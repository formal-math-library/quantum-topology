/-
The places of a general line with flat unitary bundles are a closed set.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Line.Isomorphisms
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Compactness

/-!
# Limits of flat unitary bundles on a line

The flat unitary bundles of a surface form a compact space, and the maps to the bundles of a line
have limits, up to scalars.  On a general line the limits are isomorphisms.

## Main results

* `LaszloRigidity.exists_analyticAt_of_tendsto`: limits of functions on a punctured disc.
* `LaszloRigidity.isClosed_setOf_isModification`: the places with flat unitary bundles.
-/

open Complex Set Filter Topology Metric Matrix FlatConnection QuantumRep.SUn LaszloRoute
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful FurtherProofs.LaszloSection LaszloVacuum
open StableMappingClass.Moduli
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace LaszloRigidity

/-- **Limits of functions on a punctured disc** that extend over the centre and have a common bound
on the circle extend over the centre. -/
theorem exists_analyticAt_of_tendsto {α : Type*} (u : Ultrafilter α) {q : α → ℂ → ℂ} {Q : ℂ → ℂ}
    {z : ℂ} {r B : ℝ} (hr : 0 < r)
    (hd : ∀ᶠ a in (u : Filter α), ∀ w ∈ closedBall z r, w ≠ z → DifferentiableAt ℂ (q a) w)
    (hz : ∀ᶠ a in (u : Filter α), ∃ b, AnalyticAt ℂ b z ∧ ∀ᶠ w in 𝓝[≠] z, q a w = b w)
    (hB : ∀ᶠ a in (u : Filter α), ∀ w ∈ sphere z r, ‖q a w‖ ≤ B)
    (hQ : ∀ w ∈ ball z r, w ≠ z → Tendsto (fun a => q a w) u (𝓝 (Q w))) :
    ∃ H, AnalyticAt ℂ H z ∧ ∀ᶠ w in 𝓝[≠] z, Q w = H w := by
  classical
  obtain ⟨b, hb⟩ := hz.choice
  let G : α → ℂ → ℂ := fun a => Function.update (q a) z (b a z)
  have hGz : ∀ a, G a z = b a z := fun a => Function.update_self _ _ _
  have hGw : ∀ a w, w ≠ z → G a w = q a w := fun a w hw => Function.update_of_ne hw _ _
  have h1 : ∀ᶠ a in (u : Filter α), ∀ w ∈ closedBall z r, DifferentiableAt ℂ (G a) w := by
    filter_upwards [hd, hb] with a hda hba w hw
    rcases eq_or_ne w z with rfl | hwz
    · refine hba.1.differentiableAt.congr_of_eventuallyEq ?_
      filter_upwards [eventually_nhdsWithin_iff.1 hba.2] with v hv
      by_cases hvz : v = w
      · rw [hvz, hGz]
      · rw [hGw a v hvz, hv hvz]
    · refine (hda w hw hwz).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hwz] with v hv using hGw a v hv
  obtain ⟨H, hH, hGH⟩ := exists_limit_of_bounded u (G := G) (c := z) (R := r) (M := B) (by
    filter_upwards [h1, hB] with a ha hBa
    exact ⟨fun w hw => (ha w (ball_subset_closedBall hw)).differentiableWithinAt, fun w hw =>
      norm_extension_le hr ha (fun v hv => by
        rw [hGw a v (ne_of_mem_sphere hv hr.ne')]
        exact hBa v hv) (ball_subset_closedBall hw)⟩)
  refine ⟨H, hH.analyticAt (ball_mem_nhds z hr), ?_⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hr), self_mem_nhdsWithin] with w hw hwz
  refine tendsto_nhds_unique (hQ w hw hwz) (((hGH (dist w z) hw (fun _ => id)
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε => .of_forall fun a v _ => by simpa using hε)
      ).tendsto_at (mem_closedBall.2 le_rfl)).congr fun a => hGw a w hwz)

variable {g N : ℕ}

/-- The entries of a matrix bound those of its products with unitary matrices. -/
theorem norm_mul_mul_le {U V : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (hV : V ∈ unitaryGroup (Fin N) ℂ) (M : Matrix (Fin N) (Fin N) ℂ) :
    ‖fun q : Fin N × Fin N => (U * M * V) q.1 q.2‖ ≤
      (N * N : ℝ) * ‖fun q : Fin N × Fin N => M q.1 q.2‖ := by
  set B := ‖fun q : Fin N × Fin N => M q.1 q.2‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (N * B) fun b _ => ?_).trans_eq
    (by simp [mul_assoc]))
  rw [norm_mul, Matrix.mul_apply]
  refine (mul_le_of_le_one_right (norm_nonneg _) (entry_norm_bound_of_unitary hV b q.2)).trans
    ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ B fun a _ => ?_).trans_eq (by simp)))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary hU q.1 a)).trans
    (norm_le_pi_norm (fun q : Fin N × Fin N => M q.1 q.2) (a, b))

/-- The rows of a product with the loop of a place on the line. -/
theorem loopMatrix_line_mul_apply (p : {p : Fin N × Fin N // p.1 ≠ p.2}) (b s : ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ) (i l : Fin N) : (loopMatrix [(p, -1, b)] s * X) i l =
      X i l + (if i = p.1.1 then b else 0) * s⁻¹ * X p.1.2 l := by
  rw [loopMatrix_line, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hi : i = p.1.1
  · rw [if_pos hi, hi, single_mul_apply_same, one_mul]
  · rw [if_neg hi, single_mul_apply_of_ne _ _ _ _ _ hi]
    ring

namespace IsLineMap

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ τ : Tuple g N}
  {p : {p : Fin N × Fin N // p.1 ≠ p.2}} {b : ℂ} {ψ : ℂ → Matrix (Fin N) (Fin N) ℂ}

/-- The values on an orbit have bounded quotients. -/
theorem norm_le (hψ : IsLineMap (mirrorMarking h) (values ρ) (values τ) p b ψ) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (γ : RelatorGroup g) {z : ℂ}
    (hz : z ∈ offOrbits (mirrorHom h) {I}) :
    ‖fun q : Fin N × Fin N => ψ z q.1 q.2‖ ≤
      (N * N : ℝ) * ‖fun q : Fin N × Fin N => ψ (moebius (mirrorHom h γ) z) q.1 q.2‖ := by
  obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
  have h1 : ψ z = star (FreeGroup.lift ρ w).1 *
      ψ (moebius (mirrorHom h (PresentedGroup.mk _ w)) z) * (FreeGroup.lift τ w).1 := by
    rw [mul_assoc, hψ.apply_moebius hg hh w hz, ← mul_assoc, su_star_mul, one_mul]
  rw [h1]
  exact norm_mul_mul_le (Unitary.star_mem (FreeGroup.lift ρ w).2.1) (FreeGroup.lift τ w).2.1 _

/-- The entries are functions with simple poles. -/
theorem isPolarTuple (hψ : IsLineMap (mirrorMarking h) (values ρ) (values τ) p b ψ) (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) {n : ℂ → ℕ} (hn : n I = 1) :
    IsPolarTuple (mirrorHom h) {I} n fun z (q : Fin N × Fin N) => ψ z q.1 q.2 where
  differentiableAt z hz q := (hψ.isHolomorphicOffOrbit q.1 q.2).differentiableAt (by
    filter_upwards [eventually_nhds_mem_offOrbits (isProperCocompact_mirrorHom hg hh)
      (finite_singleton I) (by simp [upperHalfPlaneSet]) hz] with w hw
      using (mem_offOrbits_singleton hg hh).1 hw)
  exists_analyticAt := by
    rintro _ rfl ⟨i, j⟩
    obtain ⟨Z, hZ, he⟩ := hψ.exists_rows
    rw [hn]
    by_cases hi : i = p.1.1
    · subst hi
      refine ⟨fun w => (w - I) * Z w p.1.1 j + b * Z w p.1.2 j, ?_, ?_⟩
      · have h1 := hZ p.1.1 j
        have h2 := hZ p.1.2 j
        fun_prop
      · filter_upwards [he, self_mem_nhdsWithin] with w hw hwI
        have h0 := sub_ne_zero.2 hwI
        rw [← hw.2, ← hw.1 _ p.2.symm]
        field_simp
        ring
    · refine ⟨fun w => (w - I) * Z w i j, ?_, ?_⟩
      · have h1 := hZ i j
        fun_prop
      · filter_upwards [he] with w hw
        rw [← hw.1 i hi, pow_one]

/-- **Maps to the bundles of a line have limits** other than zero, up to scalars. -/
theorem exists_limit {α : Type*} (u : Ultrafilter α) (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {τ : α → Tuple g N} {τ₀ : Tuple g N} {b : α → ℂ} {b₀ : ℂ} {ψ : α → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hψ : ∀ a, IsLineMap (mirrorMarking h) (values ρ) (values (τ a)) p (b a) (ψ a))
    (hτ : Tendsto τ u (𝓝 τ₀)) (hb : Tendsto b u (𝓝 b₀))
    (hne : ∀ a, ∃ z ∈ offOrbits (mirrorHom h) {I}, ψ a z ≠ 0) :
    ∃ Ψ, IsLineMap (mirrorMarking h) (values ρ) (values τ₀) p b₀ Ψ ∧
      ∃ z ∈ offOrbits (mirrorHom h) {I}, Ψ z ≠ 0 := by
  classical
  have hP : ({I} : Set ℂ) ⊆ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hι := isProperCocompact_mirrorHom hg hh
  let n : ℂ → ℕ := fun z => if z = I then 1 else 0
  have hn : n I = 1 := if_pos rfl
  have hn0 : ∀ z ∈ offOrbits (mirrorHom h) {I}, n z = 0 := fun z hz =>
    if_neg fun h0 => notMem_offOrbits hP (mem_singleton I) (h0 ▸ hz)
  obtain ⟨c, F, hF, ⟨y, hy, hFy⟩, hlim, hB⟩ := LaszloVacuum.exists_limit hι (finite_singleton I) hP
    hn0 u (fun a => (hψ a).isPolarTuple hg hh hn) (by positivity : (0 : ℝ) ≤ N * N)
    (fun a γ z hz => (hψ a).norm_le hg hh γ hz) fun a => by
      obtain ⟨z, hz, hψz⟩ := hne a
      exact ⟨z, hz, fun h0 => hψz (Matrix.ext fun i j => congrFun h0 (i, j))⟩
  have hlim' : ∀ z ∈ offOrbits (mirrorHom h) {I}, Tendsto (fun a => c a • ψ a z) u
      (𝓝 (Matrix.of fun i j => F z (i, j))) := fun z hz =>
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 (hlim z hz) (i, j)
  refine ⟨fun z => Matrix.of fun i j => F z (i, j), ⟨fun i j z hz => ?_, fun x z hz => ?_, ?_⟩,
    y, hy, fun h0 => hFy (funext fun q => congrFun (congrFun h0 q.1) q.2)⟩
  · exact (hF.differentiableAt z ((mem_offOrbits_singleton hg hh).2 hz) (i, j)
      ).differentiableWithinAt
  · have h1 := (mem_offOrbits_singleton hg hh).2 ⟨z.im_pos, hz⟩
    have h2 := moebius_mem_offOrbits hP (PresentedGroup.of x) h1
    rw [mirrorHom_of hg hh, moebius_coe] at h2
    have h3 : Tendsto (fun a => values (τ a) x) u (𝓝 (values τ₀ x)) :=
      tendsto_pi_nhds.1 ((continuous_values.tendsto τ₀).comp hτ) x
    refine tendsto_nhds_unique ((hlim' _ h2).mul h3)
      ((tendsto_const_nhds.mul (hlim' _ h1)).congr fun a => ?_)
    rw [smul_mul_assoc, (hψ a).map_generator x z hz, mul_smul_comm]
  · obtain ⟨r, hr, hball⟩ := exists_radius hι (finite_singleton I) hP hI
    have hsO : ∀ w ∈ sphere I r, w ∈ offOrbits (mirrorHom h) {I} := fun w hw =>
      hball w (sphere_subset_closedBall hw) (ne_of_mem_sphere hw hr.ne')
    obtain ⟨B, hB⟩ : ∃ B, ∀ w ∈ sphere I r, ∀ a,
        ‖c a • fun q : Fin N × Fin N => ψ a w q.1 q.2‖ ≤ B := by
      refine (isCompact_sphere I r).induction_on (p := fun s => ∃ B, ∀ w ∈ s, ∀ a,
        ‖c a • fun q : Fin N × Fin N => ψ a w q.1 q.2‖ ≤ B) ⟨0, by simp⟩
          (fun s t hst ⟨B, hB⟩ => ⟨B, fun w hw => hB w (hst hw)⟩)
          (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun w hw a => ?_⟩) fun w hw => ?_
      · exact hw.elim (fun hw => (hB w hw a).trans (le_max_left _ _))
          fun hw => (hB' w hw a).trans (le_max_right _ _)
      · obtain ⟨B, hB⟩ := hB w (hsO w hw)
        exact ⟨_, nhdsWithin_le_nhds hB, B, fun v hv => hv⟩
    have hB' : ∀ w ∈ sphere I r, ∀ a i l, ‖(c a • ψ a w) i l‖ ≤ B := fun w hw a i l =>
      (norm_le_pi_norm (c a • fun q : Fin N × Fin N => ψ a w q.1 q.2) (i, l)).trans (hB w hw a)
    have key : ∀ i l, ∃ H, AnalyticAt ℂ H I ∧ ∀ᶠ w in 𝓝[≠] I,
        (loopMatrix [(p, -1, -b₀)] (w - I) * Matrix.of fun i j => F w (i, j)) i l = H w :=
      fun i l => by
        refine exists_analyticAt_of_tendsto u (q := fun a w =>
          (loopMatrix [(p, -1, -b a)] (w - I) * (c a • ψ a w)) i l)
          (B := B + (‖b₀‖ + 1) * r⁻¹ * B) hr (.of_forall fun a w hw hwI => ?_)
          (.of_forall fun a => ?_) ?_ fun w hw hwI => ?_
        · have h1 := fun i => ((hψ a).isPolarTuple hg hh hn).differentiableAt w
            (hball w hw hwI) (i, l)
          have h2 := sub_ne_zero.2 hwI
          simp only [loopMatrix_line_mul_apply, Matrix.smul_apply, smul_eq_mul]
          fun_prop (disch := assumption)
        · obtain ⟨Z, hZ, he⟩ := (hψ a).isRegular
          refine ⟨fun w => c a * Z (w - I) i l, analyticAt_const.mul
            ((hZ i l).comp_of_eq (by fun_prop) (sub_self _)), ?_⟩
          rw [← map_I_add_nhdsNE, eventually_map]
          filter_upwards [he] with s hs
          rw [mul_smul_comm, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left, hs]
        · filter_upwards [hb.norm.eventually_le_const (lt_add_one _)] with a ha w hw
          have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB' w hw a i l)
          rw [loopMatrix_line_mul_apply]
          refine (norm_add_le _ _).trans (add_le_add (hB' w hw a i l) ?_)
          rw [norm_mul, norm_mul, norm_inv, mem_sphere_iff_norm.1 hw]
          refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hB' w hw a _ l)
            (norm_nonneg _) (by positivity)
          split_ifs
          · rwa [norm_neg]
          · rw [norm_zero]
            positivity
        · have h1 := fun i => tendsto_pi_nhds.1 (tendsto_pi_nhds.1
            (hlim' w (hball w (ball_subset_closedBall hw) hwI)) i) l
          simp only [loopMatrix_line_mul_apply]
          refine (h1 i).add (Tendsto.mul (Tendsto.mul ?_ tendsto_const_nhds) (h1 _))
          split_ifs
          · exact hb.neg
          · exact tendsto_const_nhds
    choose H hH he using key
    refine ⟨fun s => Matrix.of fun i l => H i l (I + s), fun i l =>
      (hH i l).comp_of_eq (by fun_prop) (add_zero _), ?_⟩
    have h1 := eventually_all.2 fun i => eventually_all.2 (he i)
    rw [← map_I_add_nhdsNE, eventually_map] at h1
    filter_upwards [h1] with s hs
    ext i l
    rw [← add_sub_cancel_left I s, add_sub_cancel_left I s]
    simpa using hs i l

end IsLineMap

/-- **The places of a general line with flat unitary bundles** are a closed set. -/
theorem isClosed_setOf_isModification [NeZero N] {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {d : ZMod N} {ρ : IrreducibleRep g N d} {x : Fin g × Fin 2}
    {hρ : IsMonomial ρ (rotationHom N x)} {p : {p : Fin N × Fin N // p.1 ≠ p.2}} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hgen : IsGeneralLine h hρ p) :
    IsClosed {b : ℂ | ∃ (τ : Tuple g N) (A : _), IsModification (mirrorMarking h)
      (values (tuple ρ)) (values τ) (loopMatrix [(p, -1, b)]) A} := by
  refine isClosed_iff_ultrafilter.2 fun b₀ u hu hs => ?_
  set S := {b : ℂ | ∃ (τ : Tuple g N) (A : _), IsModification (mirrorMarking h)
    (values (tuple ρ)) (values τ) (loopMatrix [(p, -1, b)]) A}
  let v : Ultrafilter S := u.comap Subtype.val_injective (by rwa [Subtype.range_coe])
  have hv : Tendsto (Subtype.val : S → ℂ) v (𝓝 b₀) :=
    (tendsto_comap (f := (Subtype.val : S → ℂ))).mono_right hu
  choose τ A hA using fun b : S => b.2
  obtain ⟨τ₀, -, hτ₀⟩ := isCompact_univ.ultrafilter_le_nhds (v.map τ) (by simp)
  obtain ⟨z, hz⟩ := (eventually_mem_offOrbits (isProperCocompact_mirrorHom hg hh)
    (finite_singleton I) (by simp [upperHalfPlaneSet])
    (by simp [upperHalfPlaneSet] : I ∈ upperHalfPlaneSet)).exists
  obtain ⟨Ψ, hΨ, y, hy, hΨy⟩ := IsLineMap.exists_limit v hg hh (fun b => (hA b).isLineMap) hτ₀ hv
    fun b => ⟨z, hz, fun h0 => by
      have h1 := (hA b).det_eq_one ⟨z, hz.1⟩ ((mem_offOrbits_singleton hg hh).1 hz).2
      have h2 := congrArg det h0
      have : Nonempty (Fin N) := ⟨p.1.1⟩
      rw [det_adjugate, h1, one_pow, det_zero] at h2
      exact one_ne_zero h2⟩
  obtain ⟨c, hc⟩ := hΨ.exists_det_eq hg hh
  rw [mem_offOrbits_singleton hg hh] at hy
  exact ⟨τ₀, hΨ.exists_isModification (hc y hy.1 hy.2 ▸
    hΨ.det_ne_zero hg hh hgen hy.1 hy.2 hΨy hy.1 hy.2) hc⟩

end LaszloRigidity

end
