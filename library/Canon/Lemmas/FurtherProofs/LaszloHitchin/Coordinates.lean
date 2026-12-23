/-
Global holomorphic sections give local coordinates almost everywhere.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Agreement
import Canon.Lemmas.FurtherProofs.LaszloVacuum.InjectiveDerivative

/-!
# Coordinates from global sections

Where the global holomorphic sections of one power of the line bundle separate the points of the
moduli space they separate the tangent vectors of the cone over a dense set of points.

## Main results

* `LaszloHitchin.IsConeFrame.exists_hasCoordinates`, `LaszloHitchin.dense_hasCoordinates`
-/

noncomputable section

open Filter Topology Module FurtherTheory.Faithful FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups

namespace LaszloHitchin

/-- Near a vector that is not zero no vector is a multiple of another by a root of unity. -/
theorem exists_mem_nhds_eq_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {z : V}
    (hz : z ≠ 0) {m : ℕ} (hm : 0 < m) :
    ∃ U ∈ 𝓝 z, ∀ w ∈ U, ∀ b : ℂ, b • w ∈ U → b ^ m = 1 → b = 1 := by
  obtain ⟨f, hf⟩ := SeparatingDual.exists_eq_one (R := ℂ) hz
  have h1 : ∀ᶠ b : ℂ in 𝓝 1, ¬(b ^ m = 1 ∧ b ≠ 1) := by
    refine (Set.Finite.isClosed (s := {b : ℂ | b ^ m = 1 ∧ b ≠ 1}) ?_).isOpen_compl.mem_nhds
      fun h => h.2 rfl
    exact (Polynomial.nthRootsFinset m (1 : ℂ)).finite_toSet.subset fun b hb =>
      (Polynomial.mem_nthRootsFinset hm 1).2 hb.1
  have h2 : ContinuousAt (fun x : V × V => f x.2 / f x.1) (z, z) :=
    (f.continuous.comp continuous_snd).continuousAt.div
      (f.continuous.comp continuous_fst).continuousAt (by simp [hf])
  have h3 : ∀ᶠ x : V × V in 𝓝 (z, z), ¬((f x.2 / f x.1) ^ m = 1 ∧ f x.2 / f x.1 ≠ 1) ∧ f x.1 ≠ 0 :=
    (h2.eventually (p := fun b => ¬(b ^ m = 1 ∧ b ≠ 1)) (by simpa only [hf, div_one] using h1)).and
      ((f.continuous.comp continuous_fst).continuousAt.eventually_ne (by simp [hf]))
  rw [nhds_prod_eq] at h3
  obtain ⟨U, hU, h⟩ := mem_prod_same_iff.1 h3
  refine ⟨U, hU, fun w hw b hb hbm => by_contra fun hb1 => ?_⟩
  obtain ⟨h4, h5⟩ := h (Set.mk_mem_prod hw hb)
  have h6 : f (b • w) / f w = b := by rw [map_smul, smul_eq_mul, mul_div_cancel_right₀ _ h5]
  exact h4 (by rw [h6]; exact ⟨hbm, hb1⟩)

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {T V : Type*} [NormedAddCommGroup T]
  [NormedSpace ℝ T] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {h : T → SurfaceGroupExtension g →* SL(2, ℝ)} {hh : ∀ y, IsTeichmullerPoint (h y)} {W : Set T}
  {O : Set (IrrTotal Q)} {Z : T → IrrTotal Q → V} {y : T} {p : IrrTotal Q}

/-- **Sections that separate points separate tangent vectors** near every point of the domain of
homogeneous coordinates. -/
theorem IsConeFrame.exists_hasCoordinates (hF : IsConeFrame h hh W O Z) (hy : y ∈ W) (hp : p ∈ O)
    (hV : 2 * finrank ℂ V = moduliDim g n + 2) {m : ℕ+} {r : ℕ} {t : Fin r → IrrTotal Q → ℂ}
    (ht : ∀ a, t a ∈ Q.verlindeFibre m (h y) (hh y)) (h0 : ∀ p, ∃ a, t a p ≠ 0)
    (hsep : ∀ p p' (b : ℂ), (∀ a, t a p' = b * t a p) → Q.projIrr p' = Q.projIrr p)
    {N : Set (IrrTotal Q)} (hN : N ∈ 𝓝 p) : ∃ p ∈ N, HasCoordinates Q (h y) (hh y) p := by
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let φ : V → Fin r → ℂ := fun z a => coneExtension O (Z y) m (t a) z
  have hh0 := fun a => hF.isHomogeneousOn hy (isEquivariant_of_mem (O := O) (ht a).1)
  have hφa : ∀ {a : ℂ}, a ≠ 0 → ∀ z, φ (a • z) = a ^ (m : ℕ) • φ z := fun ha z =>
    funext fun i => (hh0 i).coneExtension_smul_apply ha z
  have hφp : ∀ q ∈ O, φ (Z y q) = fun a => t a q := fun q hq =>
    funext fun i => (hh0 i).coneExtension_apply_self hq
  have hφ : ∀ᶠ z in 𝓝 (Z y p), ContDiffAt ℝ ∞ φ z := by
    have h1 := fun a => hF.eventually_coneExtension hy hp hV (isEquivariant_of_mem (ht a).1)
      (.of_forall (ht a).1.1) (.of_forall (ht a).2.1)
    filter_upwards [eventually_all.2 h1] with z hz
    exact contDiffAt_pi.2 fun a => (hz a).1
  have hform : ∀ᶠ z in 𝓝 (Z y p), ∃ a : ℂ, a ≠ 0 ∧ ∃ q ∈ N, q ∈ O ∧ z = a • Z y q := by
    refine hF.eventually_frame hy hp hV ?_
    filter_upwards [hN, hF.isOpen_right.mem_nhds hp] with q hq hqO a ha
    exact ⟨a, ha, q, hq, hqO, rfl⟩
  obtain ⟨U', hU', hroot⟩ := exists_mem_nhds_eq_one (hF.ne_zero y hy p hp) m.pos
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 ((hφ.and hform).and hU')
  -- the sections are injective on the cone near the point
  have hinj : Set.InjOn φ U := fun z hz z' hz' he => by
    obtain ⟨⟨-, a, ha, q, -, hq, rfl⟩, hz1⟩ := hU z hz
    obtain ⟨⟨-, a', ha', q', -, hq', rfl⟩, hz1'⟩ := hU z' hz'
    have h1 : ∀ i, t i q' = (a' ^ (m : ℕ))⁻¹ * a ^ (m : ℕ) * t i q := fun i => by
      have h2 := congrFun he i
      rw [hφa ha, hφa ha', hφp q hq, hφp q' hq', Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul] at h2
      rw [mul_assoc, h2, inv_mul_cancel_left₀ (pow_ne_zero _ ha')]
    obtain ⟨c, hc⟩ := (Q.proj_eq_iff _ _).1 (congrArg Subtype.val (hsep q q' _ h1)).symm
    have h2 : a • Z y q = (a * c * a'⁻¹) • a' • Z y q' := by
      rw [hF.smul_eq y hy q hq c q' hc, smul_smul, smul_smul, inv_mul_cancel_right₀ ha']
    have h3 : a * c * a'⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero ha (Circle.coe_ne_zero c))
      (inv_ne_zero ha')
    rw [h2] at he hz1 ⊢
    rw [hroot _ hz1' _ hz1 ?_, one_smul]
    obtain ⟨i, hi⟩ := h0 q'
    have h4 := congrFun he i
    rw [hφa h3, hφa ha', hφp q' hq', Pi.smul_apply, smul_eq_mul] at h4
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ ha') hi) (h4.trans (one_mul _).symm)
  obtain ⟨z, hz, hzinj⟩ := LaszloVacuum.exists_injective_fderiv (𝕜 := ℝ) hUo ⟨_, hpU⟩
    (fun z hz => (((hU z hz).1.1).of_le (by simp)).contDiffWithinAt) hinj
  obtain ⟨⟨hφz, a, ha, q, hqN, hq, rfl⟩, -⟩ := hU z hz
  refine ⟨q, hqN, r, fun _ => m, t, ht, fun b v hv => ?_⟩
  have hζ := hF.isHolomorphicSection y hy q hq
  have hζd := (hF.contMDiffAt_right hy hq).mdifferentiableAt (by simp)
  have h1 : ∀ i, fderiv ℂ (coneExtension O (Z y) m (t i)) (Z y q) (b • Z y q + vcov 1 (Z y) q v) =
      0 := fun i => by
    have hd := hF.differentiableAt_coneExtension hy hq hV (isEquivariant_of_mem (ht i).1)
      ((ht i).1.1 q) ((ht i).2.1 q)
    have h3 : fderiv ℂ (coneExtension O (Z y) m (t i)) (Z y q) (Z y q) =
        ((m : ℕ) : ℂ) • coneExtension O (Z y) m (t i) (Z y q) := by
      refine fderiv_ray_self hd ?_
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with x hx
      exact (hh0 i).coneExtension_smul_apply hx _
    have h4 : (fun p => coneExtension O (Z y) m (t i) (Z y p)) =ᶠ[𝓝 q] t i := by
      filter_upwards [hF.isOpen_right.mem_nhds hq] with p hp using
        (hh0 i).coneExtension_apply_self hp
    rw [map_add, map_smul, ← vcov_comp hζd hd h3, h3, vcov_congr h4,
      (hh0 i).coneExtension_apply_self hq, ← hv i, smul_eq_mul, smul_eq_mul]
    exact congrArg (· + _) (by ring)
  set e := b • Z y q + vcov 1 (Z y) q v with he
  have h2 : HasDerivAt (fun τ : ℝ => Z y q + τ • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add (Z y q)
  have h3 : HasDerivAt (fun τ : ℝ => φ (a • (Z y q + τ • e))) (fderiv ℝ φ (a • Z y q) (a • e)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := φ)
      (by simpa using (hφz.differentiableAt (by simp)).hasFDerivAt) (h2.const_smul a)
  have h4 : HasDerivAt (fun τ : ℝ => φ (a • (Z y q + τ • e))) 0 0 := by
    refine hasDerivAt_pi.2 fun i => ?_
    have hd := hF.differentiableAt_coneExtension hy hq hV (isEquivariant_of_mem (ht i).1)
      ((ht i).1.1 q) ((ht i).2.1 q)
    have h5 : HasDerivAt (fun τ : ℝ => coneExtension O (Z y) m (t i) (Z y q + τ • e)) 0 0 := by
      have h6 := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (l := coneExtension O (Z y) m (t i))
        (f := fun τ : ℝ => Z y q + τ • e) (l' := (fderiv ℂ (coneExtension O (Z y) m (t i))
          (Z y q)).restrictScalars ℝ) (by simpa using hd.hasFDerivAt.restrictScalars ℝ) h2
      rwa [ContinuousLinearMap.coe_restrictScalars', h1 i] at h6
    have h6 := h5.const_mul (a ^ (m : ℕ))
    rw [mul_zero] at h6
    exact h6.congr_of_eventuallyEq (.of_forall fun τ => (hh0 i).coneExtension_smul_apply ha _)
  have h5 : e = 0 := (smul_eq_zero.1 ((injective_iff_map_eq_zero _).1 hzinj _
    (h3.unique h4))).resolve_left ha
  have h6 : vcov 1 (Z y) q v = (-b) • Z y q := by
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h5
  have h7 := hF.dproj_eq_zero y hy q hq v _ h6
  rw [hζ.vcov_eq_zero h7] at h6
  exact ⟨neg_eq_zero.1 ((smul_eq_zero.1 h6.symm).resolve_right (hF.ne_zero y hy q hq)), h7⟩

omit [FiniteDimensional ℂ V] in
/-- The homogeneous coordinates for one marking. -/
theorem IsConeFrame.const (hF : IsConeFrame h hh W O Z) (hy : y ∈ W) :
    IsConeFrame (fun _ : ℝ => h y) (fun _ => hh y) Set.univ O fun _ => Z y where
  contMDiffOn x hx := (ContMDiffAt.comp (g := Z y) x (hF.contMDiffAt_right hy hx.2)
    contMDiffAt_snd).contMDiffWithinAt
  smul_eq _ _ := hF.smul_eq y hy
  isHolomorphicSection _ _ := hF.isHolomorphicSection y hy
  isOpen_left := isOpen_univ
  isOpen_right := hF.isOpen_right
  mem_of_projIrr_eq := hF.mem_of_projIrr_eq
  ne_zero _ _ := hF.ne_zero y hy
  projIrr_eq _ _ := hF.projIrr_eq y hy
  dproj_eq_zero _ _ := hF.dproj_eq_zero y hy

/-- **Where the line bundle is ample the holomorphic sections give coordinates** at a dense set of
points. -/
theorem dense_hasCoordinates {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (hV : 2 * finrank ℂ V = moduliDim g n + 2)
    (hF : ∀ p, ∃ (O : Set (IrrTotal Q)) (ζ : IrrTotal Q → V), p ∈ O ∧
      IsConeFrame (fun _ : ℝ => h) (fun _ => hh) Set.univ O fun _ => ζ)
    (hQ : EventuallyEmbeds Q.proj fun k => Q.globalSections k h hh)
    (hfin : ∀ k, FiniteDimensional ℂ (Q.verlindeFibre k h hh)) :
    Dense {p | HasCoordinates Q h hh p} := by
  obtain ⟨m, hm0, hm⟩ := hQ.exists
  have := hfin m
  let b := Module.finBasis ℂ (Q.verlindeFibre m h hh)
  have hb : ∀ s ∈ Q.verlindeFibre m h hh, ∃ a : Fin _ → ℂ, ∀ p, s p = ∑ i, a i * (b i).1 p :=
    fun s hs => ⟨b.repr ⟨s, hs⟩, fun p => by
      have h1 := congrArg ((LinearMap.proj (φ := fun _ : IrrTotal Q => ℂ) p).comp
        (Q.verlindeFibre m h hh).subtype) (b.sum_repr ⟨s, hs⟩)
      rw [map_sum] at h1
      exact h1.symm.trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)⟩
  refine fun p => mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨O, ζ, hp, hζ⟩ := hF p
  have h0 : ∀ p, ∃ i, (b i).1 p ≠ 0 := fun p => by
    by_contra! h0
    obtain ⟨F, hF, hFp⟩ := hm0 p.1
    obtain ⟨a, ha⟩ := hb _ hF.2
    exact hFp ((ha p).trans (Finset.sum_eq_zero fun i _ => by rw [h0, mul_zero]))
  have hsep : ∀ p p' (a : ℂ), (∀ i, (b i).1 p' = a * (b i).1 p) → Q.projIrr p' = Q.projIrr p := by
    intro p p' x hx
    by_contra hne
    obtain ⟨F, hF, hFp, hFp'⟩ := hm p.1 p'.1 fun h => hne (Subtype.ext h.symm)
    obtain ⟨a, ha⟩ := hb _ hF.2
    have h1 : F p'.1 = x * F p.1 := (ha p').trans (.trans (by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [hx]; ring) (congrArg (x * ·) (ha p)).symm)
    exact hFp' (by rw [h1, hFp, mul_zero])
  obtain ⟨q, hq, h⟩ := hζ.exists_hasCoordinates (Set.mem_univ (0 : ℝ)) hp hV (t := fun i => (b i).1)
    (fun i => (b i).2) h0 hsep hN
  exact ⟨q, hq, h⟩

end LaszloHitchin
