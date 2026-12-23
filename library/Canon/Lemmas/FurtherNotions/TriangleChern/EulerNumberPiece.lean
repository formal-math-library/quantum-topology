/-
Turns of functions without zeros on a compact surface with boundary.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SurfaceWindings
import Canon.Lemmas.Topology.DiscBoundary
import Canon.Lemmas.Topology.PoleDegree
import Mathlib.Analysis.Complex.Tietze

/-!
# Turns along the boundary of a compact piece of a surface

A compact piece of a Riemann surface is bounded by disjoint closed curves that have it on their
left.  A function on the piece that is continuous and without zeros off finitely many inner points
turns along the boundary as often as round these points together.

## Main definitions

* `FurtherNotions.TriangleChern.IsPiece F e`: the compact set `F` is bounded by the curves `e`.

## Main results

* `FurtherNotions.TriangleChern.sum_mul_turn_eq_zero`: weighted turns along the curves of a jump.
* `FurtherNotions.TriangleChern.IsPiece.sum_turn_eq`: inner turns are turns along the boundary.
-/

noncomputable section

namespace FurtherNotions.TriangleChern

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
  PoleDegree
open scoped Manifold Real

/-- A function without zeros on a compact set extends, without zeros, to an open set about it. -/
theorem exists_extension_ne_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] {K : Set X} (hK : IsCompact K) {h : X → ℂ} (hh : ContinuousOn h K)
    (h0 : ∀ x ∈ K, h x ≠ 0) :
    ∃ (O : TopologicalSpace.Opens X) (g : X → ℂ), K ⊆ O ∧ ContinuousOn g O ∧
      (∀ x ∈ O, g x ≠ 0) ∧ EqOn g h K := by
  classical
  obtain ⟨L, hL, hKL⟩ := exists_compact_superset hK
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have hm : MapsTo Subtype.val (Subtype.val ⁻¹' K : Set L) K := fun x hx => hx
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq
    (hK.isClosed.preimage (continuous_subtype_val (p := (· ∈ L))))
    ⟨fun x => h x.1, (hh.comp continuous_subtype_val.continuousOn hm).domRestrict⟩
  set G : X → ℂ := fun x => if hx : x ∈ L then g ⟨x, hx⟩ else 0 with hG
  have hGc : ContinuousOn G (interior L) :=
    (continuousOn_iff_continuous_domRestrict.2 (g.continuous.congr fun x => by
      simp [hG, domRestrict])).mono interior_subset
  have he : EqOn G h K := fun x hx => (dif_pos (interior_subset (hKL hx))).trans
    (DFunLike.congr_fun hg ⟨⟨x, interior_subset (hKL hx)⟩, hx⟩)
  exact ⟨⟨interior L ∩ G ⁻¹' {0}ᶜ, hGc.isOpen_inter_preimage isOpen_interior
    isOpen_compl_singleton⟩, G, fun x hx => ⟨hKL hx, fun e => h0 x hx ((he hx).symm.trans e)⟩,
    hGc.mono inter_subset_left, fun x hx => hx.2, he⟩

variable {T : Type*} [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T]

omit [RiemannSurface T] in
/-- Curves in general position in an open part of a surface. -/
theorem isArrangement_codRestrict {ι : Type*} {c : ι → Circle → T} (hc : IsArrangement c)
    (O : TopologicalSpace.Opens T) (hO : ∀ i z, c i z ∈ O) :
    IsArrangement fun i z => (⟨c i z, hO i z⟩ : O) where
  injective i z z' e := hc.injective i (congrArg Subtype.val e)
  contMDiff i x := (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff (U := O)
    (fun θ : ℝ => (⟨c i (Circle.exp θ), hO i _⟩ : O)) univ x).1 (hc.contMDiff i x)
  velocity_ne_zero := hc.velocity_ne_zero
  finite_inter i j hij := by
    refine ((hc.finite_inter hij).preimage Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨⟨z, rfl⟩, z', e⟩
    exact ⟨⟨z, rfl⟩, z', congrArg Subtype.val e⟩

/-- **Weighted turns.**  Let an integer function of compact support be locally constant off closed
curves in general position and jump by `A i` across the curve `i`.  Then the turns along the
curves of a function that is continuous and without zeros on the support sum to zero when they are
weighted by the jumps. -/
theorem sum_mul_turn_eq_zero {ι : Type*} [Fintype ι] {c : ι → Circle → T} (hc : IsArrangement c)
    {f : T → ℤ} (hf : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z = f p) {A : ι → ℤ}
    (hA : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) → HasJump f (c i) θ (A i))
    {K : Set T} (hK : IsCompact K) (hcK : ∀ i, range (c i) ⊆ K) (hfK : ∀ p ∉ K, f p = 0)
    {h : T → ℂ} (hh : ContinuousOn h K) (h0 : ∀ x ∈ K, h x ≠ 0) {N : ι → ℤ}
    (hN : ∀ i, Winds (fun θ => h (c i (Circle.exp θ))) (N i)) : ∑ i, A i * N i = 0 := by
  have : LocallyCompactSpace T := ChartedSpace.locallyCompactSpace ℂ T
  obtain ⟨O, g, hKO, hg, hg0, hgh⟩ := exists_extension_ne_zero hK hh h0
  have hcO : ∀ i z, c i z ∈ O := fun i z => hKO (hcK i (mem_range_self z))
  have harr := isArrangement_codRestrict hc O hcO
  have hpre : ∀ p : O, (p ∉ ⋃ i, range fun z => (⟨c i z, hcO i z⟩ : O)) →
      (p : T) ∉ ⋃ i, range (c i) := fun p hp hp' => hp <| by
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 hp'
    exact mem_iUnion.2 ⟨i, z, Subtype.ext hz⟩
  set G : C(O, Circle) :=
    ⟨fun p => ⟨g p / ‖g p‖, mem_sphere_zero_iff_norm.2 (by simp [hg0 _ p.2])⟩,
      ((hg.comp_continuous continuous_subtype_val fun p => p.2).div
        (Complex.continuous_ofReal.comp
          (hg.comp_continuous continuous_subtype_val fun p => p.2).norm)
        fun p => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hg0 _ p.2))).subtype_mk _⟩ with hG
  have hΘ := isPathInvariant_angleChange G
  have hturn : ∀ i, angleChange G (curvePath _ (harr.continuous i) 0 (2 * π)) = 2 * π * N i := by
    intro i
    obtain ⟨ℓ, hℓ, hℓe, hℓn⟩ := hN i
    rw [angleChange_curvePath G _ Real.two_pi_pos.le (Complex.continuous_im.comp hℓ).continuousOn
      fun u _ => ?_]
    · have := congrArg Complex.im hℓn
      simp at this
      simpa [mul_comm] using this
    · have e : g (c i (Circle.exp u)) = Complex.exp (ℓ u) :=
        (hgh (hcK i (mem_range_self _))).trans (hℓe u).symm
      exact ((congrArg (fun w : ℂ => w / ‖w‖) e).trans (Complex.exp_div_norm_exp _)).symm
  have hcount : ∀ (θ : ℝ) (m : ℤ), crossCount θ 0 (2 * π * m) = m := fun θ m => by
    rw [crossCount, show (2 * π * m - θ) / (2 * π) = (0 - θ) / (2 * π) + m by
      field_simp; ring, Int.floor_add_intCast]
    ring
  have hzero := harr.sum_curvePath_eq_zero hΘ (f := fun p : O => f p)
    (fun p hp => continuous_subtype_val.continuousAt.eventually (hf p (hpre p hp)))
    (IsCompact.of_isClosed_subset (s := (Subtype.val : O → T) ⁻¹' K)
      (Subtype.isCompact_iff.2 (by
        rwa [image_preimage_eq_of_subset fun z hz => ⟨⟨z, hKO hz⟩, rfl⟩])) isClosed_closure
      (closure_minimal (fun p hp => by_contra fun h' => hp.2 (hfK p h'))
        (hK.isClosed.preimage continuous_subtype_val)))
    (s := fun _ => 0) (t := fun i => 2 * π * A i) fun i θ hoth _ _ => by
      rw [hcount θ (A i)]
      exact (hasJump_coe_iff O _ f θ (A i)).2 (hA i θ fun j hj ⟨z, hz⟩ =>
        hoth j hj ⟨z, Subtype.ext hz⟩)
  simp only [hΘ.curvePath_two_pi_mul, hturn, zsmul_eq_mul] at hzero
  have key : (2 * π) * ((∑ i, A i * N i : ℤ) : ℝ) = 0 := by
    rw [← hzero]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact_mod_cast (mul_eq_zero.1 key).resolve_left Real.two_pi_pos.ne'

/-- The compact set `F` is a piece of the surface bounded by the disjoint regular closed curves
`e`, each of which has `F` on its left. -/
structure IsPiece {m : ℕ} (F : Set T) (e : Fin m → Circle → T) : Prop where
  /-- The piece is compact. -/
  isCompact : IsCompact F
  /-- The curves are disjoint, simple and regular. -/
  isCurveFamily : IsCurveFamily e
  /-- The boundary of the piece lies on the curves. -/
  frontier_subset : frontier F ⊆ ⋃ k, range (e k)
  /-- The points close to the left of a curve are in the piece, those to the right are not. -/
  left : ∀ k θ, ∀ᶠ ε : ℝ in 𝓝[>] 0, sidePoint (e k) θ ε ∈ F ∧ sidePoint (e k) θ (-ε) ∉ F

variable {m : ℕ} {F : Set T} {e : Fin m → Circle → T}

/-- The boundary curves lie in the piece, but not in its interior. -/
theorem IsPiece.mem_and_notMem_interior (hF : IsPiece F e) (k : Fin m) (z : Circle) :
    e k z ∈ F ∧ e k z ∉ interior F := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  refine ⟨hF.isCompact.isClosed.mem_of_tendsto
    ((tendsto_sidePoint (e k) θ).mono_left nhdsWithin_le_nhds)
    ((hF.left k θ).mono fun _ h => h.1), fun h => ?_⟩
  obtain ⟨ε, h1, h2⟩ := ((((tendsto_sidePoint (e k) θ).comp hneg).eventually
    (isOpen_interior.mem_nhds h)).and (hF.left k θ)).exists
  exact h2.2 (interior_subset h1)

open scoped Classical in
/-- **Turns inside and along the boundary.**  A function on a piece that is continuous and without
zeros off finitely many inner points turns along the boundary as often as round these points. -/
theorem IsPiece.sum_turn_eq (hF : IsPiece F e) {P : Finset T} (hP : ↑P ⊆ interior F) {h : T → ℂ}
    (hh : ContinuousOn h (F \ ↑P)) (h0 : ∀ x ∈ F \ ↑P, h x ≠ 0) {n : T → ℤ}
    (hn : ∀ q ∈ P, ∀ᶠ r : ℝ in 𝓝[>] 0,
      Winds (fun θ => h ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (n q)) {N : Fin m → ℤ}
    (hN : ∀ k, Winds (fun θ => h (e k (Circle.exp θ))) (N k)) : ∑ q ∈ P, n q = ∑ k, N k := by
  -- disjoint discs about the points
  obtain ⟨O, hO, hOdisj⟩ := P.finite_toSet.t2_separation
  have hrad : ∀ q : T, ∃ r : ℝ, q ∈ P → 0 < r ∧
      closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target ∩
        (chartAt ℂ q).symm ⁻¹' (O q ∩ interior F) ∧
      Winds (fun θ => h ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (n q) := by
    intro q
    by_cases hq : q ∈ P
    · obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem
        ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))
        (((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q)).preimage_mem_nhds
          (((hO q).2.inter isOpen_interior).mem_nhds
            (by rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]; exact ⟨(hO q).1, hP hq⟩))))
      obtain ⟨r, hr, hw⟩ :=
        (Filter.Eventually.and (p := fun r => r ∈ Ioc 0 ρ) (Ioc_mem_nhdsGT hρ) (hn q hq)).exists
      exact ⟨r, fun _ => ⟨hr.1, (closedBall_subset_closedBall hr.2).trans hρs, hw⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose r hr using hrad
  have hb : ∀ q ∈ P, closedBall (chartAt ℂ q q) (r q) ⊆ (chartAt ℂ q).target :=
    fun q hq => (hr q hq).2.1.trans inter_subset_left
  set D : T → Set T := fun q => (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) (r q)
  set B : T → Set T := fun q => (chartAt ℂ q).symm '' ball (chartAt ℂ q q) (r q)
  have hBD : ∀ q, B q ⊆ D q := fun q => image_mono ball_subset_closedBall
  have hDO : ∀ q ∈ P, D q ⊆ O q ∩ interior F :=
    fun q hq => image_subset_iff.2 ((hr q hq).2.1.trans inter_subset_right)
  have hDc : ∀ q ∈ P, IsClosed (D q) := fun q hq =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt ℂ q).continuousOn_symm.mono (hb q hq))).isClosed
  have hDdisj : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → Disjoint (D q) (D q') := fun q hq q' hq' hne =>
    (hOdisj hq hq' hne).mono ((hDO q hq).trans inter_subset_left)
      ((hDO q' hq').trans inter_subset_left)
  have hcD : ∀ q ∈ P, range (coordCircle q (r q)) ⊆ D q := by
    rintro q hq _ ⟨z, rfl⟩
    exact ⟨_, coordCircle_mem_closedBall q (hr q hq).1.le z, rfl⟩
  have heD : ∀ k, ∀ q ∈ P, Disjoint (range (e k)) (D q) := fun k q hq =>
    Set.disjoint_left.2 fun _ ⟨z, hz⟩ hp =>
      (hF.mem_and_notMem_interior k z).2 (hz ▸ (hDO q hq hp).2)
  -- the curves and the function that jumps across them
  set c : Fin m ⊕ P → Circle → T := Sum.elim e fun q => coordCircle (q : T) (r q) with hc
  set f : T → ℤ := fun p => if p ∈ F ∧ ∀ q ∈ P, p ∉ D q then 1 else 0 with hf
  have hdisj : ∀ i j, i ≠ j → Disjoint (range (c i)) (range (c j)) := by
    rintro (k | q) (k' | q') hne
    · exact hF.isCurveFamily.disjoint fun h => hne (congrArg Sum.inl h)
    · exact (heD k q' q'.2).mono_right (hcD q' q'.2)
    · exact ((heD k' q q.2).mono_right (hcD q q.2)).symm
    · exact (hDdisj q q.2 q' q'.2 fun h => hne (congrArg Sum.inr (Subtype.ext h))).mono
        (hcD q q.2) (hcD q' q'.2)
  have harr : IsArrangement c := by
    refine ⟨?_, ?_, ?_, fun i j hij => ?_⟩
    · rintro (k | q)
      exacts [hF.isCurveFamily.injective k, injective_coordCircle (hr q q.2).1 (hb q q.2)]
    · rintro (k | q)
      exacts [hF.isCurveFamily.contMDiff k, contMDiff_coordCircle (hr q q.2).1.le (hb q q.2)]
    · rintro (k | q)
      exacts [hF.isCurveFamily.velocity_ne_zero k,
        velocity_coordCircle_ne_zero (hr q q.2).1 (hb q q.2)]
    · exact finite_empty.subset (hdisj i j hij).inter_eq.subset
  have hloc : ∀ p ∉ ⋃ i, range (c i), ∀ᶠ z in 𝓝 p, f z = f p := fun p hp => by
    have hp' : ∀ i, p ∉ range (c i) := fun i h => hp (mem_iUnion.2 ⟨i, h⟩)
    have h1 : ∀ᶠ z in 𝓝 p, (z ∈ F ↔ p ∈ F) := by
      by_cases hpF : p ∈ F
      · have : p ∈ interior F := by_contra fun hi => hp <| by
          obtain ⟨k, hk⟩ := mem_iUnion.1 (hF.frontier_subset
            (by rw [hF.isCompact.isClosed.frontier_eq]; exact ⟨hpF, hi⟩))
          exact mem_iUnion.2 ⟨Sum.inl k, hk⟩
        filter_upwards [mem_interior_iff_mem_nhds.1 this] with z hz using iff_of_true hz hpF
      · filter_upwards [hF.isCompact.isClosed.isOpen_compl.mem_nhds hpF] with z hz
        exact iff_of_false hz hpF
    have h2 : ∀ᶠ z in 𝓝 p, ∀ q ∈ P, (z ∈ D q ↔ p ∈ D q) := P.eventually_all.2 fun q hq =>
      eventually_mem_coordDisc (hr q hq).1 (hb q hq) (hp' (Sum.inr ⟨q, hq⟩))
    filter_upwards [h1, h2] with z hz hz'
    exact if_congr (and_congr hz (forall₂_congr fun q hq => not_congr (hz' q hq))) rfl rfl
  have hneg : Tendsto (fun ε : ℝ => -ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds
  have hjump : ∀ i θ, (∀ j, j ≠ i → c i (Circle.exp θ) ∉ range (c j)) →
      HasJump f (c i) θ ((Sum.elim (fun _ => 1) fun _ => -1 : Fin m ⊕ P → ℤ) i) := by
    rintro (k | q) θ -
    · have hout : ∀ᶠ z in 𝓝 (e k (Circle.exp θ)), ∀ q ∈ P, z ∉ D q :=
        P.eventually_all.2 fun q hq => (hDc q hq).isOpen_compl.mem_nhds
          (Set.disjoint_left.1 (heD k q hq) (mem_range_self _))
      filter_upwards [hF.left k θ, ((tendsto_sidePoint (e k) θ).mono_left
        nhdsWithin_le_nhds).eventually hout] with ε h1 h2
      simp only [hf, hc, Sum.elim_inl, if_pos (And.intro h1.1 h2),
        if_neg fun h => h1.2 (And.left h), sub_zero]
    · have hmem := hcD q q.2 (mem_range_self (Circle.exp θ))
      have hev : ∀ᶠ z in 𝓝 (coordCircle (q : T) (r q) (Circle.exp θ)),
          f z = outside (q : T) (r q) z := by
        filter_upwards [isOpen_interior.mem_nhds (hDO q q.2 hmem).2,
          (P.erase q).eventually_all.2 fun q' hq' =>
            (hDc q' (Finset.mem_of_mem_erase hq')).isOpen_compl.mem_nhds
              (Set.disjoint_left.1 (hDdisj q q.2 q' (Finset.mem_of_mem_erase hq')
                (Finset.ne_of_mem_erase hq').symm) hmem)] with z hz hz'
        by_cases hzq : z ∈ D q
        · exact (if_neg fun h => h.2 q q.2 hzq).trans (if_pos hzq).symm
        · refine (if_pos ⟨interior_subset hz, fun q' hq' => ?_⟩).trans (if_neg hzq).symm
          by_cases e' : q' = q
          · rwa [e']
          · exact hz' q' (Finset.mem_erase.2 ⟨e', hq'⟩)
      have ht := tendsto_sidePoint (coordCircle (q : T) (r q)) θ
      filter_upwards [hasJump_outside (hr q q.2).1 (hb q q.2) θ,
        (ht.mono_left nhdsWithin_le_nhds).eventually hev, (ht.comp hneg).eventually hev]
        with ε e0 e1 e2
      exact (congrArg₂ (· - ·) e1 e2).trans e0
  -- the turns
  have hBsub : ∀ q ∈ P, q ∈ B q := fun q hq => ⟨_, mem_ball_self (hr q hq).1,
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)⟩
  have hKP : F \ ⋃ q ∈ P, B q ⊆ F \ ↑P := fun x hx => ⟨hx.1, fun hxP =>
    hx.2 (mem_iUnion₂.2 ⟨x, hxP, hBsub x hxP⟩)⟩
  have hmain := sum_mul_turn_eq_zero harr hloc hjump (K := F \ ⋃ q ∈ P, B q) (h := h)
    (N := Sum.elim N fun q => n q)
    (hF.isCompact.diff (isOpen_biUnion fun q hq => (chartAt ℂ q).isOpen_image_symm_of_subset_target
      isOpen_ball (ball_subset_closedBall.trans (hb q hq)))) ?_ (fun p hp => if_neg fun h' => hp
        ⟨h'.1, fun hpB => ?_⟩) (hh.mono hKP) (fun x hx => h0 x (hKP hx)) ?_
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
      Finset.sum_neg_distrib] at hmain
    rw [Finset.sum_coe_sort P n] at hmain
    linarith
  · rintro (k | q) _ ⟨z, rfl⟩
    · refine ⟨(hF.mem_and_notMem_interior k z).1, fun hz => ?_⟩
      obtain ⟨q, hq, hz⟩ := mem_iUnion₂.1 hz
      exact Set.disjoint_left.1 (heD k q hq) (mem_range_self z) (hBD q hz)
    · refine ⟨interior_subset (hDO q q.2 (hcD q q.2 (mem_range_self z))).2, fun hz => ?_⟩
      obtain ⟨q', hq', hz'⟩ := mem_iUnion₂.1 hz
      by_cases e' : (q : T) = q'
      · subst e'
        obtain ⟨w, hw, hwz⟩ := hz'
        have h1 := congrArg (chartAt ℂ (q : T)) hwz
        rw [(chartAt ℂ (q : T)).right_inv (hb q q.2 (ball_subset_closedBall hw))] at h1
        rw [h1, mem_ball, dist_eq_norm] at hw
        exact hw.ne ((mem_range_coordCircle_iff (hr q q.2).1 (hb q q.2)).1 (mem_range_self z)).2
      · exact Set.disjoint_left.1 (hDdisj q q.2 q' hq' e') (hcD q q.2 (mem_range_self z))
          (hBD q' hz')
  · obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hpB
    exact h'.2 q hq (hBD q hpq)
  · rintro (k | q)
    exacts [hN k, (hr q q.2).2.2]

end FurtherNotions.TriangleChern
