/-
Cups with the same ends are isotopic.
-/
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts
import Canon.Lemmas.Port.Manifold.UnitSpeedCurve
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Arches
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Positions
import Mathlib.Analysis.Calculus.Darboux

/-!
# Cups are unique

The definition of a cup leaves the shape of the planar arc open.  All cups with the same ends are
isotopic.

## Main results

* `FurtherTheorems.FramedCurves.IsCup.length_eq`: a cup has two ends.
* `FurtherTheorems.FramedCurves.IsCup.isIsotopic`: cups with the same ends are isotopic.
-/

open Set Filter Topology Function Module HigherBord
open FieldTheoryResults.FramedCurves
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

/-- A submanifold given by local equations has charts with retractions. -/
theorem isSubmanifold_port {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {S : Set E} (hS : IsSubmanifold d S) :
    Port.IsSubmanifold d S := fun x hx => by
  obtain ⟨A, s, O, T, hO, hT, hxO, hs, h1, h2⟩ := exists_flatChart hS hx
  let e := EuclideanSpace.equiv (Fin d) ℝ
  exact ⟨{
    domain := e.symm ⁻¹' T
    source := O ∩ A ⁻¹' T
    param := fun y => s (e.symm y)
    coord := fun y => e (A y)
    isOpen_domain := hT.preimage e.symm.continuous
    isOpen_source := hO.inter (hT.preimage A.continuous)
    contDiffOn_param := hs.comp e.symm.contDiff.contDiffOn fun _ => id
    contDiffOn_coord := (e.contDiff.comp A.contDiff).contDiffOn
    param_mem := fun y hy => ⟨(h2 _ hy).1.1, (h2 _ hy).1.2, by
      rw [mem_preimage, (h2 _ hy).2]
      exact hy⟩
    coord_mem := fun y hy => by simpa using hy.2
    coord_param := fun y hy => by rw [(h2 _ hy).2, e.apply_symm_apply]
    param_coord := fun y hy => by simpa using (h1 y ⟨hy.1, hy.2.1⟩).2 },
    hxO, (h1 x ⟨hx, hxO⟩).1⟩

variable {k : ℕ} {b : List Bool} {M : FramedCurves k [] b}
  {x : EuclideanSpace ℝ (Fin (k + 2))} {γ : ℝ → EuclideanSpace ℝ (Fin (k + 2))}

theorem height_pos_of_mem (hx : x ∈ M.carrier) : 0 < x height := by
  by_contra h
  obtain ⟨p, q, hP⟩ := exists_hasPositions M
  obtain ⟨r, -⟩ := (hP.bottom x (not_lt.1 h)).1.1 hx
  exact r.elim0

/-- The height of a curve of unit speed. -/
theorem hasDerivAt_height (hγ : Port.IsUnitCurve M.carrier γ univ) (t : ℝ) :
    HasDerivAt (fun t => γ t height) (deriv γ t height) t :=
  (heightCLM (k := k)).hasFDerivAt.comp_hasDerivAt t
    (hγ.differentiableAt isOpen_univ (mem_univ t)).hasDerivAt

/-- Above the cube a curve of unit speed runs upwards or downwards. -/
theorem deriv_eq_smul_up (hγ : Port.IsUnitCurve M.carrier γ univ) {t : ℝ} (ht : 1 ≤ γ t height) :
    deriv γ t = deriv γ t height • up k ∧ |deriv γ t height| = 1 := by
  obtain ⟨p, q, hP⟩ := exists_hasPositions M
  have hm : ∀ t, γ t ∈ M.carrier := fun t => hγ.mapsTo (mem_univ t)
  obtain ⟨s, hs⟩ := hP.exists_signFrame (hm t) fun h => h.2.not_ge ht
  have h1 := eq_smul_up (e := deriv γ t) (s := s) fun j => by
    rw [← hs, real_inner_comm]
    exact inner_deriv_frameAt (fun t => hγ.differentiableAt isOpen_univ (mem_univ t)) hm t j
  refine ⟨h1, ?_⟩
  have h2 := hγ.norm_deriv t (mem_univ t)
  rwa [h1, norm_smul, up, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h2

/-- A curve of unit speed has a horizontal tangent where its height has a critical point. -/
theorem tangent_height_eq_zero (hγ : Port.IsUnitCurve M.carrier γ univ) {t : ℝ}
    (ht : deriv γ t height = 0) : ∀ v ∈ tangentSpace M.carrier (γ t), v height = 0 := by
  have h1 := deriv_mem_tangentSpace
    (fun t => hγ.differentiableAt isOpen_univ (mem_univ t)) (fun t => hγ.mapsTo (mem_univ t)) t
  have h2 : deriv γ t ≠ 0 := fun h => by simpa [h] using hγ.norm_deriv t (mem_univ t)
  rw [tangentSpace_eq_span (hγ.mapsTo (mem_univ t)) h1 h2]
  intro v hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
  simp [ht]

/-- A curve of unit speed that does not return to a point goes up in both directions. -/
theorem tendsto_height (hγ : Port.IsUnitCurve M.carrier γ univ) (hi : Injective γ) :
    Tendsto (fun t => γ t height) (cocompact ℝ) atTop := by
  refine tendsto_atTop.2 fun R => ?_
  have hK : IsCompact ((WithLp.toLp 2 : (Fin (k + 2) → ℝ) → EuclideanSpace ℝ (Fin (k + 2))) ''
      Set.pi univ fun _ => Icc 0 (max 1 R)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  filter_upwards [(hγ.tendsto_cocompact (isSubmanifold_port isSubmanifold_carrier)
    M.isClosed_carrier hi).eventually hK.compl_mem_cocompact] with t ht
  by_contra hR
  refine ht ⟨(γ t).ofLp, fun i _ => ?_, rfl⟩
  have hm := hγ.mapsTo (mem_univ t)
  induction i using Fin.lastCases with
  | last => exact ⟨(height_pos_of_mem hm).le, (not_le.1 hR).le.trans (le_max_right _ _)⟩
  | cast i => exact ⟨(M.mem_Ioo _ hm i).1.le, (M.mem_Ioo _ hm i).2.le.trans (le_max_left _ _)⟩

/-- The curves of unit speed in a cup have one turning point. -/
theorem IsCup.exists_eq (h : M.IsCup) : ∃ x₀ ∈ M.carrier,
    ∀ γ, Port.IsUnitCurve M.carrier γ univ → Injective γ ∧ (∃ u, γ u = x₀) ∧
      ∀ t, deriv γ t height = 0 → γ t = x₀ := by
  obtain ⟨-, -, -, x₀, hm, hx₀⟩ := h
  have hS : Port.IsSubmanifold 1 M.carrier := isSubmanifold_port isSubmanifold_carrier
  refine ⟨x₀, hm.1, fun γ hγ => ?_⟩
  have key : ∀ t, deriv γ t height = 0 → γ t = x₀ := fun t ht =>
    hx₀ _ ⟨hγ.mapsTo (mem_univ t), tangent_height_eq_zero hγ ht⟩
  have hc : Continuous fun t => γ t height :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_height hγ t).continuousAt
  have hi : Injective γ := by
    refine (hγ.periodic_or_injective hS).resolve_right ?_
    rintro ⟨T, hT, hper, hinj⟩
    have hper' : ∀ t, γ (t + T) height = γ t height := fun t => by rw [hper t]
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_zero hT hc.continuousOn
      (by simpa using (hper' 0).symm) fun t _ => hasDerivAt_height hγ t
    obtain ⟨d, hd1, hd2⟩ := exists_hasDerivAt_eq_zero (lt_add_of_pos_right c hT) hc.continuousOn
      (hper' c).symm fun t _ => hasDerivAt_height hγ t
    have heq := (key c hc2).trans (key d hd2).symm
    rcases lt_or_ge d T with h1 | h1
    · exact hd1.1.ne (hinj ⟨hc1.1.le, hc1.2⟩ ⟨(hc1.1.trans hd1.1).le, h1⟩ heq)
    · rw [← hper.sub_eq d] at heq
      have := hinj ⟨hc1.1.le, hc1.2⟩ ⟨sub_nonneg.2 h1, by linarith [hc1.2, hd1.2]⟩ heq
      linarith [hd1.2]
  refine ⟨hi, ?_, key⟩
  obtain ⟨u, hu⟩ := hc.exists_forall_le (tendsto_height hγ hi)
  have hu' : IsLocalMin (fun t => γ t height) u := .of_forall hu
  exact ⟨u, key u (hu'.hasDerivAt_eq_zero (hasDerivAt_height hγ u))⟩

/-- A cup is a curve of unit speed with its turning point at the time `0`. -/
theorem IsCup.exists_curve (h : M.IsCup) : ∃ γ, Port.IsUnitCurve M.carrier γ univ ∧ Injective γ ∧
    range γ = M.carrier ∧ ∀ t, deriv γ t height = 0 → t = 0 := by
  obtain ⟨x₀, hm, h1⟩ := h.exists_eq
  have hS : Port.IsSubmanifold 1 M.carrier := isSubmanifold_port isSubmanifold_carrier
  obtain ⟨γ, hγ, rfl⟩ := hS.exists_isUnitCurve M.isClosed_carrier hm
  obtain ⟨hi, -, h2⟩ := h1 γ hγ
  refine ⟨γ, hγ, hi, (range_subset_iff.2 fun t => hγ.mapsTo (mem_univ t)).antisymm fun x hx => ?_,
    fun t ht => hi (h2 t ht)⟩
  obtain ⟨δ, hδ, rfl⟩ := hS.exists_isUnitCurve M.isClosed_carrier hx
  obtain ⟨-, ⟨u, hu⟩, -⟩ := h1 δ hδ
  rw [hγ.range_eq_connectedComponentIn hS 0, ← hu, ← hδ.range_eq_connectedComponentIn hS u]
  exact mem_range_self 0

/-- After its turning point a cup rises, and above the cube it is vertical. -/
theorem exists_top (hdepth : ∀ x ∈ M.carrier, ∀ j, x (depth j) = 1 / 2)
    (hγ : Port.IsUnitCurve M.carrier γ univ) (hi : Injective γ)
    (h0 : ∀ t, deriv γ t height = 0 → t = 0) : (∀ t > 0, 0 < deriv γ t height) ∧
      ∃ T > 0, (∀ t ∈ Ico 0 T, γ t height < 1) ∧
        ∀ v ≥ 0, γ (T + v) = place (γ T row) (1 + v) := by
  have hd := hasDerivAt_height hγ
  have hc : Continuous fun t => γ t height :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have htend := tendsto_height hγ hi
  have hmin : ∀ t, γ 0 height ≤ γ t height := by
    obtain ⟨u, hu⟩ := hc.exists_forall_le htend
    have hu' : IsLocalMin (fun t => γ t height) u := .of_forall hu
    rwa [h0 u (hu'.hasDerivAt_eq_zero (hd u))] at hu
  have hpos : ∀ t > 0, 0 < deriv γ t height := by
    refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Ioi 0)
      (fun t _ => (hd t).hasDerivWithinAt) fun t ht h => (mem_Ioi.1 ht).ne' (h0 t h)).resolve_left
        fun hneg => ?_
    have h1 : StrictAntiOn (fun t => γ t height) (Ici 0) :=
      strictAntiOn_of_deriv_neg (convex_Ici 0) hc.continuousOn fun t ht => by
        rw [(hd t).deriv]
        exact hneg t (by simpa using ht)
    exact (h1 self_mem_Ici (mem_Ici.2 zero_le_one) one_pos).not_ge (hmin 1)
  have hmono : StrictMonoOn (fun t => γ t height) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn fun t ht => by
      rw [(hd t).deriv]
      exact hpos t (by simpa using ht)
  have hlt : γ 0 height < 1 := by
    by_contra hle
    have h1 := (deriv_eq_smul_up hγ (not_lt.1 hle)).2
    have h2 : IsLocalMin (fun t => γ t height) 0 := .of_forall hmin
    rw [h2.hasDerivAt_eq_zero (hd 0)] at h1
    simp at h1
  obtain ⟨t₁, h1, ht₁⟩ := (((htend.mono_left atTop_le_cocompact).eventually_ge_atTop 1).and
    (eventually_gt_atTop (0 : ℝ))).exists
  obtain ⟨T, hT, hT1⟩ := intermediate_value_Icc ht₁.le hc.continuousOn
    (show (1 : ℝ) ∈ _ from ⟨hlt.le, h1⟩)
  have hT0 : 0 < T := lt_of_le_of_ne hT.1 fun h => by
    subst h
    exact hlt.ne hT1
  refine ⟨hpos, T, hT0, fun t ht => (hmono ht.1 hT.1 ht.2).trans_eq hT1, fun v hv => ?_⟩
  have hup : ∀ t ≥ T, deriv γ t = up k := fun t ht => by
    obtain ⟨h2, h3⟩ := deriv_eq_smul_up hγ (t := t)
      (hT1.ge.trans (hmono.monotoneOn hT.1 (hT.1.trans ht) ht))
    rw [h2, ← abs_of_pos (hpos t (hT0.trans_le ht)), h3, one_smul]
  have h2 := constant_of_has_deriv_right_zero (f := fun t => γ t - (t - T) • up k) (a := T)
    (b := T + v) ((hγ.continuous).sub (by fun_prop)).continuousOn (fun t ht => by
      have h3 := (hγ.differentiableAt isOpen_univ (mem_univ t)).hasDerivAt.sub
        (((hasDerivAt_id t).sub_const T).smul_const (up k))
      rw [hup t ht.1, one_smul, sub_self] at h3
      exact h3.hasDerivWithinAt) (T + v) ⟨le_add_of_nonneg_right hv, le_rfl⟩
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at h2
  rw [place_add, ← sub_eq_iff_eq_add, h2]
  exact ext_coords (by rw [place_height]; exact hT1) (place_row _ _).symm fun j => by
    rw [hdepth _ (hγ.mapsTo (mem_univ T)), place_depth]

/-- **A cup is a planar arc.** -/
theorem IsCup.exists_isBend (h : M.IsCup) : ∃ (c : ℝ → EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ),
    IsBend c u ∧ Injective c ∧ deriv c u ≠ 0 ∧ range c = M.carrier := by
  obtain ⟨γ, hγ, hi, hr, h0⟩ := h.exists_curve
  have hn := hγ.comp_neg isOpen_univ
  rw [preimage_univ] at hn
  have hdn : ∀ t, deriv (fun t => γ (-t)) t height = -deriv γ (-t) height := fun t => by
    rw [deriv_comp_neg, PiLp.neg_apply]
  obtain ⟨h1, T, hT, h2, h3⟩ := exists_top h.2.2.1 hγ hi h0
  obtain ⟨h1', T', hT', h2', h3'⟩ := exists_top h.2.2.1 hn (hi.comp neg_injective) fun t ht =>
    neg_eq_zero.1 (h0 _ (neg_eq_zero.1 ((hdn t).symm.trans ht)))
  have hm : 0 < T + T' := add_pos hT hT'
  have haff : ∀ t, HasDerivAt (fun t => (T + T') * t - T') (T + T') t := fun t => by
    simpa using ((hasDerivAt_id t).const_mul (T + T')).sub_const T'
  have hd : ∀ t, HasDerivAt (fun t => γ ((T + T') * t - T') height)
      (deriv γ ((T + T') * t - T') height * (T + T')) t := fun t =>
    (hasDerivAt_height hγ _).comp t (haff t)
  have hmem : ∀ t, γ t ∈ M.carrier := fun t => hγ.mapsTo (mem_univ t)
  refine ⟨fun t => γ ((T + T') * t - T'), T' / (T + T'), ?_, ?_, ?_, ?_⟩
  · refine
      { contDiff := (contDiffOn_univ.1 hγ.contDiffOn).comp (by fun_prop)
        mem_Ioo := fun t => M.mem_Ioo _ (hmem _)
        depth_eq := fun t => h.2.2.1 _ (hmem _)
        inside := fun t ht => ⟨height_pos_of_mem (hmem _), ?_⟩
        exists_eq := fun ε => ⟨T + T', hm, fun v hv => ?_⟩
        turn_mem := ⟨by positivity, (div_lt_one hm).2 (by linarith)⟩
        falls := fun t ht => ?_
        rises := fun t ht => ?_ }
    · have h4 := mul_pos hm ht.1
      have h5 := mul_lt_of_lt_one_right hm ht.2
      rcases le_total 0 ((T + T') * t - T') with h6 | h6
      · exact h2 _ ⟨h6, by linarith⟩
      · have h7 := h2' (-((T + T') * t - T')) ⟨neg_nonneg.2 h6, by linarith⟩
        rwa [neg_neg] at h7
    · have h4 : 0 ≤ (T + T') * v := mul_nonneg hm.le hv
      cases ε
      · have h5 : (T + T') * beyond false v - T' = -(T' + (T + T') * v) := by
          rw [beyond_false]
          ring
        have h6 : (T + T') * beyond false 0 - T' = -T' := by simp
        rw [h5, h6]
        exact h3' _ h4
      · have h5 : (T + T') * beyond true v - T' = T + (T + T') * v := by
          rw [beyond_true]
          ring
        have h6 : (T + T') * beyond true 0 - T' = T := by simp
        rw [h5, h6]
        exact h3 _ h4
    · rw [(hd t).deriv]
      rw [lt_div_iff₀' hm] at ht
      have h4 := h1' (-((T + T') * t - T')) (by linarith)
      rw [hdn, neg_neg] at h4
      exact mul_neg_of_neg_of_pos (neg_pos.1 h4) hm
    · rw [(hd t).deriv]
      rw [gt_iff_lt, div_lt_iff₀' hm] at ht
      exact mul_pos (h1 _ (by linarith)) hm
  · refine hi.comp fun t t' h => ?_
    simpa [hm.ne'] using h
  · intro h4
    have h5 := (hγ.differentiableAt isOpen_univ (mem_univ _)).hasDerivAt.scomp (T' / (T + T'))
      (haff (T' / (T + T')))
    have h6 := (smul_eq_zero.1 (h5.deriv.symm.trans h4)).resolve_left hm.ne'
    simpa [h6] using hγ.norm_deriv _ (mem_univ ((T + T') * (T' / (T + T')) - T'))
  · rw [← hr]
    exact Surjective.range_comp (f := fun t => (T + T') * t - T')
      (fun y => ⟨(y + T') / (T + T'), by field_simp; ring⟩) γ

/-- A cup has two ends. -/
theorem IsCup.length_eq (h : M.IsCup) : b.length = 2 := by
  obtain ⟨c, u, hc, hi, -, hr⟩ := h.exists_isBend
  obtain ⟨p, hp, hp', -⟩ := M.hasSigns_top
  have key ε v (hv : 0 ≤ v) : c (beyond ε v) height = 1 ↔ v = 0 := by
    obtain ⟨m, hm, h1⟩ := hc.exists_eq ε
    rw [h1 v hv, place_height, add_eq_left, mul_eq_zero, or_iff_right hm.ne']
  have h1 : (fun i => (p i).1) '' univ = c '' {0, 1} := by
    ext x
    rw [image_univ, mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have h2 : (p i).1 height = 1 := hp'.le (mem_range_self i)
      obtain ⟨t, ht⟩ := hr.ge (p i).2
      rw [← ht] at h2 ⊢
      refine mem_image_of_mem c ?_
      rcases le_or_gt t 0 with h0 | h0
      · have := (key false (-t) (neg_nonneg.2 h0)).1 (by simpa using h2)
        exact .inl (neg_eq_zero.1 this)
      rcases le_or_gt 1 t with h3 | h3
      · have := (key true (t - 1) (sub_nonneg.2 h3)).1 (by simpa using h2)
        exact .inr (sub_eq_zero.1 this)
      · exact absurd h2 (hc.inside t ⟨h0, h3⟩).2.ne
    · rintro ⟨t, ht, rfl⟩
      have h2 : c t height = 1 := by
        rcases ht with rfl | rfl
        · simpa using (key false 0 le_rfl).2 rfl
        · simpa using (key true 0 le_rfl).2 rfl
      obtain ⟨i, hi⟩ := hp'.ge (show (⟨c t, hr.le (mem_range_self t)⟩ : M.carrier) ∈ _ from h2)
      exact ⟨i, congrArg Subtype.val hi⟩
  have h2 : Injective fun i => (p i).1 := fun i j h => hp.injective (congrArg (fun x => x row) h)
  have h3 := congrArg Set.ncard h1
  rwa [ncard_image_of_injective _ h2, ncard_image_of_injective _ hi, ncard_univ, Nat.card_fin,
    ncard_pair zero_ne_one] at h3

/-- **Cups with the same ends are isotopic.** -/
theorem IsCup.isIsotopic {s s' : Bool} {M N : FramedCurves k [] [s, s']} (hM : M.IsCup)
    (hN : N.IsCup) : M.IsIsotopic N := by
  obtain ⟨c, u, h1, h2, h3, h4⟩ := hM.exists_isBend
  obtain ⟨c', u', h5, h6, h7, h8⟩ := hN.exists_isBend
  obtain ⟨d, v, h9, h10⟩ := h1.exists_isArch h2 h3
  obtain ⟨d', v', h11, h12⟩ := h5.exists_isArch h6 h7
  exact h9.isIsotopic h11 (h10.trans h4).symm hM.2.1 (h12.trans h8).symm hN.2.1

end FurtherTheorems.FramedCurves
