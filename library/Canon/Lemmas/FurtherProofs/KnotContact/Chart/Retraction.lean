/-
Displacements onto the cone over a link, and their boundary spaces.
-/
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.KnotContact.ConeFrame
import Canon.Lemmas.KnotContact.WeightUnique
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Bend
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Fields

/-!
# Displacements onto the cone over a link

A smooth map of space that is near a knot a retraction onto it and near a point off the knot
constant lifts to the cotangent bundle: project the covectors to those that vanish on the tangent
lines.  The directions that any field of such displacements keeps are the tangent spaces of the
cone, so its boundary spaces are the boundary conditions of discs on the link.

## Main results

* `KnotContact.exists_isRetraction`: the displacements exist.
* `KnotContact.IsRetraction.ker_fderiv_eq`: the directions that they keep.
* `KnotContact.IsRetraction.boundarySpace_eq`: the boundary spaces.
-/

open Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- A smooth map of space that is near the knot and a point off it a retraction onto them. -/
theorem exists_retraction_space (hp : ∀ s, K 0 s ≠ p) :
    ∃ g : Space → Space, ContDiff ℝ ∞ g ∧ ∀ q ∈ insert p (range (K 0)),
      g q = q ∧ ∀ᶠ y in 𝓝 q, g y ∈ insert p (range (K 0)) := by
  have hemb := K.isSmoothEmbedding_toCircle 0
  obtain ⟨U, r, hU, hr, hmem, hinv⟩ := Manifold.exists_smooth_retraction_of_embedding
    hemb.contMDiff hemb.isEmbedding.injective (hemb.isImmersion.injective_mfderiv (by simp))
  have hrange : range (K.toCircle 0) = range (K 0) := K.range_toCircle 0
  have hc : IsCompact (range (K 0)) :=
    (K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near hc
    (hU.inter isOpen_compl_singleton) (U := U ∩ {p}ᶜ) (by
      rintro _ ⟨s, rfl⟩
      obtain ⟨z, hz⟩ : K 0 s ∈ range (K.toCircle 0) := hrange ▸ ⟨s, rfl⟩
      exact ⟨hz ▸ hmem z, hp s⟩)
  have hg : ContDiffOn ℝ ∞ (fun q => K.toCircle 0 (r q)) U :=
    (hemb.contMDiff.comp_contMDiffOn hr).contDiffOn
  refine ⟨fun q => p + χ q • (K.toCircle 0 (r q) - p), contDiff_iff_contDiffAt.2 fun q => ?_, ?_⟩
  · by_cases hq : q ∈ C
    · exact contDiffAt_const.add (hχ.contDiffAt.smul
        ((hg.contDiffAt (hU.mem_nhds (hCU hq).1)).sub contDiffAt_const))
    · refine (contDiffAt_const (c := p)).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hq] with y hy
      simp [hχ0 y hy]
  · rintro q (rfl | hq)
    · have h0 : ∀ᶠ y in 𝓝 q, χ y = 0 := mem_of_superset
        (hC.isClosed.isOpen_compl.mem_nhds fun h => (hCU h).2 rfl) fun y hy => hχ0 y hy
      exact ⟨by simp [h0.self_of_nhds], h0.mono fun y hy => .inl (by simp [hy])⟩
    · have h1 := hχ1.filter_mono (nhds_le_nhdsSet hq)
      refine ⟨?_, h1.mono fun y hy => .inr ?_⟩
      · obtain ⟨z, rfl⟩ := hrange.symm ▸ hq
        simp [h1.self_of_nhds, hinv]
      · simp [hy, ← hrange]

/-- The cone over the link in terms of fields along the knot. -/
theorem LinkField.mem_cone_iff (V : LinkField K p) {x : Phase} :
    x ∈ conormalCone K ∪ fibreCone p ↔
      x.2 ≠ 0 ∧ x.1 ∈ insert p (range (K 0)) ∧ ⟪x.2, V.tangent x.1⟫ = 0 := by
  constructor
  · rintro (⟨h0, s, hs, h⟩ | ⟨h, h0⟩)
    · refine ⟨h0, .inr ⟨s, hs⟩, ?_⟩
      rw [← hs, V.tangent_knot, real_inner_smul_right, h, mul_zero]
    · exact ⟨h0, .inl h, by rw [h, V.tangent_point, inner_zero_right]⟩
  · rintro ⟨h0, h | ⟨s, hs⟩, ht⟩
    · exact .inr ⟨h, h0⟩
    · refine .inl ⟨h0, s, hs, ?_⟩
      rw [← hs, V.tangent_knot, real_inner_smul_right] at ht
      exact (mul_eq_zero.1 ht).resolve_left (inv_ne_zero (norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)))

/-- **The displacements for the cone over the link.** -/
theorem exists_isRetraction (K : SpaceKnot) {p : Space} (hp : ∀ s, K 0 s ≠ p) :
    ∃ N, IsRetraction (conormalCone K ∪ fibreCone p) N := by
  obtain ⟨g, hg, hgK⟩ := exists_retraction_space hp
  obtain ⟨V⟩ := nonempty_linkField hp
  let t : Space → Space := fun q => V.tangent (g q)
  have ht : ContDiff ℝ ∞ t := V.contDiff_tangent.comp hg
  have hN : ContDiff ℝ ∞ fun x : Phase => (g x.1 - x.1, -⟪x.2, t x.1⟫ • t x.1) := by
    have h1 := ht.comp (contDiff_fst (𝕜 := ℝ) (E := Space) (F := Space) (n := ∞))
    exact ((hg.comp contDiff_fst).sub contDiff_fst).prodMk
      ((contDiff_snd.inner ℝ h1).neg.smul h1)
  refine ⟨_, hN.contDiffOn, fun x _ c _ => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · simp [scaleFibre, real_inner_smul_left, smul_smul]
  · obtain ⟨-, h1, h2⟩ := V.mem_cone_iff.1 hx
    simp [t, (hgK _ h1).1, h2]
  · obtain ⟨h0, h1, h2⟩ := V.mem_cone_iff.1 hx
    have h3 : ∀ᶠ y : Phase in 𝓝 x, (y + (g y.1 - y.1, -⟪y.2, t y.1⟫ • t y.1) : Phase).2 ≠ 0 := by
      refine (continuous_id.add hN.continuous).snd.continuousAt.eventually_ne ?_
      simpa [t, (hgK _ h1).1, h2] using h0
    filter_upwards [h3, continuousAt_fst.eventually (hgK _ h1).2] with y hy hy'
    refine V.mem_cone_iff.2 ⟨hy, by simpa using hy', ?_⟩
    have hn : ⟪t y.1, t y.1⟫ = 1 ∨ t y.1 = 0 := by
      rcases hy' with h | ⟨s, hs⟩
      · exact .inr (by simp [t, h, V.tangent_point])
      · refine .inl ?_
        have := norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)
        simp only [t, ← hs, V.tangent_knot, real_inner_self_eq_norm_sq, norm_smul, norm_inv,
          norm_norm]
        field_simp
    have hs : (y + (g y.1 - y.1, -⟪y.2, t y.1⟫ • t y.1) : Phase).1 = g y.1 := by simp
    rw [hs]
    change ⟪y.2 + -⟪y.2, t y.1⟫ • t y.1, t y.1⟫ = 0
    rcases hn with h | h
    · rw [inner_add_left, real_inner_smul_left, h, mul_one, add_neg_cancel]
    · rw [h, inner_zero_right]

/-- The displacements are differentiable off the zero section. -/
theorem IsRetraction.hasFDerivAt {L : Set Phase} {N : Phase → Phase} (hN : IsRetraction L N)
    {x : Phase} (hx : x.2 ≠ 0) : HasFDerivAt N (fderiv ℝ N x) x :=
  ((hN.contDiffOn.contDiffAt ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds
    hx)).differentiableAt (by simp)).hasFDerivAt

/-- The displacements keep the velocities of curves on the cone. -/
theorem IsRetraction.fderiv_eq_zero {L : Set Phase} {N : Phase → Phase} (hN : IsRetraction L N)
    {x v : Phase} (hx : x.2 ≠ 0) {c : ℝ → Phase} (hc : HasDerivAt c v 0) (h0 : c 0 = x)
    (hL : ∀ᶠ t in 𝓝 0, c t ∈ L) : fderiv ℝ N x v = 0 :=
  ((hN.hasFDerivAt hx).comp_hasDerivAt_of_eq (0 : ℝ) hc h0.symm).unique
    ((hasDerivAt_const (0 : ℝ) (0 : Phase)).congr_of_eventuallyEq
      (hL.mono fun _ ht => hN.eq_zero _ ht))

/-- The directions that the displacements keep are tangent to the cone, read in a chart. -/
theorem IsRetraction.fderiv_mem {L : Set Phase} {N : Phase → Phase} (hN : IsRetraction L N)
    {φ : OpenPartialHomeomorph Phase Phase} {W : Submodule ℝ Phase}
    (hφ : ContDiffOn ℝ ∞ φ φ.source) (hφW : ∀ y ∈ φ.source, (y ∈ L ↔ φ y ∈ W)) {x : Phase}
    (h0 : x ∈ φ.source) (hx : x ∈ L) (hx0 : x.2 ≠ 0) {v : Phase} (hv : fderiv ℝ N x v = 0) :
    fderiv ℝ φ x v ∈ W := by
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((hφ.contDiffAt (φ.open_source.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h2 : HasDerivAt (fun t : ℝ => x + t • v + N (x + t • v)) v 0 := by
    have h := h1.add ((hN.hasFDerivAt hx0).comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp))
    rwa [hv, add_zero] at h
  have h3 : x + (0 : ℝ) • v + N (x + (0 : ℝ) • v) = x := by simp [hN.eq_zero x hx]
  refine W.closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1
    (hd.comp_hasDerivAt_of_eq (0 : ℝ) h2 h3.symm)) (eventually_nhdsWithin_of_eventually_nhds ?_)
  have h4 : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using h1.continuousAt.tendsto
  have h5 : Tendsto (fun t : ℝ => x + t • v + N (x + t • v)) (𝓝 0) (𝓝 x) := by
    simpa only [h3] using h2.continuousAt.tendsto
  filter_upwards [h4.eventually (hN.add_mem x hx), h5.eventually (φ.open_source.mem_nhds h0)]
    with t ht ht'
  refine W.smul_mem _ (W.sub_mem ((hφW _ ht').1 ht) ?_)
  simpa only [Function.comp_apply, h3] using (hφW x h0).1 hx

/-- By the charts of the cone the displacements keep three directions at most. -/
theorem IsRetraction.finrank_ker_fderiv_le {L : Set Phase} (hL : Compactness.IsLagrangianCone L)
    {N : Phase → Phase} (hN : IsRetraction L N) {x : Phase} (hx : x ∈ L) :
    Module.finrank ℝ (fderiv ℝ N x).ker ≤ 3 := by
  obtain ⟨φ, W, h0, -, hφ, hφ', hW, hφW⟩ := hL.straight x hx
  have hd : HasFDerivAt φ (fderiv ℝ φ x) x :=
    ((hφ.contDiffAt (φ.open_source.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt φ.symm (fderiv ℝ φ.symm (φ x)) (φ x) :=
    ((hφ'.contDiffAt (φ.open_target.mem_nhds (φ.map_source h0))).differentiableAt
      (by simp)).hasFDerivAt
  have hinv : (fderiv ℝ φ.symm (φ x)).comp (fderiv ℝ φ x) = .id ℝ Phase :=
    ((hd'.comp x hd).congr_of_eventuallyEq
      ((φ.eventually_left_inverse h0).mono fun y hy => hy.symm)).unique (hasFDerivAt_id x)
  refine le_of_le_of_eq (LinearMap.finrank_le_finrank_of_injective
    (f := ((fderiv ℝ φ x).toLinearMap.restrict fun v (hv : v ∈ (fderiv ℝ N x).ker) =>
      hN.fderiv_mem hφ hφW h0 hx (hL.subset hx) hv)) fun a b hab => Subtype.ext ?_) hW
  have h := congrArg (fderiv ℝ φ.symm (φ x)) (congrArg Subtype.val hab)
  have h' (v : Phase) : fderiv ℝ φ.symm (φ x) (fderiv ℝ φ x v) = v := congr($hinv v)
  exact (h' a).symm.trans (h.trans (h' b))

/-- The frame of the cone over the link is one. -/
theorem injective_linkFrame (hp : ∀ s, K 0 s ≠ p) {x : Phase}
    (hx : x ∈ conormalCone K ∪ fibreCone p) : Function.Injective (linkFrame K p x) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ hξ => ?_
  rcases hx with ⟨h0, s, hs, h⟩ | ⟨hxp, h0⟩
  · rw [linkFrame, if_neg (hs ▸ hp s), FurtherNotions.ConormalCone.coneFrame_eq ⟨h0, s, hs, h⟩] at hξ
    have hd := (deriv_parameter K s).1
    rw [hs] at hd
    have hv := K.deriv_ne_zero 0 s
    have e1 : ξ 0 = 0 := by simpa [Fin.sum_univ_three, hd, hv] using congrArg Prod.fst hξ
    have e2 : ξ 1 • cross (‖deriv (K 0) s‖⁻¹ • deriv (K 0) s) x.2 + ξ 2 • x.2 = 0 := by
      simpa [Fin.sum_univ_three, hd, e1] using congrArg Prod.snd hξ
    have e3 : ξ 2 = 0 := by
      simpa [inner_add_right, real_inner_smul_right, (inner_self_cross _ _).2, h0] using
        congrArg (fun w => ⟪x.2, w⟫) e2
    have e4 : ξ 1 = 0 := by
      rw [e3, zero_smul, add_zero] at e2
      refine (smul_eq_zero.1 e2).resolve_right fun hc => ?_
      have h1 := inner_cross_cross (‖deriv (K 0) s‖⁻¹ • deriv (K 0) s) x.2 x.2
      simp [hc, real_inner_smul_left, real_inner_smul_right, h, h0, hv] at h1
    ext i
    fin_cases i <;> assumption
  · rw [linkFrame, if_pos hxp] at hξ
    simpa [h0] using hξ

/-- Each vector of the frame of the cone is a velocity of a curve on it. -/
theorem exists_curve_linkFrame (hp : ∀ s, K 0 s ≠ p) {x : Phase}
    (hx : x ∈ conormalCone K ∪ fibreCone p) (ξ : Fin 3 → ℝ) :
    ∃ c : ℝ → Phase, HasDerivAt c (linkFrame K p x ξ) 0 ∧ c 0 = x ∧
      ∀ᶠ t in 𝓝 0, c t ∈ conormalCone K ∪ fibreCone p := by
  rcases hx with ⟨h0, s, hs, h⟩ | ⟨hxp, h0⟩
  · have hd := deriv_parameter K s
    rw [hs] at hd
    have hv := K.deriv_ne_zero 0 s
    let b : Space := ξ 1 • cross (‖deriv (K 0) s‖⁻¹ • deriv (K 0) s) x.2 + ξ 2 • x.2
    have hb : ⟪b, deriv (K 0) s⟫ = 0 := by
      have h1 := (inner_self_cross (‖deriv (K 0) s‖⁻¹ • deriv (K 0) s) x.2).1
      rw [real_inner_smul_left, mul_eq_zero] at h1
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, h, real_inner_comm,
        h1.resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hv)), mul_zero, mul_zero, add_zero]
    have h1 : HasDerivAt (fun t : ℝ => s + t * ξ 0) (ξ 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ξ 0)).const_add s
    have h2 : HasDerivAt (fun t => K 0 (s + t * ξ 0)) (ξ 0 • deriv (K 0) s) 0 :=
      ((K.contDiff 0).differentiable (by simp) s).hasDerivAt.scomp_of_eq (0 : ℝ) h1 (by simp)
    have hK' : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
    have h3 : HasDerivAt (fun t => deriv (K 0) (s + t * ξ 0)) (ξ 0 • deriv (deriv (K 0)) s) 0 :=
      (hK'.differentiable (by simp) s).hasDerivAt.scomp_of_eq (0 : ℝ) h1 (by simp)
    have h4 : HasDerivAt (fun t : ℝ => x.2 + t • b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add x.2
    have h5 := h2.prodMk
      (h4.sub (((h4.inner ℝ h3).div (h3.inner ℝ h3) (by simpa using hv)).smul h3))
    refine ⟨_, h5.congr_deriv ?_, ?_, ?_⟩
    · rw [linkFrame, if_neg (hs ▸ hp s), FurtherNotions.ConormalCone.coneFrame_eq ⟨h0, s, hs, h⟩]
      have hn : ⟪x.2, ξ 0 • deriv (deriv (K 0)) s⟫ * ‖deriv (K 0) s‖ ^ 2 /
          (‖deriv (K 0) s‖ ^ 2) ^ 2 =
            ξ 0 * (⟪x.2, deriv (deriv (K 0)) s⟫ / ‖deriv (K 0) s‖ ^ 2) := by
        rw [real_inner_smul_right]
        field_simp
      simp [Fin.sum_univ_three, hd, h, hb, hn, b]
      module
    · simp [h, hs]
    · refine (h5.continuousAt.snd.eventually_ne (by simpa [h] using h0)).mono fun t ht =>
        .inl ⟨ht, s + t * ξ 0, rfl, ?_⟩
      simp [inner_sub_left, real_inner_smul_left, K.deriv_ne_zero 0 (s + t * ξ 0)]
  · have h1 : HasDerivAt (fun t : ℝ => x + t • linkFrame K p x ξ) (linkFrame K p x ξ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (linkFrame K p x ξ)).const_add x
    refine ⟨_, h1, by simp, (h1.continuousAt.snd.eventually_ne (by simpa using h0)).mono
      fun t ht => .inr ⟨?_, ht⟩⟩
    simp [linkFrame, hxp]

/-- **The directions that the displacements keep** are those of the frame of the cone. -/
theorem IsRetraction.ker_fderiv_eq {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) {x : Phase}
    (hx : x ∈ conormalCone K ∪ fibreCone p) : (fderiv ℝ N x).ker = (linkFrame K p x).range := by
  have hL := Compactness.isLagrangianCone_union hp
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · rintro _ ⟨ξ, rfl⟩
    obtain ⟨c, hc, h0, hcL⟩ := exists_curve_linkFrame hp hx ξ
    exact hN.fderiv_eq_zero (hL.subset hx) hc h0 hcL
  · refine (hN.finrank_ker_fderiv_le hL hx).trans_eq ?_
    rw [LinearMap.finrank_range_of_inj (injective_linkFrame hp hx), Module.finrank_fin_fun]

/-- **The boundary spaces** are the boundary conditions of discs on the link. -/
theorem IsRetraction.boundarySpace_eq {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p)
    {N : Phase → Phase} (hN : IsRetraction (conormalCone K ∪ fibreCone p) N)
    {J : Phase → Phase →L[ℝ] Phase} {x : Phase} (hJ : (complexFrame J x).IsInvertible)
    (hx : x ∈ conormalCone K ∪ fibreCone p) :
    boundarySpace N J x = (linkCondition K p J x).range := by
  obtain ⟨e, he⟩ := hJ
  have h := hN.ker_fderiv_eq hp hx
  ext v
  rw [boundarySpace, linkCondition, ← he, ContinuousLinearMap.inverse_equiv]
  have h1 : v ∈ ((fderiv ℝ N x).comp (e : Vec →L[ℝ] Phase)).ker ↔ e v ∈ (fderiv ℝ N x).ker := .rfl
  rw [h1, h]
  exact exists_congr fun ξ => (ContinuousLinearEquiv.symm_apply_eq e).symm

end KnotContact

end
