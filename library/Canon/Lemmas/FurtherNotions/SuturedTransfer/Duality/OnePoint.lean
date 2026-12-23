/-
Maps to the circle that are one on the boundary as maps of the one-point compactification.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.Curves
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Maps of a manifold modulo its boundary

The quotient of a compact manifold by its boundary is the one-point compactification of its
interior.  So the maps of the compactification to the circle that are one at the added point are the
maps of the manifold that are one on its boundary, and have the same turns along trajectories.

## Main results

* `FurtherNotions.SuturedTransfer.exists_map_of_onePoint`: from the compactification to the manifold.
* `FurtherNotions.SuturedTransfer.exists_onePoint_of_map`: from the manifold to the compactification.
* `FurtherNotions.SuturedTransfer.isDualDomain_iff_forall_curve_onePoint`: the dual domain of a map of
  the compactification.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Topology Sutured Manifold3

noncomputable section

namespace FurtherNotions.SuturedTransfer

section Compactification

open OnePoint

variable {X : Type*} [TopologicalSpace X] {U : Set X}

/-- A map of the one-point compactification of an open subset of a Hausdorff space to the circle,
divided by its value at the added point and continued by one. -/
theorem exists_map_of_onePoint [T2Space X] (hU : IsOpen U) (η : C(OnePoint U, Circle)) :
    ∃ θ : C(X, Circle), (∀ x ∉ U, θ x = 1) ∧ ∀ x : U, θ x = η x / η OnePoint.infty := by
  classical
  let F : X → Circle := fun x => if h : x ∈ U then η (⟨x, h⟩ : U) / η OnePoint.infty else 1
  have hF : ∀ x : U, F x = η x / η OnePoint.infty := fun x => dif_pos x.2
  refine ⟨⟨F, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x hx => dif_neg hx, hF⟩
  by_cases hx : x ∈ U
  · refine (hU.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨x, hx⟩ : U))).1 ?_
    refine Continuous.continuousAt
      (((η.continuous.comp continuous_coe).div_const (η OnePoint.infty)).congr ?_)
    exact fun y => (hF y).symm
  · have h1 : ContinuousAt (fun y => η y / η OnePoint.infty) OnePoint.infty :=
      (η.continuous.div_const _).continuousAt
    refine tendsto_def.2 fun s hs => ?_
    have hs' : s ∈ 𝓝 (1 : Circle) := by rwa [show F x = 1 from dif_neg hx] at hs
    obtain ⟨t, -, ht, hts⟩ := continuousAt_infty.1 h1 s (by rwa [div_self'])
    filter_upwards [(ht.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
      fun ⟨y, _, hy⟩ => hx (hy ▸ y.2)] with y hy
    rw [mem_preimage]
    by_cases hyU : y ∈ U
    · rw [hF ⟨y, hyU⟩]
      exact hts fun h => hy ⟨_, h, rfl⟩
    · rw [show F y = 1 from dif_neg hyU]
      exact mem_of_mem_nhds hs'

/-- A map of a compact space that is constant off an open subset, as a map of the one-point
compactification of the subset. -/
theorem exists_onePoint_of_map [CompactSpace X] {Y : Type*} [TopologicalSpace Y] {y : Y}
    (θ : C(X, Y)) (hθ : ∀ x ∉ U, θ x = y) :
    ∃ η : C(OnePoint U, Y), η OnePoint.infty = y ∧ ∀ x : U, η x = θ x := by
  refine ⟨continuousMapMk (θ.comp ⟨Subtype.val, continuous_subtype_val⟩) y ?_, rfl, fun _ => rfl⟩
  refine (nhds_basis_opens y).tendsto_right_iff.2 fun s ⟨h1, hs⟩ => ?_
  have hK : IsClosed (θ ⁻¹' sᶜ) := hs.isClosed_compl.preimage θ.continuous
  have hKU : θ ⁻¹' sᶜ ⊆ range (Subtype.val : U → X) := fun x hx => by
    by_contra h
    rw [Subtype.range_coe] at h
    exact hx ((hθ x h).symm ▸ h1)
  refine mem_of_superset ((IsInducing.subtypeVal.isCompact_preimage' hK.isCompact
    hKU).compl_mem_coclosedCompact_of_isClosed (hK.preimage continuous_subtype_val)) fun x hx => ?_
  exact not_not.1 hx

end Compactification

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {θ : C(M, Circle)} {P : D.Surface → ℤ}

/-- A trajectory from `R₋` to `R₊` through the surface runs in the interior between its ends. -/
theorem mem_interior_of_curve {k : ℝ → M} {r t : ℝ} (hk : IsMIntegralCurveOn k D.field (Icc r t))
    (hr : k r ∈ γ.rMinus) (ht : k t ∈ γ.rPlus) {p : D.Surface} (hp : D.inclusion p ∈ k '' Icc r t)
    {x : ℝ} (hx : x ∈ Ioo r t) : k x ∈ (𝓡∂ 3).interior M := by
  obtain ⟨y, hy, hyp⟩ := hp
  obtain ⟨hpi, hp0⟩ := D.range_inclusion.subset (mem_range_self p)
  have hgl := D.isGradientLike
  have h1 := hgl.2.2.2.2.2.2.1.2.1 _ hr
  have h2 := hgl.2.2.2.2.2.2.1.2.2.1 _ ht
  have habs : |D.height (k x)| < 1 := by
    by_cases h0 : D.field (k x) = 0
    · exact hgl.abs_lt_one_of_zero h0
    have h3 := hgl.height_lt D.tori_eq_empty hx.1 (hk.mono (Icc_subset_Icc_right hx.2.le))
      fun h => by
        have := hgl.abs_lt_one_of_zero h
        rw [h1] at this
        norm_num at this
    have h4 := hgl.height_lt D.tori_eq_empty hx.2 (hk.mono (Icc_subset_Icc_left hx.1.le)) h0
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hpabs : |D.height (k y)| < 1 := by
    rw [hyp, hp0, abs_zero]
    exact one_pos
  rcases le_total x y with h | h
  · exact (hgl.mem_interior_iff_of_abs_lt D.tori_eq_empty h
      (hk.mono (Icc_subset_Icc hx.1.le hy.2)) habs hpabs).2 (hyp ▸ hpi)
  · exact (hgl.mem_interior_iff_of_abs_lt D.tori_eq_empty h
      (hk.mono (Icc_subset_Icc hy.1 hx.2.le)) hpabs habs).1 (hyp ▸ hpi)

/-- **The dual domain of a map of the one-point compactification** of the interior: its value at a
point is the change of the lifts along the trajectory from `R₋` to `R₊` through the point. -/
theorem isDualDomain_iff_forall_curve_onePoint {η : C(OnePoint ((𝓡∂ 3).interior M), Circle)}
    (hθ : ∀ q ∈ (𝓡∂ 3).boundary M, θ q = 1)
    (hη : ∀ q : (𝓡∂ 3).interior M, θ q = η q / η OnePoint.infty) :
    IsDualDomain D θ P ↔ ∀ (k : ℝ → M) (r t : ℝ) (u : ℝ → ℝ) (p : D.Surface),
      IsMIntegralCurveOn k D.field (Icc r t) → k r ∈ γ.rMinus → k t ∈ γ.rPlus →
      ContinuousOn u (Icc r t) →
      (∀ x ∈ Icc r t, ∀ q : (𝓡∂ 3).interior M, k x = q → η q = Circle.exp (2 * π * u x)) →
      D.inclusion p ∈ k '' Icc r t → u t - u r = P p := by
  obtain ⟨c, hc⟩ := Circle.exp_surjective (η OnePoint.infty)
  rw [isDualDomain_iff_forall_curve hθ]
  have hmul : ∀ x : ℝ, Circle.exp (2 * π * (x - c / (2 * π))) * η OnePoint.infty =
      Circle.exp (2 * π * x) := fun x => by
    rw [mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub, hc, div_mul_cancel]
  constructor
  · intro h k r t u p hk hr ht hu huη hp
    have hrt : r < t := by
      obtain ⟨x, hx, -⟩ := hp
      refine (hx.1.trans hx.2).lt_of_ne fun e => γ.disjoint_rPlus_rMinus.ne_of_mem ht hr ?_
      rw [e]
    have hc' : ContinuousOn (fun x => u x - c / (2 * π)) (Icc r t) := hu.sub continuousOn_const
    have hIoo : EqOn (fun x => Circle.exp (2 * π * (u x - c / (2 * π)))) (fun x => θ (k x))
        (Ioo r t) := fun x hx => by
      have hi := mem_interior_of_curve hk hr ht hp hx
      show _ = θ ((⟨k x, hi⟩ : (𝓡∂ 3).interior M) : M)
      rw [hη, huη x (Ioo_subset_Icc_self hx) ⟨k x, hi⟩ rfl, eq_div_iff_mul_eq', hmul]
    have := h k r t _ p hk hr ht hc' (hIoo.of_subset_closure
      (Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul hc'))
      (θ.continuous.comp_continuousOn hk.continuousOn) Ioo_subset_Icc_self
      (closure_Ioo hrt.ne).superset) hp
    linarith
  · intro h k r t u p hk hr ht hu huθ hp
    have := h k r t (fun x => u x + c / (2 * π)) p hk hr ht (hu.add continuousOn_const)
      (fun x hx q hq => by
        rw [← hmul, add_sub_cancel_right, huθ x hx, hq, hη, div_mul_cancel]) hp
    linarith

end FurtherNotions.SuturedTransfer

end
