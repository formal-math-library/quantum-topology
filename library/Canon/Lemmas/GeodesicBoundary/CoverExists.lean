/-
Universal coverings of spaces that are locally half-spaces.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.GeodesicBoundary.Planes
import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Universal coverings of spaces with half-space charts

A half-ball of hyperbolic 3-space is convex in the coordinates of the upper half-space, hence
contractible.  So a space covered by charts onto relatively open subsets of closed half-spaces is
locally path-connected and semilocally simply connected, and has a universal covering if it is
connected.

* `ComparisonTheorems.GeodesicBoundary.IsSideChart`: charts onto relatively open subsets of half-spaces.
* `ComparisonTheorems.GeodesicBoundary.contractibleSpace_image_side_inter_ball`: half-balls are
  contractible.
* `ComparisonTheorems.GeodesicBoundary.locallyPathConnectedSpace_of_isSideChart`,
  `ComparisonTheorems.GeodesicBoundary.semilocallySimplyConnected_of_isSideChart`.
* `ComparisonTheorems.GeodesicBoundary.exists_universalCovering`: the universal covering.
-/

open Set Metric Filter Topology Hyperbolic Hyperbolic.UpperHalfSpace

namespace ComparisonTheorems.GeodesicBoundary

/-- A half-ball cut out of a ball of hyperbolic space by the half-space `0 ≤ Re z` is
contractible. -/
theorem contractibleSpace_side_inter_ball {q : UpperHalfSpace} (hq : q ∈ side) {r : ℝ}
    (hr : 0 < r) : ContractibleSpace ↥(side ∩ ball q r) := by
  set B := ball (toEuclid (mk q.z (q.t * Real.cosh r) (mul_pos q.t_pos (Real.cosh_pos r))))
    (q.t * Real.sinh r)
  set P : Set (WithLp 2 (ℂ × ℝ)) := {x | 0 ≤ x.fst.re}
  have hP : Convex ℝ P := by
    intro x hx y hy a b ha hb _
    have hx' : 0 ≤ x.fst.re := hx
    have hy' : 0 ≤ y.fst.re := hy
    change 0 ≤ (a • x + b • y).fst.re
    simp only [WithLp.add_fst, WithLp.smul_fst, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    positivity
  have e : side ∩ ball q r = toEuclid ⁻¹' (P ∩ B) := by
    rw [ball_eq_preimage_toEuclid q hr]
    rfl
  have hmem : toEuclid q ∈ P ∩ B := by
    change q ∈ toEuclid ⁻¹' (P ∩ B)
    rw [← e]
    exact ⟨hq, mem_ball_self hr⟩
  have : ContractibleSpace ↥(P ∩ B) := (hP.inter (convex_ball _ _)).contractibleSpace ⟨_, hmem⟩
  exact ((Homeomorph.setCongr e).trans (isEmbedding_toEuclid.homeomorphOfSubsetRange
    (inter_subset_right.trans (ball_subset_range_toEuclid q r)))).contractibleSpace

/-- A half-ball of hyperbolic space is contractible. -/
theorem contractibleSpace_image_side_inter_ball (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {p : UpperHalfSpace} (hp : p ∈ g '' side) {r : ℝ} (hr : 0 < r) :
    ContractibleSpace ↥(g '' side ∩ ball p r) := by
  obtain ⟨q, hq, rfl⟩ := hp
  have := contractibleSpace_side_inter_ball hq hr
  have e : g '' (side ∩ ball q r) = g '' side ∩ ball (g q) r := by
    rw [image_inter g.injective, g.image_ball]
  exact ((g.toHomeomorph.image (side ∩ ball q r)).trans
    (Homeomorph.setCongr e)).symm.contractibleSpace

variable {M : Type*} [TopologicalSpace M]

/-- The partial homeomorphism `φ` is a chart of `M` onto a relatively open subset of a closed
half-space of hyperbolic 3-space. -/
def IsSideChart (φ : PartialHomeomorph M UpperHalfSpace) : Prop :=
  IsOpen φ.source ∧ ∃ (V : Set UpperHalfSpace) (g : UpperHalfSpace ≃ᵢ UpperHalfSpace),
    IsOpen V ∧ φ.target = V ∩ g '' side

/-- Each neighbourhood of a point in the domain of a chart onto an open piece of a half-space
contains a contractible open neighbourhood, the preimage of a half-ball. -/
theorem IsSideChart.exists_contractibleSpace {φ : PartialHomeomorph M UpperHalfSpace}
    (h : IsSideChart φ) {x : M} (hx : x ∈ φ.source) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ N ∧ ContractibleSpace W := by
  obtain ⟨hopen, V, g, hV, ht⟩ := h
  have h1 : φ.symm ⁻¹' N ∈ 𝓝[φ.target] (φ x) := by
    refine φ.continuousOn_symm (φ x) (φ.map_source hx) ?_
    rwa [φ.left_inv hx]
  obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have hxt : φ x ∈ V ∩ g '' side := ht ▸ φ.map_source hx
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.1 hV (φ x) hxt.1
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  have hball : g '' side ∩ ball (φ x) r ⊆ φ.target := fun y hy => by
    rw [ht]
    exact ⟨hsub₂ (ball_subset_ball (min_le_right _ _) hy.2), hy.1⟩
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ x) r, φ.continuousOn.isOpen_inter_preimage hopen isOpen_ball,
    ⟨hx, mem_ball_self hr⟩, fun y hy => ?_, ?_⟩
  · have := hsub₁ ⟨ball_subset_ball (min_le_left _ _) hy.2, φ.map_source hy.1⟩
    rwa [mem_preimage, φ.left_inv hy.1] at this
  · have himage : φ '' (φ.source ∩ φ ⁻¹' ball (φ x) r) = g '' side ∩ ball (φ x) r := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(ht.subset (φ.map_source hz.1)).2, hz.2⟩
      · intro hy
        refine ⟨φ.symm y, ⟨φ.map_target (hball hy), ?_⟩, φ.right_inv (hball hy)⟩
        rw [mem_preimage, φ.right_inv (hball hy)]
        exact hy.2
    have := contractibleSpace_image_side_inter_ball g hxt.2 hr
    exact (φ.homeomorphOfImageSubsetSource inter_subset_left himage).contractibleSpace

/-- A simply connected subset is relatively simply connected. -/
theorem isRelSimplyConnected_of_simplyConnectedSpace {W : Set M} [SimplyConnectedSpace W] :
    IsRelSimplyConnected W := by
  intro x y γ γ' hγ hγ'
  have hx : x ∈ W := γ.source ▸ hγ 0
  have hy : y ∈ W := γ.target ▸ hγ 1
  let δ : Path (⟨x, hx⟩ : W) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  let δ' : Path (⟨x, hx⟩ : W) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨γ' t, hγ' t⟩
      continuous_toFun := γ'.continuous.subtype_mk _
      source' := Subtype.ext γ'.source
      target' := Subtype.ext γ'.target }
  exact (SimplyConnectedSpace.paths_homotopic δ δ').map ⟨Subtype.val, continuous_subtype_val⟩

variable {A : Set (PartialHomeomorph M UpperHalfSpace)}

/-- A space covered by charts onto open pieces of half-spaces is locally path-connected. -/
theorem locallyPathConnectedSpace_of_isSideChart (hA : ∀ φ ∈ A, IsSideChart φ)
    (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source) : LocallyPathConnectedSpace M := by
  refine .of_bases (p := fun x W => W ∈ 𝓝 x ∧ IsPathConnected W) (s := fun _ W => W) (fun x => ?_)
    fun x W hW => hW.2
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨W, hW, hWN⟩ => mem_of_superset hW.1 hWN⟩⟩
  obtain ⟨φ, hφ, hx⟩ := hcov x
  obtain ⟨W, hW, hxW, hWN, hc⟩ := (hA φ hφ).exists_contractibleSpace hx hN
  exact ⟨W, ⟨hW.mem_nhds hxW, isPathConnected_iff_pathConnectedSpace.2 inferInstance⟩, hWN⟩

/-- A space covered by charts onto open pieces of half-spaces is semilocally simply connected. -/
theorem semilocallySimplyConnected_of_isSideChart (hA : ∀ φ ∈ A, IsSideChart φ)
    (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source) : SemilocallySimplyConnected M := by
  intro x
  obtain ⟨φ, hφ, hx⟩ := hcov x
  obtain ⟨W, hW, hxW, -, hc⟩ := (hA φ hφ).exists_contractibleSpace hx univ_mem
  exact ⟨W, hW.mem_nhds hxW, isRelSimplyConnected_of_simplyConnectedSpace⟩

/-- **The universal covering.** A connected space covered by charts onto open pieces of half-spaces
has a universal covering: a covering map onto it from a simply connected space. -/
theorem exists_universalCovering.{u} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {A : Set (PartialHomeomorph M UpperHalfSpace)} (hA : ∀ φ ∈ A, IsSideChart φ)
    (hcov : ∀ x, ∃ φ ∈ A, x ∈ φ.source) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (p : E → M),
      IsCoveringMap p ∧ Function.Surjective p ∧ SimplyConnectedSpace E := by
  have := locallyPathConnectedSpace_of_isSideChart hA hcov
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h := semilocallySimplyConnected_of_isSideChart hA hcov
  exact h.exists_isCoveringMap_simplyConnectedSpace

end ComparisonTheorems.GeodesicBoundary
