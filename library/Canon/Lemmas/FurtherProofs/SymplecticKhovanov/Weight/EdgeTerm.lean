/-
Solutions of Floer's equation with a term about a point of the edges.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.NeckedStructure

/-!
# Solutions about a point of the edges

The strip may be turned about its centre, so the half discs about the points `0` and `1` of its
edges are treated alike.  A solution of Floer's equation with a term may have its values in a part
of the manifold, and then it is a solution there.

## Main definitions

* `SeidelSmith.edgePoint b`: the strip, turned about its centre for `b`.

## Main results

* `SeidelSmith.IsTermSolution.comp_edgePoint`: turned solutions.
* `SeidelSmith.IsTermSolution.of_isChartExtension`: solutions with values in a part.
-/

open Set HeegaardFloer FloerAnalysis Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {J : ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {Y : ∀ x : X, TangentSpace 𝓘(ℝ, E) x} {κ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} {v : ℝ × ℝ → X}

/-- The point of the strip with the coordinate `z` about the point `0` or, for `b`, about the point
`1` of the edges. -/
def edgePoint (b : Bool) (z : ℝ × ℝ) : ℝ × ℝ := if b then (1, 0) - z else z

theorem contDiff_edgePoint (b : Bool) : ContDiff ℝ ∞ (edgePoint b) := by
  cases b
  · exact contDiff_id
  · exact contDiff_const.sub contDiff_id

theorem edgePoint_mem_Icc (b : Bool) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    edgePoint b z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  cases b
  · exact hz
  · exact ⟨⟨sub_nonneg.2 hz.1.2, sub_le_self _ hz.1.1⟩, mem_univ _⟩

theorem edgePoint_mem_Ioo (b : Bool) {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    edgePoint b z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
  cases b
  · exact hz
  · exact ⟨⟨sub_pos.2 hz.1.2, sub_lt_self _ hz.1.1⟩, mem_univ _⟩

/-- The coordinate about the point of the edges. -/
theorem edgeCoordinate_edgePoint (b : Bool) (z : ℝ × ℝ) :
    edgeCoordinate b ((edgePoint b z).1 + (edgePoint b z).2 * Complex.I) =
      z.1 + z.2 * Complex.I := by
  cases b
  · rfl
  · simp [edgePoint, edgeCoordinate]
    ring

/-- **Solutions in the coordinates about a point of the edges.** -/
theorem IsTermSolution.comp_edgePoint {T : Bool → Set X}
    (h : IsTermSolution (T false) (T true) J Y κ D v)
    (hsq : ∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ a : TangentSpace 𝓘(ℝ, E) (v z),
      J z (v z) (J z (v z) a) = -a) (b : Bool) :
    IsTermSolution (T b) (T !b) (fun z => J (edgePoint b z)) Y (fun z => κ (edgePoint b z))
      (edgePoint b ⁻¹' D) fun z => v (edgePoint b z) := by
  cases b
  · exact h
  · refine h.comp hsq (contDiff_edgePoint true) (fun z => ?_)
      (h.isOpen.preimage (contDiff_edgePoint true).continuous)
      (fun z hz => ⟨hz.1, edgePoint_mem_Icc true hz.2⟩)
      (fun z hz => ⟨hz.1, edgePoint_mem_Ioo true hz.2⟩) (fun t ht => ?_) fun t ht => ?_
    · rw [show edgePoint true = fun z => (1, 0) - z from rfl, fderiv_const_sub, fderiv_fun_id]
      simp
    · have h1 : edgePoint true (0, t) = (1, -t) := by simp [edgePoint]
      have h2 : edgePoint true (0, t) ∈ D := ht
      rw [h1] at h2 ⊢
      exact h.edge_one _ h2
    · have h1 : edgePoint true (1, t) = (0, -t) := by simp [edgePoint]
      have h2 : edgePoint true (1, t) ∈ D := ht
      rw [h1] at h2 ⊢
      exact h.edge_zero _ h2

/-- **Solutions with values in a part of the manifold.** -/
theorem IsTermSolution.of_isChartExtension {Z : Type*} [TopologicalSpace Z] [ChartedSpace E Z]
    [IsManifold 𝓘(ℝ, E) ∞ X] [IsManifold 𝓘(ℝ, E) ∞ Z] {j : Z → X}
    (hj : Manifold.IsChartExtension E j) {T₀ T₁ : Set Z} {w : ℝ × ℝ → X}
    (h : IsTermSolution (j '' T₀) (j '' T₁) J Y κ D w) {v : ℝ × ℝ → Z}
    (hv : ∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, j (v z) = w z) :
    IsTermSolution T₀ T₁ (fun z x => (J z (j x) : E →L[ℝ] E)) (fun x => (Y (j x) : E)) κ D v := by
  have hedge {T : Set Z} {z : ℝ × ℝ} (hz : z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ) (hw : w z ∈ j '' T) :
      v z ∈ T := by
    obtain ⟨x, hx, hxw⟩ := hw
    rwa [hj.isOpenEmbedding.injective (hxw.trans (hv z hz).symm)] at hx
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) := fun z hz => by
    have : Nonempty Z := ⟨v z⟩
    refine (((hj.contMDiffOn_symm (I := 𝓘(ℝ, E)) ∞).contMDiffAt
      (hj.isOpenEmbedding.isOpen_range.mem_nhds (hv z hz ▸ mem_range_self _))
        ).comp_contMDiffWithinAt z (h.contMDiffOn z hz)).congr (fun z' hz' => ?_) ?_
    · rw [Function.comp_apply, ← hv z' hz']
      exact ((hj.isOpenEmbedding.toOpenPartialHomeomorph j).left_inv (mem_univ _)).symm
    · rw [Function.comp_apply, ← hv z hz]
      exact ((hj.isOpenEmbedding.toOpenPartialHomeomorph j).left_inv (mem_univ _)).symm
  refine ⟨h.isOpen, hsm, h.contDiffOn_term, fun z hz => ?_,
    fun t ht => hedge ⟨ht, ⟨le_rfl, zero_le_one⟩, mem_univ _⟩ (h.edge_zero t ht),
    fun t ht => hedge ⟨ht, ⟨zero_le_one, le_rfl⟩, mem_univ _⟩ (h.edge_one t ht)⟩
  have hz' : D ∩ Icc (0 : ℝ) 1 ×ˢ univ ∈ 𝓝 z :=
    inter_mem (h.isOpen.mem_nhds hz.1) (Icc_prod_univ_mem_nhds hz.2)
  have h1 : w =ᶠ[𝓝 z] j ∘ v := by
    filter_upwards [hz'] with z' h' using (hv z' h').symm
  have h2 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) w z =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z : ℝ × ℝ →L[ℝ] E) := by
    rw [h1.mfderiv_eq, mfderiv_comp z ((hj.contMDiff (I := 𝓘(ℝ, E)) ∞ _).mdifferentiableAt
      (by simp)) ((hsm.contMDiffAt hz').mdifferentiableAt (by simp)), hj.mfderiv_eq]
    exact ContinuousLinearMap.id_comp _
  let D' : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v z
  let J' : X → E →L[ℝ] E := J z
  let Y' : X → E := Y
  have h3 (x : X) (hx : w z = x) : (D' (1, 0) - fderiv ℝ κ z (1, 0) • Y' x) +
      J' x (D' (0, 1) - fderiv ℝ κ z (0, 1) • Y' x) = 0 := by
    subst hx
    have h4 := h.equation z hz
    rw [h2] at h4
    exact h4
  exact h3 _ (hv z ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩).symm

end SeidelSmith
