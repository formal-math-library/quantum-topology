/-
Markings by triangles are the markings of a surface by pants decompositions and seams.
-/
import Canon.Surface.GraphMarking
import Canon.Surface.Marking
import Canon.Lemmas.BordismPresentation.Markings.Components
import Canon.Lemmas.FurtherTheory.PantsTriangle.Segments
import Canon.Lemmas.Skein.AnnulusStandard
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Surface.TypeGenus

/-!
# Markings by seams

On a connected surface of genus `g` with `n` boundary circles, `2 g + n > 2`, no piece of a
marking is a closed sphere.  So the markings with the triangles in the pair of pants as standard
graphs are the markings by pants decompositions and seams, and those with the straight triangle
are the standard ones.

## Main definitions

* `FurtherTheory.Marking.seamEquiv`: `Surface.Marking X ≃ Marking X IsPantsTriangle`.
* `FurtherTheory.Marking.seamTriangleEquiv`:
  `{M : Surface.Marking X // M.IsStandard} ≃ Marking X IsStraightTriangle`.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar

noncomputable section

namespace FurtherTheory.Marking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {𝒢 : GraphFamily} {g n : ℕ}

/-- If a piece of a connected surface off finitely many cuts is a closed sphere, the surface is
this sphere. -/
theorem type_eq_zero_of_isOfType_piece (hS : IsOfType S g n 0) (M : Marking X 𝒢)
    {x : S} (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ)
    (h : IsOfType (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) 0 0 0) :
    g = 0 ∧ n = 0 := by
  have := X.t2Space
  have := BordismPresentation.Markings.locallyConnectedSpace I S
  have := h.compactSpace
  have hopen : IsOpen (I.boundary S ∪ ⋃₀ M.curves)ᶜ := by
    refine ((ModelWithCorners.isClosed_boundary (I := I) (M := S) (n := ∞) (by simp)).union
      ?_).isOpen_compl
    rw [sUnion_eq_biUnion]
    exact M.finite_curves.isClosed_biUnion fun c hc =>
      (M.isSimpleClosedCurve c hc).isCompact.isClosed
  have hclopen : IsClopen (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) :=
    ⟨(isCompact_iff_compactSpace.2 h.compactSpace).isClosed, hopen.connectedComponentIn⟩
  have : ConnectedSpace S := hS.connectedSpace
  have huniv := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
  rw [huniv] at h
  have h' : IsOfType S 0 0 0 := h.of_homeomorph (Homeomorph.Set.univ S)
  exact ⟨hS.genus_unique h', hS.boundaryCount_unique h'⟩

/-- Off finitely many cuts, no piece of a connected surface other than the sphere is a closed
sphere. -/
theorem not_isOfType_piece (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) (M : Marking X 𝒢)
    {x : S} (hx : x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ) :
    ¬ IsOfType (connectedComponentIn (I.boundary S ∪ ⋃₀ M.curves)ᶜ x) 0 0 0 := fun h => by
  have := type_eq_zero_of_isOfType_piece hS M hx h
  omega

/-- No seam is distinguished. -/
theorem distinguished_eq_empty (h𝒢 : ∀ R a G D, 𝒢 R a G D → D = ∅) (M : Marking X 𝒢) :
    M.distinguished = ∅ := by
  refine eq_empty_of_forall_notMem fun A hA => ?_
  have hAe := M.distinguished_subset hA
  obtain ⟨x, hxA, hx⟩ := M.edge_meets A hAe
  rcases M.exists_chart x hx with ⟨R, a, G, D, φ, hG, -, hxφ, -, hD⟩ | ⟨-, h⟩
  · rw [h𝒢 R a G D hG, image_empty] at hD
    exact notMem_empty A (hD ▸ ⟨hA, x, hxA, hxφ⟩)
  · exact notMem_empty A (h ▸ ⟨hAe, x, hxA, mem_connectedComponentIn hx⟩)

/-- The marking by graphs of the family `𝒢` given by curves and seams, if the seams in each pair
of pants are a graph of that family. -/
def ofSeams (M : Surface.Marking X)
    (h : ∀ x ∈ (I.boundary S ∪ ⋃₀ M.curves)ᶜ, ∃ (φ : ℂ → S) (T : Set (Set ℂ)),
      𝒢 2 pantsHoles T ∅ ∧ IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles φ ∧
        x ∈ φ '' openHoledDisc 2 pantsHoles ∧
        seamsIn M.seams (φ '' openHoledDisc 2 pantsHoles) = (fun s => φ '' s) '' T) :
    Marking X 𝒢 where
  curves := M.curves
  points := M.points
  edges := M.seams
  distinguished := ∅
  finite_curves := M.finite_curves
  isSimpleClosedCurve := M.isSimpleClosedCurve
  pairwise_disjoint := M.pairwise_disjoint
  disjoint_boundary := M.disjoint_boundary
  points_subset := M.points_subset
  existsUnique_point := M.existsUnique_point
  distinguished_subset := empty_subset _
  edge_meets := M.seam_meets
  exists_chart x hx := by
    obtain ⟨φ, T, hT, hφ, hxφ, hs⟩ := h x hx
    exact Or.inl ⟨2, pantsHoles, T, ∅, φ, hT, hφ, hxφ, hs, by simp [seamsIn]⟩

/-- The pants decomposition with seams given by a marking by triangles. -/
def toSeams (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    (h𝒢 : ∀ R a G D, 𝒢 R a G D → IsPantsTriangle R a G D) (M : Marking X 𝒢) :
    Surface.Marking X where
  curves := M.curves
  points := M.points
  seams := M.edges
  finite_curves := M.finite_curves
  isSimpleClosedCurve := M.isSimpleClosedCurve
  pairwise_disjoint := M.pairwise_disjoint
  disjoint_boundary := M.disjoint_boundary
  points_subset := M.points_subset
  existsUnique_point := M.existsUnique_point
  seam_meets := M.edge_meets
  exists_pants x hx := by
    obtain ⟨R, a, G, D, φ, hG, hφ, hxφ, hs, -⟩ :=
      (M.exists_chart x hx).resolve_right fun h => M.not_isOfType_piece hS hgn hx h.1
    obtain ⟨rfl, rfl, -, hG⟩ := h𝒢 _ _ _ _ hG
    exact ⟨φ, G, hφ, hxφ, hG, hs⟩

/-- **Markings by triangles** are the markings by pants decompositions and seams. -/
def seamEquiv (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    Surface.Marking X ≃ Marking X IsPantsTriangle where
  toFun M := ofSeams M fun x hx => by
    obtain ⟨φ, T, hφ, hxφ, hT, hs⟩ := M.exists_pants x hx
    exact ⟨φ, T, ⟨rfl, rfl, rfl, hT⟩, hφ, hxφ, hs⟩
  invFun M := M.toSeams hS hgn fun _ _ _ _ => id
  left_inv _ := rfl
  right_inv M := Marking.ext rfl rfl rfl
    (M.distinguished_eq_empty fun _ _ _ _ h => h.2.2.1).symm

/-- **Markings by straight triangles** are the standard markings by pants decompositions and
seams. -/
def seamTriangleEquiv (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n) :
    {M : Surface.Marking X // M.IsStandard} ≃ Marking X IsStraightTriangle where
  toFun M := ofSeams M.1 fun x hx => by
    obtain ⟨φ, ⟨hφ, hs⟩, hxφ⟩ := M.2 x hx
    exact ⟨φ, standardSeams, isStraightTriangle_iff.2 ⟨rfl, rfl, rfl, rfl⟩, hφ, hxφ, hs⟩
  invFun M := ⟨M.toSeams hS hgn fun _ _ _ _ h => h.isPantsTriangle, fun x hx => by
    obtain ⟨R, a, G, D, φ, hG, hφ, hxφ, hs, -⟩ :=
      (M.exists_chart x hx).resolve_right fun h => M.not_isOfType_piece hS hgn hx h.1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := isStraightTriangle_iff.1 hG
    exact ⟨φ, ⟨hφ, hs⟩, hxφ⟩⟩
  left_inv _ := rfl
  right_inv M := Marking.ext rfl rfl rfl
    (M.distinguished_eq_empty fun _ _ _ _ h => h.distinguished_eq_empty).symm

/-- Images correspond to images. -/
theorem isImage_iff_of_seams {M M' : Surface.Marking X} {N N' : Marking X 𝒢} {h : S ≃ₜ S}
    (hN : N.curves = M.curves ∧ N.points = M.points ∧ N.edges = M.seams ∧ N.distinguished = ∅)
    (hN' : N'.curves = M'.curves ∧ N'.points = M'.points ∧ N'.edges = M'.seams ∧
      N'.distinguished = ∅) :
    IsImage h N N' ↔ Surface.Marking.IsImage h M M' := by
  simp [IsImage, Surface.Marking.IsImage, hN, hN']

/-- Markings by triangles are isotopic exactly when the pants decompositions with seams are. -/
theorem seamEquiv_equiv_iff (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    {M M' : Surface.Marking X} : seamEquiv hS hgn M ≈ seamEquiv hS hgn M' ↔ M ≈ M' :=
  exists_congr fun _ => and_congr_right fun _ =>
    isImage_iff_of_seams ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

/-- Markings by straight triangles are isotopic exactly when the pants decompositions with seams
are. -/
theorem seamTriangleEquiv_equiv_iff (hS : IsOfType S g n 0) (hgn : 2 < 2 * g + n)
    {M M' : {M : Surface.Marking X // M.IsStandard}} :
    seamTriangleEquiv hS hgn M ≈ seamTriangleEquiv hS hgn M' ↔ M.1 ≈ M'.1 :=
  exists_congr fun _ => and_congr_right fun _ =>
    isImage_iff_of_seams ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩

end FurtherTheory.Marking
