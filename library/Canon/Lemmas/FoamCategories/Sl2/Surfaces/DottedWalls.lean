/-
Product foams with a dot, as pieces in a disc.
-/
import Canon.Lemmas.FloerLinks.FlatMap.ProductPiece
import Canon.Lemmas.FloerLinks.Reidemeister.StackedPieces
import Canon.Lemmas.FloerLinks.TangleMaps.InnerDots
import Canon.Lemmas.FoamCategories.Reidemeister.DottedFoams
import Canon.Lemmas.LinkPoly.FoamEvaluation.EdgeDots

/-!
# Dots on the walls over a web

The product foam over a web with a dot on the wall over a segment is a piece in every disc that
contains the segment.  The piece depends only on the segments in the disc.  Stacked on a foam, the
product foam with the dot puts the dot on the facet of the foam at this segment.

* `FoamCat.dottedProduct`, `FoamCat.dotTerm`: the foam and the piece.
* `FoamCat.isRealizedBy_dotTerm`, `FoamCat.dotTerm_congr`: it is the piece and walls.
* `FoamCat.colourVector_stack_dottedProduct`: what it does to a foam below it.
-/

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween FloerLinks FloerLinks.TangleMaps
open MvPolynomial (X)

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3

variable {N : ℕ} {Γ Δ : PlaneWeb} {U : Set (ℝ × ℝ)}

/-- A triangle over a segment in the upper half of the product foam. -/
def wallTriangle (Γ : PlaneWeb) (e : Fin Γ.numEdges) : Fin (productFoam Γ).numTriangles :=
  Fin.natAdd (IsSubdivision.refl Γ).downFoam.numTriangles
    (subdivisionCell Γ Γ (.inr (.inl (e, 0))))

/-- Its vertices are those of a triangle of the straight product foam, squeezed. -/
theorem vertex_wallTriangle (e : Fin Γ.numEdges) (k : Fin 3) :
    (productFoam Γ).vertex (wallTriangle Γ e) k =
      upperHalf ((IsSubdivision.refl Γ).downFoam.vertex
        (subdivisionCell Γ Γ (.inr (.inl (e, 0)))) k) :=
  congrFun ((IsSubdivision.refl Γ).downFoam.stackVertex_natAdd (IsSubdivision.refl Γ).downFoam
    (subdivisionCell Γ Γ (.inr (.inl (e, 0))))) k

/-- The triangle depends only on the segment. -/
theorem vertex_wallTriangle_congr {e : Fin Γ.numEdges} {e' : Fin Δ.numEdges}
    (ht : Δ.tail e' = Γ.tail e) (hh : Δ.head e' = Γ.head e) :
    (productFoam Δ).vertex (wallTriangle Δ e') = (productFoam Γ).vertex (wallTriangle Γ e) := by
  funext k
  rw [vertex_wallTriangle, vertex_wallTriangle]
  refine congrArg upperHalf (congrFun ?_ k)
  have hv : ∀ {Θ : PlaneWeb} (e : Fin Θ.numEdges),
      (IsSubdivision.refl Θ).downFoam.vertex (subdivisionCell Θ Θ (.inr (.inl (e, 0)))) =
        ![rimTail Θ Θ false (.inr (.inl (e, 0))), rimHead Θ Θ false (.inr (.inl (e, 0))),
          fanApex Θ Θ false (cellFan Θ Θ id (.inr (.inl (e, 0))))] := fun {Θ} e =>
    subdivisionVertex_cell (Γ := Θ) (Γ' := Θ) (parent := id) (rev := false) _
  rw [hv, hv]
  simp [cellFan, rimTail, rimHead, fanApex, fanStart, fanFinish, PlaneWeb.segmentMiddle, ht, hh]

/-- The triangle is over the segment. -/
theorem vertex_wallTriangle_mem (e : Fin Γ.numEdges) (k : Fin 3) :
    ((productFoam Γ).vertex (wallTriangle Γ e) k).1 ∈ segment ℝ (Γ.tail e) (Γ.head e) := by
  rw [vertex_wallTriangle]
  exact (downFoam_vertex_cases (.inr (.inl (e, 0)))).1 k

/-- The dot on the wall over a segment. -/
def wallDot (Γ : PlaneWeb) (e : Fin Γ.numEdges) : ((ℝ × ℝ) × ℝ) × ℕ :=
  (centre ((productFoam Γ).vertex (wallTriangle Γ e)), 1)

/-- The product foam with a dot on the wall over a segment. -/
def dottedProduct (Γ : PlaneWeb) (e : Fin Γ.numEdges) : FoamBetween Γ Γ :=
  dotted (productFoam Γ) [wallDot Γ e] fun _ => (productFoam Γ).toFoam.facet (wallTriangle Γ e)

/-- What it has in the set. -/
def dotTerm (N : ℕ) (U : Set (ℝ × ℝ)) (Γ : PlaneWeb) (e : Fin Γ.numEdges) : LocalTerm N :=
  (1, localPieces U (productFoam Γ), [wallDot Γ e])

/-- It depends only on the segments inside. -/
theorem dotTerm_congr (hΓ : IsClearOutside U Γ) (hΔ : IsClearOutside U Δ)
    (h : innerSegments U Γ = innerSegments U Δ) {e : Fin Γ.numEdges} {e' : Fin Δ.numEdges}
    (ht : Δ.tail e' = Γ.tail e) (hh : Δ.head e' = Γ.head e) :
    dotTerm N U Δ e' = dotTerm N U Γ e := by
  rw [dotTerm, dotTerm, wallDot, wallDot, localPieces_productFoam_congr hΓ hΔ h,
    vertex_wallTriangle_congr ht hh]

variable {e : Fin Γ.numEdges}

/-- The dot is strictly between the two ends. -/
theorem hasInnerDots_dotTerm (hU : StrictConvex ℝ U) (ht : Γ.tail e ∈ U) (hh : Γ.head e ∈ U) :
    HasInnerDots (dotTerm N U Γ e) := by
  intro d hd
  obtain rfl := List.mem_singleton.1 hd
  exact (centre_mem_interior hU _ fun k =>
    hU.convex.segment_subset ht hh (vertex_wallTriangle_mem e k)).2

/-- **The product foam with a dot is a piece and walls.** -/
theorem isRealizedBy_dotTerm (hU : StrictConvex ℝ U) (hΓ : IsClearOutside U Γ)
    (ht : Γ.tail e ∈ U) (hh : Γ.head e ∈ U) :
    (dotTerm N U Γ e).IsRealizedBy U (dottedProduct Γ e) := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := isRealizedBy_of_localPieces (1, localPieces U (productFoam Γ), [])
    (N := N) rfl rfl (isWallsOutside_productFoam hU.convex hΓ) (isUndecorated_productFoam Γ)
  refine ⟨h₁, h₂, h₃, fun d hd => ?_, hasDots_dotted _ _ _ fun k => ?_⟩
  · obtain rfl := List.mem_singleton.1 hd
    exact (centre_mem_interior hU _ fun k =>
      hU.convex.segment_subset ht hh (vertex_wallTriangle_mem e k)).1
  · obtain ⟨k, hk⟩ := k
    obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
    have hin := centre_mem_inner (productFoam Γ).vertex (wallTriangle Γ e)
    refine ⟨Set.mem_iUnion.2 ⟨_, Trace.inner_subset_hull _ hin⟩, fun t' ht' => ?_⟩
    rw [(Trace.IsSpatial.of_isEmbedded (productFoam Γ).embedded).inner_inj hin ht']

/-- The pigments on the wall over a segment. -/
theorem pigments_wallTriangle (c : Colouring N (productFoam Γ).toFoam) (e : Fin Γ.numEdges) :
    c.pigments (wallTriangle Γ e) = (productFoam Γ).topPigments c e := by
  obtain ⟨h₁, h₂⟩ := (IsSubdivision.refl Γ).downFoam_pigments
    ((IsSubdivision.refl Γ).downFoam.upperColouring (IsSubdivision.refl Γ).downFoam c)
  refine Eq.trans ?_ (congrFun (topPigments_stack (IsSubdivision.refl Γ).downFoam
    (IsSubdivision.refl Γ).downFoam c) e).symm
  rw [h₂]
  exact h₁ (.inr (.inl (e, 0)))

/-- The product foam keeps colour vectors. -/
theorem colourVector_stack_productFoam
    (hΓ : ∀ γ : Fin Γ.numEdges → Finset (Fin N), Γ.IsColouring γ → IsFillable γ)
    (A : FoamBetween PlaneWeb.empty Γ) :
    colourVector N (A.stack (productFoam Γ)) = colourVector N A := by
  classical
  set T := (IsSubdivision.refl Γ).downFoam
  have hT : CarriesColourings (N := N) T fun γ => γ :=
    (IsSubdivision.refl Γ).carriesColourings_down
  have hone : ∀ γ γ', Γ.IsColouring γ →
      colourMatrix N (productFoam Γ) γ γ' = if γ = γ' then 1 else 0 := by
    intro γ γ' hγ
    rw [← SlabFoam.colourMatrix_toSlab _ hΓ hΓ, productFoam, SlabFoam.toSlab_stack,
      SlabFoam.colourMatrix_stack _ _ hΓ, SlabFoam.colourMatrix_toSlab _ hΓ hΓ, Matrix.mul_apply,
      Finset.sum_eq_single γ (fun m _ hm => by rw [hT.colourMatrix_eq_zero hm, zero_mul]) (by simp)]
    obtain ⟨c, rfl⟩ := hT.exists_bottom γ hγ
    have h := hT.colourMatrix_bottom c
    have h2 := transferWeight_sq T c (hΓ _ hγ)
    rw [hT.squareWeight_eq_one, one_mul, hT.top_eq] at h2
    have h3 : transferWeight T c ^ 2 = 1 :=
      mul_right_cancel₀ ((webSquare_ne_zero_iff _).2 (hΓ _ hγ)) (h2.trans (one_mul _).symm)
    split_ifs with he
    · rw [← he, h, ← sq, h3]
    · rw [hT.colourMatrix_eq_zero (Ne.symm he), mul_zero]
  funext γ'
  rw [colourVector_stack, Matrix.vecMul, dotProduct, Finset.sum_eq_single γ']
  · by_cases hγ : Γ.IsColouring γ'
    · rw [hone _ _ hγ, if_pos rfl, mul_one]
    · rw [colourVector_eq_zero A fun h => hγ h.isColouring, zero_mul]
  · intro γ _ hne
    by_cases hγ : Γ.IsColouring γ
    · rw [hone _ _ hγ, if_neg hne, mul_zero]
    · rw [colourVector_eq_zero A fun h => hγ h.isColouring, zero_mul]
  · simp

/-- **The product foam with a dot puts the dot on the foam below it.** -/
theorem colourVector_stack_dottedProduct (hΓ : IsDualWeb N Γ) (A : FoamBetween PlaneWeb.empty Γ) :
    colourVector N (A.stack (dottedProduct Γ e)) = colourVector N (A.withTopDot e) := by
  classical
  have hD : ∀ γ γ', colourMatrix N (dottedProduct Γ e) γ γ' =
      colourMatrix N (productFoam Γ) γ γ' *
        algebraMap _ _ (∑ i ∈ γ' e, (X i : MvPolynomial (Fin N) ℤ)) := by
    intro γ γ'
    rw [← SlabFoam.colourMatrix_toSlab _ hΓ.isFillable hΓ.isFillable,
      ← SlabFoam.colourMatrix_toSlab _ hΓ.isFillable hΓ.isFillable, dottedProduct,
      colourMatrix_dotted _ _ _ (fun k => ?_) hΓ hΓ (fun _ γ' => ∑ i ∈ γ' e, X i) (fun c => ?_),
      mul_comm]
    · obtain ⟨k, hk⟩ := k
      obtain rfl : k = 0 := Nat.lt_one_iff.1 hk
      rfl
    · have hn : (productFoam Γ).numerator c = 1 := by
        simp [DecoratedFoam.numerator, isUndecorated_productFoam Γ _]
      rw [hn, mul_one, ← pigments_wallTriangle]
      exact Fin.prod_univ_one _
  rw [colourVector_stack]
  funext γ'
  rw [colourVector_withTopDot]
  conv_rhs => rw [← colourVector_stack_productFoam hΓ.isFillable A, colourVector_stack]
  simp only [Matrix.vecMul, dotProduct, hD, Finset.sum_mul, mul_assoc]

end FoamCat
