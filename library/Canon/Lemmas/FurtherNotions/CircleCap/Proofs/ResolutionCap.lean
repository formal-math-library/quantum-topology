/-
Morphisms from the complex of cyclic words that are recognised after opening a circle.
-/
import Canon.Lemmas.CategoryTheory.Twisted.DensityFunctor
import Canon.Lemmas.CategoryTheory.Twisted.Openings
import Canon.Lemmas.ChainFactorization.CircleResolution.Arrow
import Canon.Lemmas.FurtherNotions.CircleCap.Detection
import Canon.Lemmas.FurtherNotions.CircleCap.Proofs.IncomingCircles
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Precomposition.Beside

/-!
# Morphisms from the complex of cyclic words

A morphism from the complex of cyclic words beside an object is a boundary if it becomes one after
opening an outgoing circle.

## Main results

* `FurtherNotions.CircleCap.exists_isHomologyIso_beside`: opening circles beside open surfaces.
* `FurtherNotions.CircleCap.mem_range_of_openCircle`: boundaries.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open CategoryTheory ChainFactorization ChainFactorization.CellList ChainDGCategory
  DGSymmetricMonoidalCategory ChainFactorization.DerivedExtension
  ChainFactorization.CircleResolution ChainFactorization.ClosedSector

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- An annulus between a circle and an interval. -/
theorem isCaps_capCell (b : L) :
    IsCaps (K := K) (d := d) b Set.univ 1 (chainClass K d (capCell b)) := by
  have h := (isRenumbering_empty (K := K) (d := d) Set.univ Set.univ
    (chainClass K d (capCell b))).symm
  rw [unionMarks_univ] at h
  exact ⟨(OpenClosed.empty K d L).boundary, rfl,
    h.trans (isRenumbering_empty Set.univ ∅ (caps K d b 1)).symm⟩

/-- Opening the circles of `W` and those of a target, on open surfaces beside `W`. -/
theorem exists_isHomologyIso_beside (b : L) (W : OpenClosed K d L) (X : Open K d L)
    {Z Y : OpenClosed K d L} {J : Set (Fin Y.boundary.numOpen)} {n : ℕ} {g : Z ⟶ Y}
    (hg : IsCaps b J n g) :
    let P := endsBeside (openedPlaces b W.boundary) J X.obj
    ∃ φ : (tensorObj W X.obj ⟶ Z) →ₗ[K] P.image.carrier,
      (∀ a, (φ a).1 = tensorHom (openedAnnuli K d b W) (𝟙 X.obj) ≫ a ≫ g) ∧
        IsHomologyIso (ChainDGCategory.d _ _) (GComplex.koszul K (n * d) • P.image.d) φ := by
  have hγ : ((openedBoundary b W.boundary).union X.obj.boundary).numClosed = 0 := by
    rw [OpenClosedBoundary.union, X.property]
  have hT := (isAnnuli_openedAnnuli (K := K) (d := d) b W).union rfl X.property
    (isAnnuli_surfaceId b X.property)
  obtain ⟨φ, h₁, h₂⟩ := (hT.isOpening hγ).exists_isHomologyIso hγ hg
  exact ⟨φ, fun a => (h₁ a).trans (Category.assoc _ a g), h₂⟩

/-- **Morphisms from the complex of cyclic words** are boundaries if they become ones after opening
an outgoing circle. -/
theorem mem_range_of_openCircle (b : L) (W Z : OpenClosed K d L)
    {G : tensorObj ((TwistedComplexes.inclusion K (OpenClosed K d L)).obj W)
      (closedResolution K d L) ⟶
        (TwistedComplexes.inclusion K (OpenClosed K d L)).obj (tensorObj Z (oneCircle K d L))}
    (hG : ChainDGCategory.d _ _ G = 0)
    (h : G ≫ (TwistedComplexes.inclusion K (OpenClosed K d L)).map
      (tensorHom (𝟙 Z) (openCircle K d b)) ∈ LinearMap.range (ChainDGCategory.d _ _)) :
    G ∈ LinearMap.range (ChainDGCategory.d _ _) := by
  obtain ⟨ε, hε⟩ := exists_isCaps K d b (α := Z.boundary) (β := openedBoundary b Z.boundary) rfl
    finSumFinEquiv openedBoundary_inl openedBoundary_inr
  let Z' : OpenClosed K d L := ⟨openedBoundary b Z.boundary⟩
  let ε' : Z ⟶ Z' := ε
  let g : tensorObj Z (oneCircle K d L) ⟶ tensorObj Z' ⟨capInterval b⟩ :=
    tensorHom ε' (openCircle K d b)
  have hg := hε.union (isCaps_capCell b)
  have ht := closedDegZero_openedAnnuli b W
  choose φ h₁ h₂ using fun X : Open K d L =>
    exists_isHomologyIso_beside b W X (Y := tensorObj Z' ⟨capInterval b⟩) (g := g) hg
  refine TwistedComplexes.mem_range_of_opening hasRank_closedResolution ht.1 ht.2 (g := g) hg.mem
    hg.boundaryChain_eq_zero (fun i => endsBeside (openedPlaces b W.boundary) _ (wordObject i).obj)
    (fun i j a => twistMat_mem_keepsEnds rfl _ _ i j a) (fun i => φ (wordObject i)) (fun i => h₁ _)
    (fun i => ?_) hG ?_
  · rw [Int.negOnePow_neg]
    exact h₂ _
  · have e : g = tensorHom (𝟙 Z) (openCircle K d b) ≫ tensorHom ε' (𝟙 _) := by
      rw [tensorHom_comp_of_left _ _ _ (ChainDGCategory.id_mem Z), Category.id_comp,
        Category.comp_id]
    rw [e, (TwistedComplexes.inclusion K (OpenClosed K d L)).map_comp, ← Category.assoc]
    have hε' : ChainDGCategory.d _ _ ε' = 0 := hε.boundaryChain_eq_zero
    refine comp_mem_range h (DGSymmetricMonoidalFunctor.d_map_eq_zero ?_)
    rw [ChainDGCategory.d_tensorHom_id, hε', map_zero, LinearMap.zero_apply]

end FurtherNotions.CircleCap

end
