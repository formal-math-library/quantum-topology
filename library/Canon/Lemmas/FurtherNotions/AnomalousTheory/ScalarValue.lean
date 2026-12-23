/-
Functors on closed 3-morphisms that take compact 4-manifolds with coloured boundary to scalars.
-/
import Canon.Lemmas.FurtherNotions.FilledBordism.UnitPart
import Canon.FurtherNotions.FilledBordism

/-!
# Filled cobordisms and scalars

A functor from closed 3-morphisms to endofunctors of the category of vector spaces gives a vector
space to every filled surface and a linear map to every filled cobordism.  If it takes an arrow
between closed 3-morphisms without points to a scalar, the linear map is multiplication by it.

## Main results

* `FurtherNotions.exists_iso_forall_map_filledCobordism_eq`: the comparison.
-/

open Bundle CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace PrTensor PrTensor.BrTensPresentation.IsScalarValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)
  {k : Type} [Field k] {S : SubBrTens k}

/-- Let a functor on closed 3-morphisms take those of the unit part to endofunctors identified with
the identity.  Then it takes empty fillings to endofunctors whose value at `k` is identified with
`k`, and a filled cobordism between two of these that goes to the scalar `z` to multiplication by
`z`.  The functor is given twice, on two names for the closed 3-morphisms. -/
theorem exists_iso_forall_map_filledCobordism_eq
    (V : hoCat ((filledBord E).obj (1 : ℕ)) ⥤ BrTensPresentation.UnitEndofunctor S)
    {V' : hoCat (closedCells 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)) ⥤
      BrTensPresentation.UnitEndofunctor S} (hV : V ≍ V')
    (i : ∀ x : {x // ClosedArrow.IsUnitPart (k := 3) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4))
      E 4 4) x}, V'.obj (hoCat.mk x.1) ≅ BrTensPresentation.unitEndofunctor S) :
    ∃ j : ∀ N : FilledSurface hφ, ClosedArrow.IsUnitPart (k := 3)
          (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) N.cell →
        ((V ⋙ BrTensPresentation.evalAtField).obj (hoCat.mk N.cell) ≅ ModuleCat.of k k),
      ∀ {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
          (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
        {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
        [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ}
        {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)}
        (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p o J) {N₀ N₁ : FilledSurface hφ}
        (h₀ : ClosedArrow.IsUnitPart (k := 3) _ N₀.cell)
        (h₁ : ClosedArrow.IsUnitPart (k := 3) _ N₁.cell) {f : N₀ ⟶ N₁} (F : FilledCobordism f)
        (_ : F.cell = ClosedCells.cell (isClosed_loopCell h)) (z : k)
        (_ : ∀ (x y : {x // ClosedArrow.IsUnitPart (k := 3) (PBordStrBdryGamma (EuclideanSpace ℝ
            (Fin 4)) E 4 4) x})
          (hs : edgeSource (ClosedCells.space 3 _) (ClosedCells.cell (isClosed_loopCell h)) =
            (closedCells 3 (n := 1) _).objZero x.1)
          (ht : edgeTarget (ClosedCells.space 3 _) (ClosedCells.cell (isClosed_loopCell h)) =
            (closedCells 3 (n := 1) _).objZero y.1),
          V'.map (ClosedCells.hom (isClosed_loopCell h) hs ht) ≫ (i y).hom =
            (i x).hom ≫ BrTensPresentation.scalarHom S z),
          (V ⋙ BrTensPresentation.evalAtField).map
              (hoCat.homOfEdge F.cell F.source F.target) ≫ (j N₁ h₁).hom =
            (j N₀ h₀).hom ≫ ModuleCat.ofHom (z • LinearMap.id) := by
  obtain ⟨j, hj⟩ := BrTensPresentation.exists_iso_forall_map_evalAtField_of_heq
    (Y := (filledBord E).obj (1 : ℕ)) rfl hV i
  exact ⟨fun N hN => j N.cell ⟨⟨N.cell, hN⟩, HEq.rfl⟩,
    fun {p} W _ _ _ o r J h N₀ N₁ h₀ h₁ f F hF z H => hj p (isTotal_loopCell h) z H N₀.cell N₁.cell
      ⟨⟨_, h₀⟩, HEq.rfl⟩ ⟨⟨_, h₁⟩, HEq.rfl⟩ F.cell hF.heq F.source F.target⟩

end FurtherNotions
