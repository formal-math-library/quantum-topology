import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.EndTransport
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.RegularReading
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowBetweenEnds
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowModule.SecondEnd
import Canon.Lemmas.HigherFusion.GappedBoundary.RegularModule
import Canon.Lemmas.HigherFusion.GappedBoundary.SplitBar
import Canon.Lemmas.TensorCat.Dual.BimoduleEquivalence

/-!
# The endomorphisms of a regular module category

The endomorphisms of a 1-morphism of the fully dualizable part that lies over a multifusion category
`Φ` as a module category over itself are compared with `Φ`, linearly for the scalars of `Fus`.

* `FurtherTheory.isEquivalentObj_one_regularFromVect`: in every presentation a regular module is
  equivalent to the category itself.
* `FurtherTheory.exists_linear_endComparisons_regular`: the comparisons.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat HigherFusion

open TensorCat.TCPresentation (homSpaceArrow)

noncomputable section

namespace FurtherTheory

/-- In every presentation a regular module of `Φ` is equivalent to `Φ` as a module category over
itself. -/
theorem isEquivalentObj_one_regularFromVect {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (P : TCPresentation ℂ A) {Φ : FinTensorCat.{0, 0, 1} ℂ}
    {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ} (hM : IsRegularModule M) :
    IsEquivalentObj _ (P.one M) (P.one (regularFromVect Φ)) := by
  obtain ⟨G, hl, hG, hr⟩ := hM
  let a : M ⟶ regularFromVect Φ := @ArrowModule.homOfRightLinear ℂ _ Φ M (regularFromVect Φ) G hl hr
  obtain ⟨a', ⟨η⟩, ⟨ε⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence a hG
  exact P.one_equiv_iff.2 ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η.symm ε⟩

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (E : FusEmbedding C)

/-- **The endomorphisms of a regular module category.** Over every value of the multifusion category
`Φ` as a module category over itself lies a 1-morphism of the fully dualizable part whose
endomorphisms are compared with `Φ`, linearly for the scalars of `Fus`. -/
theorem exists_linear_endComparisons_regular {Φ : FinTensorCat.{0, 0, 1} ℂ}
    [IsMultifusion ℂ Φ.carrier] {M : FinBimodCat ℂ (FinTensorCat.vect ℂ) Φ}
    (hM : IsRegularModule M) {p : ((C.obj (1 : ℕ)).curry _⦋1⦌).Obj} (hp : E.IsArrowValue M p) :
    ∃ (a b : (E.part.obj (1 : ℕ)).Obj) (f : ((E.part.obj (1 : ℕ)).homSpace a b).Obj),
      IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
          (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) (objMap (homSpaceArrow _ a b) f))
          p ∧
        ∃ c : EndComparisons ((E.part.obj (1 : ℕ)).homSpace a b) f Φ.carrier,
          E.PreservesScalarMultiples c.realize := by
  obtain ⟨z, hz, hz'⟩ := hp
  obtain ⟨x, y, f, rfl⟩ := exists_homSpaceArrow_eq (E.model.obj (1 : ℕ)) z
  let τ := (E.toFus ≫ fusGamma.ι E.pres).app (1 : ℕ)
  have hA := FusionLoops.HigherFusion.isCompleteNFoldSegal_firstArrows E.pres.complete
  obtain ⟨c, hc⟩ := FusionLoops.HigherFusion.exists_regularReading E.pres (E := Φ)
  have e : SSet.π₀.mk (objMap (homSpaceArrow _ _ _) (objMap (homSpaceMap τ x y) f)) =
      SSet.π₀.mk (objMap (homSpaceArrow _ _ _) (E.pres.one (FusionFieldTheory.vectRegular Φ))) :=
    (congrArg SSet.π₀.mk (congrArg (fun t => objMap t f)
      (SplitBar.homSpaceMap_comp_homSpaceArrow τ x y))).trans
      (((FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal hA _ _).1 hz).trans
        ((FusionLoops.HigherCat.isEquivalentObj_iff_of_isCompleteNFoldSegal hA _ _).1
          (FusionLoops.HigherCat.IsEquivalentObj.map _
            (isEquivalentObj_one_regularFromVect E.pres hM))))
  obtain ⟨c₁, hc₁⟩ := FusionLoops.HigherFusion.exists_linear_endComparisons E.pres.monoidal
    (fun z {_} φ => IsUnitMultiple φ (vectScalar E.pres 1) (vectScalar E.pres z)) e c
    (fun z g h η θ H => by obtain ⟨a, φ, hφ, hm⟩ := H; exact hc hφ hm)
  refine ⟨_, _, objMap (homSpaceMap (E.incl.app (1 : ℕ)) x y) f, ?_,
    FusionLoops.HigherFusion.FusEmbedding.exists_linear_endComparisons_incl E f c₁ hc₁⟩
  have e' := congrArg (fun t => objMap t f)
    (SplitBar.homSpaceMap_comp_homSpaceArrow (E.incl.app (1 : ℕ)) x y)
  exact (congrArg (fun t => IsEquivalentObj ((C.obj (1 : ℕ)).curry _⦋1⦌)
    (objMap ((curryMap (E.partι.app (1 : ℕ))).app (op ⦋1⦌)) t) p) e').mpr hz'

end FurtherTheory
