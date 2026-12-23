import Canon.Bordism.Higher.FramedBoundary
import Canon.CobordismLurie.Completion.Proofs.Precomp
import Canon.CobordismSingularities.Reduction.Proofs.Transport
import Canon.Lemmas.Checks.FunctorSpace.Complete
import Canon.PrTensor.Presentation.Proofs.Transport.Equivalence

/-!
# Extensions along weakly equivalent inclusions

Two diagrams of higher categories are equivalent when a third one maps to both of them by weak
equivalences.  Symmetric monoidal functors on the two then correspond to each other, those that
agree on the third up to equivalence, and extensions correspond to extensions.

## Main results

* `HigherCat.exists_corresponding`: every functor has a corresponding one, unique up to
  equivalence.
* `HigherCat.isEquivalentObj_restriction_iff`: extensions correspond to extensions.
-/

open CategoryTheory Simplicial HigherCat.NUpleSimplicialSpace BraidedDualizability.Transport

namespace HigherCat

variable {n : ℕ} {A B W A₀ B₀ W₀ C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- Restriction along a levelwise weak equivalence, as an equivalence of the spaces of symmetric
monoidal functors. -/
theorem isCompleteEquivalence_precomp (f : A ⟶ B) (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K))
    (hC : IsSymmetricMonoidalComplete C) :
    IsCompleteEquivalence (symmMonoidalFun.precomp f C) :=
  ⟨Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ hC.2,
    Checks.FunctorSpace.isCompleteNFoldSegal_symmMonoidalFun _ hC.2,
    CobordismLurie.Completion.isWeakEquivalence_symmMonoidalFun_precomp_of_levelwise f hf hC⟩

/-- **Corresponding functors.**  Let `W` map to `A`, and to `B` by a levelwise weak equivalence.
For every symmetric monoidal functor `X` on `A` there is one on `B`, unique up to equivalence, that
agrees with `X` on `W` up to equivalence. -/
theorem exists_corresponding (f : W ⟶ A) {g : W ⟶ B}
    (hg : ∀ m K, IsWeakEquivalence ((g.app m).app K))
    (hC : IsSymmetricMonoidalComplete C) (X : (symmMonoidalFun A C).Obj) :
    ∃ Y : (symmMonoidalFun B C).Obj, ∀ Y', IsEquivalentObj _
      (objMap (symmMonoidalFun.precomp g C) Y') (objMap (symmMonoidalFun.precomp f C) X) ↔
        IsEquivalentObj _ Y Y' := by
  have h := isCompleteEquivalence_precomp g hg hC
  obtain ⟨Y, hY⟩ := h.exists_isEquivalentObj id
    (fun Y => ⟨Y, (isEquivalentObj_iff_of_isCompleteNFoldSegal h.1 _ _).2 rfl⟩)
    (objMap (symmMonoidalFun.precomp f C) X)
  exact ⟨Y, fun Y' => ⟨fun hY' => h.isEquivalentObj_of_map
    (isEquivalentObj_trans_of_isCompleteNFoldSegal h.2.1 hY hY'.symm), fun hY' =>
      isEquivalentObj_trans_of_isCompleteNFoldSegal h.2.1
        (isEquivalentObj_objMap _ hY'.symm) hY⟩⟩

/-- **Extensions correspond to extensions.**  Let `W₀ ⟶ W` map to `A₀ ⟶ A` and to `B₀ ⟶ B` by
levelwise weak equivalences.  If `X` on `A` corresponds to `Y` on `B`, and `X₀` on `A₀` to `Y₀` on
`B₀`, then `X` extends `X₀` up to equivalence if and only if `Y` extends `Y₀`. -/
theorem isEquivalentObj_restriction_iff {i : A₀ ⟶ A} {j : W₀ ⟶ W} {k : B₀ ⟶ B} {f : W ⟶ A}
    {g : W ⟶ B} {f₀ : W₀ ⟶ A₀} {g₀ : W₀ ⟶ B₀} (hf : j ≫ f = f₀ ≫ i) (hg : j ≫ g = g₀ ≫ k)
    (hf₀ : ∀ m K, IsWeakEquivalence ((f₀.app m).app K))
    (hg₀ : ∀ m K, IsWeakEquivalence ((g₀.app m).app K)) (hC : IsSymmetricMonoidalComplete C)
    {X : (symmMonoidalFun A C).Obj} {Y : (symmMonoidalFun B C).Obj}
    {X₀ : (symmMonoidalFun A₀ C).Obj} {Y₀ : (symmMonoidalFun B₀ C).Obj}
    (h : IsEquivalentObj _ (objMap (symmMonoidalFun.precomp g C) Y)
      (objMap (symmMonoidalFun.precomp f C) X))
    (h₀ : IsEquivalentObj _ (objMap (symmMonoidalFun.precomp g₀ C) Y₀)
      (objMap (symmMonoidalFun.precomp f₀ C) X₀)) :
    IsEquivalentObj _ (objMap (symmMonoidalFun.precomp k C) Y) Y₀ ↔
      IsEquivalentObj _ (objMap (symmMonoidalFun.precomp i C) X) X₀ := by
  have hf' := isCompleteEquivalence_precomp f₀ hf₀ hC
  have hg' := isCompleteEquivalence_precomp g₀ hg₀ hC
  have tr := fun {a b c} => isEquivalentObj_trans_of_isCompleteNFoldSegal hf'.2.1 (x := a) (y := b)
    (z := c)
  have ef : objMap (symmMonoidalFun.precomp f₀ C) (objMap (symmMonoidalFun.precomp i C) X) =
      objMap (symmMonoidalFun.precomp j C) (objMap (symmMonoidalFun.precomp f C) X) :=
    congrArg (fun φ => objMap φ X) ((CobordismSingularities.Reduction.precomp_comp f₀ i).symm.trans
      ((congrArg (symmMonoidalFun.precomp · C) hf.symm).trans
        (CobordismSingularities.Reduction.precomp_comp j f)))
  have eg : objMap (symmMonoidalFun.precomp g₀ C) (objMap (symmMonoidalFun.precomp k C) Y) =
      objMap (symmMonoidalFun.precomp j C) (objMap (symmMonoidalFun.precomp g C) Y) :=
    congrArg (fun φ => objMap φ Y) ((CobordismSingularities.Reduction.precomp_comp g₀ k).symm.trans
      ((congrArg (symmMonoidalFun.precomp · C) hg.symm).trans
        (CobordismSingularities.Reduction.precomp_comp j g)))
  have e := isEquivalentObj_objMap (symmMonoidalFun.precomp j C) h
  rw [← ef, ← eg] at e
  constructor
  · intro hY
    exact hf'.isEquivalentObj_of_map (tr e.symm (tr (isEquivalentObj_objMap _ hY) h₀))
  · intro hX
    exact hg'.isEquivalentObj_of_map (tr e (tr (isEquivalentObj_objMap _ hX) h₀.symm))

end HigherCat
