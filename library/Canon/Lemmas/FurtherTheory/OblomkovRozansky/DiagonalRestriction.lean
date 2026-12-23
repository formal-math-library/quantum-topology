import Canon.FurtherTheory.OblomkovRozansky.DiagonalPullback

/-!
# Closing up a factorization in two steps

Along a closure map that is the identity on `G`, the closure of a `B²`-equivariant factorization is
the pullback of the factorization with its group restricted to the diagonal `B`.

## Main results

* `FurtherTheory.DiagonalMorphism.restrictGroup_comp_pullback`: the functors agree.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace

namespace FurtherTheory.DiagonalMorphism

variable {n : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S' : BorelSpace G R₀ n 1}
  {S : BorelSpace G R₀ n 2} (φ : DiagonalMorphism S' S) (hφ : ∀ h, φ.hom h = h.1)

/-- A closure map that is the identity on `G`, as a map to the space on which the diagonal acts. -/
def toMorphism : Morphism S' (S.restrictGroup (closingCopies 0)) where
  toFun := φ.toFun
  copies := RelEmbedding.refl _
  regular := φ.regular
  map_smul h z := (φ.map_smul h z).trans (congrArg (fun g : EquivGroup G n 2 => g • φ.toFun z)
    (Prod.ext (hφ h) (Prod.ext (funext fun _ => congrArg h.2.1 (Subsingleton.elim _ _)) rfl)))

theorem comap_restrictForms {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root n 2) → S.Point → W) :
    (φ.toMorphism hφ).comap (restrictForms (S := S) (closingCopies 0) m) =
      mergeForms φ.toFun m := by
  rw [mergeForms_eq_reindex, Morphism.comap,
    Forms.comap_eq_reindex _ _ (Root.mapCopy_strictMono _), restrictForms, Forms.reindex_reindex]
  exact congrArg (fun e => Forms.reindex e _ m)
    (funext fun _ => Root.ext' (Subsingleton.elim _ _) rfl rfl)

variable {F : S.Point → ℂ} {F' : S'.Point → ℂ} (hF : ∀ z, F (φ.toFun z) = F' z)

theorem pullbackObj_restrictGroupObj (X : MixedFactorization S F) :
    EquivariantFactorization.ofPotentialEqObj hF
      ((φ.toMorphism hφ).pullbackObj (X.restrictGroupObj (closingCopies 0))) =
        φ.pullbackObj hF X := by
  have h := φ.comap_restrictForms hφ X.diff
  unfold EquivariantFactorization.ofPotentialEqObj Morphism.pullbackObj
    EquivariantFactorization.restrictGroupObj pullbackObj
  congr 1
  exact MonoidHom.ext fun g => congrArg X.rep (Prod.ext (hφ g).symm
    (Prod.ext (funext fun _ => congrArg g.2.1 (Subsingleton.elim _ _)) rfl))

/-- The restriction of the group to the diagonal, followed by the pullback, is the closure. -/
theorem restrictGroup_comp_pullback :
    EquivariantFactorization.restrictGroup (closingCopies 0) ⋙ (φ.toMorphism hφ).pullback ⋙
      EquivariantFactorization.ofPotentialEq hF = φ.pullback hF := by
  refine Functor.hext (φ.pullbackObj_restrictGroupObj hφ hF) fun X Y f => ?_
  have key : ∀ {A B A' B' : MixedFactorization S' F'} (_ : A = A') (_ : B = B') (a : A ⟶ B)
      (b : A' ⟶ B'), HEq a.field b.field → HEq a b := by
    rintro A B _ _ rfl rfl a b h
    exact heq_of_eq (EquivariantFactorization.Hom.ext (eq_of_heq h))
  exact key (φ.pullbackObj_restrictGroupObj hφ hF X) (φ.pullbackObj_restrictGroupObj hφ hF Y) _ _
    (heq_of_eq (φ.comap_restrictForms hφ f.field))

end FurtherTheory.DiagonalMorphism
