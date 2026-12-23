import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FunctionRing
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Power

/-!
# Sheaves of modules over the functions with values in a subring
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} {X : Scheme.{u}}

variable (X) in
/-- The constants act on all sheaves of modules by endomorphisms of the identity functor. -/
def constantCenter (c : O) : CatCenter (SheafOfModules.{u + 1} (subringSheaf O X)) where
  app M :=
    { val :=
        { app U := ModuleCat.ofHom
            { toFun m := (show (subringSheaf O X).obj.obj U from constantSubring O U c) • m
              map_add' := smul_add _
              map_smul' r m := by
                rw [RingHom.id_apply, smul_smul, smul_smul]
                exact congrArg (· • m) (mul_comm (constantSubring O U c) r) }
          naturality {U V} f := by
            ext m
            exact (M.val.map_smul f (constantSubring O U c) m).symm } }
  naturality M N f := by
    ext U m
    exact ((f.val.app U).hom.map_smul (constantSubring O U c) m).symm

end ComparisonTheorems.GeometricCanonicalBasis
