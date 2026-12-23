import Canon.LanglandsSatake.Torus.TwistedExterior
import Canon.Lemmas.LanglandsSatake.Torus.ParityTwist

/-!
# Families of stalks with signs in the associativity isomorphism

Three parities of the rational points of the affine Grassmannian of a torus, independent if there
are such, put signs on the associativity isomorphism of families of stalks and leave everything else
as it is.

## Main definitions and results

* `LanglandsSatake.Torus.ParityTwist.signedStalks`: the monoidal category.
* `LanglandsSatake.Torus.ParityTwist.signedStalks_leftUnitor`,
  `LanglandsSatake.Torus.ParityTwist.signedStalks_rightUnitor`: its unit isomorphisms are the plain
  ones.
-/

noncomputable section

set_option maxSynthPendingDepth 4
set_option synthInstance.maxSize 2000

universe u

open CategoryTheory MonoidalCategory LanglandsStatement AlgebraicGeometry
open scoped Classical

namespace LanglandsSatake.Torus.ParityTwist

section Unit

variable {k G : Type*} [Field k] [CommGroup G] (χ : Fin 3 → Additive G →+ ZMod 2) (g : G)

theorem paritySign_one_one : paritySign k χ (1, 1, g) = 1 := by
  simp [paritySign]

theorem paritySign_apply_one_one : paritySign k χ (g, 1, 1) = 1 := by
  simp [paritySign]

end Unit

variable (k : Type u) [Field k] (M : Type u) [AddCommGroup M]

/-- Three parities of the rational points, with dual points if there are any. -/
def parities : Fin 3 → TorusGrassmannianPoints k M →+ ZMod 2 :=
  Classical.epsilon fun χ => ∃ a : Fin 3 → TorusGrassmannianPoints k M,
    ∀ i j, χ i (a j) = if i = j then 1 else 0

/-- The families of stalks, with the signs of the parities in the associativity isomorphism. -/
@[instance_reducible]
def signedStalks : MonoidalCategory (Stalks k M) :=
  TwistedMonoidGradedVect k _ (isMulCocycle₃OnProd_paritySign (parities k M))

variable {k M}

theorem scaleIso_eq_refl {c : AffineGrassmannian k (AddMonoidAlgebra k M) k → kˣ}
    (hc : ∀ g, c g = 1) (X : Stalks k M) : MonoidGradedVect.scaleIso c X = Iso.refl X := by
  refine Iso.ext (funext fun j => ?_)
  exact (congrArg (fun u : kˣ => (u : k) • 𝟙 (X j)) (hc j.toMul)).trans (by simp)

/-- The signs do not change the left unit isomorphism. -/
theorem signedStalks_leftUnitor (X : Stalks k M) : (signedStalks k M).leftUnitor X = λ_ X :=
  (congrArg (fun e : X ≅ X => λ_ X ≪≫ e) (scaleIso_eq_refl (fun g => by
    rw [paritySign_one_one, inv_one]) X)).trans (Iso.trans_refl _)

/-- The signs do not change the right unit isomorphism. -/
theorem signedStalks_rightUnitor (X : Stalks k M) : (signedStalks k M).rightUnitor X = ρ_ X :=
  (congrArg (fun e : X ≅ X => ρ_ X ≪≫ e) (scaleIso_eq_refl (fun g => by
    rw [paritySign_apply_one_one]) X)).trans (Iso.trans_refl _)

end LanglandsSatake.Torus.ParityTwist

end
