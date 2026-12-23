/-
The map onto the classical limit of the skein algebra of arcs and links.
-/
import Canon.Lemmas.Skein.RogerYang.ClassicalLimit
import Canon.Skein.RogerYang.ClassicalLimit.Projection

/-!
# The map onto the classical limit

`Skein.RogerYang.ClassicalLimit.projection` sends the class of a link to its class, and it is the
only semilinear map that does.

## Main results

* `FurtherTheory.RogerYang.projection_mk`
* `FurtherTheory.RogerYang.eq_projection`
-/

open scoped Manifold ContDiff
open Skein.RogerYang

noncomputable section

namespace FurtherTheory.RogerYang

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar}
  (o : Manifold.Orientation (𝓡 2) Sbar) {R' R : Type*} [CommRing R'] [CommRing R]
  (f : R' →+* R) {s : R'ˣ} {u' : V → R'ˣ} {u : V → Rˣ}
  (hs : f s = 1) (hu : ∀ v, f (u' v) = u v)

attribute [local instance] LinkClass.monoid

/-- The projection sends the class of a link to its class. -/
theorem projection_mk (L : Link V) :
    ClassicalLimit.projection o f hs hu (SkeinModule.mk o R' s u' L) =
      ClassicalLimit.mk o R u L := by
  refine Eq.trans (Submodule.liftQ_apply _ _ _) ?_
  show RingQuot.mkAlgHom R _
    (MonoidAlgebra.ofCoeff ((Finsupp.single (LinkClass.mk L) (1 : R')).mapRange f (map_zero f))) = _
  rw [Finsupp.mapRange_single, map_one, MonoidAlgebra.ofCoeff_single, ClassicalLimit.mk,
    MonoidAlgebra.of_apply]

/-- An additive map that is `f`-semilinear and sends links to their classes is the projection. -/
theorem eq_projection (g : SkeinModule o R' s u' → ClassicalLimit o R u)
    (hadd : ∀ a b, g (a + b) = g a + g b) (hsmul : ∀ r a, g (r • a) = f r • g a)
    (hmk : ∀ L, g (SkeinModule.mk o R' s u' L) = ClassicalLimit.mk o R u L) (a) :
    g a = ClassicalLimit.projection o f hs hu a := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  induction y using Finsupp.induction_linear with
  | zero =>
    show g 0 = ClassicalLimit.projection o f hs hu 0
    rw [map_zero]
    simpa using hsmul 0 0
  | add y z hy hz =>
    rw [Submodule.Quotient.mk_add]
    exact (hadd _ _).trans ((congrArg₂ (· + ·) hy hz).trans
      (map_add (ClassicalLimit.projection o f hs hu) _ _).symm)
  | single q r =>
    induction q using Quot.ind with | _ L =>
    have h : (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r) : SkeinModule o R' s u') =
        r • SkeinModule.mk o R' s u' L := by
      show _ = Submodule.Quotient.mk (r • Finsupp.single (LinkClass.mk L) 1)
      rw [Finsupp.smul_single_one]
    show g (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r)) =
      ClassicalLimit.projection o f hs hu (Submodule.Quotient.mk (Finsupp.single (LinkClass.mk L) r))
    rw [h, hsmul, map_smulₛₗ, projection_mk, hmk]

end FurtherTheory.RogerYang
