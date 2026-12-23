/-
The images in a completed target of the completed categorified quantum group of gl_m.
-/
import Canon.FoamCategories.RickardComplex
import Canon.KacMoody.CompletedShift
import Canon.FoamCategories.Foamation
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.Bicategory.GradedCompletion
import Mathlib.CategoryTheory.Idempotents.FunctorExtension

/-!
# Images of the completed categorified quantum group

A 2-functor out of `CategorifiedGl k m` extends to the images of idempotents of each category of
1-morphisms.  Here are this extension and the condition that it makes Rickard complexes bounded.

* `FoamCat.completedFunctor`: the extension between two weights.
* `FoamCat.RickardBounded`: the images of the Rickard complexes are bounded.
-/

noncomputable section

universe w v u

namespace FoamCat

open CategoryTheory CategoryTheory.Bicategory KacMoody
open scoped ZeroObject

variable {k : Type w} [CommRing k] {m : ℕ}

/-- The category of the images of idempotents on the 1-morphisms between two weights. -/
abbrev GlCompletedHom (lam mu : Fin m → ℤ) : Type _ :=
  Idempotents.Karoubi (glWeight k lam ⟶ glWeight k mu)

/-- The quantum shift by `t` of the completed category between two weights of `gl_m`. -/
abbrev glShift (lam mu : Fin m → ℤ) (t : ℤ) :=
  KacMoody.U.completedShift k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
    (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
    (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k) lam mu t

/-- The weight of `gl_m` reflected at the node `i`. -/
abbrev glReflect (i : Fin (m - 1)) (lam : Fin m → ℤ) : Fin m → ℤ :=
  lam - (QuantumGroup.ReductiveDatum.gl m).coroot i lam • glRoot m i

/-- The Rickard complex `T_i 1_λ` of `CategorifiedGl k m`, or `T_i^{-1} 1_λ` when `inverse` is
true. -/
abbrev glRickard (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) :
    CochainComplex (ReflectHom k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (QuantumGroup.glCartan m)
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
      (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam) ℤ :=
  bif inverse then
    rickardComplexInv k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (QuantumGroup.glCartan m)
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
      (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam
  else
    rickardComplex k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) (QuantumGroup.glCartan m)
      (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j)
      (fun i => by simp [glQ]) (glQ_isWeightedHomogeneous k) i lam

instance glShift_additive (lam mu : Fin m → ℤ) (t : ℤ) : (glShift (k := k) lam mu t).Additive :=
  ⟨Idempotents.Karoubi.Hom.ext (funext fun _ => funext fun _ => Subtype.ext rfl)⟩

instance glCompletedHom_hasZeroObject (lam mu : Fin m → ℤ) :
    Limits.HasZeroObject (GlCompletedHom (k := k) lam mu) :=
  Limits.hasZeroObject_of_hasFiniteBiproducts _

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]
  [∀ a b : C, Limits.HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive C]

/-- The object of the completed target that a weight goes to. -/
abbrev completedObj (Φ : Pseudofunctor (CategorifiedGl k m) C) (lam : Fin m → ℤ) :
    LocalIdempotentCompletion C :=
  LocalIdempotentCompletion.of (Φ.obj (glWeight k lam))

section Target

variable (Φ : Pseudofunctor (CategorifiedGl k m) C)
  (hΦ : ∀ a b : CategorifiedGl k m, (Φ.mapFunctor a b).Additive)

/-- A 2-functor on the images of idempotents. -/
def completedFunctor (lam mu : Fin m → ℤ) :
    GlCompletedHom (k := k) lam mu ⥤ (completedObj Φ lam ⟶ completedObj Φ mu) :=
  (Idempotents.functorExtension₂ (glWeight k lam ⟶ glWeight k mu)
    (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu))).obj
      (Φ.mapFunctor (glWeight k lam) (glWeight k mu))

include hΦ in
/-- The extension to images of idempotents is additive. -/
theorem completedFunctor_additive (lam mu : Fin m → ℤ) : (completedFunctor Φ lam mu).Additive :=
  haveI := hΦ (glWeight k lam) (glWeight k mu)
  ⟨fun {_ _ η θ} => Idempotents.Karoubi.Hom.ext
    ((Φ.mapFunctor (glWeight k lam) (glWeight k mu)).map_add (f := η.f) (g := θ.f))⟩

/-- A 2-functor makes the Rickard complexes bounded: for every node, weight and shift all but
finitely many terms of the complex and of its inverse go to zero, as in an integrable
2-representation.  A foamation does, as it kills the weights that are not `n`-bounded. -/
def RickardBounded (Φ : Pseudofunctor (CategorifiedGl k m) C) : Prop :=
  ∀ (i : Fin (m - 1)) (lam : Fin m → ℤ) (inverse : Bool) (t : ℤ),
    {p : ℤ | ¬ Limits.IsZero ((completedFunctor Φ lam (glReflect i lam)).obj
      ((glShift lam (glReflect i lam) t).obj ((glRickard i lam inverse).X p)))}.Finite

end Target

end FoamCat

end
