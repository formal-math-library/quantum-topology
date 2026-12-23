/-
The homotopy category of complexes with a variable.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.EquivariantHomotopy
import Mathlib.CategoryTheory.Iso

/-!
# The homotopy category of complexes with a variable

Modules with a differential and an endomorphism for the variable are the objects of a category whose
morphisms are equivariant chain maps up to equivariant homotopy. Its isomorphisms are the homotopy
equivalences. The Floer complex at a vertex is an object.

## Main definitions

* `FurtherTheory.FloerNaturality.VariableComplex`: the objects;
* `FurtherTheory.FloerNaturality.VariableComplex.homMk`: the morphism of a chain map;
* `FurtherTheory.FloerNaturality.VariableComplex.isoMk`: the isomorphism of a homotopy equivalence;
* `FurtherTheory.FloerNaturality.vertexComplex`: the complex at a vertex.

## Main results

* `FurtherTheory.FloerNaturality.VariableComplex.homMk_eq_iff`: equal morphisms are homotopic maps.
-/

open CategoryTheory FloerAnalysis

universe u v

namespace FurtherTheory.FloerNaturality

/-- A module with a differential and a variable. -/
structure VariableComplex (R : Type u) [CommRing R] where
  /-- The module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  /-- The variable. -/
  variableMap : Module.End R carrier
  /-- The differential. -/
  differential : Module.End R carrier

namespace VariableComplex

variable {R : Type u} [CommRing R]

instance (C : VariableComplex.{u, v} R) : AddCommGroup C.carrier := C.addCommGroup

instance (C : VariableComplex.{u, v} R) : Module R C.carrier := C.module

/-- The equivariant chain maps, up to homotopy. -/
def homSetoid (C C' : VariableComplex.{u, v} R) :
    Setoid {φ : C.carrier →ₗ[R] C'.carrier //
      IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ} where
  r φ ψ := AreEquivariantlyHomotopic C.variableMap C.differential C'.variableMap C'.differential
    φ.1 ψ.1
  iseqv := ⟨fun φ => φ.2.homotopic, fun h => h.symm, fun h h' => h.trans h'⟩

instance : Category (VariableComplex.{u, v} R) where
  Hom C C' := Quotient (homSetoid C C')
  id _ := Quotient.mk _ ⟨LinearMap.id, .id⟩
  comp φ ψ := Quotient.map₂ (fun φ ψ => ⟨ψ.1 ∘ₗ φ.1, ψ.2.comp φ.2⟩)
    (fun _ _ h _ _ h' => AreEquivariantlyHomotopic.comp h' h) φ ψ
  id_comp φ := by
    induction φ using Quotient.inductionOn
    rfl
  comp_id φ := by
    induction φ using Quotient.inductionOn
    rfl
  assoc φ ψ χ := by
    induction φ using Quotient.inductionOn
    induction ψ using Quotient.inductionOn
    induction χ using Quotient.inductionOn
    rfl

variable {C C' C'' : VariableComplex.{u, v} R} {φ ψ : C.carrier →ₗ[R] C'.carrier}
  {χ : C'.carrier →ₗ[R] C''.carrier}

variable (φ) in
/-- The morphism of a chain map. -/
def homMk
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ) :
    C ⟶ C' :=
  Quotient.mk (homSetoid C C') ⟨φ, h⟩

/-- The morphism of a composite. -/
theorem homMk_comp
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (h' : IsEquivariantChainMap C'.variableMap C'.differential C''.variableMap C''.differential χ) :
    homMk φ h ≫ homMk χ h' = homMk (χ ∘ₗ φ) (h'.comp h) :=
  rfl

/-- Chain maps have one morphism exactly when they are homotopic. -/
theorem homMk_eq_iff
    (h : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential φ)
    (h' : IsEquivariantChainMap C.variableMap C.differential C'.variableMap C'.differential ψ) :
    homMk φ h = homMk ψ h' ↔ AreEquivariantlyHomotopic C.variableMap C.differential C'.variableMap
      C'.differential φ ψ :=
  Quotient.eq (r := homSetoid C C')

/-- The isomorphism of a homotopy equivalence. -/
def isoMk {χ : C'.carrier →ₗ[R] C.carrier}
    (h : IsEquivariantHomotopyInverse C.variableMap C.differential C'.variableMap C'.differential
      φ χ) : C ≅ C' where
  hom := homMk φ h.1
  inv := homMk χ h.2.1
  hom_inv_id := (homMk_eq_iff _ .id).2 h.2.2.1
  inv_hom_id := (homMk_eq_iff _ .id).2 h.2.2.2

end VariableComplex

/-- The Floer complex at a vertex. -/
noncomputable abbrev vertexComplex {X : BasedThreeManifold} {f : HeegaardFloer.Flavour}
    {s : X.SpinClass} (n : FloerVertex X f s) : VariableComplex.{0, 0} (ZMod 2) where
  carrier := n.Chains
  variableMap := n.chainU
  differential := n.chainDifferential

end FurtherTheory.FloerNaturality
