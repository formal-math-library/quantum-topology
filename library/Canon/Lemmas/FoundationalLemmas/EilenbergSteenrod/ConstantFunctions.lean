import Canon.Lemmas.FoundationalLemmas.EilenbergSteenrod.FunctionClass

/-!
# Constant functions: exactness and homotopy invariance without excision

The constant functions zero on the subspace satisfy exactness, homotopy invariance and the
dimension axiom of Eilenberg and Steenrod, and not excision: for two points `a`, `b` the pair
`({a, b}, {a})` gets `0` and `({b}, ∅)` gets `R`.  They are the witness against weakenings of the
excision axiom.
-/

universe u

open CategoryTheory Opposite

namespace FoundationalLemmas.EilenbergSteenrod

variable (R : Type u) [Ring R]

/-- The constant functions. -/
def constantClass : FunctionClass R where
  submodule _ :=
    { carrier := {φ | ∀ x y, φ x = φ y}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hφ hψ x y => congrArg₂ (· + ·) (hφ x y) (hψ x y)
      smul_mem' := fun r _ hφ x y => congrArg (r • ·) (hφ x y) }
  comp_mem _ _ hφ _ _ := hφ _ _

/-- Every constant function on the subspace extends to a constant function. -/
theorem exists_constant_extension (P : TopPair.{u}) (φ : P.snd → R)
    (hφ : φ ∈ (constantClass R).submodule P.snd) :
    ∃ ψ ∈ (constantClass R).submodule P.fst, ∀ a, ψ (P.map a) = φ a := by
  classical
  by_cases hA : Nonempty P.snd
  · obtain ⟨a⟩ := hA
    exact ⟨fun _ => φ a, fun _ _ => rfl, fun b => hφ a b⟩
  · exact ⟨fun _ => 0, fun _ _ => rfl, fun b => absurd ⟨b⟩ hA⟩

/-- Any two maps of pairs, in particular homotopic ones, induce the same map. -/
theorem constantClass_map_eq (q : ℕ) {P Q : TopPair.{u}} (f g : P ⟶ Q) :
    ((constantClass R).H q).map f.op = ((constantClass R).H q).map g.op := by
  cases q with
  | zero =>
    exact ModuleCat.hom_ext (LinearMap.ext fun φ => Subtype.ext (funext fun x => φ.2.1 _ _))
  | succ q => rfl

end FoundationalLemmas.EilenbergSteenrod
