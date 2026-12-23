import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.FamilyFibres
import Canon.InfinityCat.CommutativeModules

/-!
# Modules over one algebra as a base change

The projection of `Mod_A(C)^⊗` to pointed finite sets is the base change of that of `Mod(C)^⊗`
along the pairs with first component `A`.

## Main results

* `InfinityCat.commutativeModulesOver.isPullback_proj`
* `InfinityCat.commutativeModulesOver.isCoCartesianFibration_proj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {C : SSet.{u}} (q : C ⟶ NFin.{u})
  (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)

variable {q A} in
/-- An edge of modules over the identity of `A` is an edge of `Mod_A(C)^⊗`. -/
theorem edge_mem_commutativeModulesOver {e : (commutativeModules q) _⦋1⦌}
    (he : (commutativeModules.toAlgebras q).app _ e = (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A) :
    e ∈ (commutativeModulesOver q A).obj (op ⦋1⦌) :=
  (Subcomplex.mem_ofSimplex_obj_iff A _).2 ⟨SimplexCategory.σ 0, he.symm⟩

namespace commutativeModulesOver

/-- Modules over `A` are the base change along the pairs with first component `A`. -/
theorem isPullback_proj :
    IsPullback (commutativeModulesOver q A).ι (commutativeModulesOver.proj q A)
      (commutativeModules.proj q) (lift (SSet.const A) (𝟙 NFin.{u})) := by
  have h := isPullback_fibre_slice (commutativeModules.proj q) A
  simp only [commutativeModules.proj, lift_snd] at h
  exact h

/-- Modules over `A` form a coCartesian fibration if all modules do. -/
theorem isCoCartesianFibration_proj (h : IsCoCartesianFibration (commutativeModules.proj q)) :
    IsCoCartesianFibration (commutativeModulesOver.proj q A) :=
  h.of_isPullback (isPullback_proj q A)

end commutativeModulesOver

end InfinityCat
