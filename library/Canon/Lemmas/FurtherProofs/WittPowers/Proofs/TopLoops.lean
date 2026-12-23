import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.FirstHomology
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Homology
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Loops
import Canon.Lemmas.FurtherProofs.WittPowers.Proofs.Suspension

/-!
# Components with loops in the top dimension only

Let `x` be an object of a complete `(n + 1)`-fold Segal space the loops at which have homotopy in
the top dimension only. The component of `x` in the space of objects has homotopy in dimension
`n + 1` only, and its homology in that dimension is divisible.

## Main results

* `FurtherProofs.WittPowers.HasOnlyTopLoops.fills`
* `FurtherProofs.WittPowers.HasOnlyTopLoops.divisible`
-/

open CategoryTheory HigherCat NUpleSimplicialSpace Simplicial

namespace FurtherProofs.WittPowers

/-- A group isomorphic to a divisible group is divisible. -/
theorem Divisible.of_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B) (h : Divisible A) :
    Divisible B := fun N hN b => by
  obtain ⟨a, ha⟩ := h N hN (e.inv b)
  refine ⟨e.hom a, ?_⟩
  rw [← map_nsmul, ha]
  simp

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)} (hX : IsCompleteNFoldSegal X) {x : X.Obj}

include hX

/-- The loops at an object whose invertible endomorphisms are joined to the identity are weakly
equivalent to the component of the identity. -/
theorem exists_isWeakEquivalence_component (h : HasTrivialAutomorphisms X x) :
    SSet.KanComplex X.core ∧ SSet.KanComplex (loops X.core x) ∧
      SSet.KanComplex (component (X.homSpace x x).core (X.idHom x)) ∧
      ∃ φ : loops X.core x ⟶ component (X.homSpace x x).core (X.idHom x), IsWeakEquivalence φ := by
  have hK : SSet.KanComplex X.core := hX.2.1 _
  have : SSet.KanComplex (X.homSpace x x).core := (isCompleteNFoldSegal_homSpace hX x x).2.1 _
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  exact ⟨hK, kanComplex_hoPullback _ _, kanComplex_componentsSubcomplex _,
    exists_isWeakEquivalence_loops hX x h⟩

/-- The boundaries of all dimensions but one can be filled in the component. -/
theorem HasOnlyTopLoops.fills (h : HasOnlyTopLoops X x) {m : ℕ} (hm : m ≠ n + 2) :
    Fills (component X.core x) m := by
  rcases m with _ | m
  · exact fills_component_zero _ _
  induction n generalizing m with
  | zero =>
    have : SSet.KanComplex X.core := hX.2.1 _
    exact fills_component_succ_of_loops (K := X.core) x (fills_loops_core hX x (h.1 m (by omega)))
  | succ n ih =>
    obtain ⟨_, _, _, φ, hφ⟩ := exists_isWeakEquivalence_component hX h.1
    refine fills_component_succ_of_loops (K := X.core) x ((hφ.exists_comp_eq_iff _).2 ?_)
    rcases m with _ | m
    · exact fills_component_zero _ _
    · exact ih (isCompleteNFoldSegal_homSpace hX x x) h.2 m (by omega)

/-- The homology of the component in the remaining dimension is divisible. -/
theorem HasOnlyTopLoops.divisible (h : HasOnlyTopLoops X x) :
    Divisible ((homology (n + 1)).obj (component X.core x)) := by
  induction n with
  | zero => exact divisible_homology_one hX x h.2
  | succ n ih =>
    obtain ⟨_, _, _, φ, hφ⟩ := exists_isWeakEquivalence_component hX h.1
    have := isIso_homology_map hφ (n + 1)
    exact divisible_homology_succ_of_loops (K := X.core) x (by omega)
      (fun j _ => h.fills hX (by omega)) ((ih (isCompleteNFoldSegal_homSpace hX x x) h.2).of_iso
        (asIso ((homology (n + 1)).map φ)).symm)

end FurtherProofs.WittPowers
