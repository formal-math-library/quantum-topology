/-
The map from long knots to long virtual knots and the restriction of finite type invariants.
-/
import Canon.GaussDiagram.Formula.LongFiniteType
import Canon.GaussDiagram.Formula.LongVirtualKnot
import Canon.Lemmas.GaussDiagram.Formula.LongIsotopy
import Canon.Lemmas.GaussDiagram.Formula.Resolution
import Canon.Lemmas.GaussDiagram.Formula.SwitchSum
import Canon.Lemmas.GaussDiagram.Long.Isotopy

/-!
# Finite type invariants of long virtual knots on classical long knots

A long knot gives the long virtual knot of the Gauss diagram of any of its generic diagrams.
Composed with this map an invariant of finite type of order at most `n` is a Vassiliev invariant
of long knots of order at most `n`.

## Main results

* `GaussDiagramFormula.exists_diagram`: every long knot has a Gauss diagram.
* `GaussDiagramFormula.exists_toVirtual`: the map and its property.
-/

open Knot

namespace GaussDiagramFormula

/-- Every long knot has a generic diagram and with it a Gauss diagram. -/
theorem exists_diagram (K : LongKnot) :
    ∃ (K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' ∧ K'.HasGaussDiagram G :=
  let ⟨K', hiso, hreg⟩ := K.exists_isotopic_isRegular
  let ⟨G, hG⟩ := (LongKnot.existsUnique_hasGaussDiagram hreg).exists
  ⟨K', G, hiso, hG⟩

/-- A classical long knot gives a long virtual knot, and invariants of finite type restrict to
Vassiliev invariants of the same order. -/
theorem exists_toVirtual :
    ∃ φ : LongKnot → Virtual.VirtualLongKnot,
      (∀ K K' : LongKnot, K.Isotopic K' → φ K = φ K') ∧
      (∀ (K K' : LongKnot) (G : BasedGaussDiagram), K.Isotopic K' → K'.HasGaussDiagram G →
        φ K = Virtual.VirtualLongKnot.ofDiagram G) ∧
      ∀ {A : Type*} [AddCommGroup A] (n : ℕ) (v : Virtual.VirtualLongKnot → A),
        Virtual.VirtualLongKnot.IsFiniteTypeLE n v →
          LongKnot.IsVassilievOfOrderLE n (v ∘ φ) := by
  choose D G hD hG using exists_diagram
  let φ : LongKnot → Virtual.VirtualLongKnot := fun K => .ofDiagram (G K)
  have hφ : ∀ (K K' : LongKnot) (G' : BasedGaussDiagram), K.Isotopic K' →
      K'.HasGaussDiagram G' → φ K = .ofDiagram G' := fun K K' G' h hG' =>
    LongKnot.ofDiagram_eq_of_isotopic
      (LongKnot.Isotopic.trans (LongKnot.Isotopic.symm (hD K)) h) (hG K) hG'
  have hinv : ∀ K K' : LongKnot, K.Isotopic K' → φ K = φ K' := fun K K' h =>
    hφ K _ _ (LongKnot.Isotopic.trans h (hD K')) (hG K')
  refine ⟨φ, hinv, hφ, fun {A} _ n v hv => ⟨fun K K' h => congrArg v (hinv K K' h), ?_⟩⟩
  intro k K T hk hT
  obtain ⟨m, w, sgn, e, -, hfam⟩ := K.exists_switch_family T hT
  choose K' D' hiso hD' hcode using hfam
  let S : (Fin k → Bool) → Finset (Fin m) := fun ε =>
    (Finset.univ.filter fun j => ε j = false).map e
  let back : Finset (Fin m) → Fin k → Bool := fun U j => decide (e j ∉ U)
  have hback : ∀ ε, back (S ε) = ε := fun ε => funext fun j => by
    cases h : ε j <;> simp [back, S, h]
  have hS : ∀ U ⊆ Finset.univ.map e, S (back U) = U := fun U hU => by
    ext x
    simp only [S, back, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_false_iff_not, not_not]
    exact ⟨fun ⟨j, h, hx⟩ => hx ▸ h, fun hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 (hU hx)
      exact ⟨j, hx, rfl⟩⟩
  have h := hv.sum_switch_eq_zero w sgn (Finset.univ.map e) (by simpa using hk)
    (fun U => D' (back U)) fun U hU => by
      have := hcode (back U)
      rwa [show (Finset.univ.filter fun j => back U j = false).map e = U from hS U hU] at this
  rw [← h]
  refine Finset.sum_bij' (fun ε _ => S ε) (fun U _ => back U)
    (fun ε _ => Finset.mem_powerset.2 (Finset.map_subset_map.2 (Finset.filter_subset _ _)))
    (fun _ _ => Finset.mem_univ _) (fun ε _ => hback ε)
    (fun U hU => hS U (Finset.mem_powerset.1 hU)) fun ε _ => ?_
  rw [hback, Finset.card_map, Function.comp_apply, hφ _ _ _ (hiso ε) (hD' ε)]

end GaussDiagramFormula
