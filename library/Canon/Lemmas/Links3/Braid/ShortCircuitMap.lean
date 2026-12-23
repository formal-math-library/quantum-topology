/-
The short-circuit closures of an element of the union of the pure braid groups are the knots of one
type.
-/
import Canon.Lemmas.Braid.ShortCircuitArc.Isotopic
import Canon.Lemmas.Braid.ShortCircuitClosure.Assembly
import Canon.Lemmas.Braid.ShortCircuitStabilise
import Canon.Lemmas.Knot.ParametrizedBridge

/-!
# The short-circuit closure is a map to the knot types

The short-circuit closure is given as a relation between the elements of the union `P_∞` of the pure
braid groups on an odd number of strands and the knots.  Every element has a closure, and the
closures of one element are isotopic, so that the relation is the graph of a map from `P_∞` to the
set of knot types.

## Main results

* `Published3.Braid.exists_isShortCircuitClosure`: every element of `P_∞` has a closure.
* `Published3.Braid.existsUnique_knotType`: its closures are exactly the knots of one type.
-/

open scoped Manifold

namespace Published3.Braid

open _root_.Braid _root_.Braid.IsShortCircuitClosure

/-- Every word of a pure braid on an odd number of strands has a knot in short-circuit position. -/
theorem exists_inPosition {k : ℕ} (w : List (Fin (2 * k + 1 - 1) × Bool))
    (hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1)) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      InPosition w K := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · match w with
    | [] => exact ⟨_, ShortCircuitWitness.inPosition_dKnot⟩
    | a :: _ => exact a.1.elim0
  · obtain ⟨K, hK, -⟩ := (OddSerpentine.inPosition_planar hk).exists_word strandPerm_nil
      (strandPerm_eq_one hw)
    exact ⟨K, hK⟩

/-- Every element of `P_∞` has a short-circuit closure. -/
theorem exists_isShortCircuitClosure (x : InfinitePureBraidGroup) :
    ∃ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsShortCircuitClosure x K := by
  obtain ⟨k, y, rfl⟩ :=
    DirectLimit.exists_eq_mk (f := fun _ _ h => InfinitePureBraidGroup.stabiliseLE h) x
  obtain ⟨f, hf⟩ := BraidGroup.mk_surjective (2 * k + 1) y.1
  obtain ⟨w, rfl⟩ := Quot.exists_rep f
  have hw : BraidGroup.mk (2 * k + 1) (FreeGroup.mk w) ∈ PureBraidGroup (2 * k + 1) := by
    rw [show FreeGroup.mk w = Quot.mk _ w from rfl, hf]
    exact y.2
  obtain ⟨K, hK⟩ := exists_inPosition w hw
  exact ⟨K, k, w, hw, congrArg (InfinitePureBraidGroup.of k) (Subtype.ext hf), K, .refl K, hK⟩

/-- Two short-circuit closures of one element of `P_∞` are isotopic. -/
theorem isotopicB_of_isShortCircuitClosure {x : InfinitePureBraidGroup}
    {K K' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : IsShortCircuitClosure x K) (h' : IsShortCircuitClosure x K') : K.IsotopicB K' := by
  obtain ⟨a, w, hw, e, L, i, hL⟩ := h
  obtain ⟨b, w', hw', e', L', i', hL'⟩ := h'
  wlog hab : a ≤ b generalizing K K' a b w w' L L'
  · exact (this b w' hw' e' L' i' hL' a w hw e L i hL (le_of_not_ge hab)).symm
  have e₁ : InfinitePureBraidGroup.stabiliseLE hab ⟨_, hw⟩ =
      (⟨_, hw'⟩ : ↥(PureBraidGroup (2 * b + 1))) :=
    DirectLimit.mk_injective (f := fun _ _ h => InfinitePureBraidGroup.stabiliseLE h)
      (fun _ _ h => InfinitePureBraidGroup.injective_stabiliseLE h) b
      ((InfinitePureBraidGroup.of_apply_stabiliseLE hab _).trans (e.trans e'.symm))
  obtain ⟨u, hnat, hu⟩ := exists_word_stabiliseLE hab w hw
  rw [e₁] at hu
  obtain ⟨M, j, hM⟩ := hL'.exists_isotopic_of_mk_eq hu.symm
  exact i.symm.trans (((InPosition.isotopic hw hL (.of_natWord_eq hab hnat hM)).trans j.symm).trans
    i')

/-- **The short-circuit closures of an element of `P_∞` are exactly the knots of one type.** -/
theorem existsUnique_knotType (x : InfinitePureBraidGroup) :
    ∃! T : KnotType,
      ∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        IsShortCircuitClosure x K ↔ K.knotType = T := by
  obtain ⟨K₀, h₀⟩ := exists_isShortCircuitClosure x
  refine ⟨K₀.knotType, fun K => ⟨fun h => ?_, fun h => ?_⟩, fun T hT => ((hT K₀).1 h₀).symm⟩
  · exact Knot.Link.knotType_eq_iff.2 (isotopicB_of_isShortCircuitClosure h h₀)
  · obtain ⟨k, w, hw, e, L, i, hL⟩ := h₀
    exact ⟨k, w, hw, e, L, i.trans (Knot.Link.knotType_eq_iff.1 h.symm), hL⟩

end Published3.Braid
