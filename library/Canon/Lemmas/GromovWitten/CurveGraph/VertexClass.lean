/-
The part of a vertex in the integral over a fixed locus, by the special points there.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.DomainEuler
import Canon.Lemmas.GromovWitten.FixedMaps.VertexTerm

/-!
# The class of a vertex

The integral over the fixed maps with one graph is an integral over the moduli of the curves at its
vertices.  Its integrand has one factor for every vertex.  We write this factor with the ends of
edges and the marked points at the vertex.

## Main definitions

* `GromovWitten.CurveGraph.endsAt`, `GromovWitten.CurveGraph.marksAt`: the ends of edges and the
  marked points at a vertex.

## Main results

* `GromovWitten.CurveGraph.vertexTerm_mul_eq`: the class of a vertex as a quotient.
-/

open Finset FurtherTheory FurtherNotions StableNodalCurve StableMappingClass.Moduli
open GromovWitten.FixedMaps (vertexTerm psiAt prod_getElem_eq mapIdx_map_eq_map prod_map_eq
  length_eq_card vertexTerm_point)

noncomputable section

namespace GromovWitten.CurveGraph

variable {V E : Type} [DecidableEq V] {e n r : ℕ}

/-- The marked points at a vertex. -/
def marksAt (Γ : CurveGraph V E n) (v : V) : List (Fin n) :=
  (List.finRange n).filter fun y => Γ.mark y = v

theorem nodup_marksAt (Γ : CurveGraph V E n) (v : V) : (Γ.marksAt v).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_marksAt {Γ : CurveGraph V E n} {v : V} (y : Fin n) :
    y ∈ Γ.marksAt v ↔ y ∈ ({y | Γ.mark y = v} : Finset (Fin n)) := by
  simp [marksAt]

/-- The ends of edges at a vertex. -/
def endsAt (Γ : CurveGraph V (Fin e) n) (v : V) : List (Fin e × Bool) :=
  ((List.finRange e).flatMap fun k => [(k, false), (k, true)]).filter fun s => Γ.ends s.1 s.2 = v

variable {Γ : CurveGraph V (Fin e) n} {v : V}

theorem nodup_endsAt : (Γ.endsAt v).Nodup :=
  (nodup_flatMap_ends e).filter _

theorem mem_endsAt (s : Fin e × Bool) : s ∈ Γ.endsAt v ↔ s ∈ Γ.edgeEnds v := by
  rw [endsAt, List.mem_filter, decide_eq_true_iff, mem_edgeEnds]
  exact and_iff_right (mem_flatMap_ends s)

theorem slots_eq (hΓ : Γ.order = endsFirst e n) (v : V) :
    Γ.slots v = (Γ.endsAt v).map Sum.inl ++ (Γ.marksAt v).map Sum.inr := by
  rw [slots, hΓ, endsFirst, List.filter_append, List.filter_map, List.filter_map]
  rfl

theorem length_endsAt : (Γ.endsAt v).length = (Γ.edgeEnds v).card :=
  length_eq_card nodup_endsAt mem_endsAt

theorem length_slots (hΓ : Γ.order = endsFirst e n) (v : V) :
    (Γ.slots v).length = (Γ.endsAt v).length + (Γ.marksAt v).length := by
  simp [slots_eq hΓ]

theorem getElem?_endsAt (hΓ : Γ.order = endsFirst e n) {j : ℕ} {s : Fin e × Bool}
    (hj : (Γ.endsAt v)[j]? = some s) : (Γ.slots v)[0 + j]? = some (.inl s) := by
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [slots_eq hΓ, zero_add, List.getElem?_append_left (by simpa), List.getElem?_map, hj,
    Option.map_some]

theorem getElem?_marksAt (hΓ : Γ.order = endsFirst e n) {j : ℕ} {y : Fin n}
    (hj : (Γ.marksAt v)[j]? = some y) :
    (Γ.slots v)[(Γ.endsAt v).length + j]? = some (.inr y) := by
  have := (List.getElem?_eq_some_iff.1 hj).1
  rw [slots_eq hΓ, List.getElem?_append_right (by simp)]
  simp [hj]

variable (w : Fin r → ℂ) (c : Fin e → ℂ) (κ : Fin n → ℕ)

/-- The class of a vertex with a stable curve. -/
theorem vertexTerm_of_not_isPoint (hΓ : Γ.order = endsFirst e n) (hv : ¬ Γ.IsPoint v) :
    vertexTerm (Γ.genus v) (Γ.numPoints v) w ((Γ.endsAt v).map (endWeight c))
        ((Γ.marksAt v).map κ) =
      algebraMap ℂ _ ((∏ t, w t) ^ ((Γ.edgeEnds v).card - 1 : ℤ)) *
        (∏ t, dualHodgeClass _ _ (w t)) *
        (∏ s ∈ Γ.edgeEnds v, Ring.inverse (algebraMap ℂ _ (endWeight c s) -
          Γ.slotClass v (.inl s))) *
        ∏ y with Γ.mark y = v, Γ.slotClass v (.inr y) ^ κ y := by
  have h1 := length_slots hΓ v
  have h2 : 2 < 2 * Γ.genus v + (Γ.slots v).length := not_le.1 hv
  have h3 : 2 < 2 * Γ.genus v + ((Γ.endsAt v).map (endWeight c)).length +
      ((Γ.marksAt v).map κ).length := by
    rw [List.length_map, List.length_map]
    omega
  rw [← prod_map_eq nodup_endsAt mem_endsAt, ← prod_map_eq (Γ.nodup_marksAt v) mem_marksAt,
    ← length_endsAt]
  simp only [vertexTerm, if_pos h3]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (by rw [List.length_map]) ?_) ?_
  · refine (prod_getElem_eq fun y j => Ring.inverse (algebraMap ℂ _ y - psiAt _ _ j)).trans ?_
    refine congrArg List.prod (Eq.trans ?_ (mapIdx_map_eq_map (endWeight c) (fun j i hj =>
      place_eq (getElem?_endsAt hΓ hj)) fun y j => Ring.inverse (algebraMap ℂ _ y - psiAt _ _ j)))
    simp only [zero_add]
  · refine (prod_getElem_eq fun y j =>
      psiAt _ _ (((Γ.endsAt v).map (endWeight c)).length + j) ^ y).trans ?_
    rw [List.length_map]
    exact congrArg List.prod (mapIdx_map_eq_map κ (fun j i hj =>
      place_eq (getElem?_marksAt hΓ hj)) fun y j => psiAt _ _ j ^ y)

/-- The factors of a vertex that is a point, at which `k` edges and `m` marked points lie. -/
theorem point_scalars {k m : ℕ} (h : k = 1 ∨ k = 2 ∧ m = 0) (P Q : ℂ) {S : ℂ} (hS : k = 2 → S ≠ 0) :
    P ^ (k - 1 : ℤ) * (if k + m = 1 then S else if k = 1 then 1 else S⁻¹) * Q *
      (P * if k = 2 then S else 1) = P ^ k * (if k + m = 1 then S else 1) * Q := by
  obtain rfl | ⟨rfl, rfl⟩ := h
  · rw [Nat.cast_one, sub_self, zpow_zero, if_pos rfl, if_neg (by decide : ¬ 1 = 2), pow_one]
    ring
  · rw [Nat.cast_two, show (2 : ℤ) - 1 = 1 by rfl, zpow_one]
    simp only [OfNat.ofNat_ne_one, if_false, if_true, Nat.add_zero, mul_one]
    linear_combination P ^ 2 * Q * inv_mul_cancel₀ (hS rfl)

/-- The **class of a vertex** as a quotient.  The numerator has the tangent spaces of the target at
the ends of edges, the obstructions on the curve of the vertex and the weight of the tangent line at
an end that is no special point.  The denominator has the tangent space of the target and the
smoothings of the nodes. -/
theorem vertexTerm_mul_eq (hΓ : Γ.order = endsFirst e n)
    (hpt : Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v) (hw : ∀ t, w t ≠ 0) (hc : ∀ k, c k ≠ 0)
    (hS : Γ.IsPoint v → (Γ.edgeEnds v).card = 2 → ∑ s ∈ Γ.edgeEnds v, endWeight c s ≠ 0) :
    vertexTerm (Γ.genus v) (Γ.numPoints v) w ((Γ.endsAt v).map (endWeight c))
        ((Γ.marksAt v).map κ) * (algebraMap ℂ _ (∏ t, w t) * Γ.nodeTerm c v) =
      algebraMap ℂ _ ((∏ t, w t) ^ (Γ.edgeEnds v).card) *
        (if Γ.IsPoint v then 1 else ∏ t, dualHodgeClass _ _ (w t)) *
        algebraMap ℂ _ (if Γ.IsPoint v ∧ (Γ.slots v).length = 1 then
          ∑ s ∈ Γ.edgeEnds v, endWeight c s else 1) *
        ∏ y with Γ.mark y = v, Γ.markTerm c v y ^ κ y := by
  have hw' : ∏ t, w t ≠ 0 := prod_ne_zero_iff.2 fun t _ => hw t
  by_cases hv : Γ.IsPoint v
  · have hE : 0 < (Γ.edgeEnds v).card := card_pos.2 ((hpt hv).imp fun s hs => mem_edgeEnds.2 hs)
    have h1 : 2 * Γ.genus v + ((Γ.edgeEnds v).card + (Γ.marksAt v).length) ≤ 2 := by
      rw [← length_endsAt, ← length_slots hΓ]
      exact hv
    have h2 : ((Γ.endsAt v).map (endWeight c)).sum = ∑ s ∈ Γ.edgeEnds v, endWeight c s :=
      prod_map_eq (M := Multiplicative ℂ) nodup_endsAt mem_endsAt _
    have h3 (x : ℂ) : (((Γ.marksAt v).map κ).map fun k => x ^ k).prod =
        ∏ y with Γ.mark y = v, x ^ κ y := by
      rw [List.map_map]
      exact prod_map_eq (Γ.nodup_marksAt v) mem_marksAt _
    rw [vertexTerm_point (by omega) (by rw [numPoints, if_pos hv]; omega) _ _ _ (by
      rw [List.length_map, List.length_map, length_endsAt]; omega), h2, h3, List.length_map,
      List.length_map, length_endsAt, length_slots hΓ, length_endsAt]
    simp only [nodeTerm, markTerm, hv, if_true, true_and, mul_one, ← map_pow, ← map_prod, ← map_mul]
    exact congrArg _ (point_scalars (by omega) _ _ (hS hv))
  · have h1 : (∏ t, w t) ^ ((Γ.edgeEnds v).card - 1 : ℤ) * ∏ t, w t =
        (∏ t, w t) ^ (Γ.edgeEnds v).card := by
      rw [← zpow_add_one₀ hw', sub_add_cancel, zpow_natCast]
    have h2 : (∏ s ∈ Γ.edgeEnds v, Ring.inverse (algebraMap ℂ _ (endWeight c s) -
        Γ.slotClass v (.inl s))) * ∏ s ∈ Γ.edgeEnds v, (algebraMap ℂ _ (endWeight c s) -
          Γ.slotClass v (.inl s)) = 1 := by
      rw [← prod_mul_distrib]
      refine prod_eq_one fun s _ => Ring.inverse_mul_cancel _ (Γ.isUnit_sub_slotClass ?_ v _)
      rw [endWeight]
      split_ifs
      exacts [neg_ne_zero.2 (hc _), hc _]
    simp only [vertexTerm_of_not_isPoint w c κ hΓ hv, nodeTerm, markTerm, hv, if_false, false_and,
      map_one, mul_one, ← h1, map_mul]
    linear_combination (algebraMap ℂ _ ((∏ t, w t) ^ ((Γ.edgeEnds v).card - 1 : ℤ)) *
      (∏ t, dualHodgeClass _ _ (w t)) * algebraMap ℂ _ (∏ t, w t) *
        ∏ y with Γ.mark y = v, Γ.slotClass v (.inr y) ^ κ y) * h2

end GromovWitten.CurveGraph
