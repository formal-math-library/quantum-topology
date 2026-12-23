/-
The sum of the Hennings algorithm on a sliced word and the bracket of Kauffman and Radford.
-/
import Canon.Hennings.Sliced
import Canon.Lemmas.Hopf.QuantumTrace

/-!
# The sum on a sliced word and the bracket of Kauffman and Radford

The sum `Hennings.closureBracket.sum` reads the beads of a sliced word where its walks run downwards
and multiplies them in the order in which they are met.  When `G` is a pivotal element, the word of
a walk is the antipode of the word of Kauffman and Radford (`Hennings.word`) for the passages with
over and under exchanged, through crossings of the other sign: the sum is the bracket of Kauffman
and Radford, for the linear form composed with the antipode, of the diagram with all crossings
switched.

## Main results

* `Hennings.antipode_zpow`, `Hennings.antipode_antipodePow`: the antipode of a power of a
  pivotal unit `G`, and of a power of the antipode computed with `G`.
* `Hennings.closureBracket.sum_eq_bracket`: the sum as a bracket of Kauffman and Radford.
-/

namespace Hennings

open Diagram HopfAlgebra

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {G : Hˣ}

/-- The antipode of a power of a pivotal unit is the opposite power. -/
theorem antipode_zpow (hG : Hopf.IsPivotalElem k (G : H)) (n : ℤ) :
    antipode k ((G ^ n : Hˣ) : H) = ((G ^ (-n) : Hˣ) : H) := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  have hgl : IsGroupLikeElem k ((G ^ n : Hˣ) : H) := by
    have hu : IsGroupLikeElem k ((G : Hˣ) : H) := hG.isGroupLikeElem
    induction n using Int.induction_on with
    | zero => simpa using IsGroupLikeElem.one (R := k) (A := H)
    | succ n ih => rw [zpow_add_one, Units.val_mul]; exact ih.mul hu
    | pred n ih =>
      rw [zpow_sub_one, Units.val_mul, ← hinv]
      exact ih.mul hu.antipode
  rw [zpow_neg, ← mul_one (antipode k ((G ^ n : Hˣ) : H)), ← Units.mul_inv (G ^ n), ← mul_assoc,
    hgl.antipode_mul_cancel, one_mul]

/-- For a pivotal unit `G`, the antipode of `S ^ h` of an element, computed with `G`, is
`S ^ (h + 1)` of it. -/
theorem antipode_antipodePow (hG : Hopf.IsPivotalElem k (G : H)) (h : ℤ) (x : H) :
    antipode k (antipodePow k G h x) = antipodePow k G (h + 1) x := by
  have hinv : antipode k (G : H) = ↑G⁻¹ := by
    rw [← mul_one (antipode k (G : H)), ← Units.mul_inv G, ← mul_assoc, hG.antipode_mul_cancel,
      one_mul]
  rcases Int.emod_two_eq_zero_or_one h with h0 | h1
  · have e1 : (h + 1) / 2 = h / 2 := by omega
    have e2 : (h + 1) % 2 = 1 := by omega
    simp only [antipodePow, e1, e2, h0, if_true, one_ne_zero, if_false]
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_zpow hG, antipode_zpow hG,
      neg_neg, mul_assoc]
  · have e1 : (h + 1) / 2 = h / 2 + 1 := by omega
    have e2 : (h + 1) % 2 = 0 := by omega
    simp only [antipodePow, e1, e2, h1, if_true, one_ne_zero, if_false]
    rw [antipode_mul_antidistrib, antipode_mul_antidistrib, antipode_zpow hG, antipode_zpow hG,
      neg_neg, hG.antipode_antipode, hinv, mul_assoc]
    rw [neg_add, zpow_add, zpow_add, zpow_one, zpow_neg_one, Units.val_mul, Units.val_mul]
    simp only [mul_assoc]
    congr 1
    have : (G⁻¹ : Hˣ) * G ^ (-(h / 2)) = G ^ (-(h / 2)) * G⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
    rw [← Units.val_mul, this, Units.val_mul]

variable {ι : Type*} (s t : ι → H) (w : List (List Elementary))

/-- For a pivotal unit `G`, the product of the beads of `Hennings.closureBracket.sum` along a list
of passages, in the order of the list, is the antipode of the word of Kauffman and Radford for the
passages with over and under exchanged, through crossings of the other sign. -/
theorem closureBracket.prod_map_bead (hG : Hopf.IsPivotalElem k (G : H))
    (f : Fin ((Sliced.dartEnds w).length / 4) → ι) (l : List (ℕ × Bool × ℤ)) :
    (l.map (closureBracket.bead k G s t w f)).prod =
      antipode k (word k G s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f
        (l.filterMap fun p =>
          if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, !p.2.1, p.2.2)
          else none)) := by
  induction l with
  | nil => simp [word]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases h : p.1 < (Sliced.dartEnds w).length / 4
    · rw [List.filterMap_cons_some (dif_pos h)]
      have hw : ∀ (q : Fin ((Sliced.dartEnds w).length / 4) × Bool × ℤ)
          (l' : List (Fin ((Sliced.dartEnds w).length / 4) × Bool × ℤ)),
          word k G s t (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
            Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f (q :: l') =
          word k G s t (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
            Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f l' *
            Hennings.bead k G s t (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
              Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f q := by
        intro q l'
        simp [word]
      rw [hw, antipode_mul_antidistrib]
      congr 1
      rw [closureBracket.bead, dif_pos h, Hennings.bead, antipode_antipodePow hG]
      cases p.2.1 <;> simp
    · rw [List.filterMap_cons_none (dif_neg h), closureBracket.bead, dif_neg h, one_mul]

variable [Fintype ι] (lam : H →ₗ[k] k)

/-- **The sum on a sliced word is a bracket of Kauffman and Radford.**  For a pivotal unit `G`,
the sum of the products of the beads of the sliced word `w` is the bracket of Kauffman and
Radford for the linear form `λ ∘ S` and for the rotational Gauss code of `w` with over and under
exchanged and the signs of the crossings changed: the code of the diagram with all crossings
switched. -/
theorem closureBracket.sum_eq_bracket (hG : Hopf.IsPivotalElem k (G : H))
    (gs : List (ℕ × Bool × ℕ)) :
    closureBracket.sum lam G s t w gs =
      bracket (lam ∘ₗ antipode k) G s t
        (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
          Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0)))
        (fun i : Fin gs.length => Sliced.whitneyDegree w (gs.get i))
        (fun i : Fin gs.length => (Sliced.passages w (gs.get i)).filterMap fun p =>
          if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, !p.2.1, p.2.2)
          else none) := by
  unfold closureBracket.sum bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  have key := Fin.prod_univ_fun_getElem gs fun g => (lam ∘ₗ antipode k)
    (↑(G ^ (1 - Sliced.whitneyDegree w g)) * word k G s t
      (fun c : Fin ((Sliced.dartEnds w).length / 4) =>
        Sliced.isNegEnd w ((Sliced.dartEnds w).getD (4 * c.val) (0, false, 0))) f
      ((Sliced.passages w g).filterMap fun p =>
        if h : p.1 < (Sliced.dartEnds w).length / 4 then some (⟨p.1, h⟩, !p.2.1, p.2.2)
        else none))
  simp only [List.get_eq_getElem]
  rw [key]
  congr 1
  refine List.map_congr_left fun g _ => ?_
  rw [LinearMap.comp_apply, antipode_mul_antidistrib, antipode_zpow hG, neg_sub,
    closureBracket.prod_map_bead s t w hG]

end Hennings
