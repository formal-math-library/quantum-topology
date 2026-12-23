/-
Lemmas only: a polygon through two skew lines bent into the picture of its grid diagram.
-/
import Canon.Lemmas.Grid.StandardCurve
import Canon.Lemmas.Knot.PolygonSegment

/-!
# Bending a join polygon into a grid picture

Take a component of a grid diagram and a polygon that visits in turn the point of a column on the
line `y = 0, z = 1` and the point of a row on the line `x = 0, z = -1`.  The middles of its edges
are points of the plane, one for each marked square of the component.  Subdivided there, it is
bent until above the plane it stays over the columns and below it under the rows, and the positions
are moved to the middles of the squares, through simple polygons.

## Main results

* `Grid.Diagram.joinSeq`, `Grid.Diagram.bendSeq`: the two sequences of vertices.
* `Grid.Diagram.injOn_bendSeq`: the bent polygons are simple.
* `Grid.Diagram.nearIso_joinSeq_iff_bendSeq`: the join polygon has the class of the bent one.
-/

open Set

open scoped Manifold

namespace Grid

namespace Diagram


variable {n : ℕ}

/-- The middle of the square number `c`. -/
noncomputable def squareMiddle (c : Fin n) : ℝ := (c : ℕ) + 1 / 2

/-- The vertices of the join polygon of the component of `i`, with positions `2 a` of the columns
and `2 b` of the rows. -/
noncomputable def joinSeq (G : Diagram n) (i : Fin n) (a b : Fin n → ℝ) (r : ℤ) : EuclideanSpace ℝ
    (Fin 3) :=
  if r % 2 = 0 then !₂[2 * a ((G.next ^ (r / 2)) i), 0, 1]
  else !₂[0, 2 * b (G.O ((G.next ^ (r / 2)) i)), -1]

/-- The vertices of the subdivided join polygon, bent by `s`. -/
noncomputable def bendSeq (G : Diagram n) (i : Fin n) (a b : Fin n → ℝ) (s : ℝ) (r : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  if r % 4 = 0 then
    !₂[(2 - s) * a ((G.next ^ (r / 4)) i),
      s / 2 * (b (G.X ((G.next ^ (r / 4)) i)) + b (G.O ((G.next ^ (r / 4)) i))), 1]
  else if r % 4 = 1 then
    !₂[a ((G.next ^ (r / 4)) i), b (G.O ((G.next ^ (r / 4)) i)), 0]
  else if r % 4 = 2 then
    !₂[s / 2 * (a ((G.next ^ (r / 4)) i) + a ((G.next ^ (r / 4 + 1)) i)),
      (2 - s) * b (G.O ((G.next ^ (r / 4)) i)), -1]
  else !₂[a ((G.next ^ (r / 4 + 1)) i), b (G.O ((G.next ^ (r / 4)) i)), 0]

variable (G : Diagram n) (i : Fin n) (a b : Fin n → ℝ)

/-- The vertices of the bent polygon, by residues. -/
theorem bendSeq_eq (s : ℝ) (q : ℤ) :
    bendSeq G i a b s (4 * q) = !₂[(2 - s) * a ((G.next ^ q) i),
        s / 2 * (b (G.X ((G.next ^ q) i)) + b (G.O ((G.next ^ q) i))), 1] ∧
      bendSeq G i a b s (4 * q + 1) = !₂[a ((G.next ^ q) i), b (G.O ((G.next ^ q) i)), 0] ∧
      bendSeq G i a b s (4 * q + 2) = !₂[s / 2 * (a ((G.next ^ q) i) + a ((G.next ^ (q + 1)) i)),
        (2 - s) * b (G.O ((G.next ^ q) i)), -1] ∧
      bendSeq G i a b s (4 * q + 3) = !₂[a ((G.next ^ (q + 1)) i), b (G.O ((G.next ^ q) i)), 0] ∧
      bendSeq G i a b s (4 * q + 4) = !₂[(2 - s) * a ((G.next ^ (q + 1)) i),
        s / 2 * (b (G.O ((G.next ^ q) i)) + b (G.O ((G.next ^ (q + 1)) i))), 1] := by
  have e : G.X ((G.next ^ (q + 1)) i) = G.O ((G.next ^ q) i) := by
    rw [X_zpow, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold bendSeq
  · rw [if_pos (by omega), show 4 * q / 4 = q by omega]
  · rw [if_neg (by omega), if_pos (by omega), show (4 * q + 1) / 4 = q by omega]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show (4 * q + 2) / 4 = q by omega]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
      show (4 * q + 3) / 4 = q by omega]
  · rw [if_pos (by omega), show (4 * q + 4) / 4 = q + 1 by omega, e]

/-- The join polygon closes up after two edges for each column of the component. -/
theorem periodic_joinSeq :
    Function.Periodic (joinSeq G i a b) (2 * (Function.minimalPeriod G.next i : ℤ)) := by
  intro r
  unfold joinSeq
  rw [show (r + 2 * (Function.minimalPeriod G.next i : ℤ)) % 2 = r % 2 by omega,
    show (r + 2 * (Function.minimalPeriod G.next i : ℤ)) / 2 =
      r / 2 + Function.minimalPeriod G.next i by omega, zpow_add_minimalPeriod]

/-- The bent polygon closes up after four edges for each column of the component. -/
theorem periodic_bendSeq (s : ℝ) :
    Function.Periodic (bendSeq G i a b s) (4 * (Function.minimalPeriod G.next i : ℤ)) := by
  intro r
  unfold bendSeq
  rw [show (r + 4 * (Function.minimalPeriod G.next i : ℤ)) % 4 = r % 4 by omega,
    show (r + 4 * (Function.minimalPeriod G.next i : ℤ)) / 4 =
      r / 4 + Function.minimalPeriod G.next i by omega, zpow_add_minimalPeriod,
    show r / 4 + (Function.minimalPeriod G.next i : ℤ) + 1 =
      r / 4 + 1 + Function.minimalPeriod G.next i by omega, zpow_add_minimalPeriod]

/-- Different steps of one turn reach different columns. -/
theorem zpow_apply_injective_turn {q q' : ℤ} (h0 : 0 ≤ q) (h1 : q < Function.minimalPeriod G.next i)
    (h0' : 0 ≤ q') (h1' : q' < Function.minimalPeriod G.next i)
    (h : (G.next ^ q) i = (G.next ^ q') i) : q = q' := by
  have hd := (zpow_apply_eq_iff G.next i q q').1 h
  have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
  omega

/-- **The bent polygons are simple.** -/
theorem injOn_bendSeq {a b : Fin n → ℝ} (ha : Function.Injective a) (hb : Function.Injective b)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {m : ℕ}
    (hm : (m : ℤ) + 1 = 4 * Function.minimalPeriod G.next i) :
    InjOn (Knot.polygonPath fun r : Fin (m + 1) => bendSeq G i a b s ((r : ℕ) : ℤ))
      (univ ×ˢ Ico (0 : ℝ) 1) := by
  have hper : Function.Periodic (bendSeq G i a b s) ((m : ℤ) + 1) := hm ▸ periodic_bendSeq G i a b s
  refine Knot.injOn_polygonPath_of_periodic hper fun r r' hr0 hr hr0' hr' t ht t' ht' e => ?_
  obtain ⟨q, d, hd0, hd4, rfl⟩ : ∃ q d : ℤ, 0 ≤ d ∧ d < 4 ∧ r = 4 * q + d :=
    ⟨r / 4, r % 4, by omega, by omega, by omega⟩
  obtain ⟨q', d', hd0', hd4', rfl⟩ : ∃ q' d' : ℤ, 0 ≤ d' ∧ d' < 4 ∧ r' = 4 * q' + d' :=
    ⟨r' / 4, r' % 4, by omega, by omega, by omega⟩
  obtain ⟨e₀, e₁, e₂, e₃, e₄⟩ := bendSeq_eq G i a b s q
  obtain ⟨f₀, f₁, f₂, f₃, f₄⟩ := bendSeq_eq G i a b s q'
  have hq : (G.next ^ q) i = (G.next ^ q') i → q = q' :=
    zpow_apply_injective_turn G i (by omega) (by omega) (by omega) (by omega)
  have hq₁ : (G.next ^ (q + 1)) i = (G.next ^ (q' + 1)) i → q = q' := fun h => hq <| by
    rw [next_zpow_add_one, next_zpow_add_one] at h
    exact G.next.injective h
  have hX : ∀ k : ℤ, G.X ((G.next ^ (k + 1)) i) = G.O ((G.next ^ k) i) := fun k => by
    rw [X_zpow, add_sub_cancel_right]
  have hpos : ∀ {x : ℝ}, 0 ≤ x → 0 < 1 + (1 - s) * x := fun hx => by
    have := mul_nonneg (sub_nonneg.2 hs.2) hx
    linarith
  have h₀ : ∀ k k' : ℤ, (G.next ^ k) i = (G.next ^ (k' + 1)) i →
      G.O ((G.next ^ k) i) ≠ G.O ((G.next ^ k') i) := fun k k' h h' => by
    rw [← hX k', ← h] at h'
    exact G.O_ne_X _ h'
  obtain ⟨ht0, ht1⟩ := ht
  obtain ⟨ht0', ht1'⟩ := ht'
  have x₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) e
  have y₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) e
  have z₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) e
  interval_cases d <;> interval_cases d' <;>
    simp [add_assoc, e₀, e₁, e₂, e₃, e₄, f₀, f₁, f₂, f₃, f₄,
      AffineMap.lineMap_apply_module] at x₀ y₀ z₀ ⊢
  -- an upper edge from an apex, against the others
  · obtain rfl : t = t' := by linarith
    refine ⟨hq (ha (mul_left_cancel₀ (hpos (sub_nonneg.2 ht1.le)).ne' ?_)), rfl⟩
    linear_combination x₀
  · linarith
  · linarith
  · have h : (G.next ^ q) i = (G.next ^ (q' + 1)) i := by
      refine ha (mul_left_cancel₀ (hpos ht0').ne' ?_)
      obtain rfl : t' = 1 - t := by linarith
      linear_combination x₀
    have hbeq : (1 - t') * (b (G.O ((G.next ^ q) i)) - b (G.O ((G.next ^ q') i))) = 0 := by
      obtain rfl : t' = 1 - t := by linarith
      have hX' : G.X ((G.next ^ q) i) = G.O ((G.next ^ q') i) := by rw [h, hX]
      rw [hX', ← h] at y₀
      linear_combination y₀
    exact absurd (hb (sub_eq_zero.1 ((mul_eq_zero.1 hbeq).resolve_left (by linarith)))) (h₀ _ _ h)
  -- a lower edge from a square, against the others
  · linarith
  · obtain rfl : t = t' := by linarith
    refine ⟨hq (G.O.injective (hb (mul_left_cancel₀ (hpos ht0).ne' ?_))), rfl⟩
    linear_combination y₀
  · obtain rfl : t = 1 - t' := by linarith
    have h : q = q' := hq (G.O.injective (hb (mul_left_cancel₀
      (hpos (sub_nonneg.2 ht1'.le)).ne' (by linear_combination y₀))))
    subst h
    have : t' * (a ((G.next ^ q) i) - a ((G.next ^ (q + 1)) i)) = 0 := by linear_combination x₀
    exact absurd (ha (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))))
      (zpow_add_one_ne G q i).symm
  · obtain rfl : t = 0 := by linarith
    obtain rfl : t' = 0 := by linarith
    simp at x₀ y₀
    exact absurd (hb y₀) (h₀ _ _ (ha x₀))
  -- a lower edge from an apex, against the others
  · linarith
  · obtain rfl : t' = 1 - t := by linarith
    have h : q = q' := hq (G.O.injective (hb (mul_left_cancel₀
      (hpos (sub_nonneg.2 ht1.le)).ne' (by linear_combination y₀))))
    subst h
    have : t * (a ((G.next ^ q) i) - a ((G.next ^ (q + 1)) i)) = 0 := by linear_combination -x₀
    exact absurd (ha (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by linarith))))
      (zpow_add_one_ne G q i).symm
  · obtain rfl : t = t' := by linarith
    refine ⟨hq (G.O.injective (hb (mul_left_cancel₀ (hpos (sub_nonneg.2 ht1.le)).ne' ?_))), rfl⟩
    linear_combination y₀
  · linarith
  -- an upper edge from a square, against the others
  · have h : (G.next ^ q') i = (G.next ^ (q + 1)) i := by
      refine ha (mul_left_cancel₀ (hpos ht0).ne' ?_)
      obtain rfl : t = 1 - t' := by linarith
      linear_combination -x₀
    have hbeq : (1 - t) * (b (G.O ((G.next ^ q') i)) - b (G.O ((G.next ^ q) i))) = 0 := by
      obtain rfl : t = 1 - t' := by linarith
      have hX' : G.X ((G.next ^ q') i) = G.O ((G.next ^ q) i) := by rw [h, hX]
      rw [hX', ← h] at y₀
      linear_combination -y₀
    exact absurd (hb (sub_eq_zero.1 ((mul_eq_zero.1 hbeq).resolve_left (by linarith)))) (h₀ _ _ h)
  · obtain rfl : t = 0 := by linarith
    obtain rfl : t' = 0 := by linarith
    simp at x₀ y₀
    exact absurd (hb y₀).symm (h₀ _ _ (ha x₀).symm)
  · linarith
  · obtain rfl : t = t' := by linarith
    refine ⟨hq₁ (ha (mul_left_cancel₀ (hpos ht0).ne' ?_)), rfl⟩
    linear_combination x₀

/-- **A join polygon has the class of the bent polygon** at the middles of the squares. -/
theorem nearIso_joinSeq_iff_bendSeq {a b : Fin n → ℝ} (ha : StrictMono a) (hb : StrictMono b)
    {m m' : ℕ} (hm : (m : ℤ) + 1 = 2 * Function.minimalPeriod G.next i)
    (hm' : (m' : ℤ) + 1 = 4 * Function.minimalPeriod G.next i)
    {L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) 1} :
    Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop
        fun r : Fin (m + 1) => joinSeq G i a b ((r : ℕ) : ℤ)) L ↔
      Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r : Fin (m' + 1) =>
        bendSeq G i squareMiddle squareMiddle 1 ((r : ℕ) : ℤ)) L := by
  have hW : Function.Periodic (joinSeq G i a b) ((m : ℤ) + 1) := hm ▸ periodic_joinSeq G i a b
  have hW' : Function.Periodic (bendSeq G i a b 0) ((m' : ℤ) + 1) :=
    hm' ▸ periodic_bendSeq G i a b 0
  have hcases : ∀ r : ℤ, ∃ q, r = 2 * q ∨ r = 2 * q + 1 := fun r => ⟨r / 2, by omega⟩
  have hj : ∀ q, joinSeq G i a b (2 * q) = !₂[2 * a ((G.next ^ q) i), 0, 1] ∧
      joinSeq G i a b (2 * q + 1) = !₂[0, 2 * b (G.O ((G.next ^ q) i)), -1] := fun q => by
    constructor <;> unfold joinSeq
    · rw [if_pos (by omega), show 2 * q / 2 = q by omega]
    · rw [if_neg (by omega), show (2 * q + 1) / 2 = q by omega]
  rw [← Knot.polygonLoop_subdivide (show m' + 1 = 2 * (m + 1) by omega) hW hW'
    (fun r => ?_) (fun r => ?_)]
  · set c : ℝ → Fin n → ℝ := fun s => (1 - s) • a + s • squareMiddle
    set d : ℝ → Fin n → ℝ := fun s => (1 - s) • b + s • squareMiddle
    have hstd : StrictMono (squareMiddle (n := n)) := fun x y h => by
      have : ((x : ℕ) : ℝ) < (y : ℕ) := by exact_mod_cast h
      simpa [squareMiddle]
    have hinj : ∀ f : Fin n → ℝ, StrictMono f → ∀ s ∈ Icc (0 : ℝ) 1,
        Function.Injective ((1 - s) • f + s • squareMiddle) := by
      intro f hf s hs
      refine StrictMono.injective fun x y h => ?_
      have h₁ := hf h
      have h₂ := hstd h
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases hs.2.eq_or_lt with rfl | hs'
      · linarith
      · linarith [mul_lt_mul_of_pos_left h₁ (sub_pos.2 hs'), mul_le_mul_of_nonneg_left h₂.le hs.1]
    have h := Knot.nearIso_polygonLoop_of_continuousOn
      (v := fun s (r : Fin (m' + 1)) => bendSeq G i (c s) (d s) s ((r : ℕ) : ℤ))
      (continuousOn_pi.2 fun r => by
        apply Continuous.continuousOn
        simp only [bendSeq, c, d, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> fun_prop)
      (fun s hs => injOn_bendSeq G i (hinj a ha s hs) (hinj b hb s hs) hs hm') (L := L)
    simpa [c, d] using h
  · obtain ⟨q, rfl | rfl⟩ := hcases r
    · rw [(hj q).1, show 2 * (2 * q) = 4 * q by ring, (bendSeq_eq G i a b 0 q).1]
      simp
    · rw [(hj q).2, show 2 * (2 * q + 1) = 4 * q + 2 by ring, (bendSeq_eq G i a b 0 q).2.2.1]
      simp
  · obtain ⟨q, rfl | rfl⟩ := hcases r
    · rw [(hj q).1, (hj q).2, show 2 * (2 * q) + 1 = 4 * q + 1 by ring,
        (bendSeq_eq G i a b 0 q).2.1]
      ext j
      fin_cases j <;> simp
    · rw [(hj q).2, show 2 * q + 1 + 1 = 2 * (q + 1) by ring, (hj (q + 1)).1,
        show 2 * (2 * q + 1) + 1 = 4 * q + 3 by ring, (bendSeq_eq G i a b 0 q).2.2.2.1]
      ext j
      fin_cases j <;> simp

end Diagram

end Grid
