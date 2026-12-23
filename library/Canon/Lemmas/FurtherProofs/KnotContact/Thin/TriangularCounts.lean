/-
Triangular counts for thin knots from the totals of the blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OtherLongChords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Totals
import Mathlib.Tactic.LinearCombination

/-!
# Triangular counts

The number of discs over a whole block from one long chord to another one does not depend on the
strand where both begin.  With other long chords inside the blocks, the same holds for each step.

## Main results

* `KnotContact.Thin.StepCounts.IsUnital.exists_isTriangular`
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n : ℕ}

/-- Numbers that vanish at the ends of the blocks and make the steps of each block independent of
the strand, if the totals of the blocks are. -/
private theorem exists_change {ι : Type*} (i₀ : ι) {q : ℕ} (hq : q ≠ 0) {x y : ℕ → ℤ}
    (hx : ∀ t, x t * x t = 1) (hy : ∀ t, y t * y t = 1) {T : ℕ → ℕ → ℤ} (h0 : ∀ j, T j 0 = 1)
    (hT : ∀ j k, T j (k + 1) = -(x (j * q + k) * y (j * q + k) * T j k)) {f : ℕ → ι → Bool → ℤ}
    (hf : ∀ j i, ∑ k ∈ Finset.range q, ∑ u : Bool, T j (k + u.toNat) * f (j * q + k) i u =
      ∑ k ∈ Finset.range q, ∑ u : Bool, T j (k + u.toNat) * f (j * q + k) i₀ u) :
    ∃ w : ℕ → ι → ℤ, (∀ t, q ∣ t → w t = 0) ∧ ∀ t i,
      y t * (f t i false - w t i) - x t * (f t i true + w (t + 1) i) =
        y t * f t i₀ false - x t * f t i₀ true := by
  let P (j k : ℕ) (i : ι) : ℤ :=
    ∑ k' ∈ Finset.range k, ∑ u : Bool, T j (k' + u.toNat) * f (j * q + k') i u
  let w (t : ℕ) (i : ι) : ℤ := -(T (t / q) (t % q) * (P (t / q) (t % q) i - P (t / q) (t % q) i₀))
  have hTT (j k : ℕ) : T j k * T j k = 1 := by
    induction k with
    | zero => rw [h0, one_mul]
    | succ k ih =>
      rw [hT]
      linear_combination (y (j * q + k) * y (j * q + k) * (T j k * T j k)) * hx (j * q + k) +
        (T j k * T j k) * hy (j * q + k) + ih
  have hw0 (t : ℕ) (ht : q ∣ t) : w t = 0 := by
    ext i
    simp [w, P, Nat.mod_eq_zero_of_dvd ht]
  have hw (j k : ℕ) (hk : k ≤ q) (i : ι) : w (j * q + k) i = -(T j k * (P j k i - P j k i₀)) := by
    rcases hk.lt_or_eq with hk | rfl
    · have h1 : (j * q + k) / q = j := by
        rw [add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hq), Nat.div_eq_of_lt hk,
          zero_add]
      have h2 : (j * q + k) % q = k := by
        rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hk]
      simp only [w, h1, h2]
    · rw [hw0 _ ⟨j + 1, by ring⟩]
      simp only [P, hf j i, sub_self, mul_zero, neg_zero, Pi.zero_apply]
  refine ⟨w, hw0, fun t i => ?_⟩
  obtain ⟨j, k, hk, rfl⟩ : ∃ j k, k < q ∧ t = j * q + k :=
    ⟨t / q, t % q, Nat.mod_lt _ (Nat.pos_of_ne_zero hq), (Nat.div_add_mod' t q).symm⟩
  have h3 (i : ι) : P j (k + 1) i = P j k i + (T j (k + 1) * f (j * q + k) i true +
      T j k * f (j * q + k) i false) := by
    simp [P, Finset.sum_range_succ]
  rw [add_assoc, hw j k hk.le, hw j (k + 1) hk, h3, h3, hT]
  have h4 := hTT j k
  have h5 := hx (j * q + k)
  have h6 := hy (j * q + k)
  generalize x (j * q + k) = x, y (j * q + k) = y, T j k = T, P j k i = p, P j k i₀ = p₀,
    f (j * q + k) i false = a, f (j * q + k) i₀ false = a₀, f (j * q + k) i true = b,
    f (j * q + k) i₀ true = b₀ at h4 h5 h6 ⊢
  linear_combination (-(y * T * (p - p₀)) - y * (a - a₀) * T * T +
    x * (b - b₀) * y * y * T * T) * h5 + (x * (b - b₀) * T * T) * h6 +
      (-(y * (a - a₀)) + x * (b - b₀)) * h4

namespace StepCounts

private theorem strip_eq {D : StepCounts n} {k : ℕ} {g : Fin (n - 1) × Bool} {p : OffDiag (Fin n)} {x y : ℤ}
    (h : D.short k g p = x • FreeAlgebra.ι ℤ (p, false) + y • FreeAlgebra.ι ℤ (p, true)) :
    D.strip k g p false = x ∧ D.strip k g p true = y := by
  simp [strip, h]

/-- If the totals of all blocks do not depend on the strand, other long chords inside the blocks
make each step independent of it. -/
private theorem IsUnital.exists_shift {D : StepCounts n} {N : ℤ} (hD : D.IsUnital N) {q : ℕ}
    (hq : q ≠ 0) (hF : ∀ k g i j, D.finishTotal q k g i = D.finishTotal q k g j ∧
      D.startTotal q k g i = D.startTotal q k g j) :
    ∃ w w', (∀ k, q ∣ k → w k = 0) ∧ (∀ k, q ∣ k → w' k = 0) ∧ (D.shift w w').IsTriangular N := by
  have hx (k g p) (hp : p = outward g ∨ p = inward g) (u) :
      D.strip k g p u * D.strip k g p u = 1 := by
    obtain ⟨x, y, h⟩ := hD.letter k g p hp
    obtain ⟨h1, h2⟩ := strip_eq h
    cases u
    · rw [h1, Int.units_coe_mul_self]
    · rw [h2, Int.units_coe_mul_self]
  have h1 (g : Fin (n - 1) × Bool) := exists_change (outer g) hq
    (fun t => hx t g _ (.inl rfl) false) (fun t => hx t g _ (.inl rfl) true)
    (T := fun j => D.multiple q j g (outward g)) (fun _ => rfl) (fun _ _ => rfl)
    (f := fun t i u => ∑ v, D.finish t g i u v) fun j i => by
      simpa only [finishTotal, Finset.mul_sum] using (hF j g i (outer g)).1
  have h2 (g : Fin (n - 1) × Bool) := exists_change (outer g) hq
    (fun t => hx t g _ (.inr rfl) false) (fun t => hx t g _ (.inr rfl) true)
    (T := fun j => D.multiple q j g (inward g)) (fun _ => rfl) (fun _ _ => rfl)
    (f := fun t i v => ∑ u, D.start t g i u v) fun j i => by
      have h (i : Fin n) : ∑ k ∈ Finset.range q, ∑ v : Bool,
          D.multiple q j g (inward g) (k + v.toNat) * ∑ u, D.start (j * q + k) g i u v =
            D.startTotal q j g i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Fintype.sum_bool]
        ring
      rw [h, h, (hF j g i (outer g)).2]
  choose w hw0 hw using h1
  choose w' hw0' hw' using h2
  refine ⟨fun t g => w g t, fun t g => w' g t, fun t ht => funext fun g => hw0 g t ht,
    fun t ht => funext fun g => hw0' g t ht, ⟨hD.short, fun k g => ?_, fun k g => ?_, hD.turn_α,
      hD.turn_β, hD.turn_δ, hD.turn_γ⟩⟩
  · obtain ⟨x, y, h⟩ := hD.letter k g _ (.inl rfl)
    obtain ⟨h3, h4⟩ := strip_eq h
    refine ⟨x, y, h, _, fun j => (Eq.trans ?_ (hw g k j))⟩
    rw [h3, h4]
    simp [shift]
    ring
  · obtain ⟨x, y, h⟩ := hD.letter k g _ (.inr rfl)
    obtain ⟨h3, h4⟩ := strip_eq h
    refine ⟨x, y, h, _, fun j => (Eq.trans ?_ (hw' g k j))⟩
    rw [h3, h4]
    simp [shift]
    ring

/-- The counts without those of the long chords outside of the blocks in `B`. -/
private def restrict (D : StepCounts n) (q : ℕ) (B : Set ℕ) : StepCounts n where
  short := D.short
  finish := {k | k / q ∈ B}.indicator D.finish
  start := {k | k / q ∈ B}.indicator D.start
  turn := D.turn

private theorem restrict_of_mem (D : StepCounts n) {q : ℕ} {B : Set ℕ} {k : ℕ} (h : k / q ∈ B) :
    (D.restrict q B).finish k = D.finish k ∧ (D.restrict q B).start k = D.start k :=
  ⟨Set.indicator_of_mem (s := {k | k / q ∈ B}) h _, Set.indicator_of_mem (s := {k | k / q ∈ B}) h _⟩

private theorem restrict_of_notMem (D : StepCounts n) {q : ℕ} {B : Set ℕ} {k : ℕ}
    (h : k / q ∉ B) : (D.restrict q B).finish k = 0 ∧ (D.restrict q B).start k = 0 :=
  ⟨Set.indicator_of_notMem (s := {k | k / q ∈ B}) h _,
    Set.indicator_of_notMem (s := {k | k / q ∈ B}) h _⟩

private theorem totals_restrict {D : StepCounts n} {q : ℕ} (hq : q ≠ 0) {B : Set ℕ}
    (hB : ∀ k ∈ B, ∀ g i j, D.finishTotal q k g i = D.finishTotal q k g j ∧
      D.startTotal q k g i = D.startTotal q k g j) (k : ℕ) (g : Fin (n - 1) × Bool) (i j : Fin n) :
    (D.restrict q B).finishTotal q k g i = (D.restrict q B).finishTotal q k g j ∧
      (D.restrict q B).startTotal q k g i = (D.restrict q B).startTotal q k g j := by
  have h1 {r : ℕ} (hr : r ∈ Finset.range q) : (k * q + r) / q = k := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hq),
      Nat.div_eq_of_lt (Finset.mem_range.1 hr), zero_add]
  have h2 (p) : (D.restrict q B).multiple q k g p = D.multiple q k g p := by
    ext r
    induction r with
    | zero => rfl
    | succ r ih => rw [multiple, multiple, ih]; rfl
  by_cases hk : k ∈ B
  · have h3 (i : Fin n) : (D.restrict q B).finishTotal q k g i = D.finishTotal q k g i :=
      Finset.sum_congr rfl fun r hr => by rw [h2, (D.restrict_of_mem (by rwa [h1 hr])).1]
    have h4 (i : Fin n) : (D.restrict q B).startTotal q k g i = D.startTotal q k g i :=
      Finset.sum_congr rfl fun r hr => by rw [h2, (D.restrict_of_mem (by rwa [h1 hr])).2]
    rw [h3, h3, h4, h4]
    exact hB k hk g i j
  · have h3 (i : Fin n) : (D.restrict q B).finishTotal q k g i = 0 :=
      Finset.sum_eq_zero fun r hr => by
        simp [(D.restrict_of_notMem (k := k * q + r) (by rwa [h1 hr])).1]
    have h4 (i : Fin n) : (D.restrict q B).startTotal q k g i = 0 :=
      Finset.sum_eq_zero fun r hr => by
        simp [(D.restrict_of_notMem (k := k * q + r) (by rwa [h1 hr])).2]
    exact ⟨(h3 i).trans (h3 j).symm, (h4 i).trans (h4 j).symm⟩

end StepCounts

/-- A thin knot knows the counts of the steps with letters and of the half turns alone. -/
theorem IsThin.congr {D D' : StepCounts n} {m q : ℕ} {β : Blocks n} {R : Type*} [CommRing R]
    {U μ l : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsThin D q β U μ l d X Y ξ η) (ht : D'.turn = D.turn)
    (hD : ∀ k g, β.getD (k / q) none = some g → D'.short k g = D.short k g ∧
      D'.finish k g = D.finish k g ∧ D'.start k g = D.start k g) :
    IsThin D' q β U μ l d X Y ξ η := by
  have h1 (s : ZMod (2 * m)) (M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
      D'.long q β l s M N = D.long q β l s M N := by
    have h2 {f f' : Fin (n - 1) × Bool → FreeAlgebra R (SlicedChord n m)} (s : ZMod (2 * m))
        (hf : ∀ g, β.letter q s = some g → f' g = f g) :
        (β.letter q s).elim 0 f' = (β.letter q s).elim 0 f := by
      rcases h3 : β.letter q s with _ | g
      · rfl
      · exact hf g h3
    ext i j
    simp only [StepCounts.long]
    rw [h2 (opposite s) fun g hg => ?_, h2 s fun g hg => ?_]
    · rw [(hD _ g hg).2.2]
    · rw [(hD _ g hg).2.1]
  exact
    { h with
      b := fun s p g hs => by rw [h.b s p g hs, (hD _ g hs).1]
      e := fun s i j => by rw [h.e, h1]
      flat_X := fun s => by rw [h1, h.flat_X]
      flat_Y := fun s => by rw [h1, h.flat_Y]
      turn_X := by rw [h.turn_X, StepCounts.halfTurn, StepCounts.halfTurn, ht]
      turn_Y := by rw [h.turn_Y, StepCounts.halfTurn, StepCounts.halfTurn, ht] }

/-- **Triangular data.**  If the totals of the blocks in `B` do not depend on the resting strand,
other long chords inside these blocks make each step independent of it. -/
theorem StepCounts.IsUnital.exists_isTriangular {D : StepCounts n} {N : ℤ} (hD : D.IsUnital N)
    {q : ℕ} (hq : 2 ≤ q) {B : Set ℕ} (h0 : 0 ∉ B)
    (hB : ∀ k ∈ B, ∀ g i j, D.finishTotal q k g i = D.finishTotal q k g j ∧
      D.startTotal q k g i = D.startTotal q k g j) :
    ∃ D' : StepCounts n, D'.IsTriangular N ∧ ∀ {m : ℕ} {β : Blocks n}
      (_ : ∀ k, β.getD k none ≠ none → k ∈ B) (_ : m = β.length * q) {R : Type*} [CommRing R]
      {U μ l : Rˣ} {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
      {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
      (_ : IsThin D q β U μ l d X Y ξ η), ∃ d' X' Y', IsThin D' q β U μ l d' X' Y' ξ η ∧
        ChainEquiv SlicedChord.degree d SlicedChord.degree d' := by
  have h1 : (D.restrict q B).IsUnital N :=
    ⟨hD.short, hD.letter, hD.turn_α, hD.turn_β, hD.turn_δ, hD.turn_γ⟩
  obtain ⟨w, w', hw, hw', h2⟩ := h1.exists_shift (by omega) (totals_restrict (by omega) hB)
  refine ⟨_, h2, fun {m β} hβ hm {R _ U μ l d X Y ξ η} h => ?_⟩
  rcases eq_or_ne β [] with rfl | h3
  · exact ⟨d, X, Y, h.congr (D' := (D.restrict q B).shift w w') rfl fun k g hg => by simp at hg,
      ChainEquiv.refl _ _⟩
  · refine IsThin.exists_shift hq h3 hm (not_not.1 fun h4 => h0 (hβ 0 h4)) hw hw'
      (h.congr (D' := D.restrict q B) rfl fun k g hg => ?_)
    have h4 := D.restrict_of_mem (hβ (k / q) (by rw [hg]; exact Option.some_ne_none g))
    exact ⟨rfl, congrFun h4.1 g, congrFun h4.2 g⟩

end KnotContact.Thin
