/-
The number of half turns of a thin knot is odd.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Slots
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Totals
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.UnknotTests

/-!
# The half turns of a trivial thin knot

The half turns without corners of a thin knot are counted by one integer.  If it is even, then small
maps of the cords to a ring with `2 = 0` are augmentations: once round the knot the numbers of half
turns with one letter do not change, and each pair of strands comes in both orders, so these numbers
are even, too.  But a trivial knot has at most one augmentation.

## Main results

* `KnotContact.Thin.IsThin.odd`: the integer is odd if the knot is trivial.
-/

noncomputable section

namespace KnotContact.Thin

open Braid NgDGA Windows

variable {n m q : ℕ} {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]

/-- All cords go to `e`, the other chords to `0`. -/
private def smallMap (e : S) : FreeAlgebra R (SlicedChord n m) →ₐ[R] S :=
  FreeAlgebra.lift R fun
    | .a _ _ => e
    | _ => 0

private theorem smallMap_eq_zero (e : S) {k : ℕ} (hk : k ≠ 0)
    {x : FreeAlgebra R (SlicedChord n m)} (hx : x ∈ homog R SlicedChord.degree k) :
    smallMap e x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨y, hy, hy'⟩ : ∃ y ∈ w, SlicedChord.degree y ≠ 0 := by
      by_contra! hc
      exact hk (hw.symm.trans (List.sum_eq_zero (by simpa using hc)))
    rw [map_list_prod, List.map_map]
    refine List.prod_eq_zero (List.mem_map.2 ⟨y, hy, ?_⟩)
    cases y <;> first | exact absurd rfl hy' | simp [smallMap]
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul r a _ ha => rw [map_smul, ha, smul_zero]

private theorem mul_smallMap {e : S} (he : e * e = 0) (x : FreeAlgebra R (SlicedChord n m)) :
    e * smallMap e x = e * smallMap 0 x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => simp
  | grade1 y => cases y <;> simp [smallMap, he]
  | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_right_comm, hb]; ring
  | add a b ha hb => rw [map_add, map_add, mul_add, mul_add, ha, hb]

variable {D : StepCounts n} {N : ℤ} {β : Blocks n} {U μ l : Rˣ}
  {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
  {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}

private theorem algebraMap_firstScale (hl : algebraMap R S l = 1) (i : Fin n) :
    algebraMap R S (firstScale l i) = 1 := by
  unfold firstScale
  split_ifs
  exacts [hl, map_one _]

private theorem algebraMap_firstScale_inv (hl : algebraMap R S l = 1) (i : Fin n) :
    algebraMap R S ((firstScale l i)⁻¹ : Rˣ) = 1 := by
  have h : algebraMap R S ((firstScale l i)⁻¹ : Rˣ) * algebraMap R S (firstScale l i) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rwa [algebraMap_firstScale hl, mul_one] at h

private theorem smallMap_b (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hl : algebraMap R S l = 1) (h2 : (2 : S) = 0) {e : S} (he : e * e = 0) (s : ZMod (2 * m))
    (p : OffDiag (Fin n)) : smallMap e (d (.b s p)) = 0 := by
  rcases hg : β.letter q s with _ | g
  · rw [h.b_rest s p hg]
    split_ifs
    · simp [smallMap, algebraMap_firstScale hl, algebraMap_firstScale_inv hl, Algebra.smul_def]
    · simp [smallMap]
  · rw [h.b s p g hg]
    have h1 (x) : smallMap e (FreeAlgebra.lift ℤ (FreeAlgebra.ι R ∘ β.short q s) x) =
        FreeAlgebra.lift ℤ (fun _ => e) x := by
      induction x using FreeAlgebra.induction with
      | grade0 r => simp
      | grade1 y => rcases y with ⟨p, _ | _⟩ <;> simp [smallMap, Blocks.short]
      | mul a b ha hb => simp only [map_mul, ha, hb]
      | add a b ha hb => simp only [map_add, ha, hb]
    obtain ⟨rank, hr⟩ := hD.short s.val g
    obtain ⟨x, y, hxy⟩ := hr p
    have h3 {z : FreeAlgebra ℤ (OffDiag (Fin n) × Bool)} (hz : z ∈ Submodule.span ℤ
        {z | ∃ w : List (OffDiag (Fin n) × Bool), 2 ≤ w.length ∧ (∀ a ∈ w, rank a.1 < rank p) ∧
          z = (w.map (FreeAlgebra.ι ℤ)).prod}) : FreeAlgebra.lift ℤ (fun _ => e) z = 0 := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨w, hw, -, rfl⟩ := hz
        obtain ⟨a, b, w, rfl⟩ : ∃ a b w', w = a :: b :: w' := by
          rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩ <;> simp at hw ⊢
        simp [← mul_assoc, he]
      | zero => exact map_zero _
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul r a _ ha => rw [map_smul, ha, smul_zero]
    have h4 (x : ℤˣ) : (x : ℤ) • e = e := by
      rcases Int.units_eq_one_or x with rfl | rfl
      · simp
      · simp only [Units.val_neg, Units.val_one, neg_smul, one_smul]
        linear_combination -e * h2
    rw [h1, sub_eq_zero.1 ((map_sub _ _ _).symm.trans (h3 hxy))]
    simp only [map_add, map_zsmul, FreeAlgebra.lift_ι_apply, h4]
    linear_combination e * h2

private theorem smallMap_signedDer (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hl : algebraMap R S l = 1) (h2 : (2 : S) = 0) {e : S} (he : e * e = 0) {s : ZMod (2 * m)}
    {k : ℕ} {x : FreeAlgebra R (SlicedChord n m)} (hx : x ∈ arc R s k) :
    smallMap e (signedDer SlicedChord.degree d x) = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [signedDer_ι, h.isSemifree.eq_zero _ rfl, map_zero]
    · rw [signedDer_ι, smallMap_b hD h hl h2 he]
  | algebraMap r => rw [signedDer_algebraMap, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [signedDer_mul, map_add, map_mul, map_mul, hx, hy, mul_zero, zero_mul,
      add_zero]

private theorem smallMap_long (hl : algebraMap R S l = 1) {e : S} (s : ZMod (2 * m))
    {M M' : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hM : ∀ i j, e * smallMap e (M i j) = 0) (hM' : ∀ i j, e * smallMap e (M' i j) = 0)
    (i j : Fin n) : smallMap e (D.long q β l s M M' i j) = smallMap e (M i j) -
      smallMap e (M' (β.renumber q (opposite s) i) (β.renumber q s j)) := by
  let c : Bool → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))
    | false => M
    | true => fun i j => (((if opposite s = 1 then firstScale l i else 1) *
        (if s = 1 then firstScale l j else 1)⁻¹ : Rˣ) : R) •
      M' (β.renumber q (opposite s) i) (β.renumber q s j)
  have hc : D.long q β l s M M' i j = c false i j - c true i j +
      ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then ∑ u, ∑ v,
        (D.finish (opposite s).val g j u v : R) •
          (FreeAlgebra.ι R (β.short q (opposite s) (outward g, u)) * c v (inner g) j) else 0) +
      ((β.letter q s).elim 0 fun g => if j = outer g then ∑ u, ∑ v,
        (D.start s.val g i u v : R) •
          (c u i (inner g) * FreeAlgebra.ι R (β.short q s (inward g, v))) else 0) := rfl
  have h1 (r : ZMod (2 * m)) (p v) :
      smallMap e (FreeAlgebra.ι R (β.short q r (p, v))) = e := by
    cases v <;> simp [smallMap, Blocks.short]
  have h2 (i j : Fin n) : smallMap e (c true i j) =
      smallMap e (M' (β.renumber q (opposite s) i) (β.renumber q s j)) := by
    simp only [c, Algebra.smul_def]
    split_ifs <;> simp [algebraMap_firstScale hl, algebraMap_firstScale_inv hl]
  have h3 (v i j) : e * smallMap e (c v i j) = 0 := by
    cases v
    · exact hM i j
    · rw [h2, hM']
  have h4 : smallMap e ((β.letter q (opposite s)).elim 0 fun g => if i = outer g then ∑ u, ∑ v,
      (D.finish (opposite s).val g j u v : R) •
        (FreeAlgebra.ι R (β.short q (opposite s) (outward g, u)) * c v (inner g) j) else 0) =
      0 := by
    rcases β.letter q (opposite s) with _ | g
    · exact map_zero _
    · simp only [Option.elim_some]
      split_ifs
      · simp [h1, h3]
      · exact map_zero _
  have h5 : smallMap e ((β.letter q s).elim 0 fun g => if j = outer g then ∑ u, ∑ v,
      (D.start s.val g i u v : R) •
        (c u i (inner g) * FreeAlgebra.ι R (β.short q s (inward g, v))) else 0) = 0 := by
    rcases β.letter q s with _ | g
    · exact map_zero _
    · simp only [Option.elim_some]
      split_ifs
      · simp [h1, h3, mul_comm _ e]
      · exact map_zero _
  rw [hc, map_add, map_add, map_sub, h2, h4, h5, add_zero, add_zero]

/-- Values that move on with the half circle return after one turn, with the numbers of the strands
changed by the braid. -/
private theorem eq_slot {A : Type*} (hm : m = β.length * q) (hm0 : 0 < m)
    {H : ZMod (2 * m) → Fin n → Fin n → A}
    (hH : ∀ s i j, H s i j = H (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j))
    {s₀ : ZMod (2 * m)} (hs₀ : s₀ = 0 ∨ s₀ = m) (i j : Fin n) :
    H s₀ i j = H s₀ (β.slot β.length i) (β.slot β.length j) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hlast : m / q = β.length := by rw [hm, Nat.mul_div_cancel _ hq]
  have h1 (i j) (k : ℕ) (hk : k ≤ m) : H 0 i j = H k i (β.slot (k / q) j) := by
    induction k with
    | zero => simp [Blocks.slot, List.reduceOption]
    | succ k ih =>
      have h2 : opposite (k : ZMod (2 * m)) = ((k + m : ℕ) : ZMod (2 * m)) := by simp [opposite]
      rw [ih (by omega), hH, β.renumber_slot (by omega), h2,
        β.renumber_of_length_le (by omega) (by omega), Equiv.Perm.one_apply, Nat.cast_succ]
  have h2 (i j) (k : ℕ) (hk : k ≤ m) : H m i j = H (m + k : ℕ) (β.slot (k / q) i) j := by
    induction k with
    | zero => simp [Blocks.slot, List.reduceOption]
    | succ k ih =>
      have h3 : opposite ((m + k : ℕ) : ZMod (2 * m)) = (k : ZMod (2 * m)) := by
        have := ZMod.natCast_self (2 * m)
        push_cast [opposite] at this ⊢
        linear_combination this
      rw [ih (by omega), hH, h3, β.renumber_slot (by omega),
        β.renumber_of_length_le (by omega) (by omega), Equiv.Perm.one_apply, ← Nat.cast_succ]
      rfl
  have h3 := h1 (k := m) (hk := le_rfl)
  have h4 := h2 (k := m) (hk := le_rfl)
  rw [hlast] at h3 h4
  rw [← two_mul, ZMod.natCast_self] at h4
  rcases hs₀ with rfl | rfl
  · rw [h3, h4]
  · rw [h4, h3]

/-- A cycle changes the order of each pair at some time. -/
private theorem exists_pow_lt {π : Equiv.Perm (Fin n)} (hπ : ∀ i j, π.SameCycle i j) {i j : Fin n}
    (hij : i ≠ j) : ∃ k : ℕ, (π ^ k) j < (π ^ k) i := by
  by_contra! h
  have h1 (i : Fin n) : ∑ k ∈ Finset.range (orderOf π), ((π ^ k) (π i)).val =
      ∑ k ∈ Finset.range (orderOf π), ((π ^ k) i).val := by
    have h2 := (Finset.sum_range_succ (fun k => ((π ^ k) i).val) (orderOf π)).symm.trans
      (Finset.sum_range_succ' _ _)
    rw [pow_orderOf_eq_one, pow_zero] at h2
    exact (add_right_cancel h2).symm
  have h3 (t : ℕ) : ∑ k ∈ Finset.range (orderOf π), ((π ^ k) ((π ^ t) i)).val =
      ∑ k ∈ Finset.range (orderOf π), ((π ^ k) i).val := by
    induction t with
    | zero => rfl
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
  obtain ⟨t, -, rfl⟩ := (hπ i j).exists_pow_eq'
  refine (h3 t).not_gt (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 (orderOf_pos π)⟩
    fun k _ => ?_)
  exact (h k).lt_of_ne fun h' => hij ((π ^ k).injective h')

/-- Numbers above and below the diagonal that a cycle keeps are even. -/
private theorem entries_eq_zero (h2 : (2 : S) = 0) {π : Equiv.Perm (Fin n)}
    (hπ : ∀ i j, π.SameCycle i j) {α β : Fin n → Fin n → ℤ} (hα : ∀ i j, j < i → α i j = 0)
    (hβ : ∀ i j, i < j → β i j = 0) {u v : S} (hu : u ≠ 0) (huv : u ≠ v)
    (h : ∀ i j, i ≠ j → α i j * u + β i j * v = α (π i) (π j) * u + β (π i) (π j) * v)
    {i j : Fin n} (hij : i ≠ j) : α i j * u + β i j * v = 0 := by
  have h1 (k : ℕ) : α i j * u + β i j * v =
      α ((π ^ k) i) ((π ^ k) j) * u + β ((π ^ k) i) ((π ^ k) j) * v := by
    induction k with
    | zero => rfl
    | succ k ih => rw [ih, h _ _ ((π ^ k).injective.ne hij), pow_succ']; rfl
  have h3 (a : ℤ) : (a : S) = 0 ∨ (a : S) = 1 := by
    obtain ⟨b, rfl | rfl⟩ := a.even_or_odd'
    · left; push_cast; rw [h2, zero_mul]
    · right; push_cast; rw [h2, zero_mul, zero_add]
  have key {a b : ℤ} (hab : a * u = b * v) : a * u = 0 := by
    rcases h3 a with ha | ha
    · rw [ha, zero_mul]
    · rw [ha, one_mul] at hab
      rcases h3 b with hb | hb
      · rw [hb, zero_mul] at hab
        exact absurd hab hu
      · rw [hb, one_mul] at hab
        exact absurd hab huv
  rcases hij.lt_or_gt with hlt | hgt
  · obtain ⟨k, hk⟩ := exists_pow_lt hπ hij
    have h4 := h1 k
    rw [hβ _ _ hlt, hα _ _ hk] at h4
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at h4
    rw [hβ _ _ hlt, key h4]
    simp
  · obtain ⟨k, hk⟩ := exists_pow_lt hπ hij.symm
    have h4 := h1 k
    rw [hα _ _ hgt, hβ _ _ hk] at h4
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at h4
    rw [h1 k, hβ _ _ hk, key h4.symm]
    simp

/-- Half turns over either half of the circle vanish if their number is even. -/
private theorem smallMap_half (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hl : algebraMap R S l = 1) (h2 : (2 : S) = 0) (hN : (N : S) = 0) (hm : m = β.length * q)
    (hm0 : 0 < m) (hβ : ∀ i j, (β.slot β.length).SameCycle i j) {b : Bool} {u v : R}
    (hu : algebraMap R S u = 1)
    {Z ζ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    {o : ZMod (2 * m)} {k : ℕ} (hζ : ∀ s i j, ζ s i j ∈ arc R (s + o) k)
    (hflat : ∀ s, D.long q β l s (Z s) (Z (s + 1)) +
      (ζ s).map (signedDer SlicedChord.degree d) = 0)
    {s₀ : ZMod (2 * m)} (hs₀ : s₀ = 0 ∨ s₀ = m)
    (hZ : (Z s₀).map (collapse R) = D.halfTurn b u v) {e : S} (he : e * e = 0)
    (hv : e = 0 ∨ e ≠ algebraMap R S v * e) (s : ZMod (2 * m)) (i j : Fin n) :
    smallMap e (Z s i j) = 0 := by
  have step {e : S} (he : e * e = 0) (h₀ : ∀ s i j, e * smallMap e (Z s i j) = 0) (s i j) :
      smallMap e (Z s i j) =
        smallMap e (Z (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j)) := by
    have h1 := congrArg (smallMap e) (congrFun (congrFun (hflat s) i) j)
    rwa [Matrix.add_apply, map_add, Matrix.map_apply, smallMap_signedDer hD h hl h2 he (hζ s i j),
      add_zero, smallMap_long hl s (h₀ s) (h₀ (s + 1)), Matrix.zero_apply, map_zero,
      sub_eq_zero] at h1
  have back {e : S} (he : e * e = 0) (h₀ : ∀ s i j, e * smallMap e (Z s i j) = 0)
      (hs : ∀ i j, smallMap e (Z s₀ i j) = 0) (s i j) : smallMap e (Z s i j) = 0 := by
    have h1 (k : ℕ) : ∀ i j, smallMap e (Z (s₀ - k) i j) = 0 := by
      induction k with
      | zero => simpa using hs
      | succ k ih =>
        intro i j
        rw [step he h₀, show s₀ - ((k + 1 : ℕ) : ZMod (2 * m)) + 1 = s₀ - k by push_cast; ring, ih]
    have : NeZero (2 * m) := ⟨by omega⟩
    simpa using h1 (s₀ - s).val i j
  have hval (e : S) (i j : Fin n) : smallMap e (Z s₀ i j) = if i = j then 0 else
      (D.turn b).α i j * e + (D.turn b).β i j * (algebraMap R S v * e) := by
    have h1 : smallMap (n := n) (m := m) e =
        (FreeAlgebra.lift R fun _ => e).comp (collapse R) := by
      ext x
      cases x <;> simp [smallMap, collapse]
    have h3 := congrFun (congrFun hZ i) j
    rw [Matrix.map_apply] at h3
    rw [h1, AlgHom.comp_apply, h3]
    split_ifs with hij
    · subst hij
      simp [StepCounts.halfTurn, hD.turn_δ, hD.turn_γ, hN]
    · simp [StepCounts.halfTurn, weighted_ne _ _ _ hij, hu, Algebra.smul_def]
      ring
  have h0 := back (e := 0) (mul_zero 0) (fun _ _ _ => zero_mul _) fun i j => by simp [hval]
  have h1 (s i j) : e * smallMap e (Z s i j) = 0 := by rw [mul_smallMap he, h0, mul_zero]
  refine back he h1 (fun i j => ?_) s i j
  rw [hval]
  split_ifs with hij
  · rfl
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  refine entries_eq_zero h2 hβ (hD.turn_α b) (hD.turn_β b) he0 (hv.resolve_left he0)
    (fun i j hij => ?_) hij
  have h3 := eq_slot (β := β) hm hm0 (step he h1) hs₀ i j
  rwa [hval, hval, if_neg hij, if_neg ((β.slot β.length).injective.ne hij)] at h3

/-- If the number of half turns is even, a small map of the cords is an augmentation. -/
private theorem isAugmentation_smallMap (hD : D.IsUnital N) (h : IsThin D q β U μ l d X Y ξ η)
    (hl : algebraMap R S l = 1) (hU : algebraMap R S U = 1) (h2 : (2 : S) = 0) (hN : Even N)
    (hm : m = β.length * q) (hm0 : 0 < m) (hβ : ∀ i j, (β.slot β.length).SameCycle i j) {e : S}
    (he : e * e = 0) (hv : e = 0 ∨ e ≠ algebraMap R S μ * e) :
    IsAugmentation SlicedChord.degree d (smallMap (R := R) (n := n) (m := m) e) := by
  have hN' : (N : S) = 0 := by
    obtain ⟨b, rfl⟩ := hN
    rw [← two_mul, Int.cast_mul, Int.cast_ofNat, h2, zero_mul]
  have hη (s i j) : η s i j ∈ arc R (s + (opposite 0 - 1)) (m + 3) := by
    have := h.η_mem s i j
    rwa [show opposite s - 1 = s + (opposite 0 - 1) by simp [opposite, add_sub_assoc]] at this
  refine ⟨fun x hx => smallMap_eq_zero e hx (ι_mem_homog SlicedChord.degree x), fun x => ?_⟩
  cases x with
  | a s p => rw [h.isSemifree.eq_zero _ rfl, map_zero]
  | b s p => exact smallMap_b hD h hl h2 he s p
  | c s i j =>
    rw [h.c, map_add, smallMap_half hD h hl h2 hN' hm hm0 hβ hU (o := -1)
      (by simpa [sub_eq_add_neg] using h.ξ_mem) h.flat_X (.inr rfl) h.turn_X he hv,
      smallMap_half hD h hl h2 hN' hm hm0 hβ (map_one _) hη h.flat_Y (.inl rfl) h.turn_Y he hv,
      add_zero]
  | e s i j => exact smallMap_eq_zero e one_ne_zero (h.isSemifree.mem_homog (.e s i j))

open scoped DualNumber in
private theorem exists_small : ∃ (S : Type) (_ : CommRing S) (a : Sˣ) (e : S),
    (2 : S) = 0 ∧ e * e = 0 ∧ e ≠ 0 ∧ e ≠ a * e := by
  have h2 : (2 : (ZMod 2)[ε]) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) (ZMod 2)[ε]) 2]
    exact map_zero _
  have h3 : (1 + ε : (ZMod 2)[ε]) * (1 + ε) = 1 := by
    linear_combination DualNumber.eps_mul_eps (R := ZMod 2) + (ε : (ZMod 2)[ε]) * h2
  refine ⟨(ZMod 2)[ε][ε], inferInstance, Units.map (algebraMap (ZMod 2)[ε] _).toMonoidHom
    ⟨1 + ε, 1 + ε, h3, h3⟩, ε, ?_, DualNumber.eps_mul_eps, fun h => ?_, fun h => ?_⟩
  · rw [← map_ofNat (algebraMap (ZMod 2)[ε] (ZMod 2)[ε][ε]) 2, h2, map_zero]
  · simpa using congrArg TrivSqZeroExt.snd h
  · exact zero_ne_one (α := ZMod 2) (congrArg (fun x : (ZMod 2)[ε][ε] => x.snd.snd) h)

/-- **The number of half turns is odd** if the knot is trivial: its algebra is then stable tame
isomorphic to one without generators of degree zero. -/
theorem IsThin.odd (hD : D.IsUnital N) (hn : 2 ≤ n) (hm : m = β.length * q) (hm0 : 0 < m)
    (hβ : ∀ i j, (β.slot β.length).SameCycle i j)
    (hR : ∀ (S : Type) [CommRing S] (a : Sˣ), ∃ f : R →+* S, f U = 1 ∧ f μ = a ∧ f l = 1)
    (h : IsThin D q β U μ l d X Y ξ η) {Z : Type*} {deg : Z → ℕ} {d₀ : Z → FreeAlgebra R Z}
    (hd₀ : IsSemifree deg d₀) (hdeg : ∀ z, deg z ≠ 0)
    (hd : IsStableTameIsomorphic SlicedChord.degree d deg d₀) : Odd N := by
  by_contra hN
  rw [Int.not_odd_iff_even] at hN
  obtain ⟨S, _, a, e, h2, he, he0, hae⟩ := exists_small
  obtain ⟨f, hU, hμ, hl⟩ := hR S a
  let := f.toAlgebra
  have h3 := (isAugmentation_smallMap hD h hl hU h2 hN hm hm0 hβ (mul_zero 0) (.inl rfl)).eq
    (isAugmentation_smallMap hD h hl hU h2 hN hm hm0 hβ he (.inr (hae.trans_eq
      (congrArg (· * e) hμ.symm)))) h.isSemifree hd₀ hd hdeg
  have h4 := DFunLike.congr_fun h3
    (FreeAlgebra.ι R (.a 0 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩))
  exact he0 (by simpa [smallMap] using h4.symm)

end KnotContact.Thin
