/-
Polygons in the order of a simply connected one-manifold.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafAutomorphism

/-!
# Polygons in leaf orders

The sides of a polygon in a leaf order turn in the middle, at pairs of points that face each other.
If no corner is nearer to such a pair than the ends of its side and no two pairs coincide, the
polygon does not close.
-/

open OrderDual

namespace FurtherProofs.GraphManifold.LeafOrder

universe u

variable {L : Type u} [PartialOrder L] {a b c d i k m n r N : ℕ} {p q t x y z w : L}

theorem Facing.lt (h : Facing p q) [IsLeafOrder L] (ht : p < t) : q < t :=
  let ⟨_, _, hw, hwt⟩ := h.exists_le ht
  hw.trans_le hwt

theorem Facing.not_lt (h : Facing p q) : ¬ q < p := fun hqp => by
  obtain ⟨-, t, ht, h⟩ := h
  exact lt_irrefl p ((h p ht.le).2 hqp)

/-- At least `N` intervals lead from `x` to points that are comparable with `l`. -/
def Far (N : ℕ) (l x : L) : Prop := ∀ m z, Zigzag m x z → Cmp z l → N ≤ m

theorem Far.toDual {l x : L} (h : Far N l x) : Far N (OrderDual.toDual l) (OrderDual.toDual x) :=
  fun m z hz hzl => h m (ofDual z) hz.ofDual (Or.symm hzl)

/-- The path from `x` to `y` goes in `n` intervals to a point below `p`, turns from `p` to `q`, and
comes down from there in `n` intervals. -/
structure Side (n : ℕ) (x y p q : L) : Prop where
  facing : Facing p q
  left : ∃ w ≤ p, Zigzag n x w
  right : ∃ w ≤ q, Zigzag n y w

theorem Side.symm (h : Side n x y p q) : Side n y x q p := ⟨h.facing.symm, h.right, h.left⟩

/-- The `r` sides of a polygon with the corners `x i` turn in the middle, from `p i` to `q i`, after
`n i ≤ N` intervals, at a maximum if `up i` and else at a minimum; no corner is nearer to these
points than the ends of the side, and no two sides turn at the same point. -/
structure IsTight (r N : ℕ) (up : ℕ → Prop) (n : ℕ → ℕ) (x p q : ℕ → L) : Prop where
  side : ∀ i < r, up i → Side (n i) (x i) (x (i + 1)) (p i) (q i)
  side' : ∀ i < r, ¬ up i →
    Side (n i) (toDual (x i)) (toDual (x (i + 1))) (toDual (p i)) (toDual (q i))
  far : ∀ i < r, ∀ k ≤ r, Far (n i) (p i) (x k) ∧ Far (n i) (q i) (x k)
  le : ∀ i < r, n i ≤ N
  ne : ∀ i k, i < k → k < r → (up i ↔ up k) → q i ≠ p k

theorem IsTight.dual {up : ℕ → Prop} {n : ℕ → ℕ} {x p q : ℕ → L} (h : IsTight r N up n x p q) :
    IsTight r N (fun i => ¬ up i) n (fun i => toDual (x i)) (fun i => toDual (p i))
      fun i => toDual (q i) where
  side := h.side'
  side' i hi hu := h.side i hi (not_not.1 hu)
  far i hi k hk := (h.far i hi k hk).imp Far.toDual Far.toDual
  le := h.le
  ne i k hik hk hu := h.ne i k hik hk (not_iff_not.1 hu)

variable [IsLeafOrder L] {l : L}

theorem Far.above_iff (hx : Far N l x) (h : Zigzag n x w) (hn : n ≤ N) : Above l x ↔ Above l w := by
  induction h generalizing N with
  | refl => rfl
  | @step n x y w h h' ih =>
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := N) (by omega)
    have hy : Far N l y := fun m z hz hzl => by simpa using hx (m + 1) z (.step h hz) hzl
    rw [← ih hy (by omega)]
    have hxl : ¬ Cmp x l := fun h => by simpa using hx 0 x (.refl x) h
    refine ⟨fun h₁ => by_contra fun h₂ => hxl (.inr ?_),
      fun h₁ => by_contra fun h₂ => hxl (.inl ?_)⟩
    exacts [(le_and_lt_of_cmp h.symm h₂ h₁).2.le, (le_and_lt_of_cmp h h₂ h₁).1]

/-- Points behind two points that face each other are not comparable. -/
theorem Facing.not_cmp (h : Facing p q) (hx : ¬ Above p x) (hy : ¬ Above q y) : ¬ Cmp x y :=
  fun hxy => by
    have h₁ := le_and_lt_of_cmp hxy hx (h.above_of_not_above hy)
    have h₂ := le_and_lt_of_cmp hxy.symm hy (h.symm.above_of_not_above hx)
    exact ((h₁.1.trans_lt h₁.2).trans_le h₂.1).asymm h₂.2

theorem Side.not_above (h : Side n x y p q) (hx : Far n p x) : ¬ Above p x := by
  obtain ⟨w, hw, hxw⟩ := h.left
  rw [hx.above_iff hxw le_rfl]
  exact not_above_of_le hw

/-- A side that goes up past a distant point `l` does so just before it turns. -/
theorem Side.lt_of_above (h : Side n x y p q) (hn : n ≤ N) (hx : Far N l x) (hy : Far N l y)
    (h₁ : ¬ Above l x) (h₂ : Above l y) (hl : l ≠ p) : n = N ∧ l < p := by
  obtain ⟨⟨w, hw, hxw⟩, v, hv, hyv⟩ := And.intro h.left h.right
  rw [hx.above_iff hxw hn] at h₁
  have hq : Above l q := ((hy.above_iff hyv hn).1 h₂).mono hv
  have hp : Above l p := by
    by_contra hp
    obtain ⟨-, t, ht, h'⟩ := h.facing
    have hpl := (le_and_lt_of_cmp (.inl ht.le) hp (hq.mono ((h' t le_rfl).1 ht).le)).1
    obtain ⟨u, -, hu, hul⟩ := h.facing.exists_le (hpl.lt_of_ne' hl)
    exact not_above_of_le hul (hq.mono hu.le)
  have hlp := le_and_lt_of_cmp (.inl hw) h₁ hp
  exact ⟨hn.antisymm (hx n w hxw (.inl hlp.1)), hlp.2⟩

/-- A side with a minimum in its middle that goes up past a distant point `l` does so just after the
minimum. -/
theorem Side.le_of_above (h : Side n (toDual x) (toDual y) (toDual p) (toDual q)) (hn : n ≤ N)
    (hx : Far N l x) (hy : Far N l y) (h₁ : ¬ Above l x) (h₂ : Above l y) : n = N ∧ q ≤ l := by
  obtain ⟨⟨w, hw, hxw⟩, v, hv, hyv⟩ := And.intro h.left h.right
  rw [hx.above_iff hxw.ofDual hn] at h₁
  rw [hy.above_iff hyv.ofDual hn] at h₂
  have hp : ¬ Above l p := fun h => h₁ (h.mono hw)
  have hq : ¬ Above l q := by
    intro hq
    obtain ⟨-, t, ht, h'⟩ := h.facing
    have htq : ofDual t < q := (h' t le_rfl).1 ht
    have hlq := (le_and_lt_of_cmp (.inl htq.le) (fun h => hp (h.mono (LT.lt.le ht))) hq).2
    obtain ⟨u, -, hu, hul⟩ := h.facing.symm.exists_le (toDual_lt_toDual.2 hlq)
    exact hp (above_of_lt (LE.le.trans_lt (α := L) hul hu))
  have hlp := le_and_lt_of_cmp (a := q) (b := ofDual v) (.inl hv) hq h₂
  exact ⟨hn.antisymm (hy n v hyv.ofDual (.inr hlp.2.le)), hlp.1⟩

theorem exists_step {P : ℕ → Prop} (hab : a ≤ b) (ha : ¬ P a) (hb : P b) :
    ∃ k, a ≤ k ∧ k < b ∧ ¬ P k ∧ P (k + 1) := by
  by_contra! h
  exact Nat.le_induction (m := a) (P := fun k _ => k ≤ b → ¬ P k) (fun _ => ha)
    (fun k hk ih hkb h' => h k hk hkb (ih (by omega)) h') b hab le_rfl hb

variable {up : ℕ → Prop} {n : ℕ → ℕ} {x p q : ℕ → L}

theorem IsTight.lt_of_above (h : IsTight r N up n x p q) (hi : i < r) (hN : n i = N)
    (hl : l = p i ∨ l = q i) (hk : k < r) (hlk : up k → l ≠ p k) (h₁ : ¬ Above l (x k))
    (h₂ : Above l (x (k + 1))) : n k = N ∧ (up k ∧ l < p k ∨ ¬ up k ∧ q k ≤ l) := by
  have hf (j) (hj : j ≤ r) : Far N l (x j) := by
    rcases hl with rfl | rfl
    exacts [hN ▸ (h.far i hi j hj).1, hN ▸ (h.far i hi j hj).2]
  by_cases hu : up k
  · exact ((h.side k hk hu).lt_of_above (h.le k hk) (hf k hk.le) (hf _ hk) h₁ h₂ (hlk hu)).imp id
      fun h => .inl ⟨hu, h⟩
  · exact ((h.side' k hk hu).le_of_above (h.le k hk) (hf k hk.le) (hf _ hk) h₁ h₂).imp id
      fun h => .inr ⟨hu, h⟩

theorem IsTight.lt_of_not_above (h : IsTight r N up n x p q) (hi : i < r) (hN : n i = N)
    (hl : l = p i ∨ l = q i) (hk : k < r) (hlk : up k → l ≠ q k) (h₁ : Above l (x k))
    (h₂ : ¬ Above l (x (k + 1))) : n k = N ∧ (up k ∧ l < q k ∨ ¬ up k ∧ p k ≤ l) := by
  have hf (j) (hj : j ≤ r) : Far N l (x j) := by
    rcases hl with rfl | rfl
    exacts [hN ▸ (h.far i hi j hj).1, hN ▸ (h.far i hi j hj).2]
  by_cases hu : up k
  · exact ((h.side k hk hu).symm.lt_of_above (h.le k hk) (hf _ hk) (hf k hk.le) h₂ h₁
      (hlk hu)).imp id fun h => .inl ⟨hu, h⟩
  · exact ((h.side' k hk hu).symm.le_of_above (h.le k hk) (hf _ hk) (hf k hk.le) h₂ h₁).imp id
      fun h => .inr ⟨hu, h⟩

theorem Far.above {d x q w : L} (hx : Far N l x) (h : Facing l q) (hd : d ≤ q) (hw : d ≤ w)
    (hz : Zigzag N x w) : Above l x := by
  rw [hx.above_iff hz le_rfl]
  refine Above.mono (by_contra fun h' => h.symm.not_lt ?_) hw
  exact (le_and_lt_of_cmp (.inl hd) h' h.above).2

/-- No minimum comes after a maximum and below it, if both are as far as possible from the corners
of the polygon. -/
theorem IsTight.not_le (h : IsTight r N up n x p q) (hab : a < b) (hb : b < r) (hua : up a)
    (hub : ¬ up b) (hna : n a = N) (hnb : n b = N) : ¬ q b ≤ q a ∧ ¬ p b ≤ p a := by
  induction hd : b - a using Nat.strong_induction_on generalizing a b with | _ d ih
  have ha := hab.trans hb
  constructor <;> intro hle
  · have h₁ : Above (toDual (p b)) (toDual (x (a + 1))) := by
      obtain ⟨w, hw, hxw⟩ := (h.side a ha hua).right
      exact Far.above (hnb ▸ (h.far b hb _ ha).1.toDual) (h.side' b hb hub).facing hle hw
        (hna ▸ hxw.toDual)
    have h₂ : ¬ Above (toDual (p b)) (toDual (x b)) :=
      (h.side' b hb hub).not_above (h.far b hb b hb.le).1.toDual
    obtain ⟨k, hak, hkb, h₃, h₄⟩ :=
      exists_step (P := fun k => ¬ Above (toDual (p b)) (toDual (x k))) hab (not_not.2 h₁) h₂
    obtain ⟨hnk, ⟨huk, h₅⟩ | ⟨huk, h₅⟩⟩ := h.dual.lt_of_not_above hb hnb (.inl rfl) (hkb.trans hb)
      (fun hu => (h.ne k b hkb hb (iff_of_false hu hub)).symm) (not_not.1 h₃) h₄
    · have h₆ : q k < q b := (h.side' b hb hub).facing.lt h₅
      exact (ih (k - a) (by omega) hak (hkb.trans hb) hua huk hna hnk rfl).1 (h₆.le.trans hle)
    · exact (ih (b - k) (by omega) hkb hb (not_not.1 huk) hub hnk hnb rfl).2 h₅
  · have h₁ : ¬ Above (q a) (x (a + 1)) :=
      (h.side a ha hua).symm.not_above (h.far a ha _ ha).2
    have h₂ : Above (q a) (x b) := by
      obtain ⟨w, hw, hxw⟩ := (h.side' b hb hub).left
      exact Far.above (hna ▸ (h.far a ha _ hb.le).2) (h.side a ha hua).facing.symm hle hw
        (hnb ▸ hxw.ofDual)
    obtain ⟨k, hak, hkb, h₃, h₄⟩ := exists_step (P := fun k => Above (q a) (x k)) hab h₁ h₂
    obtain ⟨hnk, ⟨huk, h₅⟩ | ⟨huk, h₅⟩⟩ := h.lt_of_above ha hna (.inr rfl) (hkb.trans hb)
      (fun hu => h.ne a k hak (hkb.trans hb) (iff_of_true hua hu)) h₃ h₄
    · have h₆ := (h.side a ha hua).facing.symm.lt h₅
      exact (ih (b - k) (by omega) hkb hb huk hub hnk hnb rfl).2 (hle.trans h₆.le)
    · exact (ih (k - a) (by omega) hak (hkb.trans hb) hua huk hna hnk rfl).1 h₅

theorem IsTight.not_up (h : IsTight r N up n x p q) (hc : Cmp (x 0) (x r)) (hi : i < r)
    (hN : n i = N) : ¬ up i := by
  intro hu
  obtain ⟨i, hi, hu, hN, hmax⟩ : ∃ i < r, up i ∧ n i = N ∧
      ∀ k < r, up k → n k = N → ¬ p i < p k ∧ ¬ p i < q k := by
    let S : Set L := {y | ∃ i < r, up i ∧ n i = N ∧ (y = p i ∨ y = q i)}
    have hS : S.Finite := by
      refine (((Set.finite_Iio r).image p).union ((Set.finite_Iio r).image q)).subset ?_
      rintro y ⟨i, hi, -, -, rfl | rfl⟩
      exacts [.inl ⟨i, hi, rfl⟩, .inr ⟨i, hi, rfl⟩]
    obtain ⟨m, ⟨i, hi, hu, hN, hm⟩, hmax⟩ := hS.exists_maximal ⟨p i, i, hi, hu, hN, .inl rfl⟩
    have hlt {t} (ht : p i < t) : m < t := by
      rcases hm with rfl | rfl
      exacts [ht, (h.side i hi hu).facing.lt ht]
    refine ⟨i, hi, hu, hN, fun k hk hu hN => ⟨fun h => ?_, fun h => ?_⟩⟩
    · exact (hlt h).not_ge (hmax ⟨k, hk, hu, hN, .inl rfl⟩ (hlt h).le)
    · exact (hlt h).not_ge (hmax ⟨k, hk, hu, hN, .inr rfl⟩ (hlt h).le)
  have hs := h.side i hi hu
  have h₁ : ¬ Above (p i) (x i) := hs.not_above (h.far i hi i hi.le).1
  have h₂ : ¬ Above (q i) (x (i + 1)) := hs.symm.not_above (h.far i hi _ hi).2
  by_cases h₃ : Above (q i) (x r)
  · obtain ⟨k, hik, hk, h₄, h₅⟩ := exists_step (P := fun k => Above (q i) (x k)) hi h₂ h₃
    obtain ⟨hnk, ⟨huk, h₆⟩ | ⟨huk, h₆⟩⟩ := h.lt_of_above hi hN (.inr rfl) hk
      (fun huk => h.ne i k hik hk (iff_of_true hu huk)) h₄ h₅
    · exact (hmax k hk huk hnk).1 (hs.facing.symm.lt h₆)
    · exact (h.not_le hik hk hu huk hN hnk).1 h₆
  by_cases h₃' : Above (p i) (x 0)
  · obtain ⟨k, -, hki, h₄, h₅⟩ := exists_step (P := fun k => ¬ Above (p i) (x k)) i.zero_le
      (not_not.2 h₃') h₁
    obtain ⟨hnk, ⟨huk, h₆⟩ | ⟨huk, h₆⟩⟩ := h.lt_of_not_above hi hN (.inl rfl) (hki.trans hi)
      (fun huk => (h.ne k i hki hi (iff_of_true huk hu)).symm) (not_not.1 h₄) h₅
    · exact (hmax k (hki.trans hi) huk hnk).2 h₆
    · exact (h.dual.not_le hki hi huk (not_not.2 hu) hnk hN).2 h₆
  exact hs.facing.not_cmp h₃' h₃ hc

/-- **A tight polygon does not close.** -/
theorem IsTight.not_cmp (h : IsTight r N up n x p q) (hi : i < r) (hN : n i = N) :
    ¬ Cmp (x 0) (x r) := fun hc =>
  h.dual.not_up hc.symm hi hN (h.not_up hc hi hN)

end FurtherProofs.GraphManifold.LeafOrder
