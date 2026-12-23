/-
The commutation of two words in letters that act on two braided strands.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.PathWeight

/-!
# Two words on two strands

Letters act on the first of two strands, and the strands are braided by `T`.  The exchange of two
letters is given by the order of their points (`IsExchange`).  Two strands that do the letters of two
paths may move in any order: the words that arise are equal up to words of paths that are joined
crosswise where the two paths cross, and up to words with fewer letters.  So two paths that are done
one after the other commute up to a power of `q` and pairs of paths of smaller weight.

* `FurtherProofs.QuiverAzumaya.IsExchange`: the rule for the exchange of two letters.
* `FurtherProofs.QuiverAzumaya.pairing`: two paths, one after the other.
* `FurtherProofs.QuiverAzumaya.exists_pairing_sub_mem`: two paths commute up to smaller ones.
-/

namespace FurtherProofs.QuiverAzumaya

section Words

variable {E L : Type*} [Ring E] (inn out : L → ℤ) (T : Eˣ) (A : L → E) (s s' : ℤ) (z : E)

/-- The words that two strands may have done after two paths, the first strand in front. -/
inductive IsBefore : List L → List L → E → Prop
  | nil : IsBefore [] [] 1
  | left {g g' y} (a : L) : IsBefore g g' y → IsBefore (a :: g) g'
      (y * ↑(T ^ (pathSign inn out 0 s g g' + orderSign (place inn out 0 g') (out a))) * A a)
  | right {g g' y} (b : L) : IsBefore g g' y → IsBefore g (b :: g')
      (y * ↑(T ^ orderSign (place inn out 0 g) (out b)) * A b *
        ↑(T ^ (-pathSign inn out 0 s g (b :: g'))))

/-- The words that two strands may do before two paths, the first strand in front. -/
inductive IsAfter : List L → List L → E → Prop
  | nil : IsAfter [] [] z
  | left {f f' v} (a : L) : IsAfter f f' v → IsAfter (a :: f) f'
      (A a * (↑(T ^ (orderSign (inn a) (place out inn 1 f') - pathSign out inn 1 s' f f')) * v))
  | right {f f' v} (b : L) : IsAfter f f' v → IsAfter f (b :: f')
      (↑(T ^ pathSign out inn 1 s' f (b :: f')) * (A b *
        (↑(T ^ orderSign (inn b) (place out inn 1 f)) * v)))

theorem exists_isAfter (f f' : List L) : ∃ v, IsAfter inn out T A s' z f f' v := by
  induction f with
  | nil =>
    induction f' with
    | nil => exact ⟨_, .nil⟩
    | cons b f' ih =>
      obtain ⟨v, h⟩ := ih
      exact ⟨_, h.right b⟩
  | cons a f ih =>
    obtain ⟨v, h⟩ := ih
    exact ⟨_, h.left a⟩

variable {inn out T A s s' z}

theorem zpow_mul_zpow (m n : ℤ) (x : E) :
    ((T ^ m : Eˣ) : E) * (((T ^ n : Eˣ) : E) * x) = ((T ^ (m + n) : Eˣ) : E) * x := by
  rw [zpow_add, Units.val_mul, mul_assoc]

theorem mul_zpow_mul (n : ℤ) (x : E) :
    (T : E) * (((T ^ n : Eˣ) : E) * x) = ((T ^ (1 + n) : Eˣ) : E) * x := by
  rw [zpow_one_add, Units.val_mul, mul_assoc]

theorem zpow_mul_of_even {x : E} (hx : (T : E) * x = ((T⁻¹ : Eˣ) : E) * x) {n : ℤ} (hn : Even n) :
    ((T ^ n : Eˣ) : E) * x = x := by
  have h₁ : ((T ^ (2 : ℤ) : Eˣ) : E) * x = x := by
    rw [zpow_two, Units.val_mul, mul_assoc, hx, Units.mul_inv_cancel_left]
  obtain ⟨m, rfl⟩ := hn
  rw [← two_mul, zpow_mul]
  have h₂ : T ^ (2 : ℤ) ∈ MulAction.stabilizer Eˣ x := h₁
  exact zpow_mem h₂ m

variable (h : ArePoints inn out)
include h

/-- A letter of the first strand passes from the future to the past. -/
theorem ArePoints.mul_left (g g' f f' : List L) (a : L) (y v : E) :
    y * (↑(T ^ leftExp inn out s g (a :: f) g') *
      (A a * (↑(T ^ (orderSign (inn a) (place out inn 1 f') - pathSign out inn 1 s' f f')) * v))) =
    y * ↑(T ^ (pathSign inn out 0 s g g' + orderSign (place inn out 0 g') (out a))) * A a *
      (↑(T ^ rightExp inn out s' (a :: g) f f') * v) := by
  simp only [leftExp, rightExp, h.orderSign_place, h.orderSign_out, h.orderSign_inn, tip, mul_assoc]

variable (s) in
/-- A letter of the second strand passes from the future to the past. -/
theorem ArePoints.mul_right (g g' f f' : List L) (b : L) (y v : E) :
    y * (↑(T ^ rightExp inn out s' g f (b :: f')) *
      (↑(T ^ pathSign out inn 1 s' f (b :: f')) * (A b *
        (↑(T ^ orderSign (inn b) (place out inn 1 f)) * v)))) =
    y * ↑(T ^ orderSign (place inn out 0 g) (out b)) * A b *
        ↑(T ^ (-pathSign inn out 0 s g (b :: g'))) * (↑(T ^ leftExp inn out s g f (b :: g')) * v) := by
  simp only [leftExp, rightExp, h.orderSign_place, h.orderSign_out, h.orderSign_inn, tip, mul_assoc,
    zpow_mul_zpow, sub_add_cancel, neg_add_cancel_left]

/-- Two strands do the same letter, in any order. -/
theorem ArePoints.exchange_self {a : L}
    (ha : Commute (A a * ↑(T ^ orderSign (inn a) (out a)) * A a) (T : E)) (f f' : List L) (v : E) :
    A a * (↑(T ^ (orderSign (inn a) (place out inn 1 (a :: f')) -
        pathSign out inn 1 s' f (a :: f'))) * (↑(T ^ pathSign out inn 1 s' f (a :: f')) * (A a *
          (↑(T ^ orderSign (inn a) (place out inn 1 f)) * v)))) =
      ↑(T ^ pathSign out inn 1 s' (a :: f) (a :: f')) * (A a *
        (↑(T ^ orderSign (inn a) (place out inn 1 (a :: f))) * (A a *
          (↑(T ^ (orderSign (inn a) (place out inn 1 f') - pathSign out inn 1 s' f f')) * v)))) := by
  have e := (ha.units_zpow_right (pathSign out inn 1 s' (a :: f) (a :: f'))).eq
  have h₁ (f : List L) : orderSign (place out inn 1 f) (inn a) =
      -orderSign (inn a) (place out inn 1 f) := orderSign_swap (h.after.place_ne f a).symm
  have h₂ := h.after.pathSign_cons_cons s' a f f'
  rw [h₁, h₁] at h₂
  have h₃ : orderSign (inn a) (place out inn 1 f') - pathSign out inn 1 s' f f' =
      -pathSign out inn 1 s' (a :: f) (a :: f') + orderSign (inn a) (place out inn 1 f) := by
    rw [h₂]; ring
  rw [zpow_mul_zpow, sub_add_cancel, h₃, ← zpow_mul_zpow]
  have e' := congrArg (· * (((T ^ (-pathSign out inn 1 s' (a :: f) (a :: f')) : Eˣ) : E) *
    (((T ^ orderSign (inn a) (tip out 1 f) : Eˣ) : E) * v))) e
  simp only [mul_assoc, zpow_mul_zpow, add_neg_cancel_left] at e'
  simpa only [zpow_mul_zpow, h.orderSign_inn, tip] using e'

variable (s) in
/-- Two strands do different letters, in any order. -/
theorem ArePoints.exchange_ne {a b : L} (hab : a ≠ b) {K : E}
    (hK : A a * (↑(T ^ orderSign (inn a) (out b)) * (A b * ↑(T ^ orderSign (inn b) (inn a)))) =
      ↑(T ^ orderSign (out a) (out b)) * (A b * (↑(T ^ orderSign (inn b) (out a)) * A a)) + K)
    (g g' f f' : List L) (y v : E) :
    y * (↑(T ^ rightExp inn out s' g (a :: f) (b :: f')) * (A a *
      (↑(T ^ (orderSign (inn a) (place out inn 1 (b :: f')) - pathSign out inn 1 s' f (b :: f'))) *
        (↑(T ^ pathSign out inn 1 s' f (b :: f')) * (A b *
          (↑(T ^ orderSign (inn b) (place out inn 1 f)) * v)))))) =
      y * ↑(T ^ orderSign (place inn out 0 g) (out b)) * A b *
        ↑(T ^ (-pathSign inn out 0 s g (b :: g'))) *
        ↑(T ^ (pathSign inn out 0 s g (b :: g') +
          orderSign (place inn out 0 (b :: g')) (out a))) * A a *
        (↑(T ^ leftExp inn out s (a :: g) f (b :: g')) * v) +
      y * (↑(T ^ rightExp inn out s' g (a :: f) (b :: f')) * (K *
        (↑(T ^ (orderSign (inn a) (inn b) + orderSign (inn b) (place out inn 1 f))) * v))) := by
  have h₁ := h.before.pathSign_cons_cons_of_ne s hab g g'
  have h₂ := h.after.pathSign_cons_cons_of_ne s' hab f f'
  have h₃ : orderSign (inn b) (inn a) = -orderSign (inn a) (inn b) :=
    orderSign_swap (by exact_mod_cast h.inn_injective.ne hab)
  have e := congrArg (fun x => y * (↑(T ^ rightExp inn out s' g (a :: f) (b :: f')) *
    (x * (↑(T ^ (orderSign (inn a) (inn b) + orderSign (inn b) (place out inn 1 f))) * v)))) hK
  simp only [add_mul, mul_add, mul_assoc, zpow_mul_zpow, h₃, neg_add_cancel_left] at e
  simp only [mul_assoc, zpow_mul_zpow, sub_add_cancel, neg_add_cancel_left]
  simp only [leftExp, rightExp, h₁, h₂, h.orderSign_place, h.orderSign_out, h.orderSign_inn, tip,
    sub_add_cancel] at e ⊢
  exact e

/-- The first strand does its path while the second one waits at the start. -/
theorem ArePoints.exists_isBefore_left (g : List L) :
    ∃ y, IsBefore inn out T A s g [] y ∧
      y * ↑(T ^ leftExp inn out s g [] []) = ↑(T ^ (s + 1)) * (g.reverse.map A).prod := by
  induction g with
  | nil => exact ⟨1, .nil, by simp [leftExp, orderSign_zero_one, pathSign]⟩
  | cons a g ih =>
    obtain ⟨y, hy, e⟩ := ih
    refine ⟨_, hy.left a, ?_⟩
    have h₁ : leftExp inn out s (a :: g) [] [] = 0 := by
      rw [leftExp, orderSign_zero_one, h.before_cons_nil]
      rfl
    rw [leftExp, orderSign_zero_one] at e
    rw [h₁, h.orderSign_zero_out, e]
    simp [mul_assoc]

/-- The second strand does its path while the first one waits at the start. -/
theorem ArePoints.isBefore_right (g : List L) :
    IsBefore inn out T A s [] g (T * (g.reverse.map A).prod * ↑T⁻¹) := by
  induction g with
  | nil => simpa using IsBefore.nil
  | cons b g ih =>
    have h₁ := ih.right b
    rw [h.orderSign_zero_out, h.before_nil_cons] at h₁
    simpa [mul_assoc] using h₁

/-- The second strand does its path while the first one waits at the end. -/
theorem ArePoints.isAfter_right (f : List L) :
    IsAfter inn out T A s' z [] f (T * ((f.map A).prod * (↑T⁻¹ * z))) := by
  induction f with
  | nil => simpa using IsAfter.nil
  | cons b f ih =>
    have h₁ := ih.right b
    rw [h.orderSign_inn_one, h.after_nil_cons] at h₁
    simpa [mul_assoc] using h₁

/-- The first strand does its path while the second one waits at the end. -/
theorem ArePoints.exists_isAfter_left (f : List L) :
    ∃ v, IsAfter inn out T A s' z f [] v ∧
      ↑(T ^ (-1 - pathSign out inn 1 s' f [])) * v = (f.map A).prod * (↑(T ^ (-1 - s')) * z) := by
  induction f with
  | nil => exact ⟨z, .nil, by simp [pathSign]⟩
  | cons a f ih =>
    obtain ⟨v, hv, e⟩ := ih
    refine ⟨_, hv.left a, ?_⟩
    rw [h.after_cons_nil, h.orderSign_inn_one, e]
    simp [mul_assoc]

end Words

section Exchange

variable {k E M L : Type*} [CommRing k] [Ring E] [Algebra k E] [AddCommGroup M] [Module k M]

/-- The rule for the exchange of two letters that act on the first of two strands, which are braided
by `T`.  `P` holds for the elements in whose rows the strands rest at two fixed vertices, so that the
square of `T` is trivial on them or `T` is subject to a quadratic relation. -/
structure IsExchange (inn out : L → ℤ) (T : Eˣ) (A : L → E) (K : L → L → E) (c : k)
    (P : E → Prop) : Prop extends ArePoints inn out where
  self (a : L) : Commute (A a * ↑(T ^ orderSign (inn a) (out a)) * A a) (T : E)
  ne {a b : L} (hab : a ≠ b) :
    A a * (↑(T ^ orderSign (inn a) (out b)) * (A b * ↑(T ^ orderSign (inn b) (inn a)))) =
      ↑(T ^ orderSign (out a) (out b)) * (A b * (↑(T ^ orderSign (inn b) (out a)) * A a)) + K a b
  braid {x : E} : P x → P (T * x)
  braid_inv {x : E} : P x → P (↑T⁻¹ * x)
  letter {x : E} (a : L) : P x → P (A a * x)
  quadratic {x : E} : P x → T * x = ↑T⁻¹ * x ∨ T * x - ↑T⁻¹ * x = c • x
  constant {x : E} (a b : L) : P x →
    K a b * x = 0 ∨ T * x = ↑T⁻¹ * x ∧ ∃ e : k, K a b * x = e • (T * x)

variable {inn out : L → ℤ} {T : Eˣ} {A : L → E} {K : L → L → E} {c : k} {P : E → Prop}
  (h : IsExchange inn out T A K c P) {s s' : ℤ} {z : E} (hz : P z) {p p' : List L}
  (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)

include h in
theorem IsExchange.braid_zpow {x : E} (hx : P x) (n : ℤ) : P (↑(T ^ n) * x) := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [zpow_add_one, Units.val_mul, mul_assoc]
    exact ih (h.braid hx)
  | pred n ih =>
    rw [zpow_sub_one, Units.val_mul, mul_assoc]
    exact ih (h.braid_inv hx)

include h hz in
theorem IsAfter.prop {f f' : List L} {v : E} (hv : IsAfter inn out T A s' z f f' v) : P v := by
  induction hv with
  | nil => exact hz
  | left a _ ih => exact h.letter a (h.braid_zpow ih _)
  | right b _ ih => exact h.braid_zpow (h.letter b (h.braid_zpow ih _)) _

variable (w : E →ₗ[k] M)
  (hc : ∀ ⦃g g' f f' y v⦄, IsBefore inn out T A s g g' y → IsAfter inn out T A s' z f f' v →
    g.reverse ++ f = p → g'.reverse ++ f' = p' →
    leftExp inn out s g f g' ≠ rightExp inn out s' g f f' →
    w (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0)
  (hk : ∀ ⦃g g' f f' a b y v⦄, IsBefore inn out T A s g g' y → IsAfter inn out T A s' z f f' v →
    g.reverse ++ a :: f = p → g'.reverse ++ b :: f' = p' →
    w (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0)

include h hs hs' hz hc in
/-- The two numbers of braidings between past and future give equal values, if the functional is zero
on the words of the paths that are joined crosswise. -/
theorem map_leftExp {g g' f f' : List L} {y v : E} (hy : IsBefore inn out T A s g g' y)
    (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ f = p) (hp' : g'.reverse ++ f' = p') :
    w (y * (↑(T ^ leftExp inn out s g f g') * v)) =
      w (y * (↑(T ^ rightExp inn out s' g f f') * v)) := by
  by_cases e : leftExp inn out s g f g' = rightExp inn out s' g f f'
  · rw [e]
  have e₁ := hc hy hv hp hp' e
  have e₂ : w (y * (↑(T ^ (orderSign (place inn out 0 g) (place out inn 1 f) + 1)) * v)) =
      w (y * (↑(T ^ (orderSign (place inn out 0 g) (place out inn 1 f) - 1)) * v)) := by
    generalize orderSign (place inn out 0 g) (place out inn 1 f) = m at e₁
    have h₁ : ((T ^ (m + 1) : Eˣ) : E) * v = T * (↑(T ^ m) * v) := by
      rw [add_comm, mul_zpow_mul]
    have h₂ : ((T ^ (m - 1) : Eˣ) : E) * v = ↑T⁻¹ * (↑(T ^ m) * v) := by
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Units.val_mul, mul_assoc]
    rw [h₁, h₂]
    rcases h.quadratic (h.braid_zpow (hv.prop h hz) m) with h₃ | h₃
    · rw [h₃]
    · rw [← sub_eq_zero, ← map_sub, ← mul_sub, h₃, mul_smul_comm, map_smul, e₁, smul_zero]
  rcases h.leftExp_eq_or hs hs' g f g' f' with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · exact absurd h e
  · rw [h, h', e₂]
  · rw [h, h', e₂]

include h hz hk in
/-- The constant terms vanish, if the functional is zero on the words of the paths that are joined
crosswise where two letters are left out. -/
theorem map_constant {g g' f f' : List L} {a b : L} {y v : E} (hab : a ≠ b)
    (hy : IsBefore inn out T A s g g' y) (hv : IsAfter inn out T A s' z f f' v)
    (hp : g.reverse ++ a :: f = p) (hp' : g'.reverse ++ b :: f' = p') :
    w (y * (↑(T ^ rightExp inn out s' g (a :: f) (b :: f')) * (K a b *
      (↑(T ^ (orderSign (inn a) (inn b) + orderSign (inn b) (place out inn 1 f))) * v)))) = 0 := by
  rcases h.constant a b (h.braid_zpow (hv.prop h hz)
    (orderSign (inn a) (inn b) + orderSign (inn b) (place out inn 1 f))) with e | ⟨e₁, r, e₂⟩
  · rw [e, mul_zero, mul_zero, map_zero]
  have e₃ := hk hy hv hp hp'
  have e₄ : Even (rightExp inn out s' g (a :: f) (b :: f') + 1 +
      (orderSign (inn a) (inn b) + orderSign (inn b) (place out inn 1 f)) -
      orderSign (place inn out 0 g) (place out inn 1 f)) := by
    rw [rightExp, h.after.pathSign_cons_cons_of_ne s' hab f f']
    obtain ⟨i₁, h₁⟩ := orderSign_odd (place inn out 0 g) (place out inn 1 (b :: f'))
    obtain ⟨i₂, h₂⟩ := orderSign_odd (out a) (out b)
    obtain ⟨i₃, h₃⟩ := orderSign_odd (inn a) (inn b)
    obtain ⟨i₄, h₄⟩ := orderSign_odd (inn b) (place out inn 1 f)
    obtain ⟨i₅, h₅⟩ := orderSign_odd (place inn out 0 g) (place out inn 1 f)
    rw [h₁, h₂, h₃, h₄, h₅]
    exact ⟨i₁ - i₂ + i₃ + i₄ - i₅ + 1, by ring⟩
  have e₅ := zpow_mul_of_even e₁ e₄
  rw [e₂]
  generalize orderSign (inn a) (inn b) + orderSign (inn b) (place out inn 1 f) = m at *
  generalize orderSign (place inn out 0 g) (place out inn 1 f) = j at *
  generalize rightExp inn out s' g (a :: f) (b :: f') = n at *
  have e₆ : ((T ^ n : Eˣ) : E) * (r • (T * (↑(T ^ m) * v))) = r • (↑(T ^ j) * v) := by
    have e₇ := congrArg (fun x => ((T ^ (j - m) : Eˣ) : E) * x) e₅
    simp only [zpow_mul_zpow] at e₇
    rw [show j - m + (n + 1 + m - j + m) = n + (1 + m) by ring, sub_add_cancel] at e₇
    rw [mul_smul_comm, mul_zpow_mul, zpow_mul_zpow, e₇]
  rw [e₆, mul_smul_comm, map_smul, e₃, smul_zero]

include h hz hs hs' hc hk in
/-- Two strands do two letters, in any order. -/
theorem map_exchange {g g' f f' : List L} {a b : L} {y v : E} (hy : IsBefore inn out T A s g g' y)
    (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ a :: f = p)
    (hp' : g'.reverse ++ b :: f' = p') :
    w (y * (↑(T ^ rightExp inn out s' g (a :: f) (b :: f')) * (A a *
      (↑(T ^ (orderSign (inn a) (place out inn 1 (b :: f')) - pathSign out inn 1 s' f (b :: f'))) *
        (↑(T ^ pathSign out inn 1 s' f (b :: f')) * (A b *
          (↑(T ^ orderSign (inn b) (place out inn 1 f)) * v))))))) =
    w (y * (↑(T ^ rightExp inn out s' g (a :: f) (b :: f')) *
      (↑(T ^ pathSign out inn 1 s' (a :: f) (b :: f')) * (A b *
        (↑(T ^ orderSign (inn b) (place out inn 1 (a :: f))) * (A a *
          (↑(T ^ (orderSign (inn a) (place out inn 1 f') -
            pathSign out inn 1 s' f f')) * v))))))) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [h.exchange_self (h.self a)]
  · rw [h.exchange_ne s hab (h.ne hab) g g', map_add, map_constant h hz w hk hab hy hv hp hp',
      add_zero, h.mul_right s g g', h.mul_left]
    exact map_leftExp h hz hs hs' w hc ((hy.right b).left a) hv (by simpa using hp)
      (by simpa using hp')

include h hz hs hs' hc hk in
/-- The value does not depend on the order in which two strands will do their letters. -/
theorem map_eq_of_isAfter {g g' f f' : List L} {y v v' : E} (hy : IsBefore inn out T A s g g' y)
    (hv : IsAfter inn out T A s' z f f' v) (hv' : IsAfter inn out T A s' z f f' v')
    (hp : g.reverse ++ f = p) (hp' : g'.reverse ++ f' = p') :
    w (y * (↑(T ^ leftExp inn out s g f g') * v)) =
      w (y * (↑(T ^ leftExp inn out s g f g') * v')) := by
  have conv {g g' f f' : List L} {y v : E} (hy : IsBefore inn out T A s g g' y)
      (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ f = p)
      (hp' : g'.reverse ++ f' = p') := map_leftExp h hz hs hs' w hc hy hv hp hp'
  obtain ⟨n, hn⟩ : ∃ n, f.length + f'.length = n := ⟨_, rfl⟩
  induction n generalizing g g' f f' y v v' with
  | zero =>
    cases hv with
    | nil => cases hv'; rfl
    | left => simp at hn
    | right => simp at hn
  | succ n ih =>
    have left {a : L} {f f' : List L} {v v' : E} (hv : IsAfter inn out T A s' z f f' v)
        (hv' : IsAfter inn out T A s' z f f' v') (hp : g.reverse ++ a :: f = p)
        (hp' : g'.reverse ++ f' = p') (hn : f.length + f'.length = n) := by
      have hp : (a :: g).reverse ++ f = p := by simpa using hp
      have e := (conv (hy.left a) hv hp hp').symm.trans
        ((ih (hy.left a) hv hv' hp hp' hn).trans (conv (hy.left a) hv' hp hp'))
      rwa [← h.mul_left, ← h.mul_left] at e
    have right {b : L} {f f' : List L} {v v' : E} (hv : IsAfter inn out T A s' z f f' v)
        (hv' : IsAfter inn out T A s' z f f' v') (hp : g.reverse ++ f = p)
        (hp' : g'.reverse ++ b :: f' = p') (hn : f.length + f'.length = n) := by
      have e := ih (hy.right b) hv hv' hp (by simpa using hp') hn
      rwa [← h.mul_right (s' := s') s g g' f f', ← h.mul_right (s' := s') s g g' f f',
        ← conv hy (hv.right b) hp hp', ← conv hy (hv'.right b) hp hp'] at e
    have mix {a b : L} {f f' : List L} {v v' : E} (hv : IsAfter inn out T A s' z f (b :: f') v)
        (hv' : IsAfter inn out T A s' z (a :: f) f' v') (hp : g.reverse ++ a :: f = p)
        (hp' : g'.reverse ++ b :: f' = p') (hn : f.length + f'.length + 1 = n) := by
      have hx := (exists_isAfter inn out T A s' z f f').choose_spec
      have e₁ := left hv (hx.right b) hp hp' (by simpa [add_assoc] using hn)
      have e₂ := right hv' (hx.left a) hp hp' (by simpa [add_right_comm] using hn)
      have e₃ := map_exchange h hz hs hs' w hc hk hy hx hp hp'
      rw [← conv hy ((hx.right b).left a) hp hp', ← conv hy ((hx.left a).right b) hp hp'] at e₃
      exact e₁.trans (e₃.trans e₂.symm)
    cases hv with
    | nil => simp at hn
    | left a hv =>
      cases hv' with
      | left _ hv' => exact left hv hv' hp hp' (by simpa [add_right_comm] using hn)
      | right b hv' => exact mix hv hv' hp hp' (by simp at hn; omega)
    | right b hv =>
      cases hv' with
      | left a hv' => exact (mix hv' hv hp hp' (by simp at hn; omega)).symm
      | right _ hv' => exact right hv hv' hp hp' (by simpa [← add_assoc] using hn)

include h hz hs hs' hc hk in
/-- The value does not depend on what two strands have done and on what they will do. -/
theorem map_eq_start {g g' f f' : List L} {y v v' : E} (hy : IsBefore inn out T A s g g' y)
    (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ f = p) (hp' : g'.reverse ++ f' = p')
    (hv' : IsAfter inn out T A s' z p p' v') :
    w (y * (↑(T ^ leftExp inn out s g f g') * v)) =
      w (1 * (↑(T ^ leftExp inn out s [] p []) * v')) := by
  induction hy generalizing f f' v with
  | nil =>
    obtain rfl : f = p := hp
    obtain rfl : f' = p' := hp'
    exact map_eq_of_isAfter h hz hs hs' w hc hk .nil hv hv' rfl rfl
  | @left g g' y a hy ih =>
    rw [map_leftExp h hz hs hs' w hc (hy.left a) hv hp hp', ← h.mul_left]
    exact ih (hv.left a) (by simpa using hp) hp'
  | @right g g' y b hy ih =>
    have e := ih (hv.right b) hp (by simpa using hp')
    rwa [map_leftExp h hz hs hs' w hc hy (hv.right b) hp (by simpa using hp'),
      h.mul_right s g g'] at e

end Exchange

section Scalars

variable {k E M L : Type*} [CommRing k] [Ring E] [Algebra k E] {T : Eˣ} {q : kˣ}

theorem zpow_mul_of_smul {z : E} (hT : T * z = (q : k) • z) (n : ℤ) :
    ((T ^ n : Eˣ) : E) * z = ((q ^ n : kˣ) : k) • z := by
  have hT' : ((T⁻¹ : Eˣ) : E) * z = ((q⁻¹ : kˣ) : k) • z := by
    have := congrArg (fun x => ((q⁻¹ : kˣ) : k) • (((T⁻¹ : Eˣ) : E) * x)) hT
    simpa [mul_smul_comm, smul_smul, eq_comm] using this
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, zpow_add_one, Units.val_mul, mul_assoc, hT, mul_smul_comm, ih,
      smul_smul, Units.val_mul, mul_comm]
  | pred n ih => rw [zpow_sub_one, zpow_sub_one, Units.val_mul, mul_assoc, hT', mul_smul_comm, ih,
      smul_smul, Units.val_mul, mul_comm]

variable [AddCommGroup M] [Module k M] {w : E →ₗ[k] M} (hw : ∀ x, w (T * x) = (q : k) • w x)
include hw

theorem map_zpow_mul (n : ℤ) (x : E) : w (↑(T ^ n) * x) = ((q ^ n : kˣ) : k) • w x := by
  have hw' (x : E) : w (↑T⁻¹ * x) = ((q⁻¹ : kˣ) : k) • w x := by
    have := hw (↑T⁻¹ * x)
    rw [Units.mul_inv_cancel_left] at this
    rw [this, smul_smul, Units.inv_mul, one_smul]
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [zpow_add_one, zpow_add_one, Units.val_mul, mul_assoc, ih, hw, smul_smul,
      Units.val_mul]
  | pred n ih => rw [zpow_sub_one, zpow_sub_one, Units.val_mul, mul_assoc, ih, hw', smul_smul,
      Units.val_mul]

variable {inn out : L → ℤ} {A : L → E} {s : ℤ} {g g' : List L} {y : E} (h : ArePoints inn out)
  (hy : IsBefore inn out T A s g g' y)
include h hy

/-- The two strands of a past are exchanged. -/
theorem ArePoints.exists_isBefore_swap : ∃ (n : ℤ) (y' : E), IsBefore inn out T A (-s) g' g y' ∧
    ∀ x, w (y * (↑(T ^ pathSign inn out 0 s g g') * x)) = ((q ^ n : kˣ) : k) • w (y' * x) := by
  induction hy with
  | nil => exact ⟨s, 1, .nil, fun x => by simp [pathSign, map_zpow_mul hw]⟩
  | @left g g' y a _ ih =>
    obtain ⟨n, y', hy', e⟩ := ih
    refine ⟨n, _, hy'.right a, fun x => ?_⟩
    rw [h.before.pathSign_swap, neg_neg]
    simp only [mul_assoc, ← e, zpow_mul_zpow]
  | @right g g' y b _ ih =>
    obtain ⟨n, y', hy', e⟩ := ih
    refine ⟨n, _, hy'.left b, fun x => ?_⟩
    rw [h.before.pathSign_swap]
    simp only [mul_assoc, ← e, zpow_mul_zpow, add_neg_cancel_left, neg_add_cancel, zpow_zero,
      Units.val_one, one_mul]

/-- The word that arises at a crossing is one of the paths that are joined crosswise. -/
theorem ArePoints.exists_eq_swap (f : List L) (v : E) :
    ∃ (n : ℤ) (y' : E), IsBefore inn out T A (-s) g' g y' ∧
      w (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) =
        ((q ^ n : kˣ) : k) • w (y' * (↑(T ^ leftExp inn out (-s) g' f g) * v)) := by
  obtain ⟨n, y', hy', e⟩ := h.exists_isBefore_swap hw hy
  refine ⟨n, y', hy', ?_⟩
  rw [← e, zpow_mul_zpow, leftExp, h.before.pathSign_swap, add_neg_cancel_left]

end Scalars

section Main

/-- The sum of the weights of two paths can be replaced by a natural number. -/
theorem exists_rank {L : Type*} [Finite L] {l : List L → ℝ} (hl : ∀ p, (p.length : ℝ) ≤ l p) :
    ∃ f : ℝ → ℕ, ∀ (r r' : List L) (c : ℝ), l r + l r' < c → f (l r + l r') < f c := by
  have hfin (c : ℝ) : {x : List L × List L | l x.1 + l x.2 < c}.Finite := by
    refine ((List.finite_length_le L ⌈c⌉₊).prod (List.finite_length_le L ⌈c⌉₊)).subset fun x hx => ?_
    have h₁ : l x.1 + l x.2 < c := hx
    have h₂ := hl x.1
    have h₃ := hl x.2
    have h₄ : (0 : ℝ) ≤ x.1.length := Nat.cast_nonneg _
    have h₅ : (0 : ℝ) ≤ x.2.length := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 ((show (x.1.length : ℝ) ≤ c by linarith).trans (Nat.le_ceil c)),
      Nat.cast_le.1 ((show (x.2.length : ℝ) ≤ c by linarith).trans (Nat.le_ceil c))⟩
  refine ⟨fun c => {x : List L × List L | l x.1 + l x.2 < c}.ncard, fun r r' c h =>
    Set.ncard_lt_ncard ⟨fun x hx => lt_trans hx h, fun hs => ?_⟩ (hfin c)⟩
  exact lt_irrefl (l r + l r') (hs (show (r, r') ∈ {x : List L × List L | l x.1 + l x.2 < c} from h))

variable {k E M L : Type*} [CommRing k] [Ring E] [Algebra k E] [AddCommGroup M] [Module k M]
  {inn out : L → ℤ} {T : Eˣ} {A : L → E} {K : L → L → E} {c : k} {P : E → Prop}

/-- Two strands do two paths one after the other. -/
def pairing (T : Eˣ) (A : L → E) (z : E) (w : E →ₗ[k] M) (p p' : List L) : M :=
  w ((p.map A).prod * (T * ((p'.map A).prod * z)))

variable (h : IsExchange inn out T A K c P) {z : E} (hz : P z) {w : E →ₗ[k] M} {q : kˣ}
  (hw : ∀ x, w (T * x) = (q : k) • w x) (hT : T * z = (q : k) • z)
include h hz hw hT

/-- All words of two paths have the value of the paths one after the other, in either order, if the
functional is zero on the words of paths that are joined crosswise. -/
theorem map_eq_pairing {s s' : ℤ} {p p' : List L} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hc : ∀ ⦃g g' f f' y v⦄, IsBefore inn out T A s g g' y → IsAfter inn out T A s' z f f' v →
      g.reverse ++ f = p → g'.reverse ++ f' = p' →
      leftExp inn out s g f g' ≠ rightExp inn out s' g f f' →
      w (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0)
    (hk : ∀ ⦃g g' f f' a b y v⦄, IsBefore inn out T A s g g' y → IsAfter inn out T A s' z f f' v →
      g.reverse ++ a :: f = p → g'.reverse ++ b :: f' = p' →
      w (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0)
    {g g' f f' : List L} {y v : E} (hy : IsBefore inn out T A s g g' y)
    (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ f = p) (hp' : g'.reverse ++ f' = p') :
    w (y * (↑(T ^ leftExp inn out s g f g') * v)) = ((q ^ s : kˣ) : k) • pairing T A z w p p' ∧
      ((q ^ s : kˣ) : k) • pairing T A z w p p' =
        ((q ^ (-s') : kˣ) : k) • pairing T A z w p' p := by
  obtain ⟨y₁, hy₁, e₁⟩ := h.exists_isBefore_left (T := T) (A := A) (s := s) p.reverse
  obtain ⟨v₂, hv₂, e₂⟩ := h.exists_isAfter_left (T := T) (A := A) (s' := s') (z := z) p
  have hv₁ := h.isAfter_right (T := T) (A := A) (s' := s') (z := z) p'
  have hy₂ := h.isBefore_right (T := T) (A := A) (s := s) p'.reverse
  rw [List.reverse_reverse] at e₁ hy₂
  have hx := (exists_isAfter inn out T A s' z p p').choose_spec
  have start {g g' f f' : List L} {y v : E} (hy : IsBefore inn out T A s g g' y)
      (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ f = p)
      (hp' : g'.reverse ++ f' = p') := map_eq_start h hz hs hs' w hc hk hy hv hp hp' hx
  have first : w (y₁ * (↑(T ^ leftExp inn out s p.reverse [] []) *
      (T * ((p'.map A).prod * (↑T⁻¹ * z))))) = ((q ^ s : kˣ) : k) • pairing T A z w p p' := by
    have h₁ := zpow_mul_of_smul hT (-1)
    rw [zpow_neg_one, zpow_neg_one] at h₁
    rw [← mul_assoc, e₁, h₁, mul_assoc, map_zpow_mul hw]
    simp only [mul_smul_comm, map_smul, smul_smul, ← Units.val_mul]
    rw [zpow_add_one, mul_inv_cancel_right, pairing]
  have last : w (T * (p'.map A).prod * ↑T⁻¹ * (↑(T ^ leftExp inn out s [] p p'.reverse) * v₂)) =
      ((q ^ (-s') : kˣ) : k) • pairing T A z w p' p := by
    have h₁ : rightExp inn out s' [] p [] = 2 + (-1 - pathSign out inn 1 s' p []) := by
      rw [rightExp, orderSign_zero_one]
      ring
    rw [map_leftExp h hz hs hs' w hc hy₂ hv₂ rfl (by simp), h₁, ← zpow_mul_zpow, e₂,
      zpow_mul_of_smul hT]
    simp only [mul_smul_comm, map_smul, mul_assoc, hw, smul_smul, ← Units.val_mul]
    rw [← zpow_neg_one, zpow_mul_zpow, pairing, show (-1 + 2 : ℤ) = 1 by rfl, zpow_one,
      ← zpow_add_one, show -1 - s' + 1 = -s' by ring]
  have h₁ := start hy₁ hv₁ (by simp) rfl
  have h₂ := start hy₂ hv₂ rfl (by simp)
  rw [first] at h₁
  rw [last] at h₂
  exact ⟨(start hy hv hp hp').trans h₁.symm, h₁.trans h₂.symm⟩

variable [Finite L] {l : List L → ℝ} (hl : IsWeight inn out l)
include hl

/-- All words of two paths are combinations of pairs of paths that do not have a greater weight. -/
theorem map_mem_span {s s' : ℤ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    {g g' f f' : List L} {y v : E} (hy : IsBefore inn out T A s g g' y)
    (hv : IsAfter inn out T A s' z f f' v) :
    w (y * (↑(T ^ leftExp inn out s g f g') * v)) ∈ Submodule.span k {x | ∃ r r', l r + l r' ≤
      l (g.reverse ++ f) + l (g'.reverse ++ f') ∧ pairing T A z w r r' = x} := by
  obtain ⟨rank, hrank⟩ := exists_rank hl.length_le
  obtain ⟨n, hn⟩ : ∃ n, rank (l (g.reverse ++ f) + l (g'.reverse ++ f')) = n := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, endCrossings inn out s s' (g.reverse ++ f) (g'.reverse ++ f') = m :=
    ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing s s' g g' f f' y v m with
  | _ n ihn =>
  induction m using Nat.strong_induction_on generalizing s s' g g' f f' y v with
  | _ m ihm =>
  set N := Submodule.span k {x | ∃ r r', l r + l r' ≤
      l (g.reverse ++ f) + l (g'.reverse ++ f') ∧ pairing T A z w r r' = x} with hN
  have hle {r r' : List L} (hr : l r + l r' ≤ l (g.reverse ++ f) + l (g'.reverse ++ f')) :
      Submodule.span k {x | ∃ t t', l t + l t' ≤ l r + l r' ∧ pairing T A z w t t' = x} ≤ N :=
    Submodule.span_mono fun x ⟨t, t', ht, e⟩ => ⟨t, t', ht.trans hr, e⟩
  have hs₀ : -s = 1 ∨ -s = -1 := by omega
  have lower {g₁ g₁' f₁ f₁' : List L} {y v : E} (hy : IsBefore inn out T A s g₁ g₁' y)
      (hv : IsAfter inn out T A s' z f₁ f₁' v)
      (hlt : l (g₁'.reverse ++ f₁) + l (g₁.reverse ++ f₁') <
        l (g.reverse ++ f) + l (g'.reverse ++ f')) :
      w (y * (↑(T ^ orderSign (place inn out 0 g₁) (place out inn 1 f₁)) * v)) ∈ N := by
    obtain ⟨i, y', hy', e⟩ := h.exists_eq_swap hw hy f₁ v
    rw [e]
    exact N.smul_mem _ (hle hlt.le (ihn _ (hn ▸ hrank _ _ _ hlt) hs₀ hs' hy' hv rfl _ rfl))
  have hc ⦃g₁ g₁' f₁ f₁' : List L⦄ ⦃y v : E⦄ (hy : IsBefore inn out T A s g₁ g₁' y)
      (hv : IsAfter inn out T A s' z f₁ f₁' v) (hp : g₁.reverse ++ f₁ = g.reverse ++ f)
      (hp' : g₁'.reverse ++ f₁' = g'.reverse ++ f')
      (hne : leftExp inn out s g₁ f₁ g₁' ≠ rightExp inn out s' g₁ f₁ f₁') :
      (N.mkQ ∘ₗ w) (y * (↑(T ^ orderSign (place inn out 0 g₁) (place out inn 1 f₁)) * v)) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    by_cases hg : g₁ = g₁'
    · subst hg
      obtain ⟨i, y', hy', e⟩ := h.exists_eq_swap hw hy f₁ v
      have h₁ := h.endCrossings_start hs hs' (p := g₁.reverse ++ f₁) (p' := g₁.reverse ++ f₁')
        (by rwa [← sub_ne_zero, ← h.start_eq, sub_ne_zero])
      rw [e]
      refine N.smul_mem _ (hle (by rw [hp, hp']) (ihm _ ?_ hs₀ hs' hy' hv ?_ rfl))
      · rw [← hm, ← hp, ← hp']
        exact h₁
      · rw [hp, hp', hn]
    by_cases hf : f₁ = f₁'
    · subst hf
      obtain ⟨i, y', hy', e⟩ := h.exists_eq_swap hw hy f₁ v
      have h₁ := h.endCrossings_finish hs hs' (p := g₁.reverse ++ f₁) (p' := g₁'.reverse ++ f₁)
        (by
          have h₂ := h.finish_eq (s := s) (s' := s') g₁ g₁' f₁
          simp only [List.reverse_append, List.reverse_reverse]
          rwa [← sub_ne_zero, ← h₂, sub_ne_zero])
      rw [e]
      refine N.smul_mem _ (hle (by rw [hp, hp', add_comm]) (ihm _ ?_ hs₀ hs' hy' hv ?_ rfl))
      · rw [← hm, ← hp, ← hp']
        exact h₁
      · rw [hp, hp', add_comm, hn]
    · exact lower hy hv (hp ▸ hp' ▸ hl.cross hg hf hne)
  have hk ⦃g₁ g₁' f₁ f₁' : List L⦄ ⦃a b : L⦄ ⦃y v : E⦄ (hy : IsBefore inn out T A s g₁ g₁' y)
      (hv : IsAfter inn out T A s' z f₁ f₁' v) (hp : g₁.reverse ++ a :: f₁ = g.reverse ++ f)
      (hp' : g₁'.reverse ++ b :: f₁' = g'.reverse ++ f') :
      (N.mkQ ∘ₗ w) (y * (↑(T ^ orderSign (place inn out 0 g₁) (place out inn 1 f₁)) * v)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (lower hy hv (hp ▸ hp' ▸ hl.cut g₁ g₁' f₁ f₁' a b))
  have e := (map_eq_pairing (w := N.mkQ ∘ₗ w) h hz (fun x => by simp [hw]) hT hs hs' hc hk hy hv rfl
    rfl).1
  have h₁ : w (y * (↑(T ^ leftExp inn out s g f g') * v)) -
      ((q ^ s : kˣ) : k) • pairing T A z w (g.reverse ++ f) (g'.reverse ++ f') ∈ N :=
    (Submodule.Quotient.eq N).1 e
  exact (N.sub_mem_iff_left (N.smul_mem _ (Submodule.subset_span ⟨_, _, le_rfl, rfl⟩))).1 h₁

/-- **Two paths commute** up to a power of `q` and pairs of paths of smaller weight. -/
theorem exists_pairing_sub_mem (p p' : List L) :
    ∃ e : ℤ, pairing T A z w p p' - ((q ^ e : kˣ) : k) • pairing T A z w p' p ∈
      Submodule.span k {x | ∃ r r', l r + l r' < l p + l p' ∧ pairing T A z w r r' = x} := by
  rcases eq_or_ne p p' with rfl | hpp
  · exact ⟨0, by simp⟩
  set N := Submodule.span k {x | ∃ r r', l r + l r' < l p + l p' ∧ pairing T A z w r r' = x}
  obtain ⟨s, hs, hs₁⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ s', leftExp inn out s [] p [] = rightExp inn out s' [] p p' := by
    refine ⟨-orderSign (place out inn 1 p) (place out inn 1 p'), ?_, fun s' => ?_⟩
    · unfold orderSign
      split_ifs <;> simp
    · rw [h.leftExp_nil_eq_iff, pathSign, if_neg hpp, neg_neg]
  obtain ⟨s', hs', hs₁'⟩ : ∃ s' : ℤ, (s' = 1 ∨ s' = -1) ∧
      leftExp inn out s p.reverse [] p'.reverse = rightExp inn out s' p.reverse [] [] := by
    refine ⟨orderSign (place inn out 0 p.reverse) (place out inn 1 []) - orderSign
      (place inn out 0 p.reverse) (place inn out 0 p'.reverse) -
        orderSign (place inn out 0 p'.reverse) (place out inn 1 []), ?_, ?_⟩
    · unfold orderSign
      grind
    · rw [leftExp, rightExp, pathSign, pathSign, if_neg (by simpa using hpp), if_pos rfl]
      ring
  have lower {g g' f f' : List L} {y v : E} (hy : IsBefore inn out T A s g g' y)
      (hv : IsAfter inn out T A s' z f f' v)
      (hlt : l (g'.reverse ++ f) + l (g.reverse ++ f') < l p + l p') :
      (N.mkQ ∘ₗ w) (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0 := by
    obtain ⟨i, y', hy', e⟩ := h.exists_eq_swap hw hy f v
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [e]
    refine N.smul_mem _ (Submodule.span_mono ?_
      (map_mem_span h hz hw hT hl (s := -s) (by omega) hs' hy' hv))
    exact fun x ⟨r, r', hr, e⟩ => ⟨r, r', hr.trans_lt hlt, e⟩
  have hc ⦃g g' f f' : List L⦄ ⦃y v : E⦄ (hy : IsBefore inn out T A s g g' y)
      (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ f = p)
      (hp' : g'.reverse ++ f' = p')
      (hne : leftExp inn out s g f g' ≠ rightExp inn out s' g f f') :
      (N.mkQ ∘ₗ w) (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0 := by
    refine lower hy hv ?_
    rw [← hp, ← hp']
    refine hl.cross (fun hg => hne ?_) (fun hf => hne ?_) hne
    · subst hg
      rw [← sub_eq_zero, h.start_eq, hp, hp', sub_eq_zero, hs₁]
    · subst hf
      have h₂ := h.finish_eq (s := s) (s' := s') g g' f
      rw [← sub_eq_zero, h₂, sub_eq_zero]
      simpa [← hp, ← hp'] using hs₁'
  have hk ⦃g g' f f' : List L⦄ ⦃a b : L⦄ ⦃y v : E⦄ (hy : IsBefore inn out T A s g g' y)
      (hv : IsAfter inn out T A s' z f f' v) (hp : g.reverse ++ a :: f = p)
      (hp' : g'.reverse ++ b :: f' = p') :
      (N.mkQ ∘ₗ w) (y * (↑(T ^ orderSign (place inn out 0 g) (place out inn 1 f)) * v)) = 0 :=
    lower hy hv (hp ▸ hp' ▸ hl.cut g g' f f' a b)
  have hx := (exists_isAfter inn out T A s' z p p').choose_spec
  have e := (map_eq_pairing (w := N.mkQ ∘ₗ w) h hz (fun x => by simp [hw]) hT hs hs' hc hk .nil hx
    rfl rfl).2
  refine ⟨-s + -s', (Submodule.Quotient.eq N).1 ?_⟩
  have e' := congrArg (((q ^ (-s) : kˣ) : k) • ·) e
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
    one_smul] at e'
  exact e'

end Main

end FurtherProofs.QuiverAzumaya
