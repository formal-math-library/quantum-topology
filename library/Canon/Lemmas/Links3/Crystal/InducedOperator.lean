/-
Operators on the classes of a lattice, and crystals given by operators.
-/
import Canon.Crystal.Abstract
import Canon.Lemmas.Crystal.MonomialSpan

/-!
# Operators on the classes of a crystal lattice

Let `L` be a lattice, over the ring of the rational functions regular at `q = 0`, in a vector space
over `ℚ(q)`.  An operator that preserves `L` acts on `L / q L`.  When it maps a set `B` of classes
into `B ∪ {0}`, it is an operator as in the definition of a crystal on the set `B`.

## Main definitions

* `Published3.BasisCrystal.onClasses`: the operator on `L / q L`.
* `Published3.BasisCrystal.within`: an element of a set, or `none`.
* `Published3.BasisCrystal.ofOperators`: the crystal with given weights, functions `ε_i` and
  operators.

## Main results

* `Published3.BasisCrystal.isGreatest_pow_apply_ne_zero`,
  `Published3.BasisCrystal.sSup_pow_apply_ne_zero`: how often an operator can be applied to a vector
  before the result is zero.
-/

namespace Published3.BasisCrystal

open scoped Pointwise

section Classes

variable {V : Type*} [AddCommGroup V] [Module (RatFunc ℚ) V]
  {L : Submodule Crystal.regularAtZero V} (T : Module.End (RatFunc ℚ) V)

/-- The operator on `L / q L` induced by an operator `T` that preserves the lattice `L`: it sends
the class of `x` to the class of `T x`. -/
noncomputable def onClasses (hT : ∀ x ∈ L, T x ∈ L) :
    Module.End Crystal.regularAtZero
      (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) :=
  Submodule.mapQ _ _ ((T.restrictScalars Crystal.regularAtZero).restrict hT)
    fun _ hx => Crystal.apply_mem_X_smul T hT hx

/-- The induced operator sends the class of `x` to the class of `T x`. -/
theorem onClasses_mk (hT : ∀ x ∈ L, T x ∈ L) (x : L) :
    onClasses T hT (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨T x, hT x x.2⟩ :=
  rfl

/-- The powers of `T` preserve the lattice. -/
theorem pow_apply_mem (hT : ∀ x ∈ L, T x ∈ L) (k : ℕ) (x : V) (hx : x ∈ L) : (T ^ k) x ∈ L := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hT _ ih

/-- The powers of the induced operator are induced by the powers of `T`. -/
theorem onClasses_pow_mk (hT : ∀ x ∈ L, T x ∈ L) (k : ℕ) (x : L) :
    (onClasses T hT ^ k) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨(T ^ k) x, pow_apply_mem T hT k x x.2⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, onClasses_mk]
    refine congrArg _ (Subtype.ext ?_)
    change T ((T ^ k) x) = (T ^ (k + 1)) x
    rw [pow_succ', Module.End.mul_apply]

end Classes

section Within

variable {X : Type*} (B : Set X)

open scoped Classical in
/-- The element `x` as an element of the set `B`, and `none` when it does not lie in `B`. -/
noncomputable def within (x : X) : Option B :=
  if h : x ∈ B then some ⟨x, h⟩ else none

theorem within_eq_some_iff {x : X} {b : B} : within B x = some b ↔ x = b := by
  unfold within
  split_ifs with h
  · exact Option.some_inj.trans Subtype.ext_iff
  · exact ⟨fun h' => absurd h' (by simp), fun h' => absurd (h' ▸ b.2) h⟩

theorem within_eq_none_iff {x : X} : within B x = none ↔ x ∉ B := by
  unfold within
  split_ifs with h <;> simp [h]

end Within

section Length

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (T : Module.End R M) {x : M}

/-- If a power of `T` kills the vector `x`, which is not zero, then the supremum of the numbers `k`
with `T ^ k x ≠ 0` is the largest of them. -/
theorem isGreatest_pow_apply_ne_zero (hx : x ≠ 0) (hT : ∃ n : ℕ, (T ^ n) x = 0) :
    IsGreatest {k : ℕ | (T ^ k) x ≠ 0} (sSup {k : ℕ | (T ^ k) x ≠ 0}) := by
  obtain ⟨n, hn⟩ := hT
  have hb : BddAbove {k : ℕ | (T ^ k) x ≠ 0} := ⟨n, fun k hk => by
    by_contra hkn
    refine hk ?_
    rw [← Nat.sub_add_cancel (Nat.le_of_lt (not_le.mp hkn)), pow_add, Module.End.mul_apply, hn,
      map_zero]⟩
  exact ⟨Nat.sSup_mem ⟨0, by simpa using hx⟩ hb, fun k hk => le_csSup hb hk⟩

/-- If `T x` is not zero and a power of `T` kills `x`, then `T` can be applied to `x` once more than
to `T x`. -/
theorem sSup_pow_apply_ne_zero (hx : T x ≠ 0) (hT : ∃ n : ℕ, (T ^ n) x = 0) :
    sSup {k : ℕ | (T ^ k) x ≠ 0} = sSup {k : ℕ | (T ^ k) (T x) ≠ 0} + 1 := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h, map_zero])
  have h1 := isGreatest_pow_apply_ne_zero T hx0 hT
  have h2 := isGreatest_pow_apply_ne_zero T hx (hT.imp fun n hn => by
    rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply, hn, map_zero])
  refine h1.unique ⟨?_, fun k hk => ?_⟩
  · have h := h2.1
    rwa [Set.mem_ofPred_eq, ← Module.End.mul_apply, ← pow_succ] at h
  · cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      refine Nat.succ_le_succ (h2.2 ?_)
      rwa [Set.mem_ofPred_eq, pow_succ, Module.End.mul_apply] at hk

end Length

section OfOperators

variable {I P B : Type*} [AddCommGroup P] {α : I → P} {h : I → P →+ ℤ}

/-- The crystal on the set `B` with weights `wt`, functions `ε_i` with values in the natural
numbers, operators `ẽ_i = e i` and `f̃_i = f i`, and `φ_i(b) = ε_i(b) + ⟨h_i, wt b⟩`.  It is enough
that `f̃_i b = b'` exactly when `ẽ_i b' = b`, and that `ẽ_i` raises the weight by `α_i` and lowers
`ε_i` by one; here `⟨h_i, α_i⟩ = 2` for all `i`. -/
def ofOperators (hα : ∀ i, h i (α i) = 2) (wt : B → P) (ε : I → B → ℕ) (e f : I → B → Option B)
    (hef : ∀ i b b', f i b = some b' ↔ e i b' = some b)
    (hwt : ∀ i b b', e i b = some b' → wt b' = wt b + α i)
    (hε : ∀ i b b', e i b = some b' → ε i b = ε i b' + 1) : AbstractCrystal α h B where
  wt := wt
  ε i b := ((ε i b : ℤ) : WithBot ℤ)
  φ i b := ((ε i b + h i (wt b) : ℤ) : WithBot ℤ)
  e := e
  f := f
  φ_eq_ε_add _ _ := rfl
  wt_of_e := hwt
  ε_of_e i b b' hb := by
    rw [hε i b b' hb, ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    push_cast
    ring
  φ_of_e i b b' hb := by
    rw [hε i b b' hb, hwt i b b' hb, map_add, hα, ← WithBot.coe_one, ← WithBot.coe_add,
      WithBot.coe_inj]
    push_cast
    ring
  wt_of_f i b b' hb := by
    rw [hwt i b' b ((hef i b b').1 hb), add_sub_cancel_right]
  ε_of_f i b b' hb := by
    rw [hε i b' b ((hef i b b').1 hb), ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    push_cast
    ring
  φ_of_f i b b' hb := by
    rw [hε i b' b ((hef i b b').1 hb), hwt i b' b ((hef i b b').1 hb), map_add, hα,
      ← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_inj]
    push_cast
    ring
  f_eq_some_iff := hef
  e_eq_none_of_φ _ _ hb := absurd hb WithBot.coe_ne_bot
  f_eq_none_of_φ _ _ hb := absurd hb WithBot.coe_ne_bot

end OfOperators

end Published3.BasisCrystal
