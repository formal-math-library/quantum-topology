/-
The fusion theory of the tetrahedral group.
-/
import Canon.Lemmas.FusionTheory.Monomial
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The fusion theory of the tetrahedral group

The group of rotations of a tetrahedron has four irreducible representations: three characters,
labelled by `some k`, and the three-dimensional representation, labelled by `none`. The product of
the last one with itself contains it twice, and the exchange of the two factors has a matrix that
is not symmetric in the basis chosen here.

## Main definitions

* `FusionTheory.Tetrahedral.family`: the representations and their splittings.

## Main results

* `FusionTheory.Tetrahedral.qdim_none`: the quantum dimension of the last representation is three.
* `FusionTheory.Tetrahedral.R_true_false`, `FusionTheory.Tetrahedral.R_false_true`: the exchange.
* `FusionTheory.Tetrahedral.topologicalSpin_none`: the topological spin of the last representation is
  one.
-/

namespace FusionTheory.Tetrahedral

/-- The basis of each representation. The three axes of the half-turns are numbered cyclically. -/
abbrev I : Option (ZMod 3) → Type
  | none => ZMod 3
  | some _ => Unit

instance : ∀ a, Fintype (I a)
  | none => inferInstanceAs (Fintype (ZMod 3))
  | some _ => inferInstanceAs (Fintype Unit)

instance : ∀ a, DecidableEq (I a)
  | none => inferInstanceAs (DecidableEq (ZMod 3))
  | some _ => inferInstanceAs (DecidableEq Unit)

/-- The basis of each space of splittings. -/
abbrev V : Option (ZMod 3) → Option (ZMod 3) → Option (ZMod 3) → Type
  | some a, some b, some c => PLift (a + b = c)
  | some _, some _, none => Empty
  | some _, none, some _ => Empty
  | none, some _, some _ => Empty
  | some _, none, none => Unit
  | none, some _, none => Unit
  | none, none, some _ => Unit
  | none, none, none => Bool

instance : ∀ a b c, Fintype (V a b c)
  | some a, some b, some c => inferInstanceAs (Fintype (PLift (a + b = c)))
  | some _, some _, none => inferInstanceAs (Fintype Empty)
  | some _, none, some _ => inferInstanceAs (Fintype Empty)
  | none, some _, some _ => inferInstanceAs (Fintype Empty)
  | some _, none, none => inferInstanceAs (Fintype Unit)
  | none, some _, none => inferInstanceAs (Fintype Unit)
  | none, none, some _ => inferInstanceAs (Fintype Unit)
  | none, none, none => inferInstanceAs (Fintype Bool)

instance : ∀ a b c, DecidableEq (V a b c)
  | some a, some b, some c => inferInstanceAs (DecidableEq (PLift (a + b = c)))
  | some _, some _, none => inferInstanceAs (DecidableEq Empty)
  | some _, none, some _ => inferInstanceAs (DecidableEq Empty)
  | none, some _, some _ => inferInstanceAs (DecidableEq Empty)
  | some _, none, none => inferInstanceAs (DecidableEq Unit)
  | none, some _, none => inferInstanceAs (DecidableEq Unit)
  | none, none, some _ => inferInstanceAs (DecidableEq Unit)
  | none, none, none => inferInstanceAs (DecidableEq Bool)

/-- The coefficients of the splittings. -/
noncomputable def E : ∀ {a b c}, V a b c → I a → I b → I c → ℂ
  | some _, some _, some _, _ => fun _ _ _ => 1
  | some a, none, none, _ => fun _ (j k : ZMod 3) => if j = k then ZMod.toCircle (a * k) else 0
  | none, some b, none, _ => fun (i : ZMod 3) _ (k : ZMod 3) =>
    if i = k then ZMod.toCircle (b * k) else 0
  | none, none, some c, _ => fun (i j : ZMod 3) _ =>
    if i = j then ZMod.toCircle (-(c * i)) / √3 else 0
  | none, none, none, true => fun i j k : ZMod 3 => if i = k + 1 ∧ j = k + 2 then 1 else 0
  | none, none, none, false => fun i j k : ZMod 3 => if i = k + 2 ∧ j = k + 1 then Complex.I else 0

/-- The rotation by a third of a turn (`none`) and the half-turns permute the three axes. -/
def perm : ∀ a, Option (ZMod 3) → Equiv.Perm (I a)
  | none, none => (Equiv.addRight 1 : Equiv.Perm (ZMod 3))
  | none, some _ => Equiv.refl _
  | some _, _ => Equiv.refl _

/-- A half-turn reverses two axes, and a character multiplies by a number. -/
noncomputable def phase : ∀ a, Option (ZMod 3) → I a → Circle
  | none, none => fun _ => 1
  | none, some s => fun i : ZMod 3 => if i = s then 1 else -1
  | some a, none => fun _ => ZMod.toCircle a
  | some _, some _ => fun _ => 1

/-- A half-turn reverses two of the three axes. -/
theorem sign_mul_sign (k s : ZMod 3) : (if k + 1 = s then 1 else -1 : Circle) *
    (if k + 2 = s then 1 else -1) = if k = s then 1 else -1 := by
  obtain rfl | rfl | rfl : s = k ∨ s = k + 1 ∨ s = k + 2 := by
    revert k s
    decide
  · rw [if_neg (by revert s; decide), if_neg (by revert s; decide), if_pos rfl, neg_mul_neg,
      one_mul]
  · rw [if_pos rfl, if_neg (by revert k; decide), if_neg (by revert k; decide), one_mul]
  · rw [if_neg (by revert k; decide), if_pos rfl, if_neg (by revert k; decide), mul_one]

/-- The splittings are morphisms of representations. -/
theorem E_perm {a b c} (ψ : V a b c) (s i j k) : E ψ (perm a s i) (perm b s j) (perm c s k) =
    phase a s i * phase b s j / phase c s k * E ψ i j k := by
  match a, b, c, ψ, s with
  | some _, some _, some _, ⟨h⟩, none =>
    simp only [E, phase, ← h, AddChar.map_add_eq_mul, Circle.coe_mul]
    field_simp [Circle.coe_ne_zero]
  | some _, some _, some _, _, some _ => simp [E, phase]
  | some a, none, none, _, none =>
    simp [E, phase, perm, mul_add, AddChar.map_add_eq_mul, mul_comm]
  | some a, none, none, _, some s =>
    by_cases h : j = k
    · subst h
      simp [E, phase, perm]
    · simp [E, phase, perm, h]
  | none, some b, none, _, none =>
    simp [E, phase, perm, mul_add, AddChar.map_add_eq_mul, mul_comm]
  | none, some b, none, _, some s =>
    by_cases h : i = k
    · subst h
      simp [E, phase, perm]
    · simp [E, phase, perm, h]
  | none, none, some c, _, none =>
    simp only [E, phase, perm, Equiv.coe_addRight, add_left_inj, mul_add, neg_add,
      AddChar.map_add_eq_mul, mul_one, AddChar.map_neg_eq_inv, Circle.coe_mul, Circle.coe_inv]
    rw [mul_ite, mul_zero]
    congr 1
    rw [Circle.coe_one]
    ring
  | none, none, some c, _, some s =>
    by_cases h : i = j
    · subst h
      simp only [E, phase, perm, Equiv.refl_apply]
      split_ifs <;> simp
    · simp [E, phase, perm, h]
  | none, none, none, true, none =>
    simp [E, phase, perm, add_right_comm k 1]
  | none, none, none, false, none =>
    simp [E, phase, perm, add_right_comm k 1]
  | none, none, none, true, some s =>
    by_cases h : i = k + 1 ∧ j = k + 2
    · obtain ⟨rfl, rfl⟩ := h
      simp only [E, phase, perm, Equiv.refl_apply, and_self, if_true, ← Circle.coe_mul,
        sign_mul_sign]
      rw [div_self (Circle.coe_ne_zero _), one_mul]
    · simp [E, phase, perm, h]
  | none, none, none, false, some s =>
    by_cases h : i = k + 2 ∧ j = k + 1
    · obtain ⟨rfl, rfl⟩ := h
      simp only [E, phase, perm, Equiv.refl_apply, and_self, if_true, ← Circle.coe_mul]
      rw [mul_comm (ite (k + 2 = s) _ _), sign_mul_sign, div_self (Circle.coe_ne_zero _), one_mul]
    · simp [E, phase, perm, h]

/-- One of the basis vectors. -/
def base : ∀ a, I a
  | none => (0 : ZMod 3)
  | some _ => ()

/-- The four representations are inequivalent. -/
theorem schur_ne {a b} (A : I a → I b → ℂ) (hab : a ≠ b)
    (hA : ∀ s i j, A (perm a s i) (perm b s j) = phase a s i / phase b s j * A i j) (i j) :
    A i j = 0 := by
  match a, b with
  | none, none => exact (hab rfl).elim
  | some a, some b =>
    have h := hA none i j
    have hne : (ZMod.toCircle a : ℂ) ≠ ZMod.toCircle b := fun h =>
      hab (congrArg some (ZMod.injective_toCircle (Circle.coe_injective h)))
    simp only [perm, phase, Equiv.refl_apply] at h
    by_contra h₀
    exact hne ((div_eq_one_iff_eq (Circle.coe_ne_zero _)).1 ((mul_eq_right₀ h₀).1 h.symm))
  | none, some b =>
    exact self_eq_neg.1 (by simpa [perm, phase] using hA (some (i + 1)) i j)
  | some a, none =>
    exact self_eq_neg.1 (by simpa [perm, phase] using hA (some (j + 1)) i j)

/-- The representations are irreducible. -/
theorem schur_self {a} (A : I a → I a → ℂ)
    (hA : ∀ s i j, A (perm a s i) (perm a s j) = phase a s i / phase a s j * A i j) (i j) :
    A i j = if i = j then A (base a) (base a) else 0 := by
  match a with
  | some a => simp [base]
  | none =>
    split_ifs with h
    · subst h
      have h (k : ZMod 3) : A (k + 1) (k + 1) = A k k := by simpa [perm, phase] using hA none k k
      obtain rfl | rfl | rfl :
          i = (0 : ZMod 3) ∨ i = (0 : ZMod 3) + 1 ∨ i = (0 : ZMod 3) + 1 + 1 := by
        revert i
        decide
      · rfl
      · exact h 0
      · exact (h _).trans (h 0)
    · exact self_eq_neg.1 (by simpa [perm, phase, Ne.symm h] using hA (some i) i j)

/-- The splittings are orthonormal. -/
theorem orthonormal {a b c} (ψ ψ' : V a b c) :
    ∑ i, ∑ j, star (E ψ i j (base c)) * E ψ' i j (base c) = if ψ = ψ' then 1 else 0 := by
  match a, b, c, ψ, ψ' with
  | some _, some _, some _, ⟨_⟩, ⟨_⟩ => simp [E]
  | some a, none, none, (), () => simp [E, base]
  | none, some b, none, (), () => simp [E, base]
  | none, none, some c, (), () =>
    have h (i j : ZMod 3) : star (if i = j then (ZMod.toCircle (-(c * i)) : ℂ) / √3 else 0) *
        (if i = j then (ZMod.toCircle (-(c * i)) : ℂ) / √3 else 0) =
          if i = j then 1 / 3 else 0 := by
      split_ifs
      · rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Circle.coe_inv_eq_conj,
          Circle.coe_inv, div_mul_div_comm, inv_mul_cancel₀ (Circle.coe_ne_zero _),
          ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_three, Complex.ofReal_ofNat]
      · rw [mul_zero]
    simp only [E, h]
    simp
  | none, none, none, true, true => simp [E, base, ite_and]
  | none, none, none, true, false =>
    simp [E, base, ite_and, show (1 : ZMod 3) ≠ 2 by decide]
  | none, none, none, false, true =>
    simp [E, base, ite_and, show (2 : ZMod 3) ≠ 1 by decide]
  | none, none, none, false, false => simp [E, base, ite_and]

/-- The products of two representations are the sums of the splittings. -/
theorem card_eq (a b : Option (ZMod 3)) : ∑ c, Fintype.card (V a b c) * Fintype.card (I c) =
    Fintype.card (I a) * Fintype.card (I b) := by
  revert a b
  decide

/-- The four irreducible representations, with bases of the spaces of splittings. -/
noncomputable def family : MonomialFamily (Option (ZMod 3)) where
  S := Option (ZMod 3)
  I := I
  base := base
  perm := perm
  phase := phase
  schur_ne := schur_ne
  schur_self := schur_self
  V := V
  E := E
  E_perm := E_perm
  orthonormal := orthonormal
  card_eq := card_eq
  one := some 0
  dual := Option.map Neg.neg
  unitL
    | none => ()
    | some a => ⟨add_zero a⟩
  unitR
    | none => ()
    | some a => ⟨zero_add a⟩
  cup
    | none => ()
    | some a => ⟨add_neg_cancel a⟩
  cupRev
    | none => ()
    | some a => ⟨neg_add_cancel a⟩
  unitL_unique
    | none, _ => rfl
    | some _, _ => rfl
  unitR_unique
    | none, _ => rfl
    | some _, _ => rfl
  vacuum_right
    | none, none, _ => rfl
    | some a, some b, ⟨h⟩ => congrArg some ((add_zero a).symm.trans h)
  vacuum_left
    | none, none, _ => rfl
    | some a, some b, ⟨h⟩ => congrArg some ((zero_add a).symm.trans h)
  eq_base_one _ := rfl
  E_unitL
    | none, _, _, _ => by simp [E]
    | some _, _, _, _ => by simp [E]
  E_unitR
    | none, _, _, _ => by simp [E]
    | some _, _, _, _ => by simp [E]
  duality
    | none => by simp [E, base]
    | some _ => by simp [E]

/-- The three-dimensional representation has quantum dimension three. -/
theorem qdim_none : family.theory.qdim none = 3 := by
  have h : ∑ j : I none, star (E (c := some 0) () j (base none) ()) *
      E (c := some 0) () (base none) j () = 1 / 3 := by
    simp [E, base, ← mul_inv, ← Complex.ofReal_mul]
  exact (congrArg (fun z : ℂ => ‖z‖⁻¹) ((MonomialFamily.F_cup (D := family) none).trans h)).trans
    (by norm_num)

/-- An entry of the exchange of two factors. -/
theorem R_apply {a b c} (ψ : V a b c) (ψ' : V b a c) : family.R a b c ψ ψ' =
    ∑ j, ∑ i, star (E ψ' j i (base c)) * E ψ i j (base c) :=
  MonomialFamily.R_apply (D := family) ψ ψ'

/-- The exchange takes the first splitting of the three-dimensional representation to a multiple of
the second one. -/
theorem R_true_false : family.braiding.R none none none true false = -Complex.I :=
  (R_apply (a := none) (b := none) (c := none) true false).trans (by simp [E, base, ite_and])

/-- The exchange takes the second splitting of the three-dimensional representation to a multiple of
the first one: the matrix of the exchange is not symmetric. -/
theorem R_false_true : family.braiding.R none none none false true = Complex.I :=
  (R_apply (a := none) (b := none) (c := none) false true).trans (by simp [E, base, ite_and])

/-- The characters have quantum dimension one. -/
theorem qdim_some (k : ZMod 3) : family.theory.qdim (some k) = 1 := by
  have h : ∑ j : I (some (-k)), star (E (a := some (-k)) (b := some k) (c := some 0)
      ⟨neg_add_cancel k⟩ j (base (some k)) ()) *
      E (a := some k) (b := some (-k)) (c := some 0) ⟨add_neg_cancel k⟩ (base (some k)) j () = 1 := by
    simp [E]
  exact (congrArg (fun z : ℂ => ‖z‖⁻¹) ((MonomialFamily.F_cup (D := family) (some k)).trans h)).trans
    (by norm_num)

/-- The exchange of two copies of the three-dimensional representation is trivial on the splittings
of a character. -/
theorem R_some (k : ZMod 3) : family.braiding.R none none (some k) () () = 1 := by
  refine (R_apply (a := none) (b := none) (c := some k) () ()).trans
    (Eq.trans ?_ ((orthonormal (a := none) (b := none) (c := some k) () ()).trans (if_pos rfl)))
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl ?_
  by_cases h : i = j
  · subst h
    rfl
  · simp [E, h, Ne.symm h]

/-- The diagonal entries of the exchange on the two splittings of the three-dimensional
representation vanish. -/
theorem R_self (b : Bool) : family.braiding.R none none none b b = 0 := by
  refine (R_apply (a := none) (b := none) (c := none) b b).trans ?_
  cases b <;> simp [E, base, ite_and, show (1 : ZMod 3) ≠ 2 by decide,
    show (2 : ZMod 3) ≠ 1 by decide]

/-- The trace of the exchange on the two splittings of the three-dimensional representation into two
copies of itself vanishes. -/
theorem trace_R_none : (family.braiding.R none none none).trace = 0 :=
  Finset.sum_eq_zero fun b _ => R_self b

/-- The topological spin of the three-dimensional representation is one: the three characters
contribute one each, and the two splittings into two copies of itself nothing. -/
theorem topologicalSpin_none : family.theory.topologicalSpin family.braiding none = 1 := by
  have h (k : ZMod 3) : (family.braiding.R none none (some k)).trace = 1 :=
    (Finset.sum_singleton _ ()).trans (R_some k)
  rw [topologicalSpin, Fintype.sum_option, trace_R_none, qdim_none]
  simp only [h, qdim_some]
  simp

end FusionTheory.Tetrahedral
