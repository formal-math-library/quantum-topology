import Canon.Lemmas.SpineCalculus.Dilogarithm.ChargeGauge

/-!
# The entries of the symmetrised quantum dilogarithm

The proofs on quantum hyperbolic invariants compute with `SpineCalculus.Dilogarithm.dilogEntry`, a
function of a sign, three complex numbers and two integers.  The official symmetrised quantum
dilogarithm `QuantumHyperbolic.symDilog` belongs to a charged tetrahedron with roots of the
numerators of its moduli under one determination of the root.  The first is the second at the index,
the roots and the charges of the tetrahedron.  Each sign, each pair of charges and each triple of
non-zero numbers whose `N`-th powers have sum zero, and are equal only for equal numbers, belong to
a charged tetrahedron.

## Main statements

* `Supplements.exists_determination`: numbers that are values of one determination of the root.
* `Published2.Links.QuantumHyperbolic.dilogEntry_eq_symDilog`
* `Published2.Links.QuantumHyperbolic.exists_symDilog_eq`
-/

open QuantumHyperbolic SpineCalculus.Dilogarithm TuraevViro

/-- If equal `N`-th powers come from equal numbers `q i` only, then one function takes every number
to an `N`-th root of it and the `N`-th power of each `q i` to `q i`. -/
theorem Supplements.exists_determination {ι : Type*} {N : ℕ} [NeZero N] (q : ι → ℂ)
    (hq : ∀ i j, q i ^ N = q j ^ N → q i = q j) :
    ∃ r : ℂ → ℂ, (∀ p, r p ^ N = p) ∧ ∀ i, r (q i ^ N) = q i := by
  classical
  choose f hf using fun p : ℂ => IsAlgClosed.exists_pow_nat_eq p (NeZero.pos N)
  refine ⟨fun p => if hp : ∃ i, q i ^ N = p then q hp.choose else f p, fun p => ?_, fun i => ?_⟩
  · beta_reduce
    split_ifs with hp
    exacts [hp.choose_spec, hf p]
  · have hp : ∃ j, q j ^ N = q i ^ N := ⟨i, rfl⟩
    exact (dif_pos hp).trans (hq _ _ hp.choose_spec)

namespace Published2.Links.QuantumHyperbolic

variable {N : ℕ} [NeZero N]

/-- At the index, the roots and the charges of a charged tetrahedron the entry that the proofs use
is the official entry of its symmetrised quantum dilogarithm. -/
theorem dilogEntry_eq_symDilog (D : ChargedTetrahedron) (q : D.Roots N) (α β γ δ : ZMod N) :
    dilogEntry N (D.index = 1) q.root (D.edgeCharge 0) (D.edgeCharge 1) α β γ δ =
      symDilog N D q α β γ δ := by
  rw [symDilog_eq, show q.turn 1 = q.root from funext fun _ => one_mul _]

/-- The charges of the edges of a tetrahedron with charges `c₀`, `c₁` at its edges `v₀v₁` and
`v₁v₂`. -/
def chargeOf (c₀ c₁ : ℤ) (s : TetEdge) : ℤ :=
  if s.1 = {0, 1} ∨ s.1 = {2, 3} then c₀ else if s.1 = {1, 2} ∨ s.1 = {0, 3} then c₁
  else 1 - c₀ - c₁

/-- Opposite edges get the same charge. -/
theorem chargeOf_eq (c₀ c₁ : ℤ) (s s' : TetEdge) (h : Disjoint s.1 s'.1) :
    chargeOf c₀ c₁ s = chargeOf c₀ c₁ s' := by
  have key : ∀ s s' : TetEdge, Disjoint s.1 s'.1 →
      ((s.1 = {0, 1} ∨ s.1 = {2, 3}) ↔ (s'.1 = {0, 1} ∨ s'.1 = {2, 3})) ∧
        ((s.1 = {1, 2} ∨ s.1 = {0, 3}) ↔ (s'.1 = {1, 2} ∨ s'.1 = {0, 3})) := by
    decide
  rw [chargeOf, chargeOf, if_congr (key s s' h).1 rfl (if_congr (key s s' h).2 rfl rfl)]

/-- The charged tetrahedron with its vertices in increasing order that has a given index, given
roots of the numerators of its moduli and given charges at its first two edges. -/
noncomputable def tetrahedronOf (ε : ℤˣ) (q : Fin 3 → ℂ) (hq : ∀ j, q j ≠ 0)
    (h : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (c₀ c₁ : ℤ) : ChargedTetrahedron where
  orientation := ε
  rank := 1
  modulus j := -(q (j + 1) ^ N) / q (j + 2) ^ N
  modulus_ne_zero j := div_ne_zero (neg_ne_zero.2 (pow_ne_zero _ (hq _))) (pow_ne_zero _ (hq _))
  modulus_succ j := by
    have hj : q j ^ N + q (j + 1) ^ N + q (j + 2) ^ N = 0 := by
      fin_cases j
      · exact h
      · exact (by ring : q 1 ^ N + q 2 ^ N + q 0 ^ N = q 0 ^ N + q 1 ^ N + q 2 ^ N).trans h
      · exact (by ring : q 2 ^ N + q 0 ^ N + q 1 ^ N = q 0 ^ N + q 1 ^ N + q 2 ^ N).trans h
    rw [show j + 1 + 1 = j + 2 by omega, show j + 1 + 2 = j by omega,
      show 1 - -(q (j + 1) ^ N) / q (j + 2) ^ N = -(q j ^ N) / q (j + 2) ^ N by
        rw [eq_div_iff (pow_ne_zero _ (hq _)), sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ (hq _))]
        linear_combination hj, one_div_div, div_neg, neg_div]
  charge := chargeOf c₀ c₁
  charge_opposite := chargeOf_eq c₀ c₁
  charge_sum := by
    change chargeOf c₀ c₁ ⟨{0, 1}, _⟩ + chargeOf c₀ c₁ ⟨{1, 2}, _⟩ + chargeOf c₀ c₁ ⟨{0, 2}, _⟩ = 1
    rw [chargeOf, chargeOf, chargeOf, if_pos (by decide), if_neg (by decide), if_pos (by decide),
      if_neg (by decide), if_neg (by decide)]
    ring

/-- Every sign, every two charges and every three non-zero numbers whose `N`-th powers have sum
zero, and are equal only for equal numbers, are those of a charged tetrahedron, so that the entries
that the proofs use at them are official entries. -/
theorem exists_symDilog_eq (pos : Prop) [Decidable pos] (q : Fin 3 → ℂ) (hq : ∀ j, q j ≠ 0)
    (h : q 0 ^ N + q 1 ^ N + q 2 ^ N = 0) (hinj : ∀ i j, q i ^ N = q j ^ N → q i = q j)
    (c₀ c₁ : ℤ) :
    ∃ (D : ChargedTetrahedron) (r : D.Roots N), r.root = q ∧ (D.index = 1 ↔ pos) ∧
      D.edgeCharge 0 = c₀ ∧ D.edgeCharge 1 = c₁ ∧
        ∀ α β γ δ, dilogEntry N pos q c₀ c₁ α β γ δ = symDilog N D r α β γ δ := by
  let D := tetrahedronOf (if pos then 1 else -1) q hq h c₀ c₁
  obtain ⟨f, hf, hr⟩ := Supplements.exists_determination q hinj
  let r : D.Roots N := ⟨fun j => q j ^ N, h, fun _ => rfl, f, hf⟩
  have hD : D.index = 1 ↔ pos := by
    change (if pos then 1 else -1) * Equiv.Perm.sign 1 = 1 ↔ pos
    split_ifs with hp <;> simp [hp]
  have h₀ : D.edgeCharge 0 = c₀ := by
    change chargeOf c₀ c₁ ⟨{0, 1}, by simp⟩ = c₀
    rw [chargeOf, if_pos (by decide)]
  have h₁ : D.edgeCharge 1 = c₁ := by
    change chargeOf c₀ c₁ ⟨{1, 2}, by simp⟩ = c₁
    rw [chargeOf, if_neg (by decide), if_pos (by decide)]
  refine ⟨D, r, funext hr, hD, h₀, h₁, fun α β γ δ => ?_⟩
  rw [← dilogEntry_eq_symDilog, h₀, h₁, show r.root = q from funext hr]
  congr 1
  exact propext hD.symm

end Published2.Links.QuantumHyperbolic
