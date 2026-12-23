/-
The periods of a torus of monomial representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.ComplexStructure.Twist
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.IntegralForms
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Torus

/-!
# Periods of a torus of representations

Translations of the parameter that twist the representations by a character, up to conjugation with
a diagonal matrix, are the periods of a torus of monomial representations.  The parameters of the
forms with trivial phases are such translations, hence the periods span the space of parameters over
the real numbers.  The permutation character gives a period with the translation zero.

## Main definition

* `FurtherTheory.Faithful.InducedTorus.Period`: the periods.

## Main results

* `FurtherTheory.Faithful.InducedTorus.Period.rep_add`: the representation of a translated
  parameter.
* `FurtherTheory.Faithful.InducedTorus.exists_period_of_hasTrivialPhases`,
  `FurtherTheory.Faithful.InducedTorus.Period.hasTrivialPhases`: the translations of the periods are
  the parameters of the forms with trivial phases.
* `FurtherTheory.Faithful.InducedTorus.exists_period_zero`: the stabiliser.
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open scoped MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {σ : RelatorGroup g →* Equiv.Perm (Fin n)}
  {ρ₀ : IrreducibleRep g n d} {ι : RelatorGroup g →* SL(2, ℝ)}

/-- The values at the generators of a twisted representation. -/
theorem holonomy_twistRep_of (χ : Fin g × Fin 2 → ZMod n) (ρ : IrreducibleRep g n d)
    (x : Fin g × Fin 2) : (twistRep χ ρ).holonomy (FreeGroup.of x) =
      exp ((2 * π * (χ x).val / n : ℝ) * I) • ρ.holonomy (FreeGroup.of x) := by
  rw [← values_tuple, ← values_tuple, values, values, tuple_twistRep, Submonoid.coe_mul]
  exact (smul_mul_assoc _ _ _).trans (congrArg _ (one_mul _))

/-- The entries of a monomial representation on the permuted places do not vanish. -/
theorem IsMonomial.apply_ne_zero (h : IsMonomial ρ₀ σ) (w : FreeGroup (Fin g × Fin 2)) (j : Fin n) :
    ρ₀.holonomy w (σ (PresentedGroup.mk _ w) j) j ≠ 0 := fun h0 => by
  have h1 : star (ρ₀.holonomy w) * ρ₀.holonomy w = 1 := mul_eq_one_comm.1 (ρ₀.holonomy_mul_star w)
  have h2 := congrFun (congrFun h1 j) j
  rw [Matrix.mul_apply, Finset.sum_eq_zero fun i _ => ?_, one_apply_eq] at h2
  · exact zero_ne_one h2
  · rcases eq_or_ne i (σ (PresentedGroup.mk _ w) j) with rfl | hi
    · rw [h0, mul_zero]
    · rw [h w i j hi, mul_zero]

namespace InducedTorus

variable (T : InducedTorus ι σ ρ₀)

/-- The representation of the parameter zero. -/
theorem rep_zero : T.rep 0 = ρ₀ :=
  irreducibleRep_ext fun x => by
    rw [T.holonomy_rep, map_zero, funext (formPhase_zero _), ← Pi.zero_def, phaseMatrix_zero,
      one_mul]

/-- A translation of the parameters that twists the representations by a character, up to
conjugation with a diagonal matrix. -/
structure Period where
  /-- The translation. -/
  vec : Fin T.dim → ℂ
  /-- The values of the character at the generators. -/
  character : Fin g × Fin 2 → ZMod n
  /-- The arguments of the diagonal matrix. -/
  arg : Fin n → ℝ
  sum_arg : ∑ j, arg j = 0
  rep_vec : T.rep vec = twistRep character (conjugate ⟨phaseMatrix arg, phaseMatrix_mem sum_arg⟩ ρ₀)

variable {T}

/-- The diagonal matrix of a period. -/
def Period.matrix (p : T.Period) : specialUnitaryGroup (Fin n) ℂ :=
  ⟨phaseMatrix p.arg, phaseMatrix_mem p.sum_arg⟩

/-- **Periodicity**: the representation of a translated parameter. -/
theorem Period.rep_add (p : T.Period) (a : Fin T.dim → ℂ) :
    T.rep (a + p.vec) = twistRep p.character (conjugate p.matrix (T.rep a)) := by
  refine irreducibleRep_ext fun x => ?_
  have h1 := congrArg (fun ρ => ρ.holonomy (FreeGroup.of x)) p.rep_vec
  have h2 : ∀ w, formPhase (T.form (a + p.vec)) w = fun j =>
      formPhase (T.form a) w j + formPhase (T.form p.vec) w j := fun w => funext fun j => by
    rw [map_add, ← one_smul ℝ (T.form a), formPhase_add_smul, one_mul, one_smul]
  simp only [holonomy_twistRep_of, holonomy_conjugate, T.holonomy_rep, Period.matrix] at h1 ⊢
  rw [h2, phaseMatrix_add, mul_assoc, h1, Matrix.mul_smul, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← phaseMatrix_add, ← phaseMatrix_add]
  simp only [add_comm]

/-- The point of the moduli space of a translated parameter. -/
theorem Period.toModuli_rep_add (p : T.Period) (a : Fin T.dim → ℂ) :
    (T.rep (a + p.vec)).toModuli = twistModuli p.character (T.rep a).toModuli := by
  rw [p.rep_add, toModuli_twistRep, toModuli_conjugate]

/-- **The periods of forms with trivial phases.** -/
theorem exists_period [NeZero n] {l : Fin T.dim → ℂ} {M : RelatorGroup g →* Multiplicative ℤ}
    {δ : Fin n → ℝ} (hM : ∀ γ j, ∃ m : ℤ, formPhase (T.form l) γ (σ γ j) =
      2 * π * (m - (M γ).toAdd / n + (δ (σ γ j) - δ j))) :
    ∃ p : T.Period, p.vec = l ∧ ∀ i j, p.arg i - p.arg j = 2 * π * (δ i - δ j) := by
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  refine ⟨⟨l, fun x => ((-(M (PresentedGroup.of x)).toAdd : ℤ) : ZMod n),
    fun j => 2 * π * (δ j - (∑ k, δ k) / n), ?_, irreducibleRep_ext fun x => ?_⟩, rfl,
    fun i j => by ring⟩
  · rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ (NeZero.ne _), sub_self, mul_zero]
  rw [holonomy_twistRep_of, holonomy_conjugate, T.holonomy_rep, star_phaseMatrix]
  simp only [phaseMatrix]
  rw [mul_assoc (Matrix.diagonal _) (ρ₀.holonomy _), T.isMonomial.mul_diagonal,
    ← mul_assoc (Matrix.diagonal _), diagonal_mul_diagonal, ← smul_mul_assoc, ← diagonal_smul]
  congr 2
  funext i
  obtain ⟨i, rfl⟩ := (σ (PresentedGroup.of x)).surjective i
  obtain ⟨m, hm⟩ := hM (PresentedGroup.of x) i
  have h1 : ((((-(M (PresentedGroup.of x)).toAdd : ℤ) : ZMod n).val : ℕ) : ℂ) = _ :=
    congrArg (Int.cast : ℤ → ℂ) ((ZMod.val_intCast (-(M (PresentedGroup.of x)).toAdd)).trans
      (Int.emod_def _ _))
  show exp (formPhase (T.form l) (PresentedGroup.of x) (σ (PresentedGroup.of x) i) * I) =
    exp _ * (exp _ * exp (((-(2 * π * (δ ((σ (PresentedGroup.of x))⁻¹
      (σ (PresentedGroup.of x) i)) - _)) : ℝ) : ℂ) * I))
  rw [hm, ← exp_add, ← exp_add, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
    Complex.exp_eq_exp_iff_exists_int]
  refine ⟨m + -(M (PresentedGroup.of x)).toAdd / n, ?_⟩
  push_cast at h1 ⊢
  rw [h1]
  field_simp
  ring

/-- The parameters of forms with trivial phases are periods. -/
theorem exists_period_of_hasTrivialPhases [NeZero n] {l : Fin T.dim → ℂ}
    (hl : HasTrivialPhases (T.form l)) : ∃ p : T.Period, p.vec = l := by
  obtain ⟨M, δ, hM⟩ := hl
  obtain ⟨p, hp, -⟩ := T.exists_period (M := M) (δ := δ) fun γ j => by simpa using hM γ j
  exact ⟨p, hp⟩

/-- Every period is the parameter of a form with trivial phases. -/
theorem Period.hasTrivialPhases [NeZero n] (p : T.Period) : HasTrivialPhases (T.form p.vec) := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  let M : RelatorGroup g →* Multiplicative ℤ := PresentedGroup.toGroup
    (f := fun x => Multiplicative.ofAdd (-((p.character x).val : ℤ)))
    fun _ hr => hr ▸ lift_surfaceWord_comm mul_comm _
  refine ⟨M, fun j => p.arg j / (2 * π), fun γ => ?_⟩
  have hγ : γ ∈ Subgroup.closure (range PresentedGroup.of) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hγ using Subgroup.closure_induction with
  | mem γ h =>
    obtain ⟨x, rfl⟩ := h
    intro j
    have h1 := congrArg (fun ρ => ρ.holonomy (FreeGroup.of x) (σ (PresentedGroup.of x) j) j)
      p.rep_vec
    simp only [holonomy_twistRep_of, holonomy_conjugate, T.holonomy_rep, star_phaseMatrix] at h1
    simp only [phaseMatrix, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h1
    have h0 : ρ₀.holonomy (FreeGroup.of x) (σ (PresentedGroup.of x) j) j ≠ 0 :=
      T.isMonomial.apply_ne_zero (FreeGroup.of x) j
    have h2 : exp (formPhase (T.form p.vec) (PresentedGroup.of x) (σ (PresentedGroup.of x) j) * I) =
        exp ((2 * π * (p.character x).val / n : ℝ) * I + p.arg (σ (PresentedGroup.of x) j) * I +
          (-p.arg j : ℝ) * I) := mul_right_cancel₀ h0 (h1.trans (by
      rw [exp_add, exp_add, smul_eq_mul]
      ring))
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have hM : (M (PresentedGroup.of x)).toAdd = -((p.character x).val : ℤ) := by
      simp only [M, PresentedGroup.toGroup.of, toAdd_ofAdd]
    have h3 : formPhase (T.form p.vec) (PresentedGroup.of x) (σ (PresentedGroup.of x) j) =
        2 * π * (p.character x).val / n + p.arg (σ (PresentedGroup.of x) j) + -p.arg j +
          m * (2 * π) := by
      simpa [-ZMod.natCast_val] using congrArg Complex.im hm
    refine ⟨m, ?_⟩
    rw [h3, hM, Fintype.card_fin]
    push_cast
    field_simp
    ring
  | one => exact fun j => ⟨0, by simp [formPhase_one]⟩
  | mul γ δ _ _ h h' =>
    intro j
    obtain ⟨m, hm⟩ := h (σ δ j)
    obtain ⟨m', hm'⟩ := h' j
    refine ⟨m + m', ?_⟩
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, formPhase_mul, hm, hm', toAdd_mul]
    push_cast
    ring
  | inv γ _ h =>
    intro j
    obtain ⟨m, hm⟩ := h (σ γ⁻¹ j)
    have h1 := formPhase_mul (T.form p.vec) γ γ⁻¹ (σ γ⁻¹ j)
    rw [mul_inv_cancel, formPhase_one, Pi.zero_apply, hm] at h1
    refine ⟨-m, ?_⟩
    have h2 : σ γ (σ γ⁻¹ j) = j := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]
    rw [h2] at h1
    rw [map_inv M, toAdd_inv, ← sub_eq_zero]
    push_cast
    linear_combination -h1

/-- **The stabiliser**: if the coordinate lines are permuted cyclically, there is a period with the
translation zero, whose diagonal matrix has different entries. -/
theorem exists_period_zero [NeZero n] {M : RelatorGroup g →* Multiplicative ℤ}
    (hM : ∀ γ j, ((σ γ j : ℕ) : ZMod n) = (j : ℕ) + (M γ).toAdd) :
    ∃ p : T.Period, p.vec = 0 ∧ ∀ i j, p.arg i - p.arg j = 2 * π * ((i : ℕ) - (j : ℕ)) / n := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨p, hp, h⟩ := T.exists_period (l := 0) (M := M) (δ := fun j => (j : ℕ) / n) fun γ j => by
    obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((j : ℕ) + (M γ).toAdd) (σ γ j : ℕ) n).1
      (by simpa using (hM γ j).symm)
    have h1 : (((σ γ j : ℕ) : ℤ) : ℝ) - (((j : ℕ) + (M γ).toAdd : ℤ) : ℝ) = ((n * m : ℤ) : ℝ) := by
      exact_mod_cast hm
    refine ⟨-m, ?_⟩
    push_cast at h1 ⊢
    rw [map_zero, formPhase_zero, eq_comm]
    refine mul_eq_zero_of_right _ ?_
    field_simp
    linear_combination h1
  exact ⟨p, hp, fun i j => by rw [h]; ring⟩

end InducedTorus

end FurtherTheory.Faithful
