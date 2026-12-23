/-
The forms of the vector fields that are invariant under the twists.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.HeisenbergExistence
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusEntries
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusPeriod
import Canon.Lemmas.FurtherProofs.LaszloRigidity.Reducible

/-!
# The forms of invariant vector fields

A vector field on the moduli space that is invariant under the twists has the conjugate holomorphic
forms at representations that are conjugate to twists of each other.  A monomial representation that
rotates the coordinate lines is conjugate to one of its twists by the clock matrix, so the form is
diagonal there.

## Main results

* `LaszloRigidity.eqOn_conjugate_of_invariant`
* `LaszloRigidity.apply_eq_zero_of_isMonomial`: the forms at monomial representations.
* `LaszloRigidity.exists_permutedForm`: diagonal forms are permuted forms.
-/

open Complex FlatConnection Function Matrix QuantumRep.SUn Set
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

/-! ### The clock matrix -/

section Clock

variable {g n : ℕ} [NeZero n] {d : ZMod n} {x : Fin g × Fin 2} {ρ : IrreducibleRep g n d}

/-- The arguments of the clock matrix, with sum zero. -/
def clockArg (n : ℕ) [NeZero n] (j : Fin n) : ℝ :=
  2 * Real.pi * (ZMod.finEquiv n j).val / n - (∑ l, 2 * Real.pi * (ZMod.finEquiv n l).val / n) / n

/-- The clock matrix. -/
def clock (n : ℕ) [NeZero n] : specialUnitaryGroup (Fin n) ℂ :=
  ⟨phaseMatrix (clockArg n), phaseMatrix_mem (by
    simp only [clockArg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_cancel₀ _ (NeZero.ne _), sub_self])⟩

/-- The clock matrix multiplies the entries of a matrix with roots of unity. -/
theorem clock_mul_mul_star_apply (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ((clock n).1 * A * star (clock n).1) i j =
      ZMod.toCircle (ZMod.finEquiv n i - ZMod.finEquiv n j) * A i j := by
  have h1 : (ZMod.toCircle (ZMod.finEquiv n i - ZMod.finEquiv n j) : ℂ) =
      exp ((clockArg n i - clockArg n j : ℝ) * I) := by
    rw [AddChar.map_sub_eq_div, Circle.coe_div, ZMod.toCircle_apply, ZMod.toCircle_apply, ← exp_sub,
      clockArg, clockArg]
    congr 1
    push_cast
    ring
  change (phaseMatrix (clockArg n) * A * star (phaseMatrix (clockArg n))) i j = _
  rw [h1, star_phaseMatrix, phaseMatrix, phaseMatrix, mul_diagonal, diagonal_mul, mul_right_comm,
    ← exp_add]
  push_cast
  ring_nf

/-- **A monomial representation is conjugate to one of its twists** by the clock matrix. -/
theorem conjugate_clock_twistRep (hρ : IsMonomial ρ (rotationHom n x)) :
    conjugate (clock n) (twistRep (Pi.single x (-1)) ρ) = ρ := irreducibleRep_ext fun y => by
  ext i j
  rw [holonomy_conjugate, clock_mul_mul_star_apply, holonomy_twistRep_of, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hi : i = rotationHom n x (PresentedGroup.of y) j
  · have h1 : ZMod.finEquiv n i = ZMod.finEquiv n j - (Pi.single x (-1) : _ → ZMod n) y := by
      rw [hi, finEquiv_rotationHom, exponentSum_of]
      rcases eq_or_ne y x with rfl | hy
      · simp
      · simp [hy]
    have h2 : exp ((2 * Real.pi * ((Pi.single x (-1) : _ → ZMod n) y).val / n : ℝ) * I) =
        ZMod.toCircle ((Pi.single x (-1) : _ → ZMod n) y) := by
      rw [ZMod.toCircle_apply]
      congr 1
      push_cast
      ring
    rw [h2, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, h1, sub_sub_cancel_left,
      neg_add_cancel, AddChar.map_zero_eq_one, Circle.coe_one, one_mul]
  · rw [hρ (FreeGroup.of y) i j hi, mul_zero, mul_zero]

end Clock

/-! ### The forms -/

/-- A diagonal holomorphic form at a monomial representation is a permuted form. -/
theorem exists_permutedForm {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
    {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ : IrreducibleRep g n d}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) (hρ : IsMonomial ρ σ)
    {ψ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hψ : IsAdjointDifferential h ρ ψ)
    (h0 : ∀ z ∈ upperHalfPlaneSet, ∀ i j, i ≠ j → ψ z i j = 0) :
    ∃ q : permutedForms ι σ, ∀ z ∈ upperHalfPlaneSet, ψ z = diagonal (q.1 z) := by
  let q : ℂ → Fin n → ℂ := upperHalfPlaneSet.indicator fun z i => ψ z i i
  have hqz : ∀ {z}, z ∈ upperHalfPlaneSet → ψ z = diagonal (q z) := fun {z} hz => by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [q, hz]
    · rw [diagonal_apply_ne _ hij, h0 z hz i j hij]
  refine ⟨⟨q, differentiableOn_pi.2 fun i => (hψ.1 i i).congr fun z hz => ?_, fun z => ?_,
    fun γ z hz i => ?_, fun z hz => indicator_of_notMem hz _⟩, fun z hz => hqz hz⟩
  · exact congrFun (indicator_of_mem hz _) i
  · by_cases hz : z ∈ upperHalfPlaneSet
    · rw [← hψ.2.1 ⟨z, hz⟩, ← trace_diagonal, ← hqz hz]
    · simp [q, hz]
  · obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
    have h1 := hρ.entry_moebius hι hψ w hz i i
    have h2 := hρ.conj_apply w 1 i i
    rw [mul_one, ρ.holonomy_mul_star, one_apply_eq, one_apply_eq, mul_one] at h2
    rw [← h2, one_mul, deriv_moebius_eq _ hz, inv_mul_eq_iff_eq_mul₀
      (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), hqz hz, hqz (moebius_mem _ hz),
      diagonal_apply_eq, diagonal_apply_eq] at h1
    exact h1

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
  (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
  {X : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n))}
  (hX : ∀ χ m, dSelf (𝓡 (moduliDim g n)) (twistModuli χ) m (X m) = X (twistModuli χ m))
  {ρ ρ' : IrreducibleRep g n d} {b b' : ℂ → Matrix (Fin n) (Fin n) ℂ}

include hA hg hX

/-- The forms of an invariant vector field are carried to each other by twists and
conjugations. -/
theorem isTangentForm_conjugate_twist (hb : IsTangentForm h ρ (X ρ.toModuli) b)
    (χ : Fin g × Fin 2 → ZMod n) (k : specialUnitaryGroup (Fin n) ℂ) :
    IsTangentForm h (conjugate k (twistRep χ ρ)) (X (conjugate k (twistRep χ ρ)).toModuli)
      fun z => k.1 * b z * star k.1 := by
  obtain ⟨L, hL⟩ := hA.exists_isTangentMap (by lia) (conjugate k (twistRep χ ρ))
  have h1 := (hb.twist hA (by lia) χ).conjugate k hL
  rw [toModuli_conjugate, toModuli_twistRep, ← hX]
  exact h1

include hh

/-- **The holomorphic forms of an invariant vector field** at representations that are conjugate to
twists of each other are conjugate. -/
theorem eqOn_conjugate_of_invariant {χ : Fin g × Fin 2 → ZMod n}
    {k : specialUnitaryGroup (Fin n) ℂ} (hρ : ρ' = conjugate k (twistRep χ ρ))
    (hb : IsTangentForm h ρ (X ρ.toModuli) b) (hb' : IsTangentForm h ρ' (X ρ'.toModuli) b')
    (hd : DifferentiableOn ℂ b upperHalfPlaneSet) (hd' : DifferentiableOn ℂ b' upperHalfPlaneSet) :
    EqOn b' (fun z => k.1 * b z * star k.1) upperHalfPlaneSet := by
  subst hρ
  exact hb'.eqOn hg hh (isTangentForm_conjugate_twist hA hg hX hb χ k) hd'
    ((hd.const_mul k.1).mul_const (star k.1))

/-- **The holomorphic form of an invariant vector field at a monomial representation is
diagonal.** -/
theorem apply_eq_zero_of_isMonomial [NeZero n] {x : Fin g × Fin 2}
    (hρ : IsMonomial ρ (rotationHom n x)) (hb : IsTangentForm h ρ (X ρ.toModuli) b)
    (hd : DifferentiableOn ℂ b upperHalfPlaneSet) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) {i j : Fin n}
    (hij : i ≠ j) : b z i j = 0 := by
  have h1 := congrFun (congrFun (eqOn_conjugate_of_invariant hA hg hh hX
    (conjugate_clock_twistRep hρ).symm hb hb hd hd hz) i) j
  beta_reduce at h1
  rw [clock_mul_mul_star_apply] at h1
  refine (mul_eq_zero.1 (show ((ZMod.toCircle (ZMod.finEquiv n i - ZMod.finEquiv n j) : ℂ) - 1) *
    b z i j = 0 by rw [sub_mul, one_mul, ← h1, sub_self])).resolve_left fun h2 => hij ?_
  have h3 : ZMod.toCircle (ZMod.finEquiv n i - ZMod.finEquiv n j) =
      ZMod.toCircle (0 : ZMod n) := by
    rw [AddChar.map_zero_eq_one]
    exact Circle.ext (by rw [sub_eq_zero.1 h2, Circle.coe_one])
  exact (ZMod.finEquiv n).injective (sub_eq_zero.1 (ZMod.injective_toCircle h3))

end LaszloRigidity

end
