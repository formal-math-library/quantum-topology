/-
The sheared plane near the line that the shears fix.
-/
import Canon.Lemmas.Hamiltonian.ShearedPlane

/-!
# Shears near their fixed line

The moment map `y² / 2` of the shears vanishes on the line `y = 0`, which the shears fix.  A
function that they fix to first order there is constant on the line.

## Main definitions

* `HamiltonianWitness.restrictLine`: the restriction of functions to the line.

## Main results

* `HamiltonianWitness.mem_radical_span_additiveComoment`: the zero locus of the moment map is the
  line.
* `HamiltonianWitness.derivative_restrictLine`: functions that are invariant modulo the moment map
  are constant on the line.
-/

noncomputable section

open MvPolynomial PoissonPlane

namespace HamiltonianWitness

/-- The points of the additive group at functions on the plane. -/
theorem additiveAction_act (g : additiveGroup.Point) (p : Plane ℂ) :
    additiveAction.act g p = shearAct g p :=
  (additiveAction.act_apply g p).trans (formAction_shear g p)

/-- The restriction of a function to the line `y = 0`. -/
def restrictLine : Plane ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval ![Polynomial.X, 0]

/-- The coordinates on the line. -/
theorem restrictLine_X : restrictLine (X 0) = Polynomial.X ∧ restrictLine (X 1) = 0 := by
  simp [restrictLine]

/-- The shears fix the line. -/
theorem restrictLine_act (g : additiveGroup.Point) (p : Plane ℂ) :
    restrictLine (additiveAction.act g p) = restrictLine p := by
  rw [additiveAction_act]
  refine DFunLike.congr_fun (f := restrictLine.comp (shearAct g))
    (MvPolynomial.algHom_ext fun i ↦ ?_) p
  fin_cases i <;> simp [shearAct, restrictLine]

/-- The derivative along the line. -/
theorem restrictLine_pderiv (p : Plane ℂ) :
    restrictLine (pderiv 0 p) = Polynomial.derivative (restrictLine p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [restrictLine]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    fin_cases i
    · simp [hp, restrictLine_X, mul_comm]
    · simp [restrictLine_X]

/-- The zero locus of the moment map is the line. -/
theorem mem_radical_span_additiveComoment (p : Plane ℂ) :
    p ∈ (Ideal.span (Set.range additiveComoment)).radical ↔ restrictLine p = 0 := by
  constructor
  · rintro ⟨n, hn⟩
    have hle : Ideal.span (Set.range additiveComoment) ≤ RingHom.ker restrictLine :=
      Ideal.span_le.2 (by rintro _ ⟨ξ, rfl⟩; simp [additiveComoment_apply, restrictLine])
    exact eq_zero_of_pow_eq_zero (n := n) ((map_pow _ p n).symm.trans (hle hn))
  · intro h
    have hX : (X 1 : Plane ℂ) ∈ (Ideal.span (Set.range additiveComoment)).radical := by
      obtain ⟨ξ, hξ⟩ := exists_tangent_coordinate
      refine ⟨2, Ideal.subset_span ⟨(2 : ℂ) • ξ, ?_⟩⟩
      rw [map_smul, additiveComoment_apply, hξ]
      simp
    have key : ∀ q : Plane ℂ, q - Polynomial.aeval (X 0) (restrictLine q) ∈
        (Ideal.span (Set.range additiveComoment)).radical := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C a => simp [restrictLine]
      | add q r hq hr => simpa [add_sub_add_comm] using add_mem hq hr
      | mul_X q i hq =>
        fin_cases i
        · simpa [restrictLine, sub_mul] using Ideal.mul_mem_right (X 0) _ hq
        · simpa [restrictLine] using Ideal.mul_mem_left _ q hX
    simpa [h] using key p

/-- A function that the group fixes modulo the moment map is constant on the line. -/
theorem derivative_restrictLine {p : Plane ℂ}
    (hp : ∀ g, additiveAction.act g p - p ∈ Ideal.span (Set.range additiveComoment)) :
    Polynomial.derivative (restrictLine p) = 0 := by
  have hsq : ∀ r ∈ Ideal.span (Set.range additiveComoment), restrictLine (pderiv 1 r) = 0 :=
    fun r hr ↦ by
      induction hr using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨ξ, rfl⟩ := hx
        simp [additiveComoment_apply, restrictLine]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | smul a x hx' hx =>
        have : restrictLine x = 0 := (mem_radical_span_additiveComoment x).1 (Ideal.le_radical hx')
        simp [Derivation.leibniz, hx, this]
  let g : additiveGroup.Point := (Polynomial.aeval (1 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ)
  have hg : g coordinate = 1 := Polynomial.aeval_X (1 : ℂ)
  have h := hsq _ (hp g)
  rw [map_sub, additiveAction_act, (pderiv_shearAct g p).2, hg, map_sub, map_sub,
    ← additiveAction_act, ← additiveAction_act, restrictLine_act, map_mul, restrictLine_act,
    restrictLine_pderiv] at h
  simpa [restrictLine] using h

end HamiltonianWitness
