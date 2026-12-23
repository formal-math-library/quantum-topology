/-
Tori of monomial representations of a closed surface group.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PermutedForms

/-!
# Tori of monomial representations

The values of a monomial representation permute the coordinate lines.  Multiplied by the diagonal
matrices of the phases of the permuted forms they are again representations.  This is a complex
torus in the moduli space of flat `SU(n)`-connections, on which the connection forms of diagonal
gauge transformations are linear functions of the parameter.

## Main definitions

* `FurtherTheory.Faithful.IsMonomial`: the values permute the coordinate lines.
* `FurtherTheory.Faithful.InducedTorus`: the family of representations, over the permuted forms.
* `FurtherTheory.Faithful.InducedTorus.gauge`: the diagonal gauge transformations.

## Main results

* `FurtherTheory.Faithful.exists_inducedTorus`: the torus through a monomial representation.
* `FurtherTheory.Faithful.InducedTorus.gauge_moebius`: the equivariance of the gauge
  transformations.
-/

open Complex FlatConnection Matrix QuantumRep.SUn Set LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The diagonal unitary matrix with given arguments. -/
def phaseMatrix (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun j => exp (θ j * I)

/-- Phases add under multiplication. -/
theorem phaseMatrix_add (θ η : Fin n → ℝ) :
    phaseMatrix (fun j => θ j + η j) = phaseMatrix θ * phaseMatrix η := by
  simp only [phaseMatrix, diagonal_mul_diagonal, ← exp_add]
  push_cast
  simp only [add_mul]

/-- The matrix of zero phases. -/
@[simp]
theorem phaseMatrix_zero : phaseMatrix (0 : Fin n → ℝ) = 1 := by
  simp [phaseMatrix]

/-- The adjoint has the opposite phases. -/
theorem star_phaseMatrix (θ : Fin n → ℝ) : star (phaseMatrix θ) = phaseMatrix fun j => -θ j := by
  rw [phaseMatrix, star_eq_conjTranspose, diagonal_conjTranspose, phaseMatrix]
  congr 1
  funext j
  simp [← exp_conj]

/-- Phases with sum zero give a special unitary matrix. -/
theorem phaseMatrix_mem {θ : Fin n → ℝ} (h : ∑ j, θ j = 0) :
    phaseMatrix θ ∈ specialUnitaryGroup (Fin n) ℂ := by
  refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
  · rw [star_phaseMatrix, ← phaseMatrix_add]
    simp [phaseMatrix]
  · rw [phaseMatrix, det_diagonal, ← exp_sum, ← Finset.sum_mul]
    simp [← ofReal_sum, h]

/-- The values of the representation `ρ` permute the coordinate lines: at the word `w` the line `j`
goes to the line `σ w j`. -/
def IsMonomial (ρ : IrreducibleRep g n d) (σ : RelatorGroup g →* Equiv.Perm (Fin n)) : Prop :=
  ∀ w i j, i ≠ σ (PresentedGroup.mk _ w) j → ρ.holonomy w i j = 0

variable {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d}

/-- A monomial value moves a diagonal matrix. -/
theorem IsMonomial.mul_diagonal (h : IsMonomial ρ₀ σ) (w : FreeGroup (Fin g × Fin 2))
    (f : Fin n → ℂ) : ρ₀.holonomy w * diagonal f =
      diagonal (fun i => f ((σ (PresentedGroup.mk _ w))⁻¹ i)) * ρ₀.holonomy w := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
  by_cases hi : i = σ (PresentedGroup.mk _ w) j
  · simp [hi]
  · simp [h w i j hi]

/-- A monomial representation permutes the entries of the diagonal matrices. -/
theorem IsMonomial.conj_diagonal (h : IsMonomial ρ₀ σ) (w : FreeGroup (Fin g × Fin 2))
    (f : Fin n → ℂ) : ρ₀.holonomy w * diagonal f * star (ρ₀.holonomy w) =
      diagonal fun i => f ((σ (PresentedGroup.mk _ w))⁻¹ i) := by
  rw [h.mul_diagonal, mul_assoc, ρ₀.holonomy_mul_star, mul_one]

/-- The torus of representations through a monomial representation `ρ₀`: a basis of the permuted
forms, and for every combination the representation that is the product of its phases and `ρ₀`. -/
structure InducedTorus (ι : RelatorGroup g →* SL(2, ℝ)) (σ : RelatorGroup g →* Equiv.Perm (Fin n))
    (ρ₀ : IrreducibleRep g n d) where
  /-- The dimension. -/
  dim : ℕ
  /-- The forms of the parameters. -/
  form : (Fin dim → ℂ) ≃ₗ[ℂ] permutedForms ι σ
  /-- The representations. -/
  rep : (Fin dim → ℂ) → IrreducibleRep g n d
  isMonomial : IsMonomial ρ₀ σ
  holonomy_rep : ∀ a w, (rep a).holonomy w =
    phaseMatrix (formPhase (form a) (PresentedGroup.mk _ w)) * ρ₀.holonomy w

variable {ι : RelatorGroup g →* SL(2, ℝ)}

/-- A monomial representation multiplied by the phases of a form is a homomorphism. -/
def IsMonomial.phaseHom (hρ : IsMonomial ρ₀ σ) (q : permutedForms ι σ) :
    FreeGroup (Fin g × Fin 2) →* Matrix (Fin n) (Fin n) ℂ where
  toFun w := phaseMatrix (formPhase q (PresentedGroup.mk _ w)) * ρ₀.holonomy w
  map_one' := by simp [formPhase_one, IrreducibleRep.holonomy]
  map_mul' v w := by
    have e : phaseMatrix (formPhase q (PresentedGroup.mk _ (v * w))) =
        phaseMatrix (formPhase q (PresentedGroup.mk _ v)) * diagonal fun i =>
          exp (formPhase q (PresentedGroup.mk _ w) ((σ (PresentedGroup.mk _ v))⁻¹ i) * I) := by
      rw [phaseMatrix, phaseMatrix, diagonal_mul_diagonal]
      congr 1
      funext i
      obtain ⟨i, rfl⟩ := (σ (PresentedGroup.mk _ v)).surjective i
      rw [map_mul, formPhase_mul, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
        ← exp_add]
      push_cast
      rw [add_mul]
    rw [e, ρ₀.holonomy_mul, mul_assoc, mul_assoc, ← mul_assoc (Matrix.diagonal _),
      ← hρ.mul_diagonal v fun i => exp (formPhase q (PresentedGroup.mk _ w) i * I), mul_assoc]
    rfl

/-- When all classes are irreducible, every tuple with the given value at the relator is that of an
irreducible representation. -/
theorem exists_tuple_eq_of_univ (hirr : irreducibleModuli g n d = univ) {a : Tuple g n}
    (hr : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1) :
    ∃ ρ : IrreducibleRep g n d, tuple ρ = a := by
  let ρ : Option (Fin g × Fin 2) → specialUnitaryGroup (Fin n) ℂ := fun o =>
    o.elim (specialUnitaryCentre n d).1 a
  have hm (w : FreeGroup (Fin g × Fin 2)) :
      FreeGroup.lift ρ (FreeGroup.map some w) = FreeGroup.lift a w :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift ρ).comp (FreeGroup.map some))
      (FreeGroup.lift a) fun x => by simp [ρ]) w
  have hρ : ρ ∈ centralHolonomyVariety g _ (specialUnitaryCentre n d) := by
    refine ⟨?_, rfl⟩
    rintro r (rfl | ⟨x, rfl⟩)
    · rw [map_mul, map_inv, hm, hr, FreeGroup.lift_apply_of]
      exact mul_inv_cancel _
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      show (specialUnitaryCentre n d).1 * a x * (specialUnitaryCentre n d).1⁻¹ * (a x)⁻¹ = 1
      rw [← Subgroup.mem_center_iff.1 (specialUnitaryCentre n d).2 (a x), mul_inv_cancel_right,
        mul_inv_cancel]
  exact ⟨⟨⟨ρ, hρ⟩, isIrreducible_of_mk_mem (by rw [hirr]; trivial)⟩, rfl⟩

/-- **The torus through a monomial representation.** -/
theorem exists_inducedTorus (h : IsProperCocompact ι) (hirr : irreducibleModuli g n d = univ)
    (hρ : IsMonomial ρ₀ σ) : Nonempty (InducedTorus ι σ ρ₀) := by
  have := finiteDimensional_permutedForms (σ := σ) h
  have hex : ∀ q : permutedForms ι σ, ∃ ρ : IrreducibleRep g n d, ∀ w,
      ρ.holonomy w = hρ.phaseHom q w := fun q => by
    let a : Tuple g n := fun x =>
      ⟨phaseMatrix (formPhase q (PresentedGroup.of x)), phaseMatrix_mem (sum_formPhase q _)⟩ *
        tuple ρ₀ x
    have ha : ∀ w, (FreeGroup.lift a w).1 = hρ.phaseHom q w := DFunLike.congr_fun
      (FreeGroup.ext_hom ((specialUnitaryGroup (Fin n) ℂ).subtype.comp (FreeGroup.lift a))
        (hρ.phaseHom q) fun x => by
          rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
          show _ * (tuple ρ₀ x).1 = _ * ρ₀.holonomy (FreeGroup.of x)
          rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
          rfl)
    have hr : FreeGroup.lift a (FreeGroup.mk (surfaceWord g)) = (specialUnitaryCentre n d).1 := by
      refine Subtype.ext ((ha _).trans ?_)
      show phaseMatrix (formPhase q (PresentedGroup.mk _ _)) * _ = _
      rw [PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))), formPhase_one,
        phaseMatrix_zero, one_mul, ρ₀.holonomy_relator]
    obtain ⟨ρ, hρ⟩ := exists_tuple_eq_of_univ hirr hr
    exact ⟨ρ, fun w => by rw [← ha, ← hρ]; rfl⟩
  choose ρ hρ' using hex
  exact ⟨⟨Module.finrank ℂ (permutedForms ι σ), (Module.finBasis ℂ _).equivFun.symm,
    fun a => ρ ((Module.finBasis ℂ _).equivFun.symm a), hρ, fun a w => hρ' _ w⟩⟩

namespace InducedTorus

variable (T : InducedTorus ι σ ρ₀)

/-- The potentials of a parameter. -/
def potential (a : Fin T.dim → ℂ) : ℂ → Fin n → ℂ :=
  Faithful.potential (T.form a)

/-- The derivative of the potential. -/
theorem hasDerivAt_potential (a : Fin T.dim → ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    HasDerivAt (fun z => T.potential a z j) ((T.form a).1 z j) z :=
  Faithful.hasDerivAt_potential (T.form a) hz j

/-- The potential is linear in the parameter. -/
theorem potential_add (a b : Fin T.dim → ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    T.potential (a + b) z j = T.potential a z j + T.potential b z j := by
  rw [potential, map_add, Faithful.potential_add _ _ hz, potential, potential]

/-- The potential is linear in the parameter. -/
theorem potential_smul (c : ℂ) (a : Fin T.dim → ℂ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet)
    (j : Fin n) : T.potential (c • a) z j = c * T.potential a z j := by
  rw [potential, map_smul, Faithful.potential_smul _ _ hz, potential]

/-- The diagonal gauge transformation of a parameter: its arguments are twice the imaginary parts of
the potentials. -/
def gauge (a : Fin T.dim → ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  phaseMatrix fun j => 2 * (T.potential a z j).im

/-- The gauge transformations are unitary. -/
theorem gauge_mul_star (a : Fin T.dim → ℂ) (z : ℂ) : T.gauge a z * star (T.gauge a z) = 1 := by
  rw [gauge, star_phaseMatrix, ← phaseMatrix_add]
  simp [phaseMatrix]

/-- **The gauge transformations are equivariant** from the representation `ρ₀` to that of the
parameter. -/
theorem gauge_moebius (a : Fin T.dim → ℂ) (w : FreeGroup (Fin g × Fin 2)) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : T.gauge a (moebius (ι (PresentedGroup.mk _ w)) z) =
      (T.rep a).holonomy w * T.gauge a z * star (ρ₀.holonomy w) := by
  rw [T.holonomy_rep, mul_assoc, mul_assoc, ← mul_assoc (ρ₀.holonomy w), gauge, gauge, phaseMatrix,
    phaseMatrix, phaseMatrix, T.isMonomial.conj_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  obtain ⟨i, rfl⟩ := (σ (PresentedGroup.mk _ w)).surjective i
  rw [potential, im_potential_moebius _ _ hz, ← Equiv.Perm.mul_apply, inv_mul_cancel,
    Equiv.Perm.one_apply, ← exp_add]
  push_cast
  rw [add_mul]

end InducedTorus

end FurtherTheory.Faithful
