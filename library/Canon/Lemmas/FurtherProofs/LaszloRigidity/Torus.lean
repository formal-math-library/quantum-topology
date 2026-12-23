/-
The torus through a monomial representation, some of whose points may be reducible.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.IntegralForms
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Torus
import Canon.Lemmas.FurtherProofs.LaszloRigidity.LocalFamily

/-!
# The torus through a monomial representation

The values of a monomial representation `ρ₀` are multiplied by the diagonal matrices of the phases
of the permuted forms.  Over the forms for which the result is irreducible, these representations
come from `ρ₀` by diagonal gauge transformations, so they are a holomorphic family.

## Main definitions

* `LaszloRigidity.torusTuple`: the values of the representation of a form.
* `LaszloRigidity.torusRep`: the representation, where it is irreducible.
* `LaszloRigidity.torusGauge`: the gauge transformations.

## Main result

* `LaszloRigidity.isGaugeFamilyOn_torus`
-/

open Complex Filter FlatConnection Function Matrix QuantumRep.SUn Set Topology
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloRigidity

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
  {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d}

/-- The values at the generators of the representation with the phases of the form `q` relative to
`ρ₀`. -/
def torusTuple (ρ₀ : IrreducibleRep g n d) (q : permutedForms ι σ) : Tuple g n := fun x =>
  ⟨phaseMatrix (formPhase q (PresentedGroup.of x)), phaseMatrix_mem (sum_formPhase q _)⟩ *
    tuple ρ₀ x

/-- The entries of the values at the generators. -/
theorem torusTuple_apply (q : permutedForms ι σ) (x : Fin g × Fin 2) (i j : Fin n) :
    (torusTuple ρ₀ q x).1 i j =
      exp (formPhase q (PresentedGroup.of x) i * I) * (tuple ρ₀ x).1 i j :=
  Matrix.diagonal_mul _ _ _ _

/-- The values at all words. -/
theorem coe_lift_torusTuple (hρ : IsMonomial ρ₀ σ) (q : permutedForms ι σ)
    (w : FreeGroup (Fin g × Fin 2)) : (FreeGroup.lift (torusTuple ρ₀ q) w).1 =
      phaseMatrix (formPhase q (PresentedGroup.mk _ w)) * ρ₀.holonomy w :=
  DFunLike.congr_fun (FreeGroup.ext_hom ((specialUnitaryGroup (Fin n) ℂ).subtype.comp
    (FreeGroup.lift (torusTuple ρ₀ q))) (hρ.phaseHom q) fun x => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      show _ * (tuple ρ₀ x).1 = _ * ρ₀.holonomy (FreeGroup.of x)
      rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
      rfl) w

/-- The value at the relator. -/
theorem lift_torusTuple (hρ : IsMonomial ρ₀ σ) (q : permutedForms ι σ) :
    FreeGroup.lift (torusTuple ρ₀ q) (FreeGroup.mk (surfaceWord g)) =
      (specialUnitaryCentre n d).1 := by
  refine Subtype.ext ((coe_lift_torusTuple hρ q _).trans ?_)
  rw [PresentedGroup.one_of_mem (mem_singleton (FreeGroup.mk (surfaceWord g))), formPhase_one,
    phaseMatrix_zero, one_mul, ρ₀.holonomy_relator]

open Classical in
/-- The representation with the phases of the form `q` relative to `ρ₀`, where it is irreducible. -/
def torusRep (ρ₀ : IrreducibleRep g n d) (q : permutedForms ι σ) : IrreducibleRep g n d :=
  if h : ∃ ρ : IrreducibleRep g n d, tuple ρ = torusTuple ρ₀ q then h.choose else ρ₀

/-- The values of an irreducible representation of the torus. -/
theorem tuple_torusRep (hρ : IsMonomial ρ₀ σ) {q : permutedForms ι σ}
    (hq : IsIrreducible (torusTuple ρ₀ q)) : tuple (torusRep ρ₀ q) = torusTuple ρ₀ q := by
  have h := exists_tuple_eq hq (lift_torusTuple hρ q)
  rw [torusRep, dif_pos h]
  exact h.choose_spec

/-- Its values at all words. -/
theorem holonomy_torusRep (hρ : IsMonomial ρ₀ σ) {q : permutedForms ι σ}
    (hq : IsIrreducible (torusTuple ρ₀ q)) (w : FreeGroup (Fin g × Fin 2)) :
    (torusRep ρ₀ q).holonomy w =
      phaseMatrix (formPhase q (PresentedGroup.mk _ w)) * ρ₀.holonomy w := by
  rw [← coe_lift_torusTuple hρ, ← tuple_torusRep hρ hq]
  rfl

/-- The representations of a torus are monomial. -/
theorem isMonomial_torusRep (hρ : IsMonomial ρ₀ σ) {q : permutedForms ι σ}
    (hq : IsIrreducible (torusTuple ρ₀ q)) : IsMonomial (torusRep ρ₀ q) σ := fun w i j hij => by
  rw [holonomy_torusRep hρ hq, phaseMatrix, Matrix.diagonal_mul, hρ w i j hij, mul_zero]

/-! ### The gauge transformations -/

/-- The diagonal gauge transformation of a form: its arguments are twice the imaginary parts of the
potentials. -/
def torusGauge (q : permutedForms ι σ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  phaseMatrix fun j => 2 * (potential q z j).im

/-- The gauge transformations are unitary. -/
theorem torusGauge_mul_star (q : permutedForms ι σ) (z : ℂ) :
    torusGauge q z * star (torusGauge q z) = 1 := by
  rw [torusGauge, star_phaseMatrix, ← phaseMatrix_add]
  simp [phaseMatrix]

/-- **The gauge transformations are equivariant.** -/
theorem torusGauge_moebius (hρ : IsMonomial ρ₀ σ) {q : permutedForms ι σ}
    (hq : IsIrreducible (torusTuple ρ₀ q)) (w : FreeGroup (Fin g × Fin 2)) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) : torusGauge q (moebius (ι (PresentedGroup.mk _ w)) z) =
      (torusRep ρ₀ q).holonomy w * torusGauge q z * star (ρ₀.holonomy w) := by
  rw [holonomy_torusRep hρ hq, mul_assoc, mul_assoc, ← mul_assoc (ρ₀.holonomy w), torusGauge,
    torusGauge, phaseMatrix, phaseMatrix, phaseMatrix, hρ.conj_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  obtain ⟨i, rfl⟩ := (σ (PresentedGroup.mk _ w)).surjective i
  rw [im_potential_moebius _ _ hz, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply,
    ← exp_add]
  push_cast
  rw [add_mul]

/-- The derivative of the gauge transformations. -/
theorem dz_torusGauge (q : permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    dz (torusGauge q) z = torusGauge q z * diagonal (q.1 z) := by
  have h1 := hasFDerivAt_pi.2 fun k => ((ofRealCLM.hasFDerivAt.comp z ((imCLM.hasFDerivAt.comp z
    ((hasDerivAt_potential q hz k).hasFDerivAt.restrictScalars ℝ)).const_mul 2)).mul_const I).cexp
  have h2 := (diagonalLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp z h1
  have h3 : HasFDerivAt (torusGauge q) _ z := h2
  rw [dz, h3.fderiv]
  ext k j
  rw [torusGauge, phaseMatrix, diagonal_mul_diagonal]
  rcases eq_or_ne k j with rfl | hk
  · simp
    linear_combination cexp (2 * (potential q z k).im * I) * re_add_im (q.1 z k) -
      cexp (2 * (potential q z k).im * I) * (q.1 z k).re * I_sq
  · simp [hk]

/-- The logarithmic derivative of the gauge transformations is the form. -/
theorem inv_mul_dz_torusGauge (q : permutedForms ι σ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    (torusGauge q z)⁻¹ * dz (torusGauge q) z = diagonal (q.1 z) := by
  have h1 : star (torusGauge q z) * torusGauge q z = 1 :=
    mul_eq_one_comm.1 (torusGauge_mul_star q z)
  rw [dz_torusGauge q hz, Matrix.inv_eq_left_inv h1, ← mul_assoc, h1, one_mul]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (form : V ≃ₗ[ℂ] permutedForms ι σ)

/-- The potentials are linear in the parameter. -/
theorem exists_potential_eq {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    ∃ L : V →L[ℂ] ℂ, ∀ a, potential (form a) z j = L a :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := fun a => potential (form a) z j
      map_add' := fun a b => by rw [map_add, potential_add _ _ hz]
      map_smul' := fun c a => by rw [map_smul, potential_smul _ _ hz, smul_eq_mul]; rfl },
    fun _ => rfl⟩

/-- The potentials are smooth in the parameter and the point together. -/
theorem contDiffAt_potential (a : V) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (j : Fin n) :
    ContDiffAt ℝ ∞ (fun p : V × ℂ => potential (form p.1) p.2 j) (a, z) := by
  let b := Module.finBasis ℂ V
  have h1 : ∀ k, ContDiffAt ℝ ∞ (fun z => potential (form (b k)) z j) z := fun k => by
    have h : DifferentiableOn ℂ (fun z => potential (form (b k)) z j) upperHalfPlaneSet :=
      fun w hw => (hasDerivAt_potential _ hw j).differentiableAt.differentiableWithinAt
    exact ((h.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).contDiffAt).restrict_scalars ℝ
  have h2 : ∀ k, ContDiff ℝ ∞ fun p : V × ℂ => b.coord k p.1 := fun k =>
    (((b.coord k).toContinuousLinearMap.restrictScalars ℝ).contDiff).comp contDiff_fst
  refine ContDiffAt.congr_of_eventuallyEq (f := fun p : V × ℂ =>
    ∑ k, b.coord k p.1 * potential (form (b k)) p.2 j) (ContDiffAt.sum fun k _ =>
      (h2 k).contDiffAt.mul ((h1 k).comp (a, z) contDiffAt_snd)) ?_
  filter_upwards [continuousAt_snd.eventually (isOpen_upperHalfPlaneSet.mem_nhds hz)] with p hp
  obtain ⟨L, hL⟩ := exists_potential_eq form hp j
  simp only [hL]
  conv_lhs => rw [← b.sum_repr p.1, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; rfl

/-- The gauge transformations are smooth in the parameter and the point together. -/
theorem contDiffAt_torusGauge (a : V) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun p : V × ℂ => torusGauge (form p.1) p.2) (a, z) := by
  refine contDiffAt_matrix_iff.2 fun i j => ?_
  rcases eq_or_ne i j with rfl | hij
  · simp only [torusGauge, phaseMatrix, diagonal_apply_eq]
    exact ((((ofRealCLM.contDiff.contDiffAt.comp (a, z) (contDiffAt_const.mul
      (imCLM.contDiff.contDiffAt.comp (a, z) (contDiffAt_potential form a hz i)))).mul
        contDiffAt_const)).cexp)
  · simp only [torusGauge, phaseMatrix, diagonal_apply_ne _ hij]
    exact contDiffAt_const

variable (ρ₀)

/-- The values at the generators are smooth in the parameter. -/
theorem contDiff_torusTuple (x : Fin g × Fin 2) (i j : Fin n) :
    ContDiff ℝ ∞ fun a => (torusTuple ρ₀ (form a) x).1 i j := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨L, hL⟩ := exists_potential_eq form (moebius_mem (ι (PresentedGroup.of x)) hI) i
  have h1 : ∀ a, (torusTuple ρ₀ (form a) x).1 i j =
      exp ((2 * (L a).im : ℝ) * I) * (tuple ρ₀ x).1 i j := fun a => by
    rw [← hL]
    exact torusTuple_apply _ _ _ _
  simp only [h1]
  exact (((ofRealCLM.contDiff.comp (contDiff_const.mul (imCLM.contDiff.comp
    (L.restrictScalars ℝ).contDiff))).mul contDiff_const).cexp).mul contDiff_const

/-- The values at the generators are continuous in the parameter. -/
theorem continuous_torusTuple : Continuous fun a => torusTuple ρ₀ (form a) :=
  continuous_pi fun x => continuous_induced_rng.2 (continuous_matrix fun i j =>
    (contDiff_torusTuple ρ₀ form x i j).continuous)

/-- The irreducible representations of the torus have an open set of parameters. -/
theorem isOpen_isIrreducible : IsOpen {a | IsIrreducible (torusTuple ρ₀ (form a))} :=
  isOpen_iff_mem_nhds.2 fun _ ha =>
    (continuous_torusTuple ρ₀ form).continuousAt.eventually (eventually_isIrreducible ha)

variable {ρ₀}

/-- **The torus is a gauge family** over the parameters of the irreducible representations. -/
theorem isGaugeFamilyOn_torus (hρ : IsMonomial ρ₀ σ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x) :
    IsGaugeFamilyOn {a | IsIrreducible (torusTuple ρ₀ (form a))} h ρ₀
      (fun a => torusRep ρ₀ (form a)) fun a => torusGauge (form a) where
  isOpen := isOpen_isIrreducible ρ₀ form
  isSmoothFamilyAt := fun a ha x i j => by
    refine ((contDiff_torusTuple ρ₀ form x i j).contMDiff a).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_isIrreducible ρ₀ form).mem_nhds ha] with b hb
    rw [← values_tuple, tuple_torusRep hρ hb]
    rfl
  contDiffOn := fun p hp => (contDiffAt_torusGauge form p.1 hp.2).contDiffWithinAt
  isUnit := fun a _ z _ => ⟨⟨torusGauge (form a) z, star (torusGauge (form a) z),
    torusGauge_mul_star _ z, mul_eq_one_comm.1 (torusGauge_mul_star _ z)⟩, rfl⟩
  apply_moebius := fun a ha x z hz => by
    rw [← hι]
    exact torusGauge_moebius hρ ha (FreeGroup.of x) hz

end LaszloRigidity

end
