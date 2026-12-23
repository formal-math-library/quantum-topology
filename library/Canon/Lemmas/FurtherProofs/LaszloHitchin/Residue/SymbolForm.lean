/-
The symbol of Hitchin's connection as a residue.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HolomorphicFamilies
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Variation
import Canon.Lemmas.FurtherTheory.Faithful.Tensor.FormInner
import Canon.Lemmas.FurtherProofs.LaszloHitchin.GluingUnique
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Beltrami
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.Velocity
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameResidue

/-!
# The symbol of Hitchin's connection as a residue

A tangent vector of the moduli space at a glued bundle has a matrix of series at the marked point.
The value of the symbol of Hitchin's connection at the vector is a residue of the square of this
matrix, and the curvature form of the vector with the velocity of a family of gluings is a residue
of its product with the velocity of the loops.

## Main results

* `LaszloHitchin.curvatureForm_velocity`: the curvature form at velocities of gluings.
* `LaszloHitchin.apply_complexStructureVariation`: the derivative of the complex structures.
* `LaszloHitchin.exists_residueForm`: the symbol and the curvature form as residues.
-/

open Complex Filter Topology Set MeasureTheory FlatConnection QuantumRep.SUn LaszloRoute LaszloLoops
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open TopologicalRecursion (residue)
open CFT.Propagation (VanishesBelow)
open UpperHalfPlane (upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ}

section Functional

variable {Q : QuantumModuli g N 0} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {ρ : IrreducibleRep g N 0} {X : EuclideanSpace ℝ (Fin (moduliDim g N))}
  {ψ : ℂ → Matrix (Fin N) (Fin N) ℂ} {β : EuclideanSpace ℝ (Fin (moduliDim g N)) →L[ℝ] ℂ}

/-- The complex linear part of the curvature form at a tangent vector `X` is the inner product with
the holomorphic form of `√-1 X`. -/
theorem curvatureForm_sub_eq (hh : IsTeichmullerPoint h) (hψ : IsAdjointDifferential h ρ ψ)
    (hX : letI := Q.charted; IsTangentForm h ρ (Q.complexStructure h hh ρ.toModuli X) ψ)
    (hβJ : ∀ v, β (Q.complexStructure h hh ρ.toModuli v) = I * β v)
    (hβ : letI := Q.charted; ∀ χ, IsCutoff (markingHom h) χ → ∀ v f, IsTangentForm h ρ v f →
      β v = formInner χ ψ f) (Y : EuclideanSpace ℝ (Fin (moduliDim g N))) :
    (Q.curvatureForm ρ.toModuli X Y : ℂ) -
      I * Q.curvatureForm ρ.toModuli X (Q.complexStructure h hh ρ.toModuli Y) = 2 / π * β Y := by
  let := Q.charted
  have hg := Q.two_le_genus
  obtain ⟨χ, hχ⟩ := exists_isCutoff (isProperCocompact_markingHom hg hh)
  obtain ⟨L, -, -, hL, -⟩ := id hX
  obtain ⟨F, hF, hFv, -, -⟩ := IsTangentForm.exists_holomorphic hL hg hh
    (Q.complexStructureData _ hh _).2
  have h1 : ampleMultiple N 0 = 1 := by
    rw [ampleMultiple, ZMod.val_zero, Nat.gcd_zero_right, Nat.div_self Q.rank_pos]
  have h2 : ∀ v, Q.curvatureForm ρ.toModuli X v = 2 / π * (β v).re := fun v => by
    have h3 := form_eq_formInner hh hχ hψ (hF (Q.complexStructure h hh ρ.toModuli v)) hX (hFv _)
    rw [form_complexStructure, ← hβ χ hχ _ _ (hFv _), hβJ, I_mul_im, h1] at h3
    rw [QuantumModuli.curvatureForm, angularForm, h3]
    field_simp
    simp
  rw [h2, h2, hβJ, I_mul_re]
  apply Complex.ext <;> simp

/-- The value of Hitchin's tensor as the complex linear part of the curvature form. -/
theorem hitchinTensorValue_eq (Q : QuantumModuli g N 0) (hh : IsTeichmullerPoint h)
    (m : irreducibleModuli g N 0) (X : EuclideanSpace ℝ (Fin (moduliDim g N)))
    (J' : EuclideanSpace ℝ (Fin (moduliDim g N)) → EuclideanSpace ℝ (Fin (moduliDim g N))) :
    hitchinTensorValue (Q.curvatureForm m) (Q.complexStructure h hh m) J' X =
      -(Q.curvatureForm m X (J' X) - I * Q.curvatureForm m X (Q.complexStructure h hh m (J' X))) /
        2 := by
  have h1 : Q.curvatureForm m (J' X) X = -Q.curvatureForm m X (J' X) := by
    rw [QuantumModuli.curvatureForm, angularForm, form_swap, mul_neg]
    rfl
  have h2 : Q.curvatureForm m (J' X) (Q.complexStructure h hh m X) =
      Q.curvatureForm m X (Q.complexStructure h hh m (J' X)) := by
    rw [QuantumModuli.curvatureForm, angularForm, form_swap, form_complexStructure_comm,
      ← form_swap]
    rfl
  rw [hitchinTensorValue, h1, h2]
  push_cast
  ring

/-- The derivative of the complex structures along a path in Teichmüller space, paired with a
holomorphic form, is a residue. -/
theorem apply_complexStructureVariation {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) {φ : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hψ : IsAdjointDifferential (c 0) ρ ψ) (hφ : IsAdjointDifferential (c 0) ρ φ)
    (hφψ : ∀ z ∈ upperHalfPlaneSet, φ z = I • ψ z)
    (hX : letI := Q.charted; IsTangentForm (c 0) ρ X ψ)
    (hβ : letI := Q.charted; ∀ χ, IsCutoff (markingHom (c 0)) χ → ∀ v f,
      IsTangentForm (c 0) ρ v f → β v = formInner χ φ f)
    {v : ℂ → ℂ} {ℓ T : LaurentSeries ℂ} (hv : IsVectorFieldLift (fun t => mirrorMarking (c t)) 0 v)
    (hℓ : ℓ.IsExpansionAtZero fun s => v (I + s)) (hT : T.IsExpansionAtZero fun s =>
      (star (φ (mirror (I + s))) * star (φ (mirror (I + s)))).trace) :
    β (Q.complexStructureVariation c hc 0 ρ.toModuli X) = -(2 * π * (ℓ * T).coeff (-1)) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  obtain ⟨χ, hχ⟩ := exists_isCutoff (isProperCocompact_markingHom hg (hc.1 0))
  have h1 := IsTangentForm.hasDerivAt_rotation hg hc hχ
    (fun t => (Q.complexStructureData (c t) (hc.1 t) ρ.toModuli).2) hφ (hβ χ hχ) hψ hX
  have h2 := β.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((contDiff_complexStructure
    (hasHolomorphicFamilies_charted Q.toPrequantumModuli) hc.1 hc.2 ρ.toModuli X).differentiable
      (by simp) 0).hasDerivAt
  have h3 : formInner χ φ (fun z => beltramiVelocity c χ z • star (ψ z)) =
      I * (π * (ℓ * T).coeff (-1)) := by
    rw [← integral_beltramiVelocity_trace hg hc hχ hφ hφ hv hℓ hT, hχ.formInner_congr
      (b' := fun z => I • (beltramiVelocity c χ z • star (φ z))) fun z hz => ?_, formInner_smul,
      formInner_eq_integral]
    · refine congrArg (I * ·) (integral_congr_ae (Eventually.of_forall fun z => ?_))
      have h4 : conj (φ z * φ z).trace = (star (φ z) * star (φ z)).trace := by
        rw [← star_mul]
        exact (Matrix.trace_conjTranspose _).symm
      simp only [map_smul, inner_smul_right, inner_toVec, h4]
    · beta_reduce
      rw [hφψ z hz, star_smul, smul_comm I, smul_smul I, show I * star I = 1 by simp, one_smul]
  refine (h2.unique h1).trans ((congrArg (2 * I * ·) h3).trans ?_)
  linear_combination (2 * π * (ℓ * T).coeff (-1)) * I_mul_I

end Functional

/-- The value of a representation at a generator. -/
theorem value_eq_holonomy (ρ : IrreducibleRep g N 0) (x : Fin g × Fin 2) :
    Rep.value ρ.1 x = ρ.holonomy (FreeGroup.of x) := by
  rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of, Rep.value]

/-- The curvature form at the velocity of a family of gluings is a residue. -/
theorem curvatureForm_velocity (Q : QuantumModuli g N 0) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))}
    {ρ : ℝ → IrreducibleRep g N 0} {r : ℝ} {A B : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hL : IsWordFamilyAt (fun _ => h) 0 L ρ r A B) {X : EuclideanSpace ℝ (Fin (moduliDim g N))}
    {φ M : ℂ → Matrix (Fin N) (Fin N) ℂ} (hφ : IsAdjointDifferential h (ρ 0) φ)
    (hX : letI := Q.charted; IsTangentForm h (ρ 0) (Q.complexStructure h hh (ρ 0).toModuli X) φ)
    (hM : ∀ i j, MeromorphicAt (fun s => M s i j) 0)
    (hLM : ∀ᶠ s in 𝓝[≠] (0 : ℂ), HasDerivAt (fun τ => loopMatrix (wordAt L τ) s)
      (loopMatrix (wordAt L 0) s * M s) 0) :
    letI := Q.charted
    ∀ Y : EuclideanSpace ℝ (Fin (moduliDim g N)),
      Y = mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun τ => (ρ τ).toModuli) 0 (1 : ℝ) →
        (Q.curvatureForm (ρ 0).toModuli X Y : ℂ) - I * Q.curvatureForm (ρ 0).toModuli X
          (Q.complexStructure h hh (ρ 0).toModuli Y) = 2 * residue (fun s =>
            ((B 0 s)⁻¹ * star (φ (mirror (I + s))) * B 0 s * M s).trace) 0 := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  intro Y hY
  obtain ⟨χ, hχ⟩ := exists_isCutoff (isProperCocompact_markingHom hg hh)
  obtain ⟨T, -, -, hT, -⟩ := id hX
  have hJ := (Q.complexStructureData h hh (ρ 0).toModuli).2
  obtain ⟨β, hβJ, hβ⟩ := exists_higgsCovector hg hh hT hJ hφ
  obtain ⟨F, -, hFv, -, -⟩ := IsTangentForm.exists_holomorphic hT hg hh hJ
  have hS : IsSmoothFamilyAt 𝓘(ℝ, ℝ) ρ 0 := fun x i j => by
    simpa only [value_eq_holonomy] using (hL.contDiffAt_value x i j).contMDiffAt
  obtain ⟨k, hk, hkY⟩ := exists_velocityCocycle Q.smooth_iff (two_pos.trans_le hg) hS hT 1
  simp only [zero_add, smul_eq_mul, mul_one] at hk
  rw [curvatureForm_sub_eq hh hφ hX hβJ hβ, hY.trans hkY, hβ χ hχ _ _ (hFv (T k)),
    formInner_eq_residue hg hh hL.isGluingData (fun z hz hz' i j =>
      (hL.contDiffAt_upperHalfPlane z hz hz' i j).of_le ENat.LEInfty.out) hL.pos hLM hχ hφ hT
      (hFv (T k)) (value_eq_holonomy (ρ 0)) (fun x => by simpa only [value_eq_holonomy] using hk x)
      (fun i j => (hL.contDiffAt_disc i j).of_le ENat.LEInfty.out) hM]
  field_simp

/-- The reflected adjoint of a holomorphic form, in the frame of a gluing over the disc, has an
expansion without poles. -/
theorem exists_isMatrixExpansion_form {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B φ : ℂ → Matrix (Fin N) (Fin N) ℂ} {ρ : IrreducibleRep g N 0}
    (hAB : IsGluingData h' R w r A B) (hr : 0 < r) (hφ : IsAdjointDifferential h ρ φ) :
    ∃ θ : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), θ.trace = 0 ∧
      (∀ i j, VanishesBelow 0 (θ i j)) ∧
      (IsMatrixExpansion θ fun s => (B s)⁻¹ * star (φ (mirror (I + s))) * B s) ∧
      (θ * θ).trace.IsExpansionAtZero fun s =>
        (star (φ (mirror (I + s))) * star (φ (mirror (I + s)))).trace := by
  have h1 := ((analyticAt_disc hAB hr).2.mul (analyticAt_star_mirror hφ)).mul
    (analyticAt_disc hAB hr).1
  choose θ hθ hθ0 using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    (((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp h1)
  have hθφ : IsMatrixExpansion (Matrix.of θ) fun s =>
    (B s)⁻¹ * star (φ (mirror (I + s))) * B s := hθ
  have hB : ∀ᶠ s in 𝓝[≠] (0 : ℂ), IsUnit (B s).det := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hr)] with s hs
    rw [hAB.det_disc s hs]
    exact isUnit_one
  refine ⟨Matrix.of θ, (isExpansionAtZero_trace hθφ).eq_series
    (LaurentSeries.IsExpansionAtZero.of_eventuallyEq expansionPairs.zero_mem ?_), hθ0, hθφ,
    (isExpansionAtZero_trace (hθφ.mul hθφ)).of_eventuallyEq (hB.mono fun s hs => ?_)⟩
  · have hI : ∀ᶠ s in 𝓝 (0 : ℂ), 0 < (I + s).im :=
      (by fun_prop : Continuous fun s : ℂ => (I + s).im).continuousAt.eventually
        (lt_mem_nhds (by simp))
    filter_upwards [hB, nhdsWithin_le_nhds hI] with s hs hs'
    have h2 := congrArg star (hφ.2.1 ⟨mirror (I + s), mirror_mem.2 hs'⟩)
    rw [← Matrix.trace_conjTranspose, star_zero] at h2
    rw [Matrix.trace_mul_comm, Matrix.mul_nonsing_inv_cancel_left _ _ hs]
    exact h2.symm
  · beta_reduce
    rw [mul_assoc, Matrix.trace_mul_comm]
    simp only [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hs]

/-- **The symbol of Hitchin's connection as a residue.**  To a tangent vector `X` at the class of a
glued bundle belongs a matrix `θ` of series without poles at the marked point.  The value of the
symbol at `X` is twice the residue of the trace of `θ²` with a vector field that moves the curves,
and the curvature form of `X` with the velocity of a family of gluings is given by the residue of
the trace of `θ` with the velocity of the loops. -/
theorem exists_residueForm (Q : QuantumModuli g N 0)
    {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} (hc : IsSmoothMarkingCurve c)
    {ρ : IrreducibleRep g N 0} {w : List (RootFactor N)} (hw : Glues (c 0) ρ.1 w)
    (X : EuclideanSpace ℝ (Fin (moduliDim g N))) :
    ∃ θ : Matrix (Fin N) (Fin N) (LaurentSeries ℂ), θ.trace = 0 ∧
      (∀ i j, VanishesBelow 0 (θ i j)) ∧
      (∀ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift (fun t => mirrorMarking (c t)) 0 v →
        ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) →
        hitchinTensorValue (Q.curvatureForm ρ.toModuli)
          (Q.complexStructure (c 0) (hc.1 0) ρ.toModuli)
          (Q.complexStructureVariation c hc 0 ρ.toModuli) X = 2 * (ℓ * (θ * θ).trace).coeff (-1)) ∧
      ∀ (L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))) (ρ' : ℝ → IrreducibleRep g N 0)
        (r : ℝ) (A B : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ)
        (x : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) (M : ℂ → Matrix (Fin N) (Fin N) ℂ),
        IsWordFamilyAt (fun _ => c 0) 0 L ρ' r A B →
        (∀ s, s ≠ 0 → loopMatrix (wordAt L 0) s = loopMatrix w s) → IsMatrixExpansion x M →
        (∀ s, s ≠ 0 → ∀ i j, HasDerivAt (fun τ => loopMatrix (wordAt L τ) s i j)
          ((loopMatrix w s * M s) i j) 0) → letI := Q.charted
        ∀ Y : EuclideanSpace ℝ (Fin (moduliDim g N)),
          Y = mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) (fun τ => (ρ' τ).toModuli) 0 (1 : ℝ) →
          (Q.curvatureForm ρ.toModuli X Y : ℂ) - Complex.I * Q.curvatureForm ρ.toModuli X
            (Q.complexStructure (c 0) (hc.1 0) ρ.toModuli Y) = 2 * (θ * x).trace.coeff (-1) := by
  let := Q.charted
  have := Q.isManifold
  have hg := Q.two_le_genus
  have hh := hc.1 0
  obtain ⟨r₀, hr₀, A₀, B₀, hAB₀⟩ := exists_isGluingData hg hh hw
  obtain ⟨T, hT⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg) ρ
  have hJ := (Q.complexStructureData _ hh ρ.toModuli).2
  obtain ⟨F, hF, hFv, hFJ, -⟩ := IsTangentForm.exists_holomorphic hT hg hh hJ
  set X' := Q.complexStructure _ hh ρ.toModuli X
  obtain ⟨β, hβJ, hβ⟩ := exists_higgsCovector hg hh hT hJ (hF X')
  obtain ⟨θ, hθ, hθ0, hθφ, hθθ⟩ := exists_isMatrixExpansion_form hAB₀ hr₀ (hF X')
  refine ⟨θ, hθ, hθ0, fun v ℓ hv hℓ => ?_, fun L ρ' r A B x M hL hLw hx hLM Y hY => ?_⟩
  · rw [hitchinTensorValue_eq, curvatureForm_sub_eq hh (hF X') (hFv X') hβJ hβ,
      apply_complexStructureVariation hc (hF X) (hF X') (hFJ X) (hFv X) hβ hv hℓ hθθ]
    field_simp
  · obtain ⟨u, hu, hρu, -, hBu⟩ := exists_eq_mul_of_isGluingData hg hh hr₀ hL.pos
      (fun s hs => (hLw s hs).symm) hAB₀ hL.isGluingData.self_of_nhds
    have hu' := Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 hu).1
    have e : conjugate ⟨u, hu⟩ ρ = ρ' 0 := irreducibleRep_ext fun y => by
      rw [holonomy_conjugate, ← value_eq_holonomy, ← value_eq_holonomy, ← hρu, mul_assoc, hu',
        mul_one]
    obtain ⟨T', hT'⟩ := IsModuliAtlas.exists_isTangentMap Q.smooth_iff (two_pos.trans_le hg)
      (conjugate ⟨u, hu⟩ ρ)
    have h1 := isAdjointDifferential_conjugate (hF X') ⟨u, hu⟩
    have h2 := (hFv X').conjugate ⟨u, hu⟩ hT'
    have h3 := toModuli_conjugate ⟨u, hu⟩ ρ
    rw [e] at h1 h2 h3
    have h4 := curvatureForm_velocity Q hh hL (X := X) h1 (by rwa [h3])
      (fun i j => (hx i j).meromorphicAt) (eventually_nhdsWithin_of_forall fun s hs =>
        hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
          rw [hLw s hs]
          exact hLM s hs i j) Y hY
    rw [h3] at h4
    rw [h4, ← (isExpansionAtZero_trace (hθφ.mul hx)).residue_eq]
    refine congrArg (2 * ·) (TopologicalRecursion.residue_congr ?_)
    filter_upwards [nhdsWithin_le_nhds hBu] with s hs
    have h5 : star u * u = 1 := mul_eq_one_comm.1 hu'
    rw [hs, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv h5]
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star u) u, h5, one_mul, ← mul_assoc (star u) u, h5, one_mul]

end LaszloHitchin
