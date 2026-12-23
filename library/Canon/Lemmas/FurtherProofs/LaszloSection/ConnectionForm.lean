/-
The connection form of a vacuum on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Conjugate
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TangentForm
import Canon.Lemmas.FurtherProofs.LaszloSection.FrameSeries
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumForm
import Canon.Lemmas.FurtherProofs.LaszloSection.VacuumRatio

/-!
# The connection form of a vacuum on the moduli space

A tangent vector of the moduli space is the class of a cocycle, and the form of a vacuum at its
periods depends neither on the cocycle nor on the representation.

## Main definitions and results

* `FurtherProofs.LaszloSection.connectionForm`: the form at a tangent vector.
* `FurtherProofs.LaszloSection.vacuumForm_conjugate`: conjugate representations.
* `FurtherProofs.LaszloSection.exists_isPeriodExpansion`: functions with the periods of a cocycle.
* `FurtherProofs.LaszloSection.connectionForm_apply`: the form at the class of a cocycle.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LaszloLoops LaszloRoute
open Matrix QuantumRep.SUn Filter Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)}
  {P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
  {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}

/-- The form of the vacuum `φ` at a tangent vector of the irreducible locus, for the periods of a
tangent cocycle that represents it. -/
def connectionForm (Q : QuantumModuli g N 0) (hN : 2 ≤ N) {K : ℕ}
    (h : SurfaceGroupExtension g →* SL(2, ℝ)) (φ : Module.Dual ℂ (vacuumModule hN K))
    (m : irreducibleModuli g N 0) (v : EuclideanSpace ℝ (Fin (moduliDim g N))) : ℂ :=
  letI := Q.charted
  Classical.epsilon fun b => ∃ (ρ : IrreducibleRep g N 0)
    (L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N))) (c : ρ.tangentCocycles),
      ρ.toModuli = m ∧ IsTangentMap ρ L ∧ L c = v ∧
        b = vacuumForm hN h φ (Rep.value ρ.1) fun x => c.1 (FreeGroup.of x)

/-- A fixed matrix is its own expansion. -/
theorem isMatrixExpansion_const (k : Matrix (Fin N) (Fin N) ℂ) :
    IsMatrixExpansion (k.map (HahnSeries.C (Γ := ℤ))) fun _ => k := fun i j =>
  (LaurentSeries.isExpansionAtZero_monomial 0 (k i j)).of_eventuallyEq (.of_forall fun s => by simp)

/-- Fixed matrices do not change the linear form of a gluing. -/
theorem gluingForm_map_mul [NeZero N] (hN : 2 ≤ N) {K : ℕ}
    {φ : Module.Dual ℂ (vacuumModule hN K)} (u : SpecialLinearGroup (Fin N) ℂ) :
    gluingForm hN (SpecialLinearGroup.map (HahnSeries.C (Γ := ℤ)) u * P) w φ =
      gluingForm hN P w φ := by
  ext1 Y
  have h1 : eulerMatrix (SpecialLinearGroup.map (HahnSeries.C (Γ := ℤ)) u).1 = 0 := by
    ext i j n
    change (n : ℂ) * (HahnSeries.C (Γ := ℤ) (u.1 i j)).coeff n = 0
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn, mul_zero]
  have h2 : ∀ Y, conjugationResidue (SpecialLinearGroup.map (HahnSeries.C (Γ := ℤ)) u) Y = 0 :=
    fun Y => by rw [conjugationResidue, h1, mul_zero, zero_mul, Matrix.trace_zero,
      HahnSeries.coeff_zero]
  change φ _ - K * conjugationResidue _ Y * _ = φ _ - K * conjugationResidue _ Y * _
  rw [conjugationResidue_mul, h2, zero_add]

/-- **The form of a vacuum at conjugates.** -/
theorem vacuumForm_conjugate [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    {K : ℕ} {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    (k : specialUnitaryGroup (Fin N) ℂ) (hR : ∀ x, R x * star (R x) = 1)
    (hP : IsFrameExpansion h R w P) (hX : IsPeriodExpansion h R c X)
    (h0 : φ (loopOrbitVector hN K w) ≠ 0) :
    vacuumForm hN h φ (fun x => k.1 * R x * star k.1) (fun x => k.1 * c x * star k.1) =
      vacuumForm hN h φ R c := by
  have hk : star k.1 * k.1 = 1 := star_mul_self_special k
  have hk' : k.1 * star k.1 = 1 := mul_eq_one_comm.1 hk
  have hdet : k.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 k.2).2
  let u : SpecialLinearGroup (Fin N) ℂ := ⟨k.1, hdet⟩
  have hu : (u⁻¹).1 = star k.1 := by
    have h1 : (u⁻¹).1 * k.1 = 1 := congrArg Subtype.val (inv_mul_cancel u)
    rw [← mul_one (u⁻¹).1, ← hk', ← mul_assoc, h1, one_mul]
  let U := SpecialLinearGroup.map (HahnSeries.C (Γ := ℤ)) u
  have hU : (U⁻¹).1 * U.1 = 1 := congrArg Subtype.val (inv_mul_cancel U)
  have hUi : (U⁻¹).1 = (star k.1).map (HahnSeries.C (Γ := ℤ)) := by
    rw [← hu, ← map_inv]
    rfl
  have hR' : ∀ x, k.1 * R x * star k.1 * star (k.1 * R x * star k.1) = 1 := fun x => by
    simp only [star_mul, star_star, mul_assoc]
    rw [← mul_assoc (star k.1) k.1, hk, one_mul, ← mul_assoc (R x), hR, one_mul, hk']
  have hP' : IsFrameExpansion h (fun x => k.1 * R x * star k.1) w (U * P) := by
    obtain ⟨r, A, B, hr, hAB, hA⟩ := hP
    refine ⟨r, fun z => k.1 * A z, fun s => k.1 * B s, hr, ⟨fun i j => ?_, fun z hz => ?_,
      fun x z hz => ?_, fun i j => ?_, fun s hs => ?_, fun s hs hs0 => ?_⟩,
      (isMatrixExpansion_const k.1).mul hA⟩
    · simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (hAB.isHolomorphicOffOrbit l j).const_mul _
    · rw [Matrix.det_mul, hdet, hAB.det_eq_one z hz, one_mul]
    · rw [hAB.map_generator x z hz]
      simp only [mul_assoc]
      rw [← mul_assoc (star k.1) k.1, hk, one_mul]
    · simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (hAB.differentiableOn_disc l j).const_mul _
    · rw [Matrix.det_mul, hdet, hAB.det_disc s hs, one_mul]
    · rw [hAB.eq_mul s hs hs0, mul_assoc]
  have hX' : IsPeriodExpansion h (fun x => k.1 * R x * star k.1) (fun x => k.1 * c x * star k.1)
      (U.1 * X * (U⁻¹).1) := by
    obtain ⟨α, hα, hαX⟩ := hX
    refine ⟨fun z => k.1 * α z * star k.1, ⟨fun i j => ?_, fun x z hz => ?_⟩, ?_⟩
    · simp only [Matrix.mul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (DifferentiableOn.fun_sum fun m _ =>
        (hα.isHolomorphicOffOrbit m l).const_mul _).mul_const _
    · rw [hα.map_generator x z hz]
      simp only [star_mul, star_star, mul_assoc, mul_add, add_mul]
      rw [← mul_assoc (star k.1) k.1, hk, one_mul, ← mul_assoc (star k.1) k.1, hk, one_mul]
    · rw [hUi]
      exact ((isMatrixExpansion_const k.1).mul hαX).mul (isMatrixExpansion_const (star k.1))
  have h1 := gluingForm_eq_vacuumForm_mul hg hN hh hR hφ hP hX h0
  have h2 := gluingForm_eq_vacuumForm_mul hg hN hh hR' hφ hP' hX' h0
  have h3 : ((U * P)⁻¹).1 * (U.1 * X * (U⁻¹).1) * (U * P).1 = (P⁻¹).1 * X * P.1 := by
    rw [show ((U * P)⁻¹).1 = (P⁻¹).1 * (U⁻¹).1 from congrArg Subtype.val (mul_inv_rev U P),
      show (U * P).1 = U.1 * P.1 from rfl]
    calc _ = (P⁻¹).1 * ((U⁻¹).1 * U.1) * X * ((U⁻¹).1 * U.1) * P.1 := by simp only [mul_assoc]
      _ = _ := by rw [hU, mul_one, mul_one]
  rw [h3, gluingForm_map_mul, h1] at h2
  exact (mul_right_cancel₀ h0 h2).symm

/-- The values of an irreducible representation. -/
theorem value_eq_holonomy (ρ : IrreducibleRep g N 0) (x : Fin g × Fin 2) :
    Rep.value ρ.1 x = ρ.holonomy (FreeGroup.of x) := by
  rw [IrreducibleRep.holonomy, FreeGroup.lift_apply_of]
  rfl

/-- **Frames and functions with the periods of a tangent cocycle.** -/
theorem exists_isPeriodExpansion (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    (ρ : IrreducibleRep g N 0) (c : ρ.tangentCocycles) :
    ∃ w P X, IsFrameExpansion h (Rep.value ρ.1) w P ∧
      IsPeriodExpansion h (Rep.value ρ.1) (fun x => c.1 (FreeGroup.of x)) X := by
  obtain ⟨γ, hγ, rfl, hc⟩ := exists_curve ρ c
  have h1 : ∀ x i j, ContDiff ℝ ∞ fun t => Rep.value (γ t).1 x i j := fun x i j => by
    simpa only [value_eq_holonomy] using hγ.contDiff_holonomy (FreeGroup.of x) i j
  obtain ⟨J, L, P, hJ, hP, hd⟩ := exists_isFrameSeries (T := ℝ) (h := fun _ => h)
    (ρ := fun t => (γ t).1) (t₀ := 0) hg hN (.of_forall fun _ => hh)
    (fun x i j => contDiffAt_const) (fun x i j => (h1 x i j).contDiffAt) 0
  obtain ⟨P', hP'⟩ := hP.isMatrixFamily.exists_hasMatrixDerivAt hP.isOpen (by simp) hJ 1
  refine ⟨_, _, _, hP.isFrameExpansion 0 hJ, hd 1 P' hP' (.of_forall fun _ => rfl) _
    fun x i j => ?_⟩
  have h2 : c.1 (FreeGroup.of x) * Rep.value (γ 0).1 x =
      Matrix.of fun i j => deriv (fun t => Rep.value (γ t).1 x i j) 0 := by
    simp only [value_eq_holonomy]
    rw [← hc, velocity, mul_assoc, mul_eq_one_comm.1 ((γ 0).holonomy_mul_star _), mul_one]
  rw [h2]
  simpa [HasLineDerivAt] using ((h1 x i j).differentiable (by simp) 0).hasDerivAt

/-- All words that glue the bundle have non-zero values at a vacuum if one has. -/
theorem apply_ne_zero_of_glues [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N) (hh : IsTeichmullerPoint h)
    {K : ℕ} {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    {w' : List (RootFactor N)} (hw : IsGluingOf (mirrorMarking h) R w)
    (h0 : φ (loopOrbitVector hN K w) ≠ 0) (hP : IsFrameExpansion h R w' P) :
    φ (loopOrbitVector hN K w') ≠ 0 := by
  obtain ⟨r, hr, A, B, hAB⟩ := exists_isGluingData hg hh hw
  obtain ⟨r', A', B', hr', hAB', -⟩ := hP
  obtain ⟨_, -, χ, hχ, h1⟩ :=
    exists_forall_apply_eq_of_isGluingData hN hg hh hr hr' hAB hAB'
  rw [(h1 K φ hφ).1]
  exact mul_ne_zero (pow_ne_zero K hχ) h0

/-- **The connection form of a vacuum** is its form at the periods of the tangent cocycles. -/
theorem connectionForm_apply (Q : QuantumModuli g N 0) (hN : 2 ≤ N) {K : ℕ}
    {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    {ρ : IrreducibleRep g N 0} {w : List (RootFactor N)} (hw : Glues h ρ.1 w)
    (h0 : φ (loopOrbitVector hN K w) ≠ 0) : letI := Q.charted
    ∀ L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)), IsTangentMap ρ L →
      ∀ c, connectionForm Q hN h φ ρ.toModuli (L c) =
        vacuumForm hN h φ (Rep.value ρ.1) fun x => c.1 (FreeGroup.of x) := by
  let _ := Q.charted
  have : NeZero N := ⟨by omega⟩
  intro L hL c
  have hg := Q.two_le_genus
  obtain ⟨ρ', L', c', hρ', hL', hc', hb⟩ := Classical.epsilon_spec (p := fun b : ℂ =>
    ∃ (ρ' : IrreducibleRep g N 0)
      (L' : ρ'.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g N)))
      (c' : ρ'.tangentCocycles), ρ'.toModuli = ρ.toModuli ∧ IsTangentMap ρ' L' ∧ L' c' = L c ∧
        b = vacuumForm hN h φ (Rep.value ρ'.1) fun x => c'.1 (FreeGroup.of x))
    ⟨_, ρ, L, c, rfl, hL, rfl, rfl⟩
  refine Eq.trans hb ?_
  have hR : ∀ (ρ : IrreducibleRep g N 0) (x : Fin g × Fin 2),
      Rep.value ρ.1 x * star (Rep.value ρ.1 x) = 1 := fun ρ x => by
    rw [value_eq_holonomy, ρ.holonomy_mul_star]
  obtain ⟨k, rfl⟩ := toModuli_eq_iff.1 hρ'.symm
  -- the conjugate cocycle has the same tangent vector
  have h1 : L' (conjugateCocycle k c) = L c := by
    obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
    have h2 : (isSmoothRepCurve_conjugate hγ k).velocityCocycle rfl =
        conjugateCocycle k (hγ.velocityCocycle rfl) :=
      Subtype.ext (funext (velocity_conjugate hγ k))
    rw [← show hγ.velocityCocycle rfl = c from Subtype.ext hv, ← hL.mfderiv_eq, ← h2,
      ← hL'.mfderiv_eq]
    exact congrArg (fun F : ℝ → irreducibleModuli g N 0 =>
      (mfderiv 𝓘(ℝ) (𝓡 (moduliDim g N)) F 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (moduliDim g N))))
      (funext fun t => toModuli_conjugate k (γ t))
  obtain ⟨Y, -, -, hY⟩ := (hL'.eq_zero_iff (c' - conjugateCocycle k c)).1
    (by rw [map_sub, h1, hc', sub_self])
  obtain ⟨w₁, P₁, X₁, hP₁, hX₁⟩ := exists_isPeriodExpansion hg hN hh ρ c
  obtain ⟨w₂, P₂, X₂, hP₂, hX₂⟩ := exists_isPeriodExpansion hg hN hh (conjugate k ρ) c'
  obtain ⟨-, -, X₃, -, hX₃⟩ :=
    exists_isPeriodExpansion hg hN hh (conjugate k ρ) (conjugateCocycle k c)
  have h2 := vacuumForm_conjugate hg hN hh hφ k (hR ρ) hP₁ hX₁
    (apply_ne_zero_of_glues hg hN hh hφ hw h0 hP₁)
  have h3 := apply_ne_zero_of_glues hg hN hh hφ (glues_of_toModuli_eq (ρ := ρ.1)
    (ρ' := (conjugate k ρ).1) (congrArg Subtype.val hρ'.symm) hw) h0 hP₂
  have h4 := gluingForm_eq_mul_of_holomorphic (a := 1) (H := fun _ => Y) hg hN hh
    (hR (conjugate k ρ)) hφ hP₂ hX₃ hX₂ (differentiableOn_const _)
    ⟨fun i j => differentiableOn_const _, fun x z hz => by
      have h5 := hY (FreeGroup.of x)
      rw [← value_eq_holonomy] at h5
      rw [one_smul]
      exact (sub_eq_iff_eq_add.1 h5.symm)⟩
  rw [gluingForm_eq_vacuumForm_mul hg hN hh (hR _) hφ hP₂ hX₂ h3,
    gluingForm_eq_vacuumForm_mul hg hN hh (hR _) hφ hP₂ hX₃ h3, one_mul] at h4
  exact (mul_right_cancel₀ h3 h4).trans h2

end FurtherProofs.LaszloSection
