/-
The density of homogeneous coordinates as the logarithm of a holomorphic family.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.GenusTwo.ConeMap
import Canon.Lemmas.FurtherNotions.HitchinOperator.PolarFamily

/-!
# The density of homogeneous coordinates as the logarithm of a holomorphic family

Let `c` be complex coordinates of Teichmüller space near `y₀` in which homogeneous coordinates of
the moduli space, in a suitable basis, are holomorphic.  Up to a part that does not depend on the
class `x`, the density of homogeneous coordinates at `x` is the restriction to the diagonal of
`log |F x (w, w')|`, where `F x` is holomorphic in `w` and `w'` and has no zeros.

## Main result

* `FurtherNotions.HitchinOperator.exists_polarDensity`
-/

open FurtherTheory.Faithful Filter Function Matrix Metric QuantumRep.SUn Set
open scoped ComplexOrder ContDiff Topology

noncomputable section

namespace FurtherNotions.HitchinOperator

/-- A positive definite form in another basis. -/
theorem exists_posDef_turned {m : ℕ} {M P : Matrix (Fin m) (Fin m) ℂ} (hM : IsUnit M)
    (hP : P.PosDef) : ∃ P' : Matrix (Fin m) (Fin m) ℂ, P'.PosDef ∧ ∀ u v,
      (M *ᵥ u) ⬝ᵥ P' *ᵥ star (M *ᵥ v) = u ⬝ᵥ P *ᵥ star v := by
  have h1 : M⁻¹ * M = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hM)
  have h2 : IsUnit M⁻¹ᵀ := M⁻¹.isUnit_transpose.2 (isUnit_nonsing_inv_iff.2 hM)
  refine ⟨M⁻¹ᵀ * P * star M⁻¹ᵀ, h2.posDef_star_right_conjugate_iff.2 hP, fun u v => ?_⟩
  have h3 : star M⁻¹ᵀ *ᵥ star (M *ᵥ v) = star v := by
    have h4 : (star M⁻¹ᵀ)ᵀ = M⁻¹ᴴ := rfl
    rw [star_mulVec, ← vecMul_transpose, h4, vecMul_vecMul, ← conjTranspose_mul, h1,
      conjTranspose_one, vecMul_one]
  have h4 : (M *ᵥ u) ᵥ* M⁻¹ᵀ = u := by
    rw [vecMul_transpose, mulVec_mulVec, h1, one_mulVec]
  rw [mul_assoc, dotProduct_mulVec, ← vecMul_vecMul, h4, ← dotProduct_mulVec, ← mulVec_mulVec, h3]

variable {g n N m r : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {V : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}

/-- A function on the cone that is constant on its lines is a function on the moduli space. -/
theorem continuousOn_uncurry_frame (hF : IsHitchinFrame Q C V Z q) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ V) {E : Type*} [TopologicalSpace E] {S : Set E} (hS : IsOpen S) {U : Set (Fin m → ℂ)}
    (hU : IsOpen U) (hZU : ∀ p : IrrTotal Q, Z y p.1 ∈ U) {F : (Fin m → ℂ) → E → ℂ}
    (hFc : ContinuousOn (uncurry F) (U ×ˢ S))
    (hFs : ∀ z ∈ U, ∀ a : ℂ, a ≠ 0 → EqOn (F (a • z)) (F z) S) :
    ContinuousOn (uncurry fun x => F (Z y (surjInv (surjective_projIrr Q) x).1)) (univ ×ˢ S) := by
  let := Q.charted
  let := Q.isManifold
  rintro ⟨x, ξ⟩ ⟨-, hξ⟩
  obtain ⟨p, rfl⟩ := surjective_projIrr Q x
  obtain ⟨σ, hσp, hσ, hσπ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    Q.contMDiff_proj (Q.surjective_mfderiv_proj p)
  have h1 : ContinuousAt (uncurry fun x => F (Z y (σ x).1)) (Q.projIrr p, ξ) := by
    have h2 : ContinuousAt (fun x => (Z y (σ x).1)) (Q.projIrr p) :=
      (hF.contMDiff_frame hy).continuous.continuousAt.comp hσ.self_of_nhds.continuousAt
    have h3 : ContinuousAt (fun x : irreducibleModuli g n d × E => (Z y (σ x.1).1, x.2))
        (Q.projIrr p, ξ) :=
      (ContinuousAt.comp (f := Prod.fst) (x := (Q.projIrr p, ξ)) h2 continuousAt_fst).prodMk
        continuousAt_snd
    exact ContinuousAt.comp (g := uncurry F) (hFc.continuousAt ((hU.prod hS).mem_nhds
      ⟨hZU (σ (Q.projIrr p)), hξ⟩)) h3
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_fst.eventually hσπ,
    continuousAt_snd.eventually (hS.mem_nhds hξ)] with x hx hx'
  have h2 := surjInv_eq (surjective_projIrr Q) x.1
  obtain ⟨a, ha⟩ := (Q.proj_eq_iff (surjInv (surjective_projIrr Q) x.1).1 (σ x.1).1).1
    (congrArg Subtype.val (h2.trans hx.symm))
  have h3 := hFs _ (hZU (σ x.1)) a a.coe_ne_zero hx'
  rw [← hF.frame_smul hy ha] at h3
  exact h3.symm

/-- The determinants of the maps between the homogeneous coordinates. -/
theorem log_abs_det_coneMap (hF : IsHitchinFrame Q C V Z q) (hm : moduliDim g n + 2 = 2 * m)
    {y₀ y : EuclideanSpace ℝ (Fin N)} (hy₀ : y₀ ∈ V) (hy : y ∈ V) {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : IsUnit M) (p : IrrTotal Q) {D : (Fin m → ℂ) →L[ℝ] Fin m → ℂ}
    (hD : ∀ u, D u = M *ᵥ fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (Z y₀ p.1) u) :
    Real.log |D.det| = coneDensity Z y (Q.projIrr p) - coneDensity Z y₀ (Q.projIrr p) +
      2 * Real.log ‖M.det‖ := by
  have h1 : D.det = ‖M.det‖ ^ 2 * (fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (Z y₀ p.1)).det := by
    have h2 : D.toLinearMap = (toLin' M).restrictScalars ℝ ∘ₗ
      (fderiv ℝ (fun z => coneMap Z y₀ (y, z)) (Z y₀ p.1)).toLinearMap := LinearMap.ext hD
    rw [ContinuousLinearMap.det, h2, LinearMap.det_comp, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, LinearMap.det_toLin']
    simp [Complex.normSq_eq_norm_sq, ContinuousLinearMap.det]
  rw [h1, abs_mul, abs_det_fderiv_coneMap hF hy₀ hy hm, abs_of_nonneg (by positivity), Real.log_mul
    (pow_ne_zero 2 (norm_ne_zero_iff.2 ((isUnit_iff_isUnit_det _).1 hM).ne_zero))
      (Real.exp_ne_zero _), Real.log_exp, Real.log_pow, add_comm]
  norm_num

/-- **The density of homogeneous coordinates is the logarithm of a holomorphic family** without
zeros, on the diagonal. -/
theorem exists_polarDensity (hF : IsHitchinFrame Q C V Z q) (hm : moduliDim g n + 2 = 2 * m)
    {y₀ : EuclideanSpace ℝ (Fin N)}
    {c : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin N)) (Fin r → ℂ)}
    {A : EuclideanSpace ℝ (Fin N) → Matrix (Fin m) (Fin m) ℂ} (h₀ : y₀ ∈ c.source)
    (hcV : c.source ⊆ V) (hc : ContDiffOn ℝ ∞ c.symm c.target)
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun y => A y i j) c.source) (hA' : ∀ y ∈ c.source, IsUnit (A y))
    (hZ : ∀ p : IrrTotal Q,
      DifferentiableOn ℂ (fun w => A (c.symm w) *ᵥ Z (c.symm w) p.1) c.target) :
    ∃ (R B : ℝ) (F : irreducibleModuli g n d → (Fin r → ℂ) × (Fin r → ℂ) → ℂ), 0 < R ∧
      ball (c y₀) R ⊆ c.target ∧
      ContinuousOn (uncurry F) (Set.univ ×ˢ ball (c y₀, star (c y₀)) R) ∧
      (∀ x, DifferentiableOn ℂ (F x) (ball (c y₀, star (c y₀)) R)) ∧
      (∀ x, ∀ ξ ∈ ball (c y₀, star (c y₀)) R, F x ξ ≠ 0) ∧
      (∀ x, ∀ w ∈ ball (c y₀) R, Real.log ‖F x (w, star w)‖ = coneDensity Z (c.symm w) x -
        coneDensity Z y₀ x + 2 * Real.log (‖(A (c.symm w)).det‖ / ‖(A y₀).det‖)) ∧
      ∀ x, ∀ w ∈ ball (c y₀) R, ∀ w' ∈ ball (c y₀) R, 2 * Real.log ‖F x (w, star w')‖ ≤
        B + Real.log ‖F x (w, star w)‖ + Real.log ‖F x (w', star w')‖ := by
  have hy₀ : y₀ ∈ V := hcV h₀
  have hcy₀ : c.symm (c y₀) = y₀ := c.left_inv h₀
  obtain ⟨R, hR, hRc⟩ := Metric.isOpen_iff.1 c.open_target _ (c.map_source h₀)
  have hw : ∀ w ∈ ball (c y₀) R, c.symm w ∈ c.source := fun w hw => c.map_target (hRc hw)
  let U : Set (Fin m → ℂ) := {z | ∃ (a : ℂ) (p : IrrTotal Q), a ≠ 0 ∧ z = a • Z y₀ p.1}
  have hUs : ∀ z ∈ U, ∀ a : ℂ, a ≠ 0 → a • z ∈ U := by
    rintro _ ⟨b, p, hb, rfl⟩ a ha
    exact ⟨a * b, p, mul_ne_zero ha hb, smul_smul a b _⟩
  have hU : IsOpen U := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨a, p, ha, rfl⟩
    have h1 : ∀ᶠ z in 𝓝 (Z y₀ p.1), z ∈ U :=
      hF.eventually_frame hy₀ hm (.of_forall fun p b hb => ⟨b, p, hb, rfl⟩)
    have h2 : Tendsto (fun z : Fin m → ℂ => a⁻¹ • z) (𝓝 (a • Z y₀ p.1)) (𝓝 (Z y₀ p.1)) := by
      have h3 := (continuous_const_smul a⁻¹).tendsto (a • Z y₀ p.1)
      rwa [inv_smul_smul₀ ha] at h3
    exact (h2.eventually h1).mono fun z hz => smul_inv_smul₀ ha z ▸ hUs _ hz a ha
  -- the maps between the turned coordinates
  obtain ⟨B, hBdef⟩ : ∃ B : (Fin r → ℂ) → Matrix (Fin m) (Fin m) ℂ,
    ∀ w, B w = (A y₀)⁻¹ * A (c.symm w) := ⟨_, fun _ => rfl⟩
  have hB : ∀ w ∈ ball (c y₀) R, IsUnit (B w) := fun w h => by
    rw [hBdef]
    exact (isUnit_nonsing_inv_iff.2 (hA' y₀ h₀)).mul (hA' _ (hw w h))
  have hB0 : B (c y₀) = 1 := by
    rw [hBdef, hcy₀, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (hA' y₀ h₀))]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Fin r → ℂ) × (Fin m → ℂ) → Fin m → ℂ,
    ∀ x, Ψ x = B x.1 *ᵥ coneMap Z y₀ (c.symm x.1, x.2) := ⟨_, fun _ => rfl⟩
  have hK : ∀ w ∈ ball (c y₀) R, ∀ z ∈ U, ∃ K : Matrix (Fin m) (Fin m) ℂ, K.PosDef ∧ ∀ u v,
      (B w *ᵥ u) ⬝ᵥ K *ᵥ star (B w *ᵥ v) =
        u ⬝ᵥ levi (coneNorm Z (c.symm w)) (coneMap Z y₀ (c.symm w, z)) *ᵥ star v := by
    rintro w h _ ⟨a, p, ha, rfl⟩
    rw [coneMap_smul_frame hF hy₀ (hcV (hw w h)) ha, levi_coneNorm_smul hF (hcV (hw w h)) hm p ha]
    exact exists_posDef_turned (hB w h) (posDef_levi_coneNorm hF (hcV (hw w h)) hm p)
  choose! K hKp hK using hK
  have hΨs : ContDiffOn ℝ ∞ Ψ (ball (c y₀) R ×ˢ U) := by
    rintro ⟨w, _⟩ ⟨h, a, p, ha, rfl⟩
    have h1 : ContDiffAt ℝ ∞ c.symm w := hc.contDiffAt (c.open_target.mem_nhds (hRc h))
    have h2 : ContDiffAt ℝ ∞ (fun x : (Fin r → ℂ) × (Fin m → ℂ) => coneMap Z y₀ (c.symm x.1, x.2))
        (w, a • Z y₀ p.1) :=
      ContDiffAt.comp (g := coneMap Z y₀) (f := fun x => (c.symm x.1, x.2)) (w, a • Z y₀ p.1)
        (contDiffAt_coneMap hF hy₀ (hcV (hw w h)) ha hm p)
        ((h1.comp (w, a • Z y₀ p.1) contDiffAt_fst).prodMk contDiffAt_snd)
    have h3 : ∀ i j, ContDiffAt ℝ ∞ (fun w => B w i j) w := fun i j => by
      simp only [hBdef, Matrix.mul_apply]
      exact .sum fun k _ => contDiffAt_const.mul
        (((hA k j).contDiffAt (c.open_source.mem_nhds (hw w h))).comp w h1)
    have h4 : ContDiffAt ℝ ∞ (fun (x : (Fin r → ℂ) × (Fin m → ℂ)) i =>
        ∑ j, B x.1 i j * coneMap Z y₀ (c.symm x.1, x.2) j) (w, a • Z y₀ p.1) :=
      contDiffAt_pi.2 fun i => .sum fun j _ => (ContDiffAt.comp (g := fun w => B w i j)
        (f := Prod.fst) (w, a • Z y₀ p.1) (h3 i j) contDiffAt_fst).mul (contDiffAt_pi.1 h2 j)
    rw [funext hΨ]
    exact h4.contDiffWithinAt
  have hΨh : ∀ z ∈ U, DifferentiableOn ℂ (fun w => Ψ (w, z)) (ball (c y₀) R) := by
    rintro _ ⟨a, p, ha, rfl⟩
    refine (((A y₀)⁻¹.mulVecLin.toContinuousLinearMap.differentiable.comp_differentiableOn
      ((hZ p).mono hRc)).const_smul a).congr fun w h => ?_
    rw [hΨ, hBdef, coneMap_smul_frame hF hy₀ (hcV (hw w h)) ha, mulVec_smul, ← mulVec_mulVec]
    rfl
  have hΨ0 : ∀ z ∈ U, Ψ (c y₀, z) = z := by
    rintro _ ⟨a, p, ha, rfl⟩
    rw [hΨ, hB0, one_mulVec, hcy₀, coneMap_smul_frame hF hy₀ hy₀ ha]
  have hΨc : ∀ z ∈ U, ∀ a : ℂ, a ≠ 0 →
      a • z ∈ U ∧ ∀ w ∈ ball (c y₀) R, Ψ (w, a • z) = a • Ψ (w, z) := fun z hz a ha =>
    ⟨hUs z hz a ha, fun w h => by
      rw [hΨ, hΨ, coneMap_smul hF hy₀ (hcV (hw w h)) ha, mulVec_smul]⟩
  have hΨd : ∀ w ∈ ball (c y₀) R, ∀ z ∈ U, ∀ u, fderiv ℝ (fun z => Ψ (w, z)) z u =
      B w *ᵥ fderiv ℝ (fun z => coneMap Z y₀ (c.symm w, z)) z u := by
    rintro w h _ ⟨a, p, ha, rfl⟩ u
    have h1 : DifferentiableAt ℝ (fun z => coneMap Z y₀ (c.symm w, z)) (a • Z y₀ p.1) :=
      (ContDiffAt.comp (f := fun z => (c.symm w, z)) (a • Z y₀ p.1)
        (contDiffAt_coneMap hF hy₀ (hcV (hw w h)) ha hm p) (by fun_prop)).differentiableAt (by simp)
    have h2 := ((B w).mulVecLin.restrictScalars ℝ).toContinuousLinearMap.hasFDerivAt.comp
      (a • Z y₀ p.1) h1.hasFDerivAt
    rw [funext fun z => hΨ (w, z)]
    exact congrArg (fun L : (Fin m → ℂ) →L[ℝ] Fin m → ℂ => L u) h2.fderiv
  have hσ : ∀ w ∈ ball (c y₀) R, ∀ z ∈ U, ∀ u v,
      (fderiv ℝ (fun z => Ψ (w, z)) z u ⬝ᵥ K w z *ᵥ star (fderiv ℝ (fun z => Ψ (w, z)) z v)).im =
        (u ⬝ᵥ K (c y₀) z *ᵥ star v).im := by
    rintro w h _ ⟨a, p, ha, rfl⟩ u v
    have h0 := mem_ball_self (x := c y₀) hR
    have hz : a • Z y₀ p.1 ∈ U := ⟨a, p, ha, rfl⟩
    have h1 := hK _ h0 _ hz u v
    rw [hB0, one_mulVec, one_mulVec, hcy₀, coneMap_smul_frame hF hy₀ hy₀ ha,
      levi_coneNorm_smul hF hy₀ hm p ha] at h1
    rw [hΨd w h _ hz, hΨd w h _ hz, hK w h _ hz, coneMap_smul_frame hF hy₀ (hcV (hw w h)) ha,
      levi_coneNorm_smul hF (hcV (hw w h)) hm p ha,
      im_fderiv_coneMap hF hy₀ (hcV (hw w h)) ha hm, h1]
  obtain ⟨b, F, hF1, hF2, hF3⟩ := exists_polarFamily hU hΨs hΨh hΨ0 hΨc hKp hσ
  have hxU : ∀ p : IrrTotal Q, Z y₀ p.1 ∈ U := fun p => ⟨1, p, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨R / 2, b, fun x => F (Z y₀ (surjInv (surjective_projIrr Q) x).1), half_pos hR,
    (ball_subset_ball (half_le_self hR.le)).trans hRc, ?_, fun x => (hF3 _ (hxU _)).1,
    fun x => (hF3 _ (hxU _)).2.1, fun x w hw' => ?_, fun x => (hF3 _ (hxU _)).2.2.2⟩
  · exact continuousOn_uncurry_frame hF hy₀ isOpen_ball hU hxU hF1 hF2
  · have h := ball_subset_ball (half_le_self hR.le) hw'
    have h1 := log_abs_det_coneMap hF hm hy₀ (hcV (hw w h)) (hB w h)
      (surjInv (surjective_projIrr Q) x) (hΨd w h _ (hxU _))
    rw [surjInv_eq (surjective_projIrr Q) x, ← (hF3 _ (hxU _)).2.2.1 w hw', hBdef, det_mul,
      det_nonsing_inv, Ring.inverse_eq_inv', norm_mul, norm_inv, inv_mul_eq_div] at h1
    exact h1

end FurtherNotions.HitchinOperator

end
