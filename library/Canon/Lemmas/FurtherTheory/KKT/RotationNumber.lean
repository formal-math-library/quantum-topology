/-
A Pontryagin number of a changed framing and the logarithm of its series, with no uniqueness.
-/
import Canon.Lemmas.Jacobi.PropagatorSeries
import Canon.Lemmas.Manifold.Pontryagin.SphereFilling
import Canon.Lemmas.Manifold3.KKT.Anomaly.DataIntegral
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.Assembly
import Canon.Lemmas.Manifold3.KKT.Primitive.Existence
import Canon.Lemmas.Manifold3.KKT.Stokes.DiagonalVariation
import Canon.Lemmas.Manifold3.KKT.Stokes.DirectionVariation

/-!
# A change of framing without uniqueness of Pontryagin numbers

A number of one framing standard at infinity gives one of every other with the same end: the
number less `(24π²)⁻¹ ∫ tr (a ∧ a ∧ a)` for the rotation factor of the change, the triangular
factor adding nothing.  With this number the logarithm of the series moves by `(p' - p) / 4`
times `-64 π²` times the series of the faces of total collision.

## Main results

* `FurtherTheory.RotationNumber.isAsymptoticFramingNumber_turning`.
* `FurtherTheory.RotationNumber.exists_propagator_log_eq`.
* `FurtherTheory.RotationNumber.exists_number_log_eq`.
* `FurtherTheory.RotationNumber.exists_number_of_exists`.
-/

open Set Filter Manifold Manifold3 Manifold3.KKT MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace FurtherTheory.RotationNumber

section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {τ τ' : (x : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {e : R3 → M} {r p : ℝ}

/-- A number of the second framing through the rotation factor of the change. -/
theorem isAsymptoticFramingNumber_turning (hs' : IsStandardAtInfinity o e r τ')
    (hp : IsAsymptoticFramingNumber o e r τ p) :
    IsAsymptoticFramingNumber o e r τ' (p - 1 / (24 * Real.pi ^ 2) *
      Manifold.integral (𝓡 3) o (cubeTraceForm (turningFactor (changeRows e τ τ')))) := by
  have hs := hp.1
  set g := endRatio e τ τ' with hg_def
  set rows : M → Fin 3 → R3 := changeRows e τ τ' with hrows_def
  have hdet := tripleDet_changeRows hs hs'
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g := contMDiff_endRatio hs hs'
  set R := turningFactor rows with hR_def
  have hR : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ R :=
    contMDiff_turningFactor hdet (contMDiff_changeRows hs hs')
  have hdR : ∀ x, (R x).det = 1 := fun x => det_turningFactor (hdet x)
  have hbR : ∀ x, Function.Bijective (R x) := fun x =>
    bijective_of_det_pos (by rw [hdR]; exact one_pos)
  have huR : ∀ x, IsUnit (R x) := fun x => isUnit_of_bijective (hbR x)
  set T : M → EndThree := fun x => g x * Ring.inverse (R x) with hT_def
  have hTR : (fun x => T x * R x) = g := funext fun x => by
    simp only [hT_def, mul_assoc, Ring.inverse_mul_cancel _ (huR x), mul_one]
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ T := fun x => by
    obtain ⟨u, hu⟩ := huR x
    exact (hg x).clm_comp
      ((hu ▸ contDiffAt_ringInverse ℝ u : ContDiffAt ℝ ∞ Ring.inverse (R x)).comp_contMDiffAt
        (hR x))
  have hdT : ∀ x, 0 < (T x).det := fun x => by
    have h : (T x).det * (R x).det = (g x).det := by
      rw [← congrFun hTR x]
      exact (map_mul LinearMap.det (T x : R3 →ₗ[ℝ] R3) (R x : R3 →ₗ[ℝ] R3)).symm
    rw [hdR, mul_one] at h
    rw [h]
    exact det_endRatio_pos hs hs' x
  have hR1 : ∀ w, ‖w‖ < r → R (e w) = 1 := fun w hw => by
    show rowEnd (rowFrame (endRows (g (e w)))) = 1
    rw [hg_def, endRatio_eq_one hs hs' hw, endRows_one, rowFrame_standard, ← endRows_one,
      rowEnd_endRows]
  have hT1 : ∀ w, ‖w‖ < r → T (e w) = 1 := fun w hw => by
    simp only [hT_def, hR1 w hw, Ring.inverse_one, mul_one]
    exact endRatio_eq_one hs hs' hw
  have htri : ∀ x, (endMatrix (T x)).BlockTriangular OrderDual.toDual := fun x i j hij => by
    rw [endMatrix_apply]
    have hinv : Ring.inverse (R x) (EuclideanSpace.single j 1) = rowFrame (rows x) j := by
      rw [← rowEnd_frame (isFrame_rowFrame (hdet x)) j]
      exact ringInverse_apply (huR x) _
    show g x (Ring.inverse (R x) (EuclideanSpace.single j 1)) i = 0
    rw [hinv, ← rowEnd_endRows (g x), rowEnd_apply]
    exact triangularEntry_eq_zero (hdet x) (OrderDual.toDual_lt_toDual.1 hij)
  have hzero : Manifold.integral (𝓡 3) o (cubeTraceForm T) = 0 := by
    have e0 : cubeTraceForm T = 0 := funext fun x =>
      cubeTraceForm_eq_zero_of_blockTriangular ((hT x).mdifferentiableAt (by simp))
        (bijective_of_det_pos (hdT x)) OrderDual.toDual.injective htri
    rw [e0, Manifold.integral]
    split_ifs
    · exact finsum_eq_zero_of_forall_eq_zero fun c =>
        setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _
    · rfl
  have h := isAsymptoticFramingNumber_frameMul hR (fun x => by rw [hdR]; exact one_pos) hR1
    (isAsymptoticFramingNumber_frameMul hT hdT hT1 hp)
  rw [hzero, mul_zero, sub_zero,
    frameMul_frameMul (fun x => bijective_of_det_pos (hdT x)) hbR, hTR] at h
  exact isAsymptoticFramingNumber_congr hs' (fun x hx => (frameMul_endRatio hx).symm) h

omit [CompactSpace M] [T2Space M] in
/-- Smooth framings differ by a smooth positive change. -/
theorem exists_frameMul_eq {σ σ' : (x : M) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
    (hF : IsFraming o σ)
    (hfr : IsLocalFrameOn (𝓡 3) R3 ∞ (fun i x => σ x (EuclideanSpace.single i 1)) univ)
    (hF' : IsFraming o σ')
    (hfr' : IsLocalFrameOn (𝓡 3) R3 ∞ (fun i x => σ' x (EuclideanSpace.single i 1)) univ) :
    ∃ g : M → EndThree, ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g ∧ (∀ x, 0 < (g x).det) ∧
      frameMul σ g = σ' :=
  ⟨frameRatio σ σ', fun _ => contMDiffAt_frameRatio hfr hfr' isOpen_univ (mem_univ _),
    fun x => det_frameRatio_pos (hF.2 x) (hF'.2 x), frameMul_frameRatio⟩

/-- **One number gives numbers for all**: every framing standard at infinity, for any end, has a
number as soon as one has, for the smooth fillings differ by smooth changes. -/
theorem exists_number_of_exists {e' : R3 → M} {r' : ℝ}
    (hs' : IsStandardAtInfinity o e' r' τ') (hp : IsAsymptoticFramingNumber o e r τ p) :
    ∃ p', IsAsymptoticFramingNumber o e' r' τ' p' := by
  obtain ⟨-, -, -, -, -, -, σ₀, σ, q, q₀, -, -, -, -, -, -, -, -, -, -, hq, hq₀, -⟩ := hp
  obtain ⟨ρ, h, e₀, φ₀, τ₀, σ₀', σ', hρ, hρr, he, hφ, hi, hrange, hglue, ht, hf, hf₀, hF, hfr,
    hF₀, hfr₀⟩ := hs'.exists_fillings
  obtain ⟨g, hg, hdg, hgσ⟩ := exists_frameMul_eq hq.1 hq.2.1 hF hfr
  obtain ⟨g₀, hg₀, hdg₀, hgσ₀⟩ := exists_frameMul_eq hq₀.1 hq₀.2.1 hF₀ hfr₀
  have h₁ := isFramingNumber_frameMul hg hdg hq
  have h₂ := isFramingNumber_frameMul hg₀ hdg₀ hq₀
  rw [hgσ] at h₁
  rw [hgσ₀] at h₂
  exact ⟨_, hs', ρ, h, e₀, φ₀, τ₀, σ₀', σ', _, _, hρ, hρr, he, hφ, hi, hrange, hglue, ht, hf,
    hf₀, h₁, h₂, rfl⟩

end

variable {M : BordismB.ClosedOrientedManifold 3} {e : R3 → M.carrier} {r p : ℝ}
  {τ τ' : (x : M.carrier) → R3 ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {η : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
  {Z : Jacobi.Space.Completed ℝ}

/-- For a second framing some propagator moves the logarithm of the series as that number
does. -/
theorem exists_propagator_log_eq (hη : IsPropagator M.orientation e r τ η)
    (hs' : IsStandardAtInfinity M.orientation e r τ')
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z) :
    ∃ η' Z', IsPropagator M.orientation e r τ' η' ∧
      Jacobi.Space.IsConfigurationSeries M.orientation η' Z' ∧
      GradedCompletion.log Z' = ((-(1 / (24 * Real.pi ^ 2)) *
        Manifold.integral (𝓡 3) M.orientation (cubeTraceForm (turningFactor (changeRows e τ τ')))) /
          4) • ((-(64 * Real.pi ^ 2)) • anomalySeries) + GradedCompletion.log Z := by
  have hs := hη.1
  obtain ⟨Ω, hΩ, h0, hη'⟩ := exists_isFamily_framingData hs' hη
  obtain ⟨c, rate, hc, hcoef, hint⟩ :=
    exists_rate_framingData (tripleDet_changeRows hs hs') (contMDiff_changeRows hs hs')
      M.orientation
  obtain ⟨Z', hZ', -⟩ := Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries hη'
  refine ⟨slice Ω 1, Z', hη', hZ', GradedCompletion.ext fun d => ?_⟩
  have h := log_eq_of_hasLogVariation
    (hasLogVariation_of_isFamily hΩ h0 (fun _ _ _ => rfl) hc)
    (rate := fun t => -rate t) (fun t n D hD => by rw [hcoef t n D hD, neg_mul]) hZ hZ'
  rw [h, map_add, map_add, intervalIntegral.integral_neg, hint, map_smul, map_smul, map_smul,
    smul_smul]
  congr 2
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- On a rational homology sphere a number of one framing gives, for every framing with the same
end and every propagator of it, a number by whose quarter difference the logarithm moves. -/
theorem exists_number_log_eq (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (hη : IsPropagator M.orientation e r τ η)
    (hp : IsAsymptoticFramingNumber M.orientation e r τ p)
    (hZ : Jacobi.Space.IsConfigurationSeries M.orientation η Z)
    {η' : (q : M.carrier × M.carrier) → TangentSpace ((𝓡 3).prod (𝓡 3)) q [⋀^Fin 2]→L[ℝ] ℝ}
    {Z' : Jacobi.Space.Completed ℝ} (hη' : IsPropagator M.orientation e r τ' η')
    (hZ' : Jacobi.Space.IsConfigurationSeries M.orientation η' Z') :
    ∃ p', IsAsymptoticFramingNumber M.orientation e r τ' p' ∧
      GradedCompletion.log Z' =
        ((p' - p) / 4) • ((-(64 * Real.pi ^ 2)) • anomalySeries) + GradedCompletion.log Z := by
  refine ⟨_, isAsymptoticFramingNumber_turning hη'.1 hp, ?_⟩
  obtain ⟨η₁, Z₁, hη₁, hZ₁, h⟩ := exists_propagator_log_eq hη hη'.1 hZ
  have hsame := GradedCompletion.ext (hasPropagatorIndependence_of_primitives M
    (fun _ _ _ _ _ a b => exists_isPrimitive hM a b) e r τ' η₁ η' Z₁ Z' hη₁ hη' hZ₁ hZ')
  rw [hsame, h]
  congr 3
  ring

end FurtherTheory.RotationNumber

end
