/-
Data of symplectic Khovanov cohomology on one strand along turning points.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.DehnTwist.NotIdentity
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Data
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.TurnedPhase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.BraidLoops

/-!
# One strand, turned and turned back

Two opposite points that turn by the angles `φ s`, with `φ 0 = φ 1 = 0`, are a loop of the trivial
braid.  Transport turns the sphere of Hermitian matrices with them, and its grading grows by
`φ s / π`.

## Main results

* `KhovanovStudies.SymplecticKhovanov.isBraidLoop_turned`.
* `KhovanovStudies.SymplecticKhovanov.exists_invariantData_turned`.
-/

open Set EmbeddedKahler SymplecticKhovanov Braid SeidelSmith.Transport FurtherNotions.KahlerFloer
open FurtherNotions.AbouzaidSmith.Sphere FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace KhovanovStudies.SymplecticKhovanov

variable {φ : ℝ → ℝ}

/-- Points that turn about the origin and back are a loop of the trivial braid. -/
theorem isBraidLoop_turned {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (h0 : ∑ k, t k = 0)
    (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    IsBraidLoop t 1 fun s k => (Circle.exp (φ s) : ℂ) * t k := by
  have hi : ∀ z : Circle, Function.Injective fun k => (z : ℂ) * t k := fun z =>
    (mul_right_injective₀ z.coe_ne_zero).comp (Complex.ofReal_injective.comp ht.injective)
  have hc : IsCentredLoop (fun k => (t k : ℂ)) fun s k => (Circle.exp (φ s) : ℂ) * t k := by
    refine ⟨contDiff_pi.2 fun k => ?_, by simp [hφ0], by simp [hφ1], fun s _ => ⟨hi _, ?_⟩⟩
    · simp only [Circle.coe_exp]
      exact (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hφ).mul
        contDiff_const)).mul contDiff_const
    · rw [← Finset.mul_sum, ← Complex.ofReal_sum, h0, Complex.ofReal_zero, mul_zero]
  obtain ⟨-, a, p, seg, w, hp, hs, hw, H⟩ := isBraidLoop_const ht h0
  obtain ⟨q, hq⟩ := SeidelSmith.exists_hasTrace_loop hc (a := a) (by simpa using hp.2 0)
  refine ⟨hc, a, q, seg, w, hq.isTraceOf hc.1.continuous.continuousOn, hs, hw,
    (SeidelSmith.homotopic_of_deformation hq hp.hasTrace
      (H := fun x k => (Circle.exp ((1 - x.1) * φ x.2) : ℂ) * t k) ?_ (fun _ _ _ _ => hi _)
      ?_ ?_ ?_ ?_).trans H⟩
  · have := hφ.continuous
    fun_prop
  all_goals simp [hφ0, hφ1]

/-- **Transport along turning points turns the sphere** of one arc with them. -/
theorem exists_turned_transport (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    ∃ (c σ : ℝ) (U : Slice 1 → ℝ → Slice 1),
      IsRescaledTransport (fun s => fibre 1 fun k =>
        (Circle.exp (φ s) : ℂ) * symmetricPoints 1 k) c σ U ∧
      (∀ y ∈ roundSphere, ‖y‖ ^ 2 / 4 ≤ c) ∧
      ∀ s ∈ Icc 0 (1 + σ), ∀ y ∈ roundSphere, U y s = Circle.exp (φ (min s 1)) • y := by
  have ht := strictMono_symmetricPoints 1
  obtain ⟨⟨hγ, hγ0, -, hγi⟩, -⟩ := isBraidLoop_turned ht (sum_symmetricPoints 1) hφ hφ0 hφ1
  have hP := isExactPath_of_isNested isNestedMatchingLagrangian_roundSphere
  have hF : ∀ s, fibre 1 (fun k => (Circle.exp (φ s) : ℂ) * symmetricPoints 1 k) =
      quadric (E := Slice 1) adjointMap ((Circle.exp (φ s) : ℂ) ^ 2 * (2 : ℝ)) := fun s => by
    refine (fibre_one _).trans (congrArg (quadric (E := Slice 1) adjointMap) ?_)
    simp [symmetricPoints]
    ring
  have hLF : roundSphere ⊆ fibre 1 fun k => (symmetricPoints 1 k : ℂ) :=
    hP.mapsTo 0 (left_mem_Icc.2 zero_le_one)
  replace hLF := hLF.trans_eq (congrArg (fibre 1) hγ0.symm)
  obtain ⟨c, σ, U, -, hU, hc, -⟩ := (isTameFamily_fibreEquation le_rfl).exists_transport hγ
    (fun s hs => (hγi s hs).1) hP.isCompact (hLF.trans_eq (level_fibreEquation le_rfl _).symm)
  simp only [level_fibreEquation le_rfl] at hU
  refine ⟨c, σ, U, hU, hc, fun s hs y hy => ?_⟩
  have h0 := hU.start y (hLF hy) (hc y hy)
  have hd : ∀ s, HasDerivAt (fun s => (Circle.exp (φ s) : ℂ))
      (Complex.exp (φ s * Complex.I) * (deriv φ s * Complex.I)) s := fun s => by
    simp only [Circle.coe_exp]
    exact (((hφ.differentiable (by simp) s).hasDerivAt.ofReal_comp).mul_const Complex.I).cexp
  have h1 := hU.isTransportLine y (hLF hy) (hc y hy)
  have h2 := isConjugation_adjointMap.isTransportLine_smul hy (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => (Circle.exp (φ s)).coe_ne_zero) two_ne_zero (fun s _ => hF s) σ (I := Icc 0 1)
  simp only [← level_fibreEquation (le_refl 1)] at h1 h2
  have h3 := eqOn_of_isTransportLine (isTameFamily_fibreEquation le_rfl) hγ
    (fun s hs => (hγi s hs).1) h1 h2 (by simp [h0, hφ0])
  rcases le_total s 1 with h | h
  · rw [min_eq_left h]
    exact h3 ⟨hs.1, h⟩
  · have h4 := isTransportLine_of_isLiouvilleLine (hU.isLiouvilleLine y (hLF hy) (hc y hy))
    have h5 := isTransportLine_of_isLiouvilleLine
      (isConjugation_adjointMap.isLiouvilleLine_const hy two_ne_zero (Icc 1 (1 + σ)))
    have hF1 := (hF 1).trans (by rw [hφ1, Circle.exp_zero, Circle.coe_one, one_pow, one_mul])
    simp only [← hF1, ← level_fibreEquation (le_refl 1)] at h4 h5
    rw [min_eq_right h, hφ1, Circle.exp_zero, one_smul]
    exact eqOn_of_isTransportLine (isTameFamily_fibreEquation le_rfl) contDiff_const
      (fun _ _ => (hγi 1 (right_mem_Icc.2 zero_le_one)).1) h4 h5
      ((h3 (right_mem_Icc.2 zero_le_one)).trans (by simp [hφ1])) ⟨h, hs.2⟩

/-- **Data along turning points**: transport turns the sphere by `φ s`, and the continued grading
grows by `φ s / π`. -/
theorem exists_invariantData_turned (hφ : ContDiff ℝ ∞ φ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    ∃ D : InvariantData 1 (1 : BraidGroup 1), ∀ y ∈ D.lagrangian, ∀ s ∈ Icc (0 : ℝ) 1,
      D.transport y s = Circle.exp (φ s) • y ∧
        D.transportedGrading y s = D.grading y + φ s / Real.pi := by
  obtain ⟨θ₀, F, -⟩ := exists_floerData_cohomology
  obtain ⟨c, σ, U, hU, hc, hs⟩ := exists_turned_transport hφ hφ0 hφ1
  have hσ := hU.rescaling_pos
  have hθ := F.isGradedLagrangian_fst.2.2.2.2
  have h1 : 1 + σ ∈ Icc 0 (1 + σ) := right_mem_Icc.2 (by linarith)
  have hend : ∀ y ∈ roundSphere, U y (1 + σ) = y := fun y hy => by
    rw [hs _ h1 y hy, min_eq_right (by linarith), hφ1, Circle.exp_zero, one_smul]
  exact ⟨{
    points := symmetricPoints 1
    strictMono := strictMono_symmetricPoints 1
    sum_eq_zero := sum_symmetricPoints 1
    lagrangian := roundSphere
    isNestedMatchingLagrangian := isNestedMatchingLagrangian_roundSphere
    grading := fun _ => θ₀
    isGrading := hθ
    loop := fun s k => (Circle.exp (φ s) : ℂ) * symmetricPoints 1 k
    isBraidLoop := by
      rw [map_one]
      exact isBraidLoop_turned (strictMono_symmetricPoints 1) (sum_symmetricPoints 1) hφ hφ0 hφ1
    radius := c
    rescaling := σ
    transport := U
    isRescaledTransport := hU
    norm_sq_le_radius := hc
    transportedGrading := fun _ s => θ₀ + φ (min s 1) / Real.pi
    continuousOn_transportedGrading := by
      have := hφ.continuous
      fun_prop
    transportedGrading_zero := fun _ _ => by simp [hφ0]
    hasSquaredPhase := fun y hy s h => by
      rw [image_congr (hs s h), hs s h y hy]
      convert hasSquaredPhase_turned two_pos hy (hθ.2 y hy) (Circle.exp (φ (min s 1))) using 1
      rw [sq, ← Circle.exp_add, ← Circle.exp_add]
      congr 1
      field_simp
      ring
    imageGrading := fun _ => θ₀
    imageGrading_eq := fun _ _ => by simp [hφ1, hσ.le]
    floer := by
      rw [image_congr hend, image_id']
      exact F }, fun y hy s h => ⟨by
        simpa [min_eq_left h.2] using hs s ⟨h.1, by linarith [h.2]⟩ y hy, by
          simp [min_eq_left h.2]⟩⟩

end KhovanovStudies.SymplecticKhovanov
