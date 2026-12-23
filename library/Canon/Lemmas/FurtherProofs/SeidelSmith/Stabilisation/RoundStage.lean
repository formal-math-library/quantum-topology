import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BlockPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.ProductLinks

/-!
# Round spheres for changing metrics

Before a third point joins the small pair, the round spheres are moved to spheres that are round for
the metrics in which the kernel and the image of a projection are orthogonal.

## Main definitions

* `SeidelSmith.roundMetric`: the metrics between.
* `SeidelSmith.roundSphere`: the matrices of the spheres.
* `SeidelSmith.splitSphere`: the bundle of spheres in the end.

## Main results

* `SeidelSmith.eventually_exists_roundPath`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Filter Function Matrix Metric Polynomial
open FurtherProofs.SeidelSmith Set SymplecticKhovanov Topology
open scoped ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SeidelSmith

section Metric

variable {V : Type}

/-- The metrics between the standard one and that in which the kernel of `P` is orthogonal to its
image. -/
def roundMetric (P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ) (x : ℝ × V) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 - Real.smoothTransition x.1) • 1 + Real.smoothTransition x.1 • splitMetric 1 (P x)

variable {P : ℝ × V → Matrix (Fin 2) (Fin 2) ℂ}

theorem posDef_roundMetric (x : ℝ × V) : (roundMetric P x).PosDef := by
  have h1 := posDef_splitMetric one_pos (P x)
  rcases (Real.smoothTransition.nonneg x.1).eq_or_lt with h | h
  · rw [roundMetric, ← h]
    simpa using Matrix.PosDef.one
  · exact (h1.smul h).posSemidef_add
      (Matrix.PosSemidef.one.smul (sub_nonneg.2 (Real.smoothTransition.le_one x.1)))

theorem contDiff_roundMetric [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (hP : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (roundMetric P) := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × V => Real.smoothTransition x.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have h2 := contDiff_splitMetric.comp ((contDiff_const (c := (1 : ℝ))).prodMk hP)
  exact ((contDiff_const.sub h1).smul contDiff_const).add (h1.smul h2)

end Metric

variable {n : ℕ} {c : Fin (2 * n) → ℂ}

/-- The pair `-η`, `η` beside the points `c`. -/
theorem prod_pair (c : Fin (2 * n) → ℂ) (η : ℂ) :
    ∏ k, (X - C (insertPair c (-η) η k)) = (X ^ 2 - C (η ^ 2)) * ∏ k, (X - C (c k)) := by
  rw [prod_insertPair fun z => X - C z, C_neg, C_pow]
  ring

/-- The matrices of the round spheres for the metrics between. -/
def roundSphere (P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ)
    (x : ℝ × (Slice n × EuclideanSpace ℝ (Fin 3))) : Matrix (Fin 2) (Fin 2) ℂ :=
  η • metricPauli (roundMetric P (x.1, x.2.1)) x.2.2

/-- The spheres are small. -/
theorem eventually_norm_roundSphere_lt {P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : ContDiff ℝ ∞ P) {A : Set (Slice n)} (hA : IsCompact A) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ A ×ˢ sphere 0 1,
      ‖roundSphere P η (s, z)‖ < δ := by
  have h1 := (isSpherePath_metricPauli (contDiff_roundMetric hP) posDef_roundMetric one_ne_zero
    fun _ => A).2.contDiff.continuous
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (hA.prod
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).exists_bound_of_continuousOn
      h1.continuousOn
  have h2 : Tendsto (fun η : ℝ => η * (|M| + 1)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  filter_upwards [h2.eventually_lt_const hδ, self_mem_nhdsWithin] with η h3 h4 s hs z hz
  have h5 := hM (s, z) ⟨hs, hz⟩
  rw [one_smul] at h5
  refine (norm_smul_le η _).trans_lt (lt_of_le_of_lt ?_ h3)
  rw [Real.norm_of_nonneg (le_of_lt h4)]
  exact mul_le_mul_of_nonneg_left (h5.trans (by linarith [le_abs_self M])) (le_of_lt h4)

/-- The points of a configuration with a pair are continuous. -/
theorem continuous_insertPair {X : Type*} [TopologicalSpace X] {z : X → Fin (2 * n) → ℂ}
    {p q : X → ℂ} (hz : Continuous z) (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x => insertPair (z x) (p x) (q x) := by
  refine continuous_pi fun k => ?_
  unfold insertPair
  split_ifs
  · exact (continuous_apply _).comp hz
  · exact hp
  · exact hq
  · exact (continuous_apply _).comp hz

/-- The standard round spheres. -/
theorem linearChart_roundSphere_zero (d κ : ℂ) (P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ) (η : ℝ)
    (z : Slice n × EuclideanSpace ℝ (Fin 3)) :
    linearChart (place c) d κ (0 : ℝ) (z.1, roundSphere P η (0, z)) =
      linearChart (place c) 0 0 0 (z.1, (η : ℂ) • pauli z.2) := by
  have h1 : posRoot 1 = 1 := by
    have h2 : √((2 : ℝ) + 2 * 1) = 2 := by
      rw [show (2 : ℝ) + 2 * 1 = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    simp only [posRoot, Matrix.trace_one, Fintype.card_fin, Matrix.det_one, Complex.one_re,
      Real.sqrt_one, one_smul, Nat.cast_ofNat, Complex.re_ofNat, h2]
    rw [← two_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℂ), smul_smul]
    norm_num
  have h2 : roundSphere P η (0, z) = (η : ℂ) • pauli z.2 := by
    rw [roundSphere, roundMetric, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul,
      add_zero, metricPauli, h1, inv_one, Matrix.one_mul, Matrix.mul_one, Complex.coe_smul]
  rw [h2, linearChart, linearChart, linearModel, linearModel, Complex.ofReal_zero]
  simp

/-- **Round spheres for changing metrics.** -/
theorem eventually_exists_roundPath (hn : 1 ≤ n) (hc : Injective c) (h0 : ∀ k, c k ≠ 0)
    (k₀ : Fin (2 * n)) {A : Set (Slice n)}
    (hA : IsExactPath (2 * n) (fun _ => fibre n c) A fun _ => id)
    {P : ℝ × Slice n → Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P = fun x => rootProjection (place c) (c k₀) (rootWeight c k₀) x.2) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∃ (Φ : ℝ → Slice (n + 1) → ℝ) (e : ℝ → Slice (n + 1) → Slice (n + 1)),
      IsPotentialFamily (fibreEquation (n + 1)) (fun _ => insertPair c (-η : ℂ) η) (Icc 0 1) 1 Φ ∧
      IsPotentialPath (2 * (n + 1)) (fun _ => fibre (n + 1) (insertPair c (-η : ℂ) η)) Φ
        (productSphere c η A) e ∧
      ∀ s : ℝ, ∀ z ∈ A ×ˢ sphere 0 1, e s (linearChart (place c) 0 0 0 (z.1, (η : ℂ) • pauli z.2)) =
        linearChart (place c) (c k₀) (rootWeight c k₀) s (z.1, roundSphere P η (s, z)) := by
  have hP' := contDiff_of_parameters (P := ℝ) (E := Slice n) contDiff_rootProjection
    (contDiff_const (c := (place c, c k₀, rootWeight c k₀)))
  have hg := contDiff_roundMetric hP'
  have hΨ := isCoreChart_linearChart hn (contDiff_const (c := c)) (fun _ _ => h0)
    (contDiff_const (c := c k₀)) (contDiff_const (c := rootWeight c k₀)) Complex.ofRealCLM.contDiff
  dsimp only at hP' hg
  rw [← hP] at hP' hg
  have hp : ∀ x, (roundMetric P x).PosDef := posDef_roundMetric
  have h1 := hΨ.exists_isPotentialPath hn contDiff_const
    (c' := fun x => insertPair c (-(x.2 : ℂ)) x.2)
    (continuous_insertPair continuous_const (by fun_prop) (by fun_prop)) (fun s _ => by
      rw [prod_pair]
      simp) hA (isSpherePath_metricPauli hg hp one_ne_zero fun _ => fibre n c).1
    (m := roundSphere P) (fun δ hδ => ?_) ?_
  · simp only [linearChart_roundSphere_zero, ← productSphere_eq_image, id, Complex.ofRealCLM_apply]
      at h1
    exact h1
  · exact eventually_norm_roundSphere_lt hP' hA.isCompact hδ
  · filter_upwards [self_mem_nhdsWithin] with η hη
    refine ⟨(isSpherePath_metricPauli hg hp (ne_of_gt hη) fun _ => fibre n c).2, fun s _ z hz => ?_⟩
    refine (linearChart_mem_fibre (η := η) hn hc hz.1 ?_ ?_ (prod_pair c η)).2
    · rw [roundSphere, Matrix.trace_smul, trace_metricPauli (hp _), smul_zero]
    · rw [roundSphere, ← Complex.coe_smul, Matrix.det_smul, det_metricPauli (hp _),
        mem_sphere_zero_iff_norm.1 hz.2]
      simp

/-- The bundle of the spheres that are round for the metrics in which the kernel of the projection
at `c k₀` is orthogonal to its image. -/
def splitSphere (c : Fin (2 * n) → ℂ) (k₀ : Fin (2 * n)) (η : ℝ) (A : Set (Slice n)) :
    Set (Slice (n + 1)) :=
  (fun z : Slice n × EuclideanSpace ℝ (Fin 3) =>
    linearChart (place c) (c k₀) (rootWeight c k₀) 1
      (z.1, η • splitPauli (rootProjection (place c) (c k₀) (rootWeight c k₀) z.1) z.2)) ''
    A ×ˢ sphere 0 1

end SeidelSmith
