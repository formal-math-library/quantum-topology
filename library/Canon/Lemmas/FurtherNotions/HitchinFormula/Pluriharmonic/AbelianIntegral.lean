/-
Functions on the irreducible locus of genus two near the reducible classes.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.AbelianForm

/-!
# Integrable functions near the reducible classes

A function that is integrable on the irreducible locus for `(2, 2, 0)` is integrable in the
parameters of the families of representations at the reducible classes that are not central: the
density of the Liouville measure in these parameters is bounded below.

## Main results

* `FurtherNotions.HitchinFormula.integrableOn_comp_of_le_gramDet`: integrable functions in coordinates.
* `FurtherNotions.HitchinFormula.isAbelianIntegrable_of_integrable`
-/

open FurtherTheory.Faithful QuantumRep.SUn Manifold MeasureTheory Metric Set
open scoped ContDiff

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- An integrable function on a manifold is integrable in coordinates in which the density of the
Liouville measure is bounded below. -/
theorem integrableOn_comp_of_le_gramDet {E H M P : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (vol : LiouvilleMeasure I Ω)
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    [SecondCountableTopology P] [LocallyCompactSpace P]
    {μ : Measure P} [μ.IsAddHaarMeasure] (T : E ≃L[ℝ] P) {f : P → M} {U : Set P} (hU : IsOpen U)
    (hf : ∀ y ∈ U, MDifferentiableAt 𝓘(ℝ, P) I f y) (hinj : InjOn f U) {δ : ℝ} (hδ : 0 < δ)
    (hδf : ∀ y ∈ U, δ ≤ gramDet Ω (fun i => T (stdOrthonormalBasis ℝ E i)) f y) {F : M → ℝ}
    (hF : Continuous F) (hi : Integrable F vol.μ) : IntegrableOn (fun y => F (f y)) U μ := by
  have hV : IsOpen (T ⁻¹' U) := hU.preimage T.continuous
  have hd : ∀ e ∈ T ⁻¹' U, HasMFDerivAt 𝓘(ℝ, E) I (fun e => f (T e)) e
      ((mfderiv 𝓘(ℝ, P) I f (T e)).comp (T : E →L[ℝ] P)) := fun e he =>
    (hf _ he).hasMFDerivAt.comp e T.hasFDerivAt.hasMFDerivAt
  have hg : ∀ e ∈ T ⁻¹' U, √δ ≤ √(gramDet Ω (stdOrthonormalBasis ℝ E) (fun e => f (T e)) e) :=
    fun e he => by
      refine Real.sqrt_le_sqrt ((hδf _ he).trans_eq ?_)
      rw [gramDet, gramDet, (hd e he).mfderiv]
      rfl
  have h1 := mul_setLIntegral_comp_le vol hV (fun e he => (hd e he).mdifferentiableAt)
    (fun e he e' he' h => T.injective (hinj he he' h)) hg hF.measurable.enorm
  have h2 : IntegrableOn (fun e => F (f (T e))) (T ⁻¹' U) := by
    refine ⟨(hF.comp_continuousOn fun e he => (hd e he).continuousAt.continuousWithinAt
      ).aestronglyMeasurable hV.measurableSet, ?_⟩
    exact ENNReal.lt_top_of_mul_ne_top_right (h1.trans_lt hi.2).ne (by simpa using hδ)
  have h3 : IntegrableOn (fun y => F (f y)) U (volume.map T) :=
    T.toHomeomorph.measurableEmbedding.integrableOn_map_iff.2 h2
  rw [Measure.isAddLeftInvariant_eq_smul μ (volume.map T), IntegrableOn, Measure.restrict_smul]
  exact h3.smul_measure_nnreal

/-- **An integrable function on the irreducible locus** for `(2, 2, 0)` is integrable in the
parameters of the families of representations at the reducible classes that are not central. -/
theorem isAbelianIntegrable_of_integrable (Q : QuantumModuli 2 2 0) :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
    haveI : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
    ∀ (vol : LiouvilleMeasure (𝓡 (moduliDim 2 2)) fun m => (2 * Real.pi) • Q.symplecticForm m)
      {F : irreducibleModuli 2 2 0 → ℝ}, Continuous F → Integrable F vol.μ →
      IsAbelianIntegrable (Function.extend Subtype.val F 0) := by
  let := Q.charted
  have := Q.isManifold
  let : MeasurableSpace (irreducibleModuli 2 2 0) := borel _
  have : BorelSpace (irreducibleModuli 2 2 0) := ⟨rfl⟩
  intro vol F hF hi c s ε hε x₀ r G hr hcs hs hG
  classical
  -- the map to the irreducible locus
  obtain ⟨f, hf⟩ : ∃ f : Tip.AbelianCoord → irreducibleModuli 2 2 0,
      ∀ y ∈ ball (0 : Tip.AbelianCoord) r, y.2 ≠ 0 → (f y).1 = Quotient.mk'' (G y) := by
    have h1 : Quotient.mk'' (G (0, fun _ => r / 2)) ∈ irreducibleModuli 2 2 0 := by
      refine (mk_abelianRep_mem_iff hG ?_).2 fun h => ?_
      · rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_lt_iff, pi_norm_lt_iff hr]
        exact ⟨hr, fun _ => by rw [Real.norm_of_nonneg (by positivity)]; exact half_lt_self hr⟩
      · exact (half_pos hr).ne' (congrFun h 0)
    exact ⟨fun y => if h : Quotient.mk'' (G y) ∈ irreducibleModuli 2 2 0 then ⟨_, h⟩ else ⟨_, h1⟩,
      fun y hy h0 => by simp only [dif_pos ((mk_abelianRep_mem_iff hG hy).2 h0)]⟩
  let T : EuclideanSpace ℝ (Fin (moduliDim 2 2)) ≃L[ℝ] Tip.AbelianCoord :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [moduliDim])
  have : (volume : Measure Tip.AbelianCoord).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  obtain ⟨δ, hδ, hδf⟩ := exists_le_gramDet hG hr hcs hs Q (C := 2 * Real.pi) (by positivity)
    ((stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (moduliDim 2 2)))).toBasis.map
      T.toLinearEquiv) hf
  obtain ⟨t, ht, htB⟩ := eventually_nhds_iff_ball.1 (hδf.and (ball_mem_nhds 0 hr))
  refine ⟨ball 0 t, ball_mem_nhds 0 ht, ?_⟩
  -- the map is injective where one of the last two parameters has a sign
  let U : ℝ → Set Tip.AbelianCoord := fun σ => ball 0 t ∩ {y | 0 < σ * y.2 0}
  have hU : ∀ σ, IsOpen (U σ) := fun σ => isOpen_ball.inter
    (isOpen_lt continuous_const (by fun_prop))
  have h0 : ∀ {σ y}, y ∈ U σ → y.2 ≠ 0 := fun hy h => by
    have h1 := hy.2
    simp [h] at h1
  have key : ∀ σ, IntegrableOn
      (fun y => Function.extend Subtype.val F 0 (Quotient.mk'' (G y))) (U σ) := fun σ => by
    refine (integrableOn_comp_of_le_gramDet vol T (hU σ) (f := f)
      (fun y hy => ((htB y hy.1).1 (h0 hy)).1) (fun y hy y' hy' h => ?_) hδ
      (fun y hy => ?_) hF hi).congr_fun (fun y hy => ?_) (hU σ).measurableSet
    · rcases (mk_abelianRep_eq_iff hcs hG (htB y hy.1).2 (htB y' hy'.1).2).1 (by
        rw [← hf y (htB y hy.1).2 (h0 hy), ← hf y' (htB y' hy'.1).2 (h0 hy'), h]) with h1 | rfl
      · exact h1.symm
      · have h1 := hy.2
        have h2 := hy'.2
        simp at h1 h2
        linarith
    · exact ((htB y hy.1).1 (h0 hy)).2.trans_eq (congrArg (gramDet _ · f y) (funext fun i => by
        simp))
    · have h1 := hf y (htB y hy.1).2 (h0 hy)
      show F (f y) = Function.extend Subtype.val F 0 (Quotient.mk'' (G y))
      rw [← h1, Subtype.val_injective.extend_apply]
  -- the rest is a null set
  let ℓ : Tip.AbelianCoord →ₗ[ℝ] ℝ := LinearMap.proj 0 ∘ₗ LinearMap.snd ℝ _ _
  have hℓ : volume (LinearMap.ker ℓ : Set Tip.AbelianCoord) = 0 :=
    Measure.addHaar_submodule _ _ fun h => one_ne_zero
      (LinearMap.mem_ker.1 (h ▸ Submodule.mem_top : (0, fun _ => 1) ∈ LinearMap.ker ℓ))
  refine ((key 1).union (key (-1))).congr_set_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hℓ] with y hy
  have h1 : y.2 0 ≠ 0 := hy
  refine propext ⟨fun h => ?_, fun h => h.elim And.left And.left⟩
  rcases lt_or_gt_of_ne h1 with h2 | h2
  · exact Or.inr ⟨h, by simpa using h2⟩
  · exact Or.inl ⟨h, by simpa using h2⟩

end FurtherNotions.HitchinFormula
