/-
The area of the discs of a diagram against the multiplicities of their classes.
-/
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.DiagramBounded
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckModel

/-!
# The area of a disc read on the strip

The density of the area is multiplied by the Jacobian under an injective holomorphic change of
the variable, so the area of a disc is that of its strip form.  Hence an area bound with a
constant `K` bounds the area of the strip form of a disc by `K` times a bound on the
multiplicities of its class, and that constant is the only one that enters.

## Main results

* `FloerAnalysis.areaDensity_comp`: the change of the variable.
* `FloerAnalysis.Stab.lintegral_areaDensity_disk_le`: the bound on the disc.
* `FloerAnalysis.Stab.lintegral_areaDensity_strip_le`: the bound on the strip.
-/

open MeasureTheory Set Metric Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis

section Comp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

omit [Nonempty S] in
/-- The areas of two vectors turned by a complex factor `c` in their plane. -/
theorem factorArea_turn (hg : IsInvariantI g) (p : Fin d → S) (v w : Fin d → ℂ) (c : ℂ) :
    factorArea g p (c.re • v + c.im • w) (-c.im • v + c.re • w) =
      Complex.normSq c * factorArea g p v w := by
  simp only [factorArea, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : ∀ B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ, (∀ a b, B a b = B b a) →
      (∀ a b, B (Complex.I * a) (Complex.I * b) = B a b) →
      B (Complex.I * (c.re * v k + c.im * w k)) ((-c.im : ℝ) * v k + c.re * w k) =
        Complex.normSq c * B (Complex.I * v k) (w k) := by
    intro B hs hI
    have hII : ∀ a : ℂ, B (Complex.I * (Complex.I * a)) = -B a := fun a => by
      rw [← mul_assoc, Complex.I_mul_I, neg_one_mul, map_neg]
    have hanti : ∀ a b : ℂ, B (Complex.I * a) b = -B (Complex.I * b) a := fun a b => by
      rw [← hI, hII, neg_apply, hs a]
    have hzero : ∀ a : ℂ, B (Complex.I * a) a = 0 := fun a => by linarith [hanti a a]
    have hsmul : ∀ (r : ℝ) (a : ℂ), (r : ℂ) * a = r • a := fun r a =>
      (Complex.real_smul).symm
    simp only [hsmul, mul_add, mul_smul_comm, map_add, map_smul, add_apply, smul_apply,
      smul_eq_mul, hzero, Complex.normSq_apply, hanti (w k) (v k)]
    ring
  simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
  exact key (g.inner (p k)) (g.symm (p k)) (hg (p k))

/-- **Change of the variable.**  Along a holomorphic change of the variable the density of the
area is multiplied by the Jacobian. -/
theorem areaDensity_comp (hg : IsInvariantI g) {u : ℂ → SymmetricProductSpace S d} {φ : ℂ → ℂ}
    {z c : ℂ} (hφ : HasDerivAt φ c z)
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) u (φ z)) :
    areaDensity g (u ∘ φ) z = Complex.normSq c * areaDensity g u (φ z) := by
  by_cases hn : (points (u (φ z))).Nodup
  swap
  · rw [areaDensity_eq_zero_of_not_nodup hn,
      areaDensity_eq_zero_of_not_nodup (u := u ∘ φ) hn, mul_zero]
  obtain ⟨p, hp⟩ := mk_surjective (u (φ z))
  have hinj : Function.Injective p := nodup_points_mk.1 (hp ▸ hn)
  obtain ⟨v, w, hl⟩ := exists_isVectorLift hp hinj
  set D := planeDeriv u (φ z) with hD
  have hcomp : ∀ a : ℂ, planeDeriv (u ∘ φ) z a = D (a * c) := fun a => by
    rw [planeDeriv, (hu.hasMFDerivAt.comp z
      (hφ.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt).mfderiv]
    rfl
  have hl' : IsVectorLift (u ∘ φ) z p (c.re • v + c.im • w) (-c.im • v + c.re • w) := by
    refine ⟨hp, hinj, ?_, ?_⟩
    · rw [hcomp, map_add, map_smul, map_smul, hl.2.2.1, hl.2.2.2, ← map_smul, ← map_smul,
        ← map_add]
      exact congrArg D (by apply Complex.ext <;> simp)
    · rw [hcomp, map_add, map_smul, map_smul, hl.2.2.1, hl.2.2.2, ← map_smul, ← map_smul,
        ← map_add]
      exact congrArg D (by apply Complex.ext <;> simp)
  rw [areaDensity_eq_of_lift hl', areaDensity_eq_of_lift hl, factorArea_turn hg]

end Comp

namespace Stab

variable {D : PointedDiagram} (A : AnalyticData D)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- The strip form of a map of the disc in the complex coordinate. -/
theorem stripForm_comp_equivRealProd {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) :
    stripForm u ∘ Complex.equivRealProdCLM = diskExtension u ∘ HeegaardFloer.stripMap :=
  funext fun w => by
    rw [Function.comp_apply, StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply]
    rfl

/-- The open strip in the complex coordinate. -/
theorem preimage_openStrip :
    Complex.equivRealProdCLM ⁻¹' Pinch.openStrip = Complex.re ⁻¹' Ioo (0 : ℝ) 1 := by
  ext w
  simp

/-- **The area of a disc.**  With an area bound of constant `K` the area of a disc of the path is
at most `K M` when `M` bounds the multiplicities of its class off the circles. -/
theorem lintegral_areaDensity_disk_le (hJ : A.IsPath J) {K : ℝ≥0}
    (hK : HasAreaBound A.metric K) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) {M : ℕ}
    (hM : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n → n ≤ (M : ℤ)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (areaDensity A.metric (diskExtension u) z) ≤
      K * M := by
  obtain ⟨J₀, ⟨-, -, hV, hdiag, -, hT, hg⟩, -⟩ := A.exists_isNearlySymmetric
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨C, hC0, hC⟩ := exists_isTamedField_of_path A.metric G hV hdiag hg hJ
  have hfin := energy_ne_top_of_mem_moduliSpace G A hJ hu
  have hZ := (finite_diagonalPreimage hV hdiag hJ.2.1 hT hu).countable
  obtain ⟨-, hW, hφ, hsm, hhol⟩ := hu
  set f := diskExtension u with hf
  set e : ℂ → ℝ := fun z =>
    G.inner (f z) (FloerAnalysis.planeDeriv f z 1) (FloerAnalysis.planeDeriv f z 1) +
      G.inner (f z) (FloerAnalysis.planeDeriv f z Complex.I)
        (FloerAnalysis.planeDeriv f z Complex.I) with he
  have henergy : energy G (ball 0 1) f = 2⁻¹ * ∫⁻ z in ball 0 1, ENNReal.ofReal (e z) := rfl
  have hs : ∀ z ∈ ball (0 : ℂ) 1, stripCoordinate z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    MultiplicityPositive.stripCoordinate_mem_Icc hz
  have hnn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ areaDensity A.metric f z := fun z hz => by
    by_cases hn : (points (f z)).Nodup
    · exact ((hC _ (hs z hz)).inner_planeDeriv_le A.metric hn (hhol z hz)).1
    · exact (areaDensity_eq_zero_of_not_nodup hn).ge
  have hneg : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : Fin D.d → D.Surface) (v w : Fin D.d → ℂ),
      IsVectorLift f z p v w →
      ∑ k, ENNReal.ofReal (-A.metric.inner (p k) (Complex.I * v k : ℂ) (w k)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (e z) := by
    intro z hz p v w hl
    have hvw : mkDeriv p w = J (stripCoordinate z) (mk p) (mkDeriv p v) := by
      rw [hl.2.2.1, hl.2.2.2, hl.1]
      exact hhol z hz
    by_cases hpV : mk p ∈ A.nearDiagonal
    · rw [hJ.2.1 _ (hs z hz) _ hpV, ← mkDeriv_smul_I] at hvw
      obtain rfl : w = Complex.I • v := (bijective_mkDeriv hl.2.1).1 hvw
      refine (Finset.sum_eq_zero fun k _ => ENNReal.ofReal_eq_zero.2 (neg_nonpos.2 ?_)).trans_le
        zero_le
      simp only [Pi.smul_apply, smul_eq_mul]
      exact inner_surface_self_nonneg A.metric (p k) (Complex.I * v k)
    · have hle := (hC _ (hs z hz) p hl.2.1 v w hvw).2.2 hpV
      rw [hl.2.2.1, hl.2.2.2, hl.1] at hle
      rw [← ENNReal.ofReal_mul hC0.le]
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal hle)
      have hs0 : ∀ k, 0 ≤ A.metric.inner (p k) (v k) (v k) + A.metric.inner (p k) (w k) (w k) :=
        fun k => add_nonneg (inner_surface_self_nonneg A.metric (p k) (v k))
          (inner_surface_self_nonneg A.metric (p k) (w k))
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hs0 k]
      exact Finset.sum_le_sum fun k _ => ENNReal.ofReal_le_ofReal
        ((neg_inner_I_mul_le hg (p k) (v k) (w k)).trans (half_le_self (hs0 k)))
  have hint : ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal C * ENNReal.ofReal (e z) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top fun h => hfin ?_
    rw [henergy, h, ENNReal.mul_top (by simp)]
  refine hK D.d (ball 0 1) f isOpen_ball hZ
    (fun z hz hn => exists_isLocalLift isOpen_ball hsm hz hn) hnn _ hint hneg
    _ (isChartNull_iUnion fun k =>
      (isChartNull_range (D.lower_isSmoothEmbedding k).contMDiff).union
        (isChartNull_range (D.upper_isSmoothEmbedding k).contMDiff))
    (fun w hw => isCompact_setOf_mem_points hW hw) M fun w hw F ε hF hε => ?_
  refine hM w ?_ _ ⟨u, hW, hφ, hasMultiplicity_sum_sign hW hw hF hε⟩
  simp only [offCurves, curveUnion, mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists,
    Function.comp_apply] at hw ⊢
  exact ⟨fun k => (hw k).1, fun k => (hw k).2⟩

/-- **The area of the strip form of a disc.**  With an area bound of constant `K` the area of the
strip form of a disc of the path is at most `K M` when `M` bounds the multiplicities of its class
off the circles. -/
theorem lintegral_areaDensity_strip_le (hJ : A.IsPath J) {K : ℝ≥0}
    (hK : HasAreaBound A.metric K) {x y : D.Generator}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ) {M : ℕ}
    (hM : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n → n ≤ (M : ℤ)) :
    ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip,
      ENNReal.ofReal (areaDensity A.metric (stripForm u ∘ Complex.equivRealProdCLM) z) ≤
        K * M := by
  have hball := lintegral_areaDensity_disk_le A hJ hK hu hM
  obtain ⟨J₀, ⟨-, -, -, -, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨-, -, -, hsm, -⟩ := hu
  set f := diskExtension u with hf
  refine le_trans (le_of_eq ?_) hball
  rw [preimage_openStrip, stripForm_comp_equivRealProd, ← EN.image_stripMap]
  have hd : ∀ w ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 1,
      HasDerivAt HeegaardFloer.stripMap (deriv HeegaardFloer.stripMap w) w :=
    fun w hw => (hasDerivAt_stripMap (exp_pi_I_mul_add_I_ne_zero (le_of_lt hw.1)
      (le_of_lt hw.2))).differentiableAt.hasDerivAt
  have hm : MeasurableSet (Complex.re ⁻¹' Ioo (0 : ℝ) 1) :=
    (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hm
    (fun w hw => ((hd w hw).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    fun a ha b hb h => by
      rw [← stripInv_stripMap (Ioo_subset_Icc_self ha),
        ← stripInv_stripMap (Ioo_subset_Icc_self hb), h]]
  refine setLIntegral_congr_fun hm fun w hw => ?_
  have hwb : HeegaardFloer.stripMap w ∈ ball (0 : ℂ) 1 := StripDisc.stripMap_mem_ball hw
  set c := deriv HeegaardFloer.stripMap w
  have hdet : |((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det| =
      Complex.normSq c := by
    rw [ContinuousLinearMap.det, show
      (((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
        Algebra.lmul ℝ ℂ c from LinearMap.ext fun v => mul_comm v _,
      ← Algebra.norm_apply, Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _)]
  change ENNReal.ofReal (areaDensity A.metric (f ∘ HeegaardFloer.stripMap) w) = _
  rw [hdet, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
    areaDensity_comp hg (hd w hw)
      ((hsm.contMDiffAt (isOpen_ball.mem_nhds hwb)).mdifferentiableAt (by simp))]

end Stab

end FurtherProofs.RationalSurgery.FloerAnalysis
