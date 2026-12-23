/-
A linear estimate for functions on a punctured surface that nearly solve an equation.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.SquareEstimate

/-!
# The linear estimate

Let finitely many functions `Y i` span the cokernel of an operator of Cauchy-Riemann type, and let a
density have an integral that is not zero against some element of the kernel.  For functions that
are smooth off a finite set, with integral zero, the coefficients `x` of an equation
`D f + ∑ i, x i • Y i = 0` that holds up to a small multiple of the size of `f` and a multiple `a`
of a given weight are bounded by `a` and by a linear expression in `f` and `x`.

## Main result

* `FarFloer.Taubes.exists_linear_bound`.
-/

universe u

open Asymptotics Complex EmbeddedContact Filter Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace FarFloer.Taubes

/-- **The classes of functions in `L^p`** depend linearly on the functions, also after an extension
to all functions. -/
theorem exists_linearMap_eq_toLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (p : ℝ≥0∞) (μ : Measure α) :
    ∃ R : (α → E) →ₗ[ℝ] Lp E p μ, ∀ f (hf : MemLp f p μ), R f = hf.toLp := by
  let U : Submodule ℝ (α → E) :=
    { carrier := {f | MemLp f p μ}
      add_mem' := fun hf hg => hf.add hg
      zero_mem' := .zero
      smul_mem' := fun c _ hf => hf.const_smul c }
  obtain ⟨R, hR⟩ := LinearMap.exists_extend (p := U)
    { toFun := fun f => f.2.toLp
      map_add' := fun _ _ => MemLp.toLp_add _ _
      map_smul' := fun _ _ => MemLp.toLp_const_smul _ _ }
  exact ⟨R, fun f hf => DFunLike.congr_fun hR (⟨f, hf⟩ : U)⟩

/-- Terms with small coefficients are absorbed. -/
private theorem le_mul_add {s N a G c C ε : ℝ} (hs : 0 ≤ s) (hN : 0 ≤ N) (hG : 0 < G) (hc : 0 < c)
    (hC : 4 * c * (1 + G) ≤ C) (h1 : 12 * c * ε ≤ 1) (h2 : 3 * C * ε ≤ G)
    (h3 : s ≤ c * (3 * ε * s + |a| * G + N)) (h4 : a < 0 → |a| * G ≤ 3 * ε * s) :
    s ≤ C * (a + N) := by
  have h5 : 12 * c * ε * s ≤ 1 * s := mul_le_mul_of_nonneg_right h1 hs
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h3
    have h6 : 4 * c * (1 + G) * (a + N) ≤ C * (a + N) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    have h7 : 0 ≤ 4 * c * (a + N * G) := by positivity
    have h8 : 0 ≤ c * (a * G + N) := by positivity
    linarith
  · have h6 := h4 ha
    rw [abs_of_neg ha] at h3 h6
    have h7 : C * -a * G ≤ s * G := by
      have h7 := mul_le_mul_of_nonneg_left h6 ((by positivity : 0 ≤ 4 * c * (1 + G)).trans hC)
      have h8 := mul_le_mul_of_nonneg_right h2 hs
      linarith
    have h8 := le_of_mul_le_mul_right h7 hG
    have h9 : 4 * c * (1 + G) * N ≤ C * N := mul_le_mul_of_nonneg_right hC hN
    have h10 := mul_le_mul_of_nonneg_left h6 hc.le
    have h11 : 0 ≤ c * G * N := by positivity
    linarith

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T : v.Domain → ℂ →L[ℝ] ℂ} {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {n : ℤ}

/-- **The linear estimate.** -/
theorem exists_linear_bound [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X)
    (hT : IsSurfacePotential v σ l T A) (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p))
    (hn : HasSurfaceIndex v σ X T n) {g : v.Domain → ℝ} (hg : ContinuousOn g v.interior)
    (hg0 : ∀ z ∈ v.interior, 0 < g z) (hgp : ∀ p ∈ v.punctures, ∃ δ > 0,
      g =O[𝓝[≠] p] fun z => Real.exp (-δ * |(endCoordinate v p (σ p) z).re|))
    {q : ℕ} {Y : Fin q → v.Domain → ℂ}
    (hY : ∀ i, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Y i) ∧ tsupport (Y i) ⊆ v.interior)
    (hYs : ∀ g ∈ surfaceFields v σ, ∃ f ∈ surfaceFields v σ, ∃ c : Fin q → ℝ,
      ∀ z, surfaceOperator v X T f z + ∑ i, c i • Y i z = g z)
    {z₀ : v.Domain} {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθs : tsupport θ ⊆ (chartAt ℂ z₀).target ∩ (chartAt ℂ z₀).symm ⁻¹' v.interior)
    {τ : v.Domain → ℂ} (hτ : τ ∈ surfaceFields v σ) (hτ0 : surfaceOperator v X T τ = 0)
    (hτθ : chartPairing z₀ θ τ ≠ 0) {Z : Set v.Domain} (hZ : Z.Finite) :
    ∃ d : ℕ, (d : ℤ) + 1 = n + q ∧ ∃ (ε C : ℝ) (P : (v.Domain → ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
      (B : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin d)), 0 < ε ∧
        ∀ f : v.Domain → ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (v.interior \ Z) →
          (∃ K, ∀ z ∈ v.interior \ Z, jetSize X f z ≤ K * g z) →
          ((∀ z ∈ v.interior \ Z, ‖f z‖ ≤ g z) → ‖P f‖ ≤ C) ∧
          (chartPairing z₀ θ f = 0 →
            (∀ (x : EuclideanSpace ℝ (Fin q)) (a : ℝ), (∀ z ∈ v.interior \ Z,
              ‖surfaceOperator v X T f z + ∑ i, x i • Y i z‖ ≤ ε * jetSize X f z + a * g z) →
                ‖x‖ ≤ C * (a + ‖P f + B x‖)) ∧
            ((∀ z ∈ v.interior \ Z, ‖surfaceOperator v X T f z‖ ≤ ε * jetSize X f z) → P f = 0 →
              ∀ z ∈ v.interior \ Z, f z = 0)) := by
  set F := MetricBundle.trivial (surfaceMetric hX) ℂ
  have hg2 : MemLp (fun z : surface v => g z) 2 (surfaceMetric hX).volume := by
    have h1 : MemLp (fun z : surface v => (g z : ℂ)) 2 (surfaceMetric hX).volume :=
      memLp_of_isBigO hX (f := fun z => (g z : ℂ)) (continuous_ofReal.comp_continuousOn hg)
        fun p hp => (hgp p hp).imp fun δ h => ⟨h.1, (isBigO_norm_left.1 (by
          simpa using h.2.norm_left))⟩
    simpa using h1.re
  set g' : Lp ℝ 2 (surfaceMetric hX).volume := hg2.toLp
  have hg' : 0 < ‖g'‖ := norm_pos_iff.2 fun h => by
    obtain ⟨w, hw⟩ : ∃ w, θ w ≠ 0 := by
      by_contra! h
      exact hτθ (by simp [chartPairing, h])
    have h1 := hθs (subset_tsupport θ hw)
    have h2 : Continuous fun z : surface v => g z := hg.domRestrict
    have h3 := (h2.ae_eq_iff_eq (surfaceMetric hX).volume continuous_zero).1
      (hg2.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 h))
    exact (hg0 _ h1.2).ne' (congrFun h3 ⟨_, h1.2⟩)
  have hY' (i : Fin q) : Y i ∈ surfaceTests v :=
    ⟨(hY i).1.contMDiffOn, fun p hp => notMem_tsupport_iff_eventuallyEq.1 fun h => (hY i).2 h hp⟩
  obtain ⟨d, hd, P, C₀, hC₀, h⟩ :=
    exists_norm_le_of_forall_eq_add_sum hX hT hA hn hY' hYs hθ.continuous hθc hθs hτ hτ0 hτθ
  obtain ⟨R, hR⟩ := exists_linearMap_eq_toLp (E := ℂ) 2 (surfaceMetric hX).volume
  set P₀ := P ∘L .inr ℝ _ _
  set B := P ∘L .inl ℝ _ _
  set C := 4 * C₀ * (1 + ‖g'‖) + ‖P₀‖ * ‖g'‖
  obtain ⟨ε, hε, h1, h2⟩ : ∃ ε > 0, 12 * C₀ * ε ≤ 1 ∧ 3 * C * ε ≤ ‖g'‖ := by
    have hC : 0 < C := by positivity
    refine ⟨min (1 / (12 * C₀)) (‖g'‖ / (3 * C)), by positivity, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans
        (mul_one_div_cancel (by positivity)).le
    · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
        (mul_div_cancel₀ _ (by positivity)).le
  refine ⟨d, hd, ε, C, P₀.toLinearMap ∘ₗ R ∘ₗ LinearMap.funLeft ℝ ℂ Subtype.val, B, hε,
    fun f hf ⟨k, hk⟩ => ?_⟩
  obtain ⟨K, hK, hK', J, hJ, hJ'⟩ := exists_jetValue_of_jetSize_le hX (hT.memLp hX)
    (hg.const_smul k) (hg2.const_mul k) hZ hf hk
  have hP : (P₀.toLinearMap ∘ₗ R ∘ₗ LinearMap.funLeft ℝ ℂ Subtype.val) f = P₀ (F.jetValue K) := by
    have h3 := (memLp_congr_ae hK).1 (Lp.memLp _)
    exact congrArg P₀ ((hR _ h3).trans (Lp.ext (h3.coeFn_toLp.trans hK.symm)))
  rw [hP]
  have hZ' := ae_notMem_of_finite hX hZ
  have h3 (x : EuclideanSpace ℝ (Fin q)) : P (x, F.jetValue K) = P₀ (F.jetValue K) + B x := by
    rw [← add_comm (B x)]
    simp [P₀, B, ← map_add]
  have h4 (hf0 : chartPairing z₀ θ f = 0) (x : EuclideanSpace ℝ (Fin q)) (a : ℝ)
      (ha : ∀ z ∈ v.interior \ Z,
        ‖surfaceOperator v X T f z + ∑ i, x i • Y i z‖ ≤ ε * jetSize X f z + a * g z) :
      ‖(x, K)‖ ≤ C * (a + ‖P₀ (F.jetValue K) + B x‖) := by
    have h4 : ‖ε • J‖ ≤ 3 * ε * ‖(x, K)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hε.le, mul_comm 3, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_left (norm_snd_le (x, K))
        zero_le_three)) hε.le
    have h5 : ‖|a| • g'‖ = |a| * ‖g'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_abs]
    have h6 : ∀ᵐ z : surface v ∂(surfaceMetric hX).volume,
        ‖surfaceMap hX (hT.memLp hX) K z + ∑ i, x i • Y i z‖ ≤ (ε • J) z + a * g z := by
      filter_upwards [hK', hJ', hZ', Lp.coeFn_smul ε J] with z h6 h7 h8 h9
      rw [h6, h9]
      exact (ha z ⟨z.2, h8⟩).trans (add_le_add_left (mul_le_mul_of_nonneg_left h7 hε.le) _)
    have h7 : |a| • g' =ᵐ[(surfaceMetric hX).volume] fun z => |a| * g z := by
      filter_upwards [Lp.coeFn_smul |a| g', hg2.coeFn_toLp] with z h7 h8
      rw [h7, Pi.smul_apply, h8, smul_eq_mul]
    refine le_mul_add (norm_nonneg _) (norm_nonneg _) hg' hC₀ (le_add_of_nonneg_right
      (by positivity)) h1 h2 ((h x K f (ε • J + |a| • g') hK hf0 ?_).trans
        (mul_le_mul_of_nonneg_left (h3 x ▸ add_le_add_left ((norm_add_le _ _).trans
          (add_le_add h4 h5.le)) _) hC₀.le)) fun ha0 => h5 ▸ (Lp.norm_le_norm_of_ae_le ?_).trans h4
    · filter_upwards [h6, h7, Lp.coeFn_add (ε • J) (|a| • g')] with z h6 h7 h8
      rw [h8, Pi.add_apply, h7]
      exact h6.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self a)
        (hg0 z z.2).le) _)
    · filter_upwards [h6, h7] with z h6 h7
      have h8 := (norm_nonneg _).trans h6
      rw [h7, abs_of_neg ha0, Real.norm_of_nonneg (by nlinarith [hg0 z z.2])]
      exact le_trans (by linarith) (le_abs_self _)
  refine ⟨fun h5 => ?_, fun hf0 => ⟨fun x a ha => (norm_fst_le (x, K)).trans (h4 hf0 x a ha),
    fun h5 h6 => ?_⟩⟩
  · refine (P₀.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (Lp.norm_le_norm_of_ae_le ?_)
      (norm_nonneg _)).trans (le_add_of_nonneg_left (by positivity)))
    filter_upwards [hK, hZ', hg2.coeFn_toLp] with z h6 h7 h8
    rw [h6, h8]
    exact (h5 z ⟨z.2, h7⟩).trans (le_abs_self _)
  · have h7 := h4 hf0 0 0 (by simpa using h5)
    rw [h6] at h7
    have h8 : K = 0 := by simpa using h7
    have h9 : (fun z : surface v => f z) =ᵐ[(surfaceMetric hX).volume] 0 :=
      hK.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 (by rw [h8, map_zero]))
    exact fun z hz => Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae h9)
      (hZ.isClosed.isOpen_compl.preimage continuous_subtype_val) (hf.continuousOn.comp
        continuous_subtype_val.continuousOn fun z hz => ⟨z.2, hz⟩) continuousOn_const
      (show (⟨z, hz.1⟩ : surface v) ∈ _ from hz.2)

end FarFloer.Taubes
