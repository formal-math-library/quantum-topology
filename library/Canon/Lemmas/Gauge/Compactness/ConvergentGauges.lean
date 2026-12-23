/-
Local gauges with convergent forms for sequences of instantons of bounded energy.
-/
import Canon.Lemmas.Gauge.ChartBridge.ChartSystem
import Canon.Lemmas.Gauge.Compactness.ChartGauges
import Canon.Lemmas.Gauge.Compactness.EnergyBound
import Canon.Lemmas.Gauge.CurvatureEstimates.EpsilonRegularity
import Canon.Lemmas.Gauge.CurvatureEstimates.LocalCompactness
import Canon.Lemmas.Gauge.MatrixBundle.BallTrivialisation
import Canon.Lemmas.Gauge.Patching.Extraction
import Canon.Lemmas.Gauge.Patching.LimitValues
import Canon.Lemmas.MeasureTheory.SmallEnergyCover
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Convergent gauges away from finitely many points

Anti-self-dual connections of bounded energy on an `SU(2)`-bundle over a closed four-manifold
have a subsequence, finitely many points where its energy concentrates and, on countably many
chart domains that cover the complement of the points, local gauges in which the forms converge
with all derivatives: epsilon-regularity bounds the curvature on coordinate balls of small
energy, and there local compactness gives the gauges.

## Main results

* `Gauge.Compactness.exists_chart_system`: a chart in which the connections form a system.
* `Gauge.Compactness.exists_local_limit`: convergent gauges on a ball of small energy.
* `Gauge.Compactness.exists_convergent_gauges`: the global statement.
-/

open Set Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator ENNReal NNReal
open Gauge.CurvatureEstimates

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.Compactness

open SmoothConvergence ChartBridge MatrixBundle

universe u w

/-- A family indexed through a map is a system when the given one is. -/
theorem isSystem_comp {n : ℕ} {ι κ : Type*} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {β : InvariantBracket V} {U : Set (Space n)}
    {G : ι → Fin n → Fin n → Space n → ℝ} {b : ι → Fin n → Fin n → Fin n → Space n → ℝ}
    {a : ι → Fin n → Space n → V} {μ : ℝ} (hs : IsSystem β U G b a μ) (f : κ → ι) :
    IsSystem β U (G ∘ f) (b ∘ f) (a ∘ f) μ :=
  ⟨hs.isOpen, fun c => hs.smooth (f c),
    fun i l => ⟨fun c => (hs.unifG i l).1 (f c),
      fun L => ((hs.unifG i l).2 L).imp fun _ hC c => hC (f c)⟩,
    fun k i l => ⟨fun c => (hs.unifb k i l).1 (f c),
      fun L => ((hs.unifb k i l).2 L).imp fun _ hC c => hC (f c)⟩,
    fun c => hs.symm (f c), hs.pos, fun c => hs.elliptic (f c), fun c => hs.divEq (f c)⟩

/-- The conjugation `X ↦ s X s⋆`. -/
abbrev conjLinear {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [StarRing 𝔸] (s : 𝔸) : 𝔸 →ₗ[ℝ] 𝔸 :=
  (LinearMap.mulLeft ℝ s).comp (LinearMap.mulRight ℝ (star s))

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}

/-- **A chart in which the connections form a system.**  Round every point there are a smooth
chart and a local gauge over a ball in which anti-self-dual connections are a system for the
curvature estimates, and the chart frame is positive on the closed ball. -/
theorem exists_chart_system
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) {A : ℕ → P.Connection}
    (hA : ∀ n, (A n).IsAntiSelfDual g o) (x : M) :
    ∃ (e : OpenPartialHomeomorph M (Space 4)) (R : ℝ)
      (σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ) (G : ℕ → Fin 4 → Fin 4 → Space 4 → ℝ)
      (b : ℕ → Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ) (μ : ℝ),
      0 < R ∧ IsSmoothChart e ∧ x ∈ e.source ∧ e x ∈ ball 0 R ∧ closedBall 0 R ⊆ e.target ∧
      (∀ z ∈ closedBall (0 : Space 4) R, IsPositiveAt o e z) ∧
      P.IsLocalGauge (e.source ∩ e ⁻¹' ball 0 R) σ ∧
      IsSystem su2Bracket (ball 0 R) G b
        (fun n p z => su2Coord (coordGaugedForm (A n) σ e p z)) μ := by
  obtain ⟨e, R, hR, he, hx, hex, hsub, -, hpos⟩ := ChartBridge.exists_oriented_chart g o x
  obtain ⟨σ, hσ⟩ := MatrixBundle.exists_isLocalGauge_ball P he hR hsub
  have hR2 : ball (0 : Space 4) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  set U := e.source ∩ e ⁻¹' ball 0 R
  have hU : IsOpen U := e.isOpen_inter_preimage isOpen_ball
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, a ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun a ha => (Matrix.mem_specialUnitaryGroup_iff.1 ha).1
  have hmem : ∀ z ∈ ball (0 : Space 4) (R / 2), z ∈ e.target ∧ e.symm z ∈ U := fun z hz => by
    have hzt := hsub (ball_subset_closedBall (hR2 hz))
    exact ⟨hzt, e.map_target hzt, by
      rw [mem_preimage, e.right_inv hzt]; exact hR2 hz⟩
  have hW : ball (0 : Space 4) R ⊆ e.target := ball_subset_closedBall.trans hsub
  obtain ⟨μ, hs⟩ := exists_isSystem_of_chart g o isOpen_ball (isOpen_ball (x := (0 : Space 4)))
    (isCompact_closedBall 0 (R / 2)) ball_subset_closedBall
    (closedBall_subset_ball (half_lt_self hR)) (fun z hz => hpos z (ball_subset_closedBall hz))
    (fun p q => (he.contDiffOn_gram g p q).mono hW)
    (A := fun n p => coordGaugedForm (A n) σ e p)
    (fun n p => (contDiffOn_coordGaugedForm hG he (A n) hU hσ p).mono hmem)
    (fun n p z hz => coordGaugedForm_mem_lieAlgebra he (A n) hU hσ (hmem z hz).1 (hmem z hz).2 p)
    (fun n z hz p q => by
      obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
      have hz' : z ∈ closedBall (0 : Space 4) R := ball_subset_closedBall (hR2 hz)
      have h := antiSelfDual_map (conjLinear (σ i (e.symm z)))
        ((hodgeStar_eq_neg_iff_chart g o (hpos z hz') ((A n).curvature i)).1 (hA n i _ hi)) p q
      have hc : ∀ r s, conjLinear (σ i (e.symm z)) (coordTwoForm e ((A n).curvature i) r s z) =
          pd r (coordGaugedForm (A n) σ e s) z - pd s (coordGaugedForm (A n) σ e r) z +
            (coordGaugedForm (A n) σ e r z * coordGaugedForm (A n) σ e s z -
              coordGaugedForm (A n) σ e s z * coordGaugedForm (A n) σ e r z) := fun r s => by
        rw [curvature_coordGaugedForm hG he (A n) hU hσ (hmem z hz).1 (hmem z hz).2 hi, mul_assoc]
        rfl
      simpa only [hc] using h)
  refine ⟨e, R / 2, σ, _, _, μ, half_pos hR, he, hx, by rw [hex]; exact mem_ball_self (half_pos hR),
    (closedBall_subset_closedBall (by linarith)).trans hsub,
    fun z hz => hpos z (closedBall_subset_closedBall (by linarith) hz), ?_, hs⟩
  exact MatrixBundle.IsLocalGauge.mono hσ (inter_subset_inter_right _ (preimage_mono hR2))

/-- **Convergent gauges on a ball of small energy.**  When along a sequence the energy of a system
on a ball of radius `r ≤ 1` is below the threshold of epsilon-regularity, a subsequence converges
on the ball of a quarter of the radius after changes of gauge. -/
theorem exists_local_limit {U : Set (Space 4)} {G : ℕ → Fin 4 → Fin 4 → Space 4 → ℝ}
    {b : ℕ → Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ} {a : ℕ → Fin 4 → Space 4 → Space 3} {μ ε : ℝ}
    (hs : IsSystem su2Bracket U G b a μ)
    (hε : ∀ m x₀ R, 0 < R → R ≤ 1 → closedBall x₀ R ⊆ U →
      (∫ x in ball x₀ R, covNormSq su2Bracket (a m) 0 x) ≤ ε →
      ∀ x ∈ closedBall x₀ R, (R - dist x x₀) ^ 2 * √(covNormSq su2Bracket (a m) 0 x) ≤ 1)
    {c : Space 4} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hsub : closedBall c r ⊆ U) {φ : ℕ → ℕ}
    (hev : ∀ᶠ m in atTop, ∫ x in ball c r, covNormSq su2Bracket (a (φ m)) 0 x ≤ ε) :
    ∃ (ψ : ℕ → ℕ) (u : ℕ → Space 4 → Matrix (Fin 2) (Fin 2) ℂ)
      (α : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ), StrictMono ψ ∧
      (∀ m, ContDiffOn ℝ ∞ (u m) (ball c (r / 4)) ∧
        ∀ x ∈ ball c (r / 4), u m x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ p, ∀ x ∈ ball c (r / 4), TendstoNear atTop (fun m => RadialGauge.transformed (u m)
        (fun y => su2Matrix (a (φ (ψ m)) p y)) (basisVec p)) (α p) x := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hbound : ∀ m, ∀ x ∈ closedBall c (r / 2),
      covNormSq su2Bracket (a (φ (m + N))) 0 x ≤ (4 / r ^ 2) ^ 2 := by
    intro m x hx
    have hd : r / 2 ≤ r - dist x c := by linarith [mem_closedBall.1 hx]
    have h := hε (φ (m + N)) c r hr hr1 hsub (hN _ (Nat.le_add_left N m)) x
      (closedBall_subset_closedBall (by linarith) hx)
    have h2 : (r / 2) ^ 2 * √(covNormSq su2Bracket (a (φ (m + N))) 0 x) ≤ 1 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2)
        (Real.sqrt_nonneg _)).trans h
    refine (Real.sqrt_le_iff.1 ?_).2
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨ψ, u, α, hψ, hu, huG, -, -, hlim⟩ :=
    IsSystem.exists_subseq_specialUnitary_gauge (isSystem_comp hs fun m => φ (m + N))
      (half_pos hr) ((closedBall_subset_closedBall (by linarith)).trans hsub) hbound
  rw [show r / 2 / 2 = r / 4 by ring] at hu huG hlim
  exact ⟨fun m => ψ m + N, u, α, fun i j hij => Nat.add_lt_add_right (hψ hij) N,
    fun m => ⟨hu m, huG m⟩, hlim⟩

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- **Convergent gauges.**  Anti-self-dual connections of bounded energy have a subsequence along
which the energy measures converge and, off the finitely many points of a set where the limit
has positive mass, local gauges on countably many chart domains with convergent forms. -/
theorem exists_convergent_gauges
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4)
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Manifold.Orientation (𝓡 4) M) {A : ℕ → P.Connection}
    (hA : ∀ n, (A n).IsAntiSelfDual g o)
    (hint : ∀ n, Integrable ((A n).curvatureDensity g) (Riemannian.volumeMeasure g)) {C : ℝ}
    (hE : ∀ n, (∫ x, (A n).curvatureDensity g x ∂(Riemannian.volumeMeasure g)) ≤ C) :
    ∃ (φ : ℕ → ℕ) (S : Finset M) (μs : ℕ → FiniteMeasure M) (μ : FiniteMeasure M) (κ : Type u)
      (_ : Countable κ) (U : κ → Set M) (c : κ → M)
      (σ : ℕ → κ → P.ι → M → Matrix (Fin 2) (Fin 2) ℂ)
      (α : κ → Space 4 → Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ),
      StrictMono φ ∧
      (∀ n, (μs n : Measure M) = (Riemannian.volumeMeasure g).withDensity
        fun x => ENNReal.ofReal ((A (φ n)).curvatureDensity g x)) ∧
      Tendsto μs atTop (𝓝 μ) ∧ (∀ s ∈ S, 0 < (μ : Measure M) {s}) ∧
      (∀ a, IsOpen (U a)) ∧ (∀ a, U a ⊆ (extChartAt (𝓡 4) (c a)).source) ∧
      (⋃ a, U a) = (S : Set M)ᶜ ∧ (∀ a, ∀ᶠ n in atTop, P.IsLocalGauge (U a) (σ n a)) ∧
      (∀ a, ∀ y ∈ U a, TendstoNear atTop (fun n => (A (φ n)).gaugedForm (σ n a) (c a)) (α a)
        (extChartAt (𝓡 4) (c a) y)) ∧
      ∀ a, ∀ y ∈ U a, ∀ v, α a (extChartAt (𝓡 4) (c a) y) v ∈
        lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ) := by
  classical
  have := Manifold.metrizableSpace (𝓡 4) M
  let _ : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  choose e R σ₀ G b ν hR he hxs hxb hsub hpos hσ₀ hs using exists_chart_system g o hA
  have hW : ∀ x, IsOpen ((e x).source ∩ e x ⁻¹' ball 0 (R x)) :=
    fun x => (e x).isOpen_inter_preimage isOpen_ball
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _ hW
    fun x _ => mem_iUnion.2 ⟨x, hxs x, hxb x⟩
  obtain ⟨Tc, hTc⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => (extChartAt (𝓡 4) x).source) (fun x => isOpen_extChartAt_source x)
    fun x _ => mem_iUnion.2 ⟨x, mem_extChartAt_source x⟩
  -- the thresholds in the charts
  choose δ hδ hreg using fun x => (hs x).exists_energy_threshold one_pos
  choose K hK using fun x => exists_lintegral_covNormSq_le g (he x) (hsub x) (hσ₀ x)
  set ε : M → ℝ≥0 := fun x => (δ x).toNNReal / (K x + 1) with hεdef
  have hεpos : ∀ x, 0 < ε x := fun x => div_pos (Real.toNNReal_pos.2 (hδ x)) (by positivity)
  have hnn : ∀ n x, 0 ≤ (A n).curvatureDensity g x :=
    fun n x => Real.iSup_nonneg fun i => by positivity
  -- the energy measures
  let νs : ℕ → FiniteMeasure M := fun n =>
    ⟨(Riemannian.volumeMeasure g).withDensity
      fun x => ENNReal.ofReal ((A n).curvatureDensity g x),
      isFiniteMeasure_withDensity_ofReal (hint n).hasFiniteIntegral⟩
  have hmass : ∀ n, (νs n).mass ≤ C.toNNReal := fun n => by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    show (Riemannian.volumeMeasure g).withDensity _ univ ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall (hnn n))]
    exact ENNReal.ofReal_le_ofReal (hE n)
  obtain ⟨μ, φ₀, S, J, hφ₀, hlim, -, hS, hJc, hJ, hcover⟩ :=
    FiniteMeasure.exists_small_ball_cover (fun a : {x // x ∈ T} => e a.1) (fun a => R a.1)
      (fun y => by
        obtain ⟨x, hxT, hy⟩ := mem_iUnion₂.1 (hT (mem_univ y))
        exact ⟨⟨x, hxT⟩, hy⟩)
      (fun a => ball_subset_closedBall.trans (hsub a.1)) (fun a => ε a.1) (fun a => hεpos a.1)
      νs hmass
  -- the property of a subsequence on one ball
  let Q : J → (ℕ → ℕ) → Prop := fun j φ =>
    ∃ (u : ℕ → Space 4 → Matrix (Fin 2) (Fin 2) ℂ)
      (α : Fin 4 → Space 4 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) (ball j.1.2.1 (j.1.2.2 / 4)) ∧
        ∀ z ∈ ball j.1.2.1 (j.1.2.2 / 4), u n z ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧
      ∀ p, ∀ z ∈ ball j.1.2.1 (j.1.2.2 / 4), TendstoNear atTop (fun n =>
        RadialGauge.transformed (u n)
          (coordGaugedForm (A (φ₀ (φ n))) (σ₀ j.1.1.1) (e j.1.1.1) p) (basisVec p)) (α p) z
  have hG : ∀ a ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, a ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun a ha => (Matrix.mem_specialUnitaryGroup_iff.1 ha).1
  have hQext : ∀ j φ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Q j (φ ∘ ψ) := by
    rintro ⟨⟨⟨x, hxT⟩, c, r⟩, hj⟩ φ hφ
    obtain ⟨hr, hr1, hball, -, hev⟩ := hJ _ hj
    simp only at hr hr1 hball hev
    have hev' : ∀ᶠ m in atTop, ∫ z in ball c r, covNormSq su2Bracket
        (fun p z => su2Coord (coordGaugedForm (A (φ₀ (φ m))) (σ₀ x) (e x) p z)) 0 z ≤ δ x := by
      filter_upwards [hφ.tendsto_atTop.eventually hev] with m hm
      refine (ENNReal.ofReal_le_ofReal_iff (hδ x).le).1
        ((hK x (A (φ₀ (φ m))) (hint _).aemeasurable c r hball).trans ?_)
      calc (K x : ℝ≥0∞) * ∫⁻ y in (e x).source ∩ e x ⁻¹' closedBall c r,
            ENNReal.ofReal ((A (φ₀ (φ m))).curvatureDensity g y) ∂(Riemannian.volumeMeasure g)
          ≤ (K x : ℝ≥0∞) * (ε x : ℝ≥0∞) := by
            gcongr
            exact (withDensity_apply_le _ _).trans hm.le
        _ ≤ ENNReal.ofReal (δ x) := by
            rw [← ENNReal.coe_mul]
            refine ENNReal.coe_le_coe.2 ?_
            calc K x * ((δ x).toNNReal / (K x + 1)) ≤ (K x + 1) * ((δ x).toNNReal / (K x + 1)) :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) zero_le
              _ = (δ x).toNNReal := mul_div_cancel₀ _ (by positivity)
    obtain ⟨ψ, u, α, hψ, hu, hlim⟩ := exists_local_limit (hs x)
      (fun m x₀ R h1 h2 h3 h4 => hreg x m x₀ R h1 h2 h3 h4) hr hr1 hball
      (φ := fun m => φ₀ (φ m)) hev'
    refine ⟨ψ, hψ, u, α, Eventually.of_forall hu, fun p z hz => ?_⟩
    refine (hlim p z hz).congr (isOpen_ball.mem_nhds hz) (Eventually.of_forall fun n y hy => ?_)
      fun _ _ => rfl
    have hyR : y ∈ ball (0 : Space 4) (R x) :=
      hball (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
    have hyt : y ∈ (e x).target := hsub x (ball_subset_closedBall hyR)
    simp only [RadialGauge.transformed, Function.comp_apply]
    rw [su2Matrix_su2Coord (coordGaugedForm_mem_lieAlgebra (he x) _ (hW x) (hσ₀ x) hyt
      ⟨(e x).map_target hyt, by rw [mem_preimage, (e x).right_inv hyt]; exact hyR⟩ p)]
  have hQsub : ∀ j φ φ' τ, Q j φ → Tendsto τ atTop atTop → φ' =ᶠ[atTop] φ ∘ τ → Q j φ' := by
    rintro j φ φ' τ ⟨u, α, hu, hlim⟩ hτ heq
    refine ⟨fun n => u (τ n), α, hτ.eventually hu, fun p z hz => ?_⟩
    obtain ⟨V, hV, hzV, hfV, hgV, hd⟩ := hlim p z hz
    have h : TendstoNear atTop (fun n => RadialGauge.transformed (u (τ n))
        (coordGaugedForm (A (φ₀ (φ (τ n)))) (σ₀ j.1.1.1) (e j.1.1.1) p) (basisVec p)) (α p) z :=
      ⟨V, hV, hzV, hτ.eventually hfV, hgV, fun k i hi t ht => hτ.eventually (hd k i hi t ht)⟩
    refine h.congr univ_mem ?_ fun _ _ => rfl
    filter_upwards [heq] with n hn y _
    rw [hn]
    rfl
  have : Encodable J := hJc.toEncodable
  obtain ⟨φ₁, hφ₁, hQ⟩ := exists_diagonal_subseq
    (P := fun m φ => ∀ j : J, Encodable.encode j = m → Q j φ)
    (fun m φ hφ => by
      by_cases h : ∃ j : J, Encodable.encode j = m
      · obtain ⟨j, hj⟩ := h
        obtain ⟨ψ, hψ, hQ⟩ := hQext j φ hφ
        exact ⟨ψ, hψ, fun j' hj' => Encodable.encode_injective (hj.trans hj'.symm) ▸ hQ⟩
      · exact ⟨id, strictMono_id, fun j hj => absurd ⟨j, hj⟩ h⟩)
    (fun m φ φ' τ h hτ heq j hj => hQsub j φ φ' τ (h j hj) hτ heq)
  choose u α hu hα using fun j => hQ _ j rfl
  have := hJc.to_subtype
  let U : J × {x // x ∈ Tc} → Set M := fun a =>
    (e a.1.1.1.1).source ∩ e a.1.1.1.1 ⁻¹' ball a.1.1.2.1 (a.1.1.2.2 / 4) ∩
      (extChartAt (𝓡 4) a.2.1).source
  have hUo : ∀ a, IsOpen (U a) := fun a =>
    ((e _).isOpen_inter_preimage isOpen_ball).inter (isOpen_extChartAt_source _)
  have hUsub : ∀ a : J × {x // x ∈ Tc}, ball a.1.1.2.1 (a.1.1.2.2 / 4) ⊆ ball 0 (R a.1.1.1.1) :=
    fun a => (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [(hJ _ a.1.2).1]))).trans (hJ _ a.1.2).2.2.1
  set V : M → Set M := fun x => (e x).source ∩ e x ⁻¹' ball 0 (R x)
  let σ : ℕ → J × {x // x ∈ Tc} → P.ι → M → Matrix (Fin 2) (Fin 2) ℂ := fun n a i y =>
    star (u a.1 n (e a.1.1.1.1 y)) * σ₀ a.1.1.1.1 i y
  let αl : J × {x // x ∈ Tc} → Space 4 → Space 4 →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ := fun a z =>
    ∑ p, ((EuclideanSpace.proj p).comp
      (fderiv ℝ (e a.1.1.1.1 ∘ (extChartAt (𝓡 4) a.2.1).symm) z)).smulRight
        (α a.1 p (e a.1.1.1.1 ((extChartAt (𝓡 4) a.2.1).symm z)))
  have hgauge : ∀ a, ∀ᶠ n in atTop, P.IsLocalGauge (U a) (σ n a) := fun a => by
    filter_upwards [hu a.1] with n hn
    refine MatrixBundle.IsLocalGauge.mono (isLocalGauge_mul (he _) (hσ₀ a.1.1.1.1) hn.1 fun z hz =>
      Matrix.star_mem_specialUnitary (hn.2 z hz)) fun y hy => ?_
    exact ⟨⟨hy.1.1, hUsub a hy.1.2⟩, hy.1⟩
  have hconv : ∀ a, ∀ y ∈ U a, TendstoNear atTop
      (fun n => (A (φ₀ (φ₁ n))).gaugedForm (σ n a) a.2.1) (αl a)
      (extChartAt (𝓡 4) a.2.1 y) := fun a y hy =>
    Connection.tendstoNear_gaugedForm_chart (hW a.1.1.1.1) (hσ₀ _) (he _) inter_subset_left
      isOpen_ball (hu a.1) ⟨hy.1.1, hUsub a hy.1.2⟩ hy.1.2 hy.2 fun p => hα a.1 p _ hy.1.2
  refine ⟨φ₀ ∘ φ₁, S, fun n => νs (φ₀ (φ₁ n)), μ, J × {x // x ∈ Tc}, inferInstance, U,
    fun a => a.2.1, σ, αl, hφ₀.comp hφ₁, fun n => rfl, hlim.comp hφ₁.tendsto_atTop, hS, hUo,
    fun a => inter_subset_right, ?_, hgauge, hconv, fun a y hy => ?_⟩
  · refine subset_antisymm (iUnion_subset fun a y hy hyS => ?_) fun y hy => ?_
    · refine (hJ _ a.1.2).2.2.2.1 y hyS hy.1.1
        (ball_subset_closedBall (ball_subset_ball ?_ hy.1.2))
      linarith [(hJ _ a.1.2).1]
    · obtain ⟨j, hj, hys, hyb⟩ := hcover y hy
      obtain ⟨x, hx, hyc⟩ := mem_iUnion₂.1 (hTc (mem_univ y))
      exact mem_iUnion.2 ⟨(⟨j, hj⟩, ⟨x, hx⟩), ⟨hys, hyb⟩, hyc⟩
  · exact fun v => Connection.limit_mem_lieAlgebra (hUo a) (hgauge a) (hconv a y hy)
      ((extChartAt (𝓡 4) a.2.1).map_source hy.2)
      (by rw [(extChartAt (𝓡 4) a.2.1).left_inv hy.2]; exact hy) v

end Gauge.Compactness

end
