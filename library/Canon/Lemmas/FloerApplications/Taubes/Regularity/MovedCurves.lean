/-
The equation of the curves near a curve with a transverse frame, in a chart.
-/
import Canon.Lemmas.FloerApplications.Taubes.Regularity.ChartInequality
import Canon.Lemmas.FloerApplications.Taubes.Regularity.StructureDifferences
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Variations

/-!
# The inequality at a point

Two curves near a holomorphic curve with a transverse frame have nearly complex tangent planes, for
two structures near that of the curve.  Then the difference of the two motions nearly satisfies the
linearised equation.  Here this is shown at a point, from bounds in a chart.

## Main definitions

* `FarFloer.Taubes.IsBoundedFrameAt`: the bounds for the curve and the frame.

## Main results

* `FarFloer.Taubes.IsBoundedFrameAt.norm_variation_le`: the inequality.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Metric Set
open GaugeAnalysis (curveDeriv_mul_I)
open Manifold (IsLocalAddition chartVector)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {K : Set Space} {v : Parametrisation M}
  {z : v.Domain} {e : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {k : ℕ}
  {τ : Fin k → v.Domain → ℝ × Space} {C g : ℝ} {E : TangentBundle (𝓡 3) M → M}

/-- In the chart at `x₀` the curve `v`, the section `e` and the sections `τ i` are bounded by `C` at
the point `z`, with their derivatives, and `e` is transverse to the curve.  The sections `τ i` and
the image of `X` in the contact plane are bounded by `C g`. -/
structure IsBoundedFrameAt (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (J : EndomorphismField (𝓡 3) M) (x₀ : M) (K : Set Space) (v : Parametrisation M)
    (e : v.Domain → ℝ × Space) (X : v.Domain → ℂ) {k : ℕ} (τ : Fin k → v.Domain → ℝ × Space)
    (C g : ℝ) (z : v.Domain) : Prop where
  mem_source : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source
  mem : extChartAt (𝓡 3) x₀ (v.map z).2 ∈ K
  isBoundedAt : IsBoundedAt x₀ v e C z
  isBoundedAt_family (i : Fin k) : IsBoundedAt x₀ v (τ i) (C * g) z
  norm_normalQuotient_le (w : ℝ × Space) :
    ‖normalQuotient α J v e z (lineChange x₀ (v.map z).2 (v.map z).2 w)‖ ≤ C * ‖w‖
  norm_chartVelocity_le : ‖chartVelocity x₀ v z (X z)‖ ≤ C
  norm_chartEndomorphism_le : ‖chartEndomorphism J x₀ (extChartAt (𝓡 3) x₀ (v.map z).2)
    (chartVelocity x₀ v z (X z)).2‖ ≤ C * g

theorem chartAddition_zero (hE : IsLocalAddition E) {y : Space}
    (hy : y ∈ (extChartAt (𝓡 3) x₀).target) : chartAddition x₀ E (y, 0) = y := by
  have h1 : chartVector x₀ y 0 = ⟨(extChartAt (𝓡 3) x₀).symm y, 0⟩ := by
    simp only [chartVector, map_zero]
    rfl
  rw [chartAddition, h1, hE.apply_zero, (extChartAt (𝓡 3) x₀).right_inv hy]

theorem IsBoundedAt.mono {C' : ℝ} {η : v.Domain → ℝ × Space} (h : IsBoundedAt x₀ v η C z)
    (hC : C ≤ C') : IsBoundedAt x₀ v η C' z :=
  ⟨h.norm_le.trans hC, let ⟨D, hD, h1⟩ := h.exists_hasMFDerivAt
    ⟨D, hD, fun a => (h1 a).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩⟩

/-- Surfaces that are nearly holomorphic, in a chart. -/
theorem IsNearlyHolomorphic.exists_norm_sub_le
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {w : Parametrisation M}
    {Y : w.Domain → ℂ} {b : w.Domain → ℝ} (h : IsNearlyHolomorphic α J w Y b) {z : w.Domain}
    (hz : z ∈ immersedPart w) (hx : (w.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) (hC : 0 ≤ C)
    (hm : ∀ u, ‖lineChange (w.map z).2 x₀ (w.map z).2 u‖ ≤ C * metricLength α J (w.map z).2 u) :
    ∃ a, ‖structureInChart α J x₀ (extChartAt (𝓡 3) x₀ (w.map z).2) (chartVelocity x₀ w z (Y z)) -
      chartVelocity x₀ w z a‖ ≤ C * b z := by
  obtain ⟨a, ha⟩ := h z hz
  refine ⟨a, le_trans (le_of_eq ?_) ((hm _).trans (mul_le_mul_of_nonneg_left ha hC))⟩
  rw [map_sub, ← chartStructure_lineChange hx]
  rfl

/-- Small motions of the curve, in a chart. -/
theorem exists_hasMFDerivAt_motion_le
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {C' δ ε : ℝ}
    {h : v.Domain → ℂ} {κ : EuclideanSpace ℝ (Fin k)} {b : v.Domain → ℝ} (hg : 0 ≤ b z)
    (he : IsBoundedAt x₀ v e C z)
    (he' : IsBoundedAt x₀ v (fun y => complexStructure α J (v.map y).2 (e y)) C z)
    (hτ : ∀ i, IsBoundedAt x₀ v (τ i) (C * b z) z)
    (hm : ∀ u, metricLength α J (v.map z).2 u ≤ C' * ‖lineChange (v.map z).2 x₀ (v.map z).2 u‖)
    (hh : IsSmallFunction α J v (δ • b) h) (hz : z ∈ immersedPart v)
    (hhz : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) (hδ : 0 ≤ δ) (hκ : ‖κ‖ ≤ δ)
    (hε : (2 + k) * C * (2 + C') * δ ≤ ε) (hC' : 0 ≤ C') :
    ‖chartSection x₀ v (motion α J v e τ h κ) z‖ ≤ ε * b z ∧ ∃ D : ℂ →L[ℝ] ℝ × Space,
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v (motion α J v e τ h κ)) z D ∧
        ∀ a, ‖D a‖ ≤ ε * b z * ‖chartVelocity x₀ v z a‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans he.norm_le
  obtain ⟨h1, D, hD, h2⟩ := exists_hasMFDerivAt_motion hg he he' hτ hhz.hasMFDerivAt κ
  have h3 : ‖h z‖ + b z * ‖κ‖ ≤ 2 * δ * b z := by
    have h3 : ‖h z‖ ≤ δ * b z := hh.norm_le z hz
    have h4 := mul_le_mul_of_nonneg_left hκ hg
    linarith
  have h4 : 0 ≤ (2 + k) * C := by positivity
  have h5 : (2 + k) * C * (2 * δ * b z) ≤ ε * b z := by
    have h6 := mul_le_mul_of_nonneg_right hε hg
    have h7 : 0 ≤ (2 + k) * C * C' * δ * b z := by positivity
    linarith
  refine ⟨h1.trans ((mul_le_mul_of_nonneg_left h3 h4).trans h5), D, hD, fun a => (h2 a).trans ?_⟩
  have h6 : ‖(show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) a‖ ≤
      δ * b z * (C' * ‖chartVelocity x₀ v z a‖) :=
    (hh.norm_mfderiv_le z a hz).trans (mul_le_mul_of_nonneg_left (hm _) (mul_nonneg hδ hg))
  have h7 := mul_le_mul_of_nonneg_right h3 (norm_nonneg (chartVelocity x₀ v z a))
  refine (mul_le_mul_of_nonneg_left (add_le_add h6 h7) h4).trans ?_
  have h8 := mul_le_mul_of_nonneg_right hε (mul_nonneg hg (norm_nonneg (chartVelocity x₀ v z a)))
  linarith

section Frame

variable {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {q : ℕ} {B : Fin q → EndomorphismField (𝓡 3) M}

/-- The changes of the equation under a motion and a change of the structure, in a chart. -/
theorem IsTransverseFrame.norm_variation_eq (hα : IsContactForm o α) {J : EndomorphismField (𝓡 3) M}
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hτ : ∀ i, IsSmoothAlong v (τ i) v.interior) (hB : ∀ i, IsStructureField α (B i))
    (hz : z ∈ immersedPart v) (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) {h : v.Domain → ℂ}
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) {κ : EuclideanSpace ℝ (Fin k)}
    (ξ : EuclideanSpace ℝ (Fin q)) {D : ℂ →L[ℝ] ℝ × Space} (hD : HasMFDerivAt 𝓘(ℝ, ℂ)
      𝓘(ℝ, ℝ × Space) (chartSection x₀ v (motion α J v e τ h κ)) z D) :
    let y := extChartAt (𝓡 3) x₀ (v.map z).2
    let S := structureInChart α J x₀
    let V := chartVelocity x₀ v z (X z)
    ‖surfaceOperator v X T h z + ∑ i, κ i • sectionVariation α J v e X (τ i) z +
        ∑ i, ξ i • structureVariation α J v e X (B i) z‖ =
      ‖normalQuotient α J v e z (lineChange x₀ (v.map z).2 (v.map z).2
        (S y (D (X z)) - D (I * X z) +
          (fderiv ℝ S y (chartSection x₀ v (motion α J v e τ h κ) z).2 V +
            (0, (∑ i, ξ i • chartCommutator J (B i) x₀ y) V.2))))‖ := by
  intro y S V
  have := hv.isCurve.2.1
  have hhz := hv.isCurve.2.2.2.2.2.1 z hz.1
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hz.2 (h.trans (map_zero _).symm))
  have hvz := (hv.isCurve.2.2.2.2.1.contMDiffAt (isOpen_punctured.mem_nhds hz.1)).mdifferentiableAt
    (by simp)
  have h3 := normalQuotient_eq_quotientMap (e := e) hα hJ hhz h0
  rw [h3]
  set L := quotientMap α J (v.map z).2 (normalPart α J v z (e z))
  set N := lineChange x₀ (v.map z).2 (v.map z).2
  set n := chartSection x₀ v (motion α J v e τ h κ) z
  have h1 : L (N (S y (D (X z)) - D (I * X z) + fderiv ℝ S y n.2 V)) = I *
      (surfaceOperator v X T h z + ∑ i, κ i • sectionVariation α J v e X (τ i) z) := by
    rw [← h3, ← hv.sectionVariation_motion hα hJ hτ hz hh κ]
    exact normalQuotient_lineChange_eq hα hJ hhz h0 hvz hx
      (hv.isDifferentiableAlong_motion hα hJ hτ hz.1 hh κ).2 hD
  have h2 (i : Fin q) : L (N (0, chartCommutator J (B i) x₀ y V.2)) =
      I * structureVariation α J v e X (B i) z := by
    rw [← h3]
    exact normalQuotient_lineChange_structure hα hJ hhz h0 hx (hB i).apply_reeb
      (hB i).contact_apply
  have h4 : ((0, (∑ i, ξ i • chartCommutator J (B i) x₀ y) V.2) : ℝ × Space) =
      ∑ i, ξ i • (0, chartCommutator J (B i) x₀ y V.2) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  have h5 : L (N (S y (D (X z)) - D (I * X z) + (fderiv ℝ S y n.2 V +
      (0, (∑ i, ξ i • chartCommutator J (B i) x₀ y) V.2)))) =
      I * (surfaceOperator v X T h z + ∑ i, κ i • sectionVariation α J v e X (τ i) z +
        ∑ i, ξ i • structureVariation α J v e X (B i) z) := by
    rw [← add_assoc, map_add, map_add, h1, h4, map_sum, map_sum, mul_add I (_ + _), Finset.mul_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul, map_smul, h2, mul_smul_comm]
  rw [h5, norm_mul, norm_I, one_mul]

/-- A moved curve that is nearly holomorphic, in a chart. -/
theorem exists_norm_moved_sub_le {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {η : v.Domain → ℝ × Space} {D : ℂ →L[ℝ] ℝ × Space} {N ε : ℝ} {b : v.Domain → ℝ}
    (hvz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z)
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) (hz : z ∈ immersedPart v)
    (hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v η) z D)
    (hN : 1 ≤ N) (hε : 0 ≤ ε) (hεN : 24 * (N * ε) ≤ 1) (hg : 0 ≤ g) (hg1 : g ≤ 1)
    (hn : ‖chartSection x₀ v η z‖ ≤ ε * g) (hDn : ∀ a, ‖D a‖ ≤ ε * g * ‖chartVelocity x₀ v z a‖)
    (hE : (extChartAt (𝓡 3) x₀ (v.map z).2, (chartSection x₀ v η z).2) ∈ additionDomain x₀ E)
    (hP : ∀ a b, ‖fderiv ℝ (chartAddition x₀ E) (extChartAt (𝓡 3) x₀ (v.map z).2,
      (chartSection x₀ v η z).2) (a, b) - (a + b)‖ ≤ ‖chartSection x₀ v η z‖ * (‖a‖ + N * ‖b‖))
    (hw : IsNearlyHolomorphic α J (moved E v η) X b)
    (hm : ∀ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x = chartAddition x₀ E
      (extChartAt (𝓡 3) x₀ (v.map z).2, (chartSection x₀ v η z).2) → ∀ u,
        ‖lineChange x x₀ x u‖ ≤ N * metricLength α J x u) :
    ∃ (A : ℂ →L[ℝ] ℝ × Space) (c : ℂ), (∀ a, A a = ((chartVelocity x₀ v z a).1 + (D a).1,
      fderiv ℝ (chartAddition x₀ E) (extChartAt (𝓡 3) x₀ (v.map z).2, (chartSection x₀ v η z).2)
        ((chartVelocity x₀ v z a).2, (D a).2))) ∧
      ‖structureInChart α J x₀ (chartAddition x₀ E (extChartAt (𝓡 3) x₀ (v.map z).2,
        (chartSection x₀ v η z).2)) (A (X z)) - A c‖ ≤ N * b z := by
  obtain ⟨s, e, hA⟩ := chartVelocity_moved hvz hx hD hE
  have hN0 : 0 < N := one_pos.trans_le hN
  have h1 := norm_moved_sub_le hN0.le hε (by linarith) hg hg1 hn hDn hP hA
  have hi : z ∈ immersedPart (moved E v η) := by
    refine ⟨hz.1, (injective_iff_map_eq_zero _).2 fun a ha => ?_⟩
    have h2 := h1 a
    have h3 : chartVelocity x₀ (moved E v η) z a = 0 :=
      (congrArg (lineChange _ x₀ _) ha).trans (map_zero _)
    rw [h3, zero_sub, norm_neg] at h2
    have h4 : ε * g * ‖chartVelocity x₀ v z a‖ ≤ ε * ‖chartVelocity x₀ v z a‖ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε hg1) (norm_nonneg _)
    have h5 : ‖chartVelocity x₀ v z a‖ = 0 := by
      have h5 : ε ≤ N * ε := le_mul_of_one_le_left hε hN
      nlinarith [norm_nonneg (chartVelocity x₀ v z a)]
    refine (injective_iff_map_eq_zero _).1 hz.2 a ?_
    rw [← lineChange_lineChange (mem_extChartAt_source (v.map z).2) hx (curveDeriv v z a)]
    exact (congrArg _ (norm_eq_zero.1 h5)).trans (map_zero _)
  obtain ⟨c, hc⟩ := hw.exists_norm_sub_le hi s hN0.le (hm _ s e)
  exact ⟨chartVelocity x₀ (moved E v η) z, c, hA, e ▸ hc⟩

/-- The inequality at a point, from bounds in a chart. -/
theorem IsBoundedFrameAt.norm_variation_le (hα : IsContactForm o α) (hE : IsLocalAddition E)
    {J J' J'' : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}}
    (hv : IsTransverseFrame α J.1 v σ l e X T A) (hτ : ∀ i, IsSmoothAlong v (τ i) v.interior)
    (hB : ∀ i, IsStructureField α (B i)) (hz : z ∈ immersedPart v) {g : v.Domain → ℝ}
    (hg : 0 < g z) (hg1 : g z ≤ 1) (hf : IsBoundedFrameAt α J.1 x₀ K v e X τ C (g z) z)
    (hKt : K ⊆ (extChartAt (𝓡 3) x₀).target) {K' : Set Space}
    (hKt' : K' ⊆ (extChartAt (𝓡 3) x₀).target) {N ε r θ b : ℝ} (hN : 1 ≤ N) (hCN : C ≤ N)
    (hε : 0 ≤ ε) (hεN : 24 * N ^ 3 * ε ≤ 1) (hθ : 0 ≤ θ) (ξ : EuclideanSpace ℝ (Fin q))
    (hS : let y := extChartAt (𝓡 3) x₀ (v.map z).2
      ‖structureInChart α J.1 x₀ y‖ ≤ N ∧ ‖fderiv ℝ (structureInChart α J.1 x₀) y‖ ≤ N ∧
        ‖chartEndomorphism J.1 x₀ y‖ ≤ N ∧ ‖∑ i, ξ i • chartCommutator J.1 (B i) x₀ y‖ ≤ N * ‖ξ‖)
    (hS' : let y := extChartAt (𝓡 3) x₀ (v.map z).2
      ∀ a ∈ ball y r, ∀ b ∈ ball y r, b ∈ K' ∧
        ‖structureInChart α J'.1 x₀ a - structureInChart α J.1 x₀ y‖ ≤ ε ∧
        ‖structureInChart α J'.1 x₀ b - structureInChart α J'.1 x₀ a -
          fderiv ℝ (structureInChart α J.1 x₀) y (b - a)‖ ≤ ε * ‖b - a‖ ∧
        2 * ‖chartEndomorphism J.1 x₀ b - chartEndomorphism J.1 x₀ y‖ ≤ N * ‖b - y‖ ∧
        ‖∑ i, ξ i • chartCommutator J.1 (B i) x₀ b - ∑ i, ξ i • chartCommutator J.1 (B i) x₀ y‖ ≤
          ε * ‖ξ‖)
    (hA : let y := extChartAt (𝓡 3) x₀ (v.map z).2
      ∀ ξ₁ ∈ ball (0 : Space) (r / 2), ∀ ξ₂ ∈ ball (0 : Space) (r / 2),
        (y, ξ₁) ∈ additionDomain x₀ E ∧
        ‖chartAddition x₀ E (y, ξ₂) - chartAddition x₀ E (y, ξ₁) - (ξ₂ - ξ₁)‖ ≤ ε * ‖ξ₂ - ξ₁‖ ∧
        ∀ a b, ‖fderiv ℝ (chartAddition x₀ E) (y, ξ₂) (a, b) -
          fderiv ℝ (chartAddition x₀ E) (y, ξ₁) (a, b)‖ ≤ ‖ξ₂ - ξ₁‖ * (ε * ‖a‖ + N * ‖b‖))
    (hθ' : ∀ y ∈ K', ‖chartEndomorphism J''.1 x₀ y - chartEndomorphism J'.1 x₀ y -
      ∑ i, ξ i • chartCommutator J.1 (B i) x₀ y‖ ≤ θ)
    (hm : ∀ x ∈ (extChartAt (𝓡 3) x₀).source, extChartAt (𝓡 3) x₀ x ∈ K' → ∀ w,
      ‖lineChange x x₀ x w‖ ≤ N * metricLength α J'.1 x w ∧
        ‖lineChange x x₀ x w‖ ≤ N * metricLength α J''.1 x w)
    {h' h'' : v.Domain → ℂ}
    (hh' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h' z) (hh'' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h'' z)
    {κ' κ'' : EuclideanSpace ℝ (Fin k)} {D' D'' : ℂ →L[ℝ] ℝ × Space}
    (hD' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
      (chartSection x₀ v (motion α J.1 v e τ h' κ')) z D')
    (hD'' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
      (chartSection x₀ v (motion α J.1 v e τ h'' κ'')) z D'')
    (hn' : ‖chartSection x₀ v (motion α J.1 v e τ h' κ') z‖ ≤ ε * g z)
    (hn'' : ‖chartSection x₀ v (motion α J.1 v e τ h'' κ'') z‖ ≤ ε * g z)
    (hr' : ‖chartSection x₀ v (motion α J.1 v e τ h' κ') z‖ < r / 2)
    (hr'' : ‖chartSection x₀ v (motion α J.1 v e τ h'' κ'') z‖ < r / 2)
    (hDn' : ∀ a, ‖D' a‖ ≤ ε * g z * ‖chartVelocity x₀ v z a‖)
    (hDn'' : ∀ a, ‖D'' a‖ ≤ ε * g z * ‖chartVelocity x₀ v z a‖)
    (hw' : IsNearlyHolomorphic α J'.1 (moved E v (motion α J.1 v e τ h' κ')) X (b • g))
    (hw'' : IsNearlyHolomorphic α J''.1 (moved E v (motion α J.1 v e τ h'' κ'')) X (b • g)) :
    0 ≤ b ∧ ‖surfaceOperator v X T (h'' - h') z +
        ∑ i, (κ'' - κ') i • sectionVariation α J.1 v e X (τ i) z +
        ∑ i, ξ i • structureVariation α J.1 v e X (B i) z‖ ≤
      7000 * N ^ 8 * (ε * (‖chartSection x₀ v (motion α J.1 v e τ (h'' - h') (κ'' - κ')) z‖ +
        ‖(D'' - D') (X z)‖ + ‖(D'' - D') (I * X z)‖ + ‖ξ‖ * g z) + θ * g z + N * (b * g z)) := by
  set y := extChartAt (𝓡 3) x₀ (v.map z).2 with hy
  have hx := hf.mem_source
  have hhz := hv.isCurve.2.2.2.2.2.1 z hz.1
  have := hv.isCurve.2.1
  have hvz := (hv.isCurve.2.2.2.2.1.contMDiffAt (isOpen_punctured.mem_nhds hz.1)).mdifferentiableAt
    (by simp)
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hz.2 (h.trans (map_zero _).symm))
  have hX := hv.isSurfaceField.ne_zero z hz.1
  set n₁ := chartSection x₀ v (motion α J.1 v e τ h' κ') z
  set n₂ := chartSection x₀ v (motion α J.1 v e τ h'' κ'') z
  have hn : chartSection x₀ v (motion α J.1 v e τ (h'' - h') (κ'' - κ')) z = n₂ - n₁ :=
    chartSection_motion_sub z
  have hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space)
      (chartSection x₀ v (motion α J.1 v e τ (h'' - h') (κ'' - κ'))) z (D'' - D') :=
    (hD''.sub hD').congr_of_eventuallyEq (.of_forall fun y => chartSection_motion_sub y)
  have hN0 : 0 < N := one_pos.trans_le hN
  have hN3 : N ≤ N ^ 3 := le_self_pow₀ hN (by norm_num)
  have hNε : 24 * (N * ε) ≤ 1 := by linarith [mul_le_mul_of_nonneg_right hN3 hε]
  have hε1 : ε ≤ 1 := by linarith [le_mul_of_one_le_left hε hN, mul_nonneg hN0.le hε]
  -- the points of the moved curves
  have b₁ : n₁.2 ∈ ball (0 : Space) (r / 2) :=
    mem_ball_zero_iff.2 ((norm_snd_le n₁).trans_lt hr')
  have b₂ : n₂.2 ∈ ball (0 : Space) (r / 2) :=
    mem_ball_zero_iff.2 ((norm_snd_le n₂).trans_lt hr'')
  have b₀ : (0 : Space) ∈ ball (0 : Space) (r / 2) := mem_ball_self ((norm_nonneg _).trans_lt hr')
  have hy0 := chartAddition_zero hE (hKt hf.mem)
  have hyn {ξ : Space} (hξ : ξ ∈ ball (0 : Space) (r / 2)) :
      ‖chartAddition x₀ E (y, ξ) - y‖ ≤ 2 * ‖ξ‖ := by
    have h1 := (hA 0 b₀ ξ hξ).2.1
    rw [hy0, sub_zero] at h1
    have h2 := norm_add_le (chartAddition x₀ E (y, ξ) - y - ξ) ξ
    rw [sub_add_cancel] at h2
    nlinarith [norm_nonneg ξ]
  have hyb {ξ : Space} (hξ : ξ ∈ ball (0 : Space) (r / 2)) :
      chartAddition x₀ E (y, ξ) ∈ ball y r := by
    rw [mem_ball_iff_norm]
    linarith [hyn hξ, mem_ball_zero_iff.1 hξ]
  have hP {n : ℝ × Space} (hn : n.2 ∈ ball (0 : Space) (r / 2)) (a b : Space) :
      ‖fderiv ℝ (chartAddition x₀ E) (y, n.2) (a, b) - (a + b)‖ ≤ ‖n‖ * (‖a‖ + N * ‖b‖) := by
    have h1 := (hA 0 b₀ _ hn).2.2 a b
    rw [fderiv_chartAddition hE (hKt hf.mem), sub_zero] at h1
    refine h1.trans (mul_le_mul (norm_snd_le n) ?_ (by positivity) (norm_nonneg _))
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg a) hε1
  obtain ⟨k₂, t₁, t₃, t₂, tξ⟩ := hS' _ (hyb b₁) _ (hyb b₂)
  have k₁ := (hS' _ (hyb b₂) _ (hyb b₁)).1
  obtain ⟨A₁, c₁, hA₁, h₁⟩ := exists_norm_moved_sub_le hvz hx hz hD' hN hε hNε hg.le hg1 hn' hDn'
    (hA _ b₁ _ b₁).1 (hP b₁) hw' fun x hx h u => (hm x hx (h ▸ k₁) u).1
  obtain ⟨A₂, c₂, hA₂, h₂⟩ := exists_norm_moved_sub_le hvz hx hz hD'' hN hε hNε hg.le hg1 hn'' hDn''
    (hA _ b₂ _ b₂).1 (hP b₂) hw'' fun x hx h u => (hm x hx (h ▸ k₂) u).2
  constructor
  · have h3 : 0 ≤ N * (b * g z) := (norm_nonneg _).trans h₁
    have h4 := nonneg_of_mul_nonneg_right h3 hN0
    exact nonneg_of_mul_nonneg_left h4 hg
  let L : ℝ × Space →L[ℝ] ℂ := (quotientMap α J.1 (v.map z).2 (normalPart α J.1 v z (e z))).comp
    (lineChange x₀ (v.map z).2 (v.map z).2)
  have hL (w : ℝ × Space) :
      normalQuotient α J.1 v e z (lineChange x₀ (v.map z).2 (v.map z).2 w) = L w :=
    normalQuotient_eq_quotientMap hα J.2 hhz h0 _
  have hLV (c : ℂ) : L (chartVelocity x₀ v z c) = 0 := by
    rw [← hL]
    refine (congrArg (normalQuotient α J.1 v e z) (lineChange_lineChange (mem_extChartAt_source _)
      hx _)).trans (normalQuotient_curveDeriv hα J.2 hhz h0 c)
  have hV0 : chartVelocity x₀ v z (X z) ≠ 0 := fun h => hX <|
    (injective_iff_map_eq_zero _).1 hz.2 _ <| by
      rw [← lineChange_lineChange (mem_extChartAt_source (v.map z).2) hx (curveDeriv v z (X z))]
      exact (congrArg _ h).trans (map_zero _)
  rw [hv.norm_variation_eq hα J.2 hτ hB hz hx (hh''.sub hh') ξ hD, hL, hn]
  set y₁ := chartAddition x₀ E (y, n₁.2)
  set y₂ := chartAddition x₀ E (y, n₂.2)
  refine norm_apply_le_of_moved (V := chartVelocity x₀ v z) (A₁ := A₁) (A₂ := A₂)
    (S₁ := structureInChart α J'.1 x₀ y₁) (S₂ := structureInChart α J''.1 x₀ y₂)
    (S₃ := structureInChart α J'.1 x₀ y₂) (y := y₂ - y₁)
    (R := chartEndomorphism J''.1 x₀ y₂ - chartEndomorphism J'.1 x₀ y₂)
    (Ξ := ∑ i, ξ i • chartCommutator J.1 (B i) x₀ y) (K := chartEndomorphism J.1 x₀ y)
    (K₂ := chartEndomorphism J.1 x₀ y₂) (x := ‖ξ‖) hN hε hεN hg.le hg1 (norm_nonneg _) hθ hX hV0
    (hf.norm_chartVelocity_le.trans hCN) hLV (fun w => ?_) hS.1 hS.2.1 (fun c => ?_) hn' hn'' hDn'
    hDn'' (hP b₁) (hP b₂) (fun a b => ?_) hA₁ hA₂ ?_ t₁ t₃ (fun w => ?_) (fun u => ?_) (fun u => ?_)
    ?_ hS.2.2.2 hS.2.2.1 ?_ ?_ h₁ h₂
  · rw [← hL]
    exact (hf.norm_normalQuotient_le w).trans (mul_le_mul_of_nonneg_right hCN (norm_nonneg _))
  · exact (chartStructure_lineChange hx _ _).trans
      (congrArg _ (curveDeriv_mul_I hα J.2 hhz c).symm)
  · exact ((hA _ b₁ _ b₂).2.2 a b).trans
      (mul_le_mul_of_nonneg_right (norm_snd_le (n₂ - n₁)) (by positivity))
  · exact (hA _ b₁ _ b₂).2.1.trans (mul_le_mul_of_nonneg_left (norm_snd_le (n₂ - n₁)) hε)
  · exact structureInChart_sub_apply J'.1 J''.1 x₀ y₂ w
  · have h3 {J' : {J : EndomorphismField (𝓡 3) M // IsCompatibleStructure α J}} :
        chartEndomorphism J'.1 x₀ y₂ (chartEndomorphism J.1 x₀ y₂ (chartEndomorphism J.1 x₀ y₂ u)) =
          -chartEndomorphism J'.1 x₀ y₂ u :=
      chartEndomorphism_complex_complex hα J.2 J'.2.2.1 (hKt' k₂) u
    rw [sub_apply, sub_apply, h3, h3]
    abel
  · have h3 (i : Fin q) : chartCommutator J.1 (B i) x₀ y (chartEndomorphism J.1 x₀ y
        (chartEndomorphism J.1 x₀ y u)) = -chartCommutator J.1 (B i) x₀ y u :=
      chartCommutator_complex_complex hα J.2 (hB i) (hKt hf.mem) u
    simp only [sum_apply, smul_apply, h3, smul_neg, Finset.sum_neg_distrib]
  · have h3 := norm_add_le (chartEndomorphism J''.1 x₀ y₂ - chartEndomorphism J'.1 x₀ y₂ -
      ∑ i, ξ i • chartCommutator J.1 (B i) x₀ y₂) (∑ i, ξ i • chartCommutator J.1 (B i) x₀ y₂ -
        ∑ i, ξ i • chartCommutator J.1 (B i) x₀ y)
    rw [sub_add_sub_cancel] at h3
    linarith [hθ' _ k₂]
  · have h3 := mul_le_mul_of_nonneg_left ((hyn b₂).trans (mul_le_mul_of_nonneg_left
      ((norm_snd_le n₂).trans hn'') zero_le_two)) hN0.le
    linarith
  · exact hf.norm_chartEndomorphism_le.trans (mul_le_mul_of_nonneg_right hCN hg.le)

end Frame

end FarFloer.Taubes
