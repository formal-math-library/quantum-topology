/-
Spectral flows along segments of coefficients of twisted operators.
-/
import Canon.Lemmas.Gauge.TwistedSignature.Basic
import Canon.Lemmas.SpectralFlow.RegularFamily
import Canon.Lemmas.SpectralFlow.RegularHomotopy
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Spectral flows along segments of coefficients

The skew coefficient forms make a vector space. If the twisted operators of these forms have
regular realisations that depend on the form affinely and boundedly, every segment of
coefficients has a spectral flow, and the flows over two sides of a triangle add up to that over
the third.

## Main results

* `Gauge.RegularRealisation.exists_segmentFlow`: existence over a segment.
* `Gauge.RegularRealisation.segmentFlow_triangle`: additivity over a triangle.
-/

open scoped Manifold ContDiff
open scoped RealInnerProductSpace
open Filter Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

variable (I M W) in
/-- The smooth one-forms whose values are skew endomorphisms of `W`. -/
def skewCoefficients : Submodule ℝ ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) where
  carrier := {Φ | Manifold.IsSmoothForm I Φ ∧
    ∀ (x : M) (v : Fin 1 → TangentSpace I x) (p q : W), ⟪Φ x v p, q⟫ + ⟪p, Φ x v q⟫ = 0}
  add_mem' := fun h₁ h₂ => ⟨h₁.1.add h₂.1, fun x v p q => by
    simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply, _root_.add_apply,
      inner_add_left, inner_add_right]
    linarith [h₁.2 x v p q, h₂.2 x v p q]⟩
  zero_mem' := ⟨Manifold.isSmoothForm_zero, fun _ _ _ _ => by simp⟩
  smul_mem' := fun c _ h => ⟨h.1.const_smul c, fun x v p q => by
    simp only [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, _root_.smul_apply,
      real_inner_smul_left, real_inner_smul_right]
    rw [← mul_add, h.2 x v p q, mul_zero]⟩

variable [FiniteDimensional ℝ E]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Manifold.Orientation I M) (W)

/-- Regular operators on an inner product space with the eigenspaces of the twisted operators,
depending affinely and boundedly on the coefficient form. -/
structure RegularRealisation (S : Type*) [NormedAddCommGroup S] [InnerProductSpace ℝ S] where
  /-- The space as a space of pairs of forms. -/
  embed : S →ₗ[ℝ] ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] W) ×
    ((x : M) → TangentSpace I x [⋀^Fin 3]→L[ℝ] W)
  /-- The map to pairs of forms is injective. -/
  injective_embed : Function.Injective embed
  /-- The operator of a coefficient form. -/
  op : ((x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) → Module.End ℝ S
  /-- The operators have the eigenvectors of the twisted operators. -/
  eigenspace_eq : ∀ Φ ∈ skewCoefficients I M W, ∀ μ,
    SpectralFlow.eigenspace (twistedSignature Φ g o) μ =
      (SpectralFlow.eigenspace ((op Φ).toPMap ⊤) μ).map embed
  /-- The operators are regular. -/
  regularOperator : ∀ Φ ∈ skewCoefficients I M W, SpectralFlow.RegularOperator (op Φ)
  /-- The operators depend affinely on the form. -/
  op_add_smul : ∀ Φ ∈ skewCoefficients I M W, ∀ Ψ ∈ skewCoefficients I M W, ∀ c : ℝ,
    op (Φ + c • Ψ) = op Φ + c • (op Ψ - op 0)
  /-- The dependence is bounded. -/
  exists_bound : ∀ Φ ∈ skewCoefficients I M W, ∃ C, ∀ v, ‖op Φ v - op 0 v‖ ≤ C * ‖v‖

variable {W g o}

/-- The integer `n` is the spectral flow of the twisted operators along the segment from the
coefficient `Φ` to the coefficient `Ψ`. -/
def IsSegmentFlow (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (o : Manifold.Orientation I M)
    (Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)) (n : ℤ) : Prop :=
  SpectralFlow.IsSpectralFlow (fun t => twistedSignature (Φ + t • (Ψ - Φ)) g o) 0 1 n

namespace RegularRealisation

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  (R : RegularRealisation W g o S)

/-- The operators of a plane of coefficients depend continuously on the coordinates. -/
theorem eventually_norm_sub_le {X : Type*} [TopologicalSpace X]
    {Φ A B : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients I M W) (hA : A ∈ skewCoefficients I M W)
    (hB : B ∈ skewCoefficients I M W) {a b : X → ℝ} (ha : Continuous a) (hb : Continuous b)
    (s : Set X) (t : X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[s] t, ∀ v, ‖R.op (Φ + a r • A + b r • B) v - R.op (Φ + a t • A + b t • B) v‖ ≤
      ε * (‖v‖ + ‖R.op (Φ + a t • A + b t • B) v‖) := by
  have hop : ∀ r, R.op (Φ + a r • A + b r • B) =
      R.op Φ + a r • (R.op A - R.op 0) + b r • (R.op B - R.op 0) := fun r => by
    rw [R.op_add_smul _ (add_mem hΦ (Submodule.smul_mem _ _ hA)) _ hB,
      R.op_add_smul _ hΦ _ hA]
  obtain ⟨CA, hCA⟩ := R.exists_bound A hA
  obtain ⟨CB, hCB⟩ := R.exists_bound B hB
  have h0 : Tendsto (fun r => |a r - a t| * CA + |b r - b t| * CB) (𝓝[s] t) (𝓝 0) := by
    have h : Continuous fun r => |a r - a t| * CA + |b r - b t| * CB := by fun_prop
    simpa using (h.tendsto t).mono_left nhdsWithin_le_nhds
  filter_upwards [h0.eventually (eventually_lt_nhds hε)] with r hr v
  have he : R.op (Φ + a r • A + b r • B) v - R.op (Φ + a t • A + b t • B) v =
      (a r - a t) • (R.op A v - R.op 0 v) + (b r - b t) • (R.op B v - R.op 0 v) := by
    rw [hop, hop]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, sub_smul]
    abel
  calc _ ≤ |a r - a t| * (CA * ‖v‖) + |b r - b t| * (CB * ‖v‖) := by
        rw [he]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_eq_abs]
        · exact mul_le_mul_of_nonneg_left (hCA v) (abs_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hCB v) (abs_nonneg _)
    _ = (|a r - a t| * CA + |b r - b t| * CB) * ‖v‖ := by ring
    _ ≤ ε * (‖v‖ + _) := (mul_le_mul_of_nonneg_right hr.le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hε.le)

include R in
/-- A continuous path in a plane of coefficients has a spectral flow. -/
theorem exists_isSpectralFlow {Φ A B : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients I M W) (hA : A ∈ skewCoefficients I M W)
    (hB : B ∈ skewCoefficients I M W) {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    {α β : ℝ} (hαβ : α ≤ β) :
    ∃ n, SpectralFlow.IsSpectralFlow
      (fun t => twistedSignature (Φ + a t • A + b t • B) g o) α β n := by
  have hmem : ∀ t, Φ + a t • A + b t • B ∈ skewCoefficients I M W := fun t =>
    add_mem (add_mem hΦ (Submodule.smul_mem _ _ hA)) (Submodule.smul_mem _ _ hB)
  exact SpectralFlow.exists_isSpectralFlow_of_regularOperator
    (T := fun t => R.op (Φ + a t • A + b t • B)) hαβ R.embed R.injective_embed
    (fun t _ => R.eigenspace_eq _ (hmem t)) (fun t _ => R.regularOperator _ (hmem t))
    fun t _ _ hε => R.eventually_norm_sub_le hΦ hA hB ha hb _ t hε

include R in
/-- Every segment of coefficients has a spectral flow. -/
theorem exists_segmentFlow {Φ Ψ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients I M W) (hΨ : Ψ ∈ skewCoefficients I M W) :
    ∃ n, IsSegmentFlow g o Φ Ψ n := by
  obtain ⟨n, hn⟩ := R.exists_isSpectralFlow hΦ (sub_mem hΨ hΦ) (zero_mem _) continuous_id
    (continuous_const (y := 0)) zero_le_one
  exact ⟨n, hn.congr_family fun t _ => by simp⟩

/-- Paths of coefficients that agree on an interval have the same flows there. -/
theorem isSpectralFlow_congr
    {c c' : ℝ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)} {α β : ℝ} {n : ℤ}
    (h : ∀ t ∈ Set.Icc α β, c t = c' t)
    (hn : SpectralFlow.IsSpectralFlow (fun t => twistedSignature (c t) g o) α β n) :
    SpectralFlow.IsSpectralFlow (fun t => twistedSignature (c' t) g o) α β n :=
  hn.congr_family fun t ht => congrArg (fun Φ => twistedSignature Φ g o) (h t ht)

include R in
/-- **The triangle.** The flows over two sides of a triangle of coefficients add up to the flow
over the third. -/
theorem segmentFlow_triangle {Φ Ψ Θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W)}
    (hΦ : Φ ∈ skewCoefficients I M W) (hΨ : Ψ ∈ skewCoefficients I M W)
    (hΘ : Θ ∈ skewCoefficients I M W) {n m p : ℤ} (h₁ : IsSegmentFlow g o Φ Ψ n)
    (h₂ : IsSegmentFlow g o Ψ Θ m) (h : IsSegmentFlow g o Φ Θ p) : n + m = p := by
  have hA := sub_mem hΨ hΦ
  have hB := sub_mem hΘ hΦ
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ → ℝ,
      f = fun u t => (1 - u) * (min t 1 - max (t - 1) 0) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ → ℝ,
      k = fun u t => (1 - u) * max (t - 1) 0 + u * min t 1 := ⟨_, rfl⟩
  have hfc : Continuous fun q : ℝ × ℝ => f q.1 q.2 := by rw [hf]; fun_prop
  have hkc : Continuous fun q : ℝ × ℝ => k q.1 q.2 := by rw [hk]; fun_prop
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ → (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] (W →L[ℝ] W),
      ∀ u t, P u t = Φ + f u t • (Ψ - Φ) + k u t • (Θ - Φ) := ⟨_, fun u t => rfl⟩
  have hmem : ∀ u t, P u t ∈ skewCoefficients I M W := fun u t => by
    rw [hP]
    exact add_mem (add_mem hΦ (Submodule.smul_mem _ _ hA)) (Submodule.smul_mem _ _ hB)
  have hl : ∀ u, ∀ t ∈ Set.Icc (0 : ℝ) 1, P u t =
      Φ + ((1 - u) * t) • (Ψ - Φ) + (u * t) • (Θ - Φ) := fun u t ht => by
    simp [hP, hf, hk, min_eq_left ht.2, max_eq_right (sub_nonpos.mpr ht.2)]
  have hr : ∀ u, ∀ t ∈ Set.Icc (1 : ℝ) 2, P u t =
      Φ + ((1 - u) * (2 - t)) • (Ψ - Φ) + ((1 - u) * (t - 1) + u) • (Θ - Φ) := fun u t ht => by
    simp only [hP, hf, hk, min_eq_right ht.1, max_eq_left (sub_nonneg.mpr ht.1)]
    ring_nf
  -- the broken path
  have g₁ : SpectralFlow.IsSpectralFlow (fun t => twistedSignature (P 0 t) g o) 0 1 n :=
    isSpectralFlow_congr (fun t ht => by rw [hl 0 t ht]; simp) h₁
  have g₂ : SpectralFlow.IsSpectralFlow (fun t => twistedSignature (P 0 t) g o) (0 + 1) (1 + 1)
      m := by
    refine SpectralFlow.IsSpectralFlow.shift (D := fun t => twistedSignature (P 0 t) g o) 1 ?_
    refine isSpectralFlow_congr (c' := fun t => P 0 (t + 1)) (fun t ht => ?_) h₂
    rw [hr 0 (t + 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    module
  rw [zero_add] at g₂
  -- the padded segment
  have g₃ : SpectralFlow.IsSpectralFlow (fun t => twistedSignature (P 1 t) g o) 0 1 p :=
    isSpectralFlow_congr (fun t ht => by rw [hl 1 t ht]; simp) h
  obtain ⟨q, hq⟩ := R.exists_isSpectralFlow hΦ hA hB
    (hfc.comp (continuous_const.prodMk continuous_id) : Continuous fun t => f 1 t)
    (hkc.comp (continuous_const.prodMk continuous_id) : Continuous fun t => k 1 t)
    (by norm_num : (1 : ℝ) ≤ 1 + 1)
  have g₄ : SpectralFlow.IsSpectralFlow (fun t => twistedSignature (P 1 t) g o) 1 (1 + 1) q :=
    isSpectralFlow_congr (fun t _ => (hP 1 t).symm) hq
  have hq0 : q = 0 := (isSpectralFlow_congr (c' := fun _ => Θ) (fun t ht => by
    rw [hr 1 t ⟨ht.1, by linarith [ht.2]⟩]; simp) g₄).eq_zero_of_constant
  subst hq0
  have hends : ∀ u t, t = 0 ∨ t = 1 + 1 → P u t = P 0 t := fun u t ht => by
    rcases ht with rfl | rfl
    · rw [hl u 0 ⟨le_rfl, zero_le_one⟩, hl 0 0 ⟨le_rfl, zero_le_one⟩]; simp
    · rw [hr u _ ⟨by norm_num, by norm_num⟩, hr 0 _ ⟨by norm_num, by norm_num⟩]
      norm_num
  have hh := SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1)
    (g₁.append g₂).left_le R.embed R.injective_embed (T := fun u t => R.op (P u t))
    (D := fun u t => twistedSignature (P u t) g o)
    (fun u _ t _ => R.eigenspace_eq _ (hmem u t))
    (fun u _ t _ => R.regularOperator _ (hmem u t))
    (fun u _ t _ ε hε => by
      simp only [hP]
      exact R.eventually_norm_sub_le hΦ hA hB (a := fun q : ℝ × ℝ => f q.1 q.2)
        (b := fun q : ℝ × ℝ => k q.1 q.2) hfc hkc _ (u, t) hε)
    (fun u _ => ⟨by rw [hends u 0 (Or.inl rfl)], by rw [hends u (1 + 1) (Or.inr rfl)]⟩)
    (u := 1) (u' := 0) ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩ (g₃.append g₄)
  simpa using (g₁.append g₂).unique hh

end RegularRealisation

end Gauge

end
