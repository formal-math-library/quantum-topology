/-
Framings of equations over a cylinder and their signs do not depend on the weight.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovingClasses
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Paths
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.TimeProducts
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders
import Canon.Lemmas.FurtherProofs.SingularSigns.Corresponding
import Canon.Lemmas.FurtherProofs.SingularSigns.ExponentialWeights

/-!
# Framings for all weights

An equation over a cylinder acts on the sections which have an exponential weight.  As long as no
limit of the equation becomes singular, its kernel and its cokernel do not depend on the weight.  So
a border with compact support is a framing for all these weights if it is one for a single weight,
and its sign is the same.

## Main definitions

* `FurtherProofs.Orbifold.MetricBundle.sliceInner`: the inner product with a path of sections
  over the slice.

## Main results

* `FurtherProofs.Orbifold.isFraming_of_isFraming_weight`: framings.
* `FurtherProofs.InstantonKnot.OrientsMoving.hasSign_of_hasSign`: signs.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter Manifold MeasureTheory UniformSpace
open FloerAnalysis.Orientation (Realisation bordered isInvertible_bordered_iff)
open SingularInstanton (Border)
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (BorderFunction OrientsMoving)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Signs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {Q₀ : Set (X → ℝ)}
  {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X}

variable (F) in
/-- The inner product with a square integrable path of sections over the slice. -/
def MetricBundle.sliceInner (g : Lp (Completion (SmoothSection F)) 2 (volume : Measure ℝ)) :
    F.cylinder.jets →L[ℝ] ℝ :=
  innerSL ℝ g ∘L F.sliceEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L F.cylinder.jetValue

theorem MetricBundle.continuous_sliceInner : Continuous F.sliceInner := by
  unfold MetricBundle.sliceInner
  fun_prop

theorem MetricBundle.sliceInner_apply {g : Lp (Completion (SmoothSection F)) 2 (volume : Measure ℝ)}
    {η : ℝ → Completion (SmoothSection F)} (h : g =ᵐ[volume] η) (u : F.cylinder.jets) :
    F.sliceInner g u = ∫ t, ⟪η t, F.sliceEquiv (F.cylinder.jetValue u) t⟫ := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [h] with t ht
  rw [ht]
  rfl

/-- The extension of an operator by a border with compact support. -/
theorem AreWeightedPaths.isExtension {U₀ T₀ : Submodule ℝ X}
    {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 T.cylinder.volume)} {x : ℝ}
    (hR : AreWeightedPaths R p τ x) {b : Border X X} (hψ : ∀ j, b.ψ j ∈ T₀)
    {η : Fin b.n → ℝ → Completion (SmoothSection F)}
    (hη : ∀ k, ∀ u ∈ U₀, b.Q u k = ∫ t, ⟪η k t, p u t⟫) {ℓ : Fin b.n → F.cylinder.jets →L[ℝ] ℝ}
    (hℓ : ∀ k u, ℓ k u =
      ∫ t, ⟪Real.exp (-(x * t)) • η k t, F.sliceEquiv (F.cylinder.jetValue u) t⟫)
    (L : F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume) :
    R.IsExtension L b (bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M) := by
  refine FloerAnalysis.Orientation.Realisation.isExtension_bordered hψ (fun k u => ?_) L
  rw [hη k u u.2, hℓ, hR.jetValue_emb]
  refine integral_congr_ae ?_
  filter_upwards [hR.sliceEquiv_tgt ⟨u, hR.le u.2⟩] with t ht
  rw [ht, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-- **The sign of a framing does not depend on the weight.** -/
theorem _root_.FurtherProofs.InstantonKnot.OrientsMoving.hasSign_of_hasSign {𝒲 : Set ℝ}
    (h𝒲 : 𝒲.OrdConnected) {L : 𝒲 → F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    {𝒟 : 𝒲 → Set (F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume)}
    {σ : 𝒲 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)} (hσ : OrientsMoving L 𝒟 σ)
    (hL : ∀ ε, L ε ∈ 𝒟 ε) {U' T' : ℝ → Submodule ℝ X}
    {R : ∀ ε, Realisation (U' ε) (T' ε) Q₀ F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    (hR : ∀ ε ∈ 𝒲, AreWeightedPaths (R ε) p τ ε) {D : ℝ → X → X}
    (hD : ∀ ε : 𝒲, (R ε).Realises (D ε) (L ε)) {b : Border X X}
    (hb : IsCompactBorder (⋃ ε ∈ 𝒲, U' ε) (⋂ ε ∈ 𝒲, T' ε) Q₀ p b)
    (hf : ∀ ε ∈ 𝒲, b.IsFraming (D ε) (U' ε) (T' ε) Q₀) {ε ε' : 𝒲} {s : ℤ}
    (h : (R ε).HasSign (L ε) (σ ε) b s) : (R ε').HasSign (L ε') (σ ε') b s := by
  have := isPreconnected_iff_preconnectedSpace.1 h𝒲.isPreconnected
  have hψ (x : 𝒲) (j : Fin b.m) : b.ψ j ∈ T' x := mem_iInter₂.1 (hb.vector_mem j) x x.2
  choose η hη hηc hηb using hb.form
  have hc (x : 𝒲) (k : Fin b.n) : MemLp (fun t => Real.exp (-(x * t)) • η k t) 2 volume :=
    memLp_exp_smul (continuous_const.mul continuous_id).neg (hη k) (hηc k)
  let S (x : 𝒲) := bordered (L x) (fun j => (R x).tgt ⟨b.ψ j, hψ x j⟩)
    (fun k => F.sliceInner (hc x k).toLp) b.M
  have h1 (x : 𝒲) : (R x).IsExtension (L x) b (S x) := (hR x x.2).isExtension (hψ x)
    (fun k u hu => hηb k u (mem_biUnion x.2 hu))
    (fun k u => MetricBundle.sliceInner_apply (hc x k).coeFn_toLp u) (L x)
  have h2 (x : 𝒲) : (S x).IsInvertible :=
    (h1 x).isInvertible (hD x) ((hσ.isOperatorClass x).isFredholm (hL x)) (hf x x.2)
  have h3 : Continuous S := by
    refine hσ.continuous.bordered (continuous_pi fun j => ?_) (continuous_pi fun k => ?_) b.M
    · obtain ⟨r, hr⟩ := hb.vector j
      have h4 := continuous_of_exp_smul continuous_subtype_val hr
        fun x : 𝒲 => (hR x x.2).sliceEquiv_tgt ⟨b.ψ j, hψ x j⟩
      exact (F.sliceEquiv.symm.continuous.comp h4).congr fun x => F.sliceEquiv.symm_apply_apply _
    · obtain ⟨r, hr⟩ := (hηc k).isCompact.isBounded.exists_norm_le
      refine F.continuous_sliceInner.comp (continuous_of_exp_smul (w := fun x : 𝒲 => -(x : ℝ))
        continuous_subtype_val.neg (τ := fun t => t) (r := r) (q := η k)
        (.of_forall fun t ht => ?_) fun x => ?_)
      · exact image_eq_zero_of_notMem_tsupport fun h => ht.not_ge (hr t h)
      · simpa only [neg_mul] using (hc x k).coeFn_toLp
  have h4 : ∀ {S' : F.cylinder.jets × (Fin b.m → ℝ) →L[ℝ] Lp V 2 T.cylinder.volume × (Fin b.n → ℝ)},
      (R ε).IsExtension (L ε) b S' → S' = S ε := fun {S'} h => by
    refine ContinuousLinearMap.ext fun ⟨x, a⟩ => ?_
    obtain ⟨u, rfl⟩ := (hR ε ε.2).surjective_emb x
    exact Prod.ext ((h.fst_eq _ a).trans ((h1 ε).fst_eq _ a).symm)
      ((h.snd_eq u a).trans ((h1 ε).snd_eq u a).symm)
  obtain ⟨S', hS', -, rfl⟩ := h
  rw [h4 hS', hσ.eq_of_continuous h3 (fun x => (h1 x).corner_eq ▸ hL x) h2 ε ε']
  exact ⟨S ε', h1 ε', h2 ε', rfl⟩

end Signs

section Framing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V →L[ℝ] V} {X : Type*} [AddCommGroup X]
  [Module ℝ X] {Q₀ : Set (X → ℝ)}
  {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X}

/-- The extensions of two operators by borders which correspond to each other by the product with
the function `θ` of the time. -/
theorem isInvertible_iff_of_weight (hγ : γ 0 = .id ℝ V) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {C : ℝ}
    (hC : ∀ t, |θ t| ≤ C ∧ |deriv θ t| ≤ C) (h0 : ∀ t, θ t ≠ 0)
    {b b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t, θ t • b' t = θ t • b t - deriv θ t • .id ℝ _)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, IsFredholm (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
      (AffineMap.lineMap b b' r))) {k l : ℕ} {v v' : Fin k → Lp V 2 Ψ.frame.cylinder.volume}
    (hv : ∀ j, F.sliceEquiv (v' j) =ᵐ[volume] fun t => θ t • F.sliceEquiv (v j) t)
    {η η' : Fin l → ℝ → Completion (SmoothSection F)} (hη : ∀ i t, θ t • η' i t = η i t)
    {ℓ ℓ' : Fin l → F.cylinder.jets →L[ℝ] ℝ}
    (hℓ : ∀ i u, ℓ i u = ∫ t, ⟪η i t, F.sliceEquiv (F.cylinder.jetValue u) t⟫)
    (hℓ' : ∀ i u, ℓ' i u = ∫ t, ⟪η' i t, F.sliceEquiv (F.cylinder.jetValue u) t⟫)
    (A : Matrix (Fin l) (Fin k) ℝ) :
    (bordered (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b) v ℓ A).IsInvertible ↔
      (bordered (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b') v' ℓ' A).IsInvertible := by
  have hθ' := isBoundedCutoff_fst Ψ.frame hθ hC
  have h1 := isInvertible_bordered_iff
    (L := fun r => F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (AffineMap.lineMap b b' r))
    ((continuous_lineOperator F γ).comp AffineMap.lineMap_continuous) hF
    (f := F.cylinder.jetSmul hθ') (g := lpSmul V hθ') ?_ (denseRange_lpSmul hθ' fun p => h0 p.1) ?_
    (e := v) (e' := v') ?_ (ℓ := ℓ) (ℓ' := ℓ') ?_ A
  · rwa [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] at h1
  · exact MetricBundle.injective_jetSmul hθ' fun p => h0 p.1
  · intro u
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
    exact lineOperator_jetSmul hγ hθ hC hb u
  · refine fun j => F.sliceEquiv.injective (Lp.ext ((hv j).trans ?_))
    exact (coeFn_sliceEquiv_smul hθ (fun t => (hC t).1) (coeFn_lpSmul hθ' (v j))).symm
  · intro i u
    rw [hℓ, hℓ']
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sliceEquiv_smul (F := F) hθ (fun t => (hC t).1)
      (F.cylinder.coeFn_jetValue_jetSmul hθ' u)] with t ht
    rw [ht, real_inner_smul_right, ← real_inner_smul_left, hη]

/-- A border is a framing for the weight `exp (x t)` exactly if its extension for the smaller weight
`exp (φ t)` is invertible. -/
theorem isFraming_iff_isInvertible (hγ : γ 0 = .id ℝ V) {x : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφx : ∀ t, φ t ≤ x * t) {C : ℝ} (hC : ∀ t, |deriv φ t| ≤ C)
    {c b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t, c t - b' t = (deriv φ t - x) • .id ℝ _)
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, IsFredholm (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
      (AffineMap.lineMap c b' r)))
    {U₀ T₀ : Submodule ℝ X}
    {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
    (hR : AreWeightedPaths R p τ x) {D : X → X}
    (hD : R.Realises D (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) c))
    {b : Border X X} (hψ : ∀ j, b.ψ j ∈ T₀) (hQ : ∀ k, (fun u => b.Q u k) ∈ Q₀)
    {η : Fin b.n → ℝ → Completion (SmoothSection F)} (hη : ∀ k, Continuous (η k))
    (hc : ∀ k, HasCompactSupport (η k)) (hbη : ∀ k, ∀ u ∈ U₀, b.Q u k = ∫ t, ⟪η k t, p u t⟫)
    {v : Fin b.m → Lp V 2 Ψ.frame.cylinder.volume}
    (hv : ∀ j, F.sliceEquiv (v j) =ᵐ[volume] fun t => Real.exp (φ t) • p (b.ψ j) t)
    {ℓ : Fin b.n → F.cylinder.jets →L[ℝ] ℝ}
    (hℓ : ∀ k u, ℓ k u = ∫ t, ⟪Real.exp (-φ t) • η k t, F.sliceEquiv (F.cylinder.jetValue u) t⟫) :
    b.IsFraming D U₀ T₀ Q₀ ↔
      (bordered (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b') v ℓ b.M).IsInvertible := by
  obtain ⟨hθ, hθ', K, hK⟩ := contDiff_exp_sub hφ hC hφx
  have hcx (k : Fin b.n) : MemLp (fun t => Real.exp (-(x * t)) • η k t) 2 volume :=
    memLp_exp_smul (continuous_const.mul continuous_id).neg (hη k) (hc k)
  have hℓ₀ (k : Fin b.n) := MetricBundle.sliceInner_apply (F := F) (hcx k).coeFn_toLp
  have h1 := hR.isExtension hψ hbη hℓ₀ (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) c)
  have h2 := hF 0 ⟨le_rfl, zero_le_one⟩
  rw [AffineMap.lineMap_apply_zero] at h2
  have h3 (t : ℝ) : Real.exp (φ t - x * t) • b' t = Real.exp (φ t - x * t) • c t -
      deriv (fun t => Real.exp (φ t - x * t)) t • .id ℝ (Completion (SmoothSection F)) := by
    rw [hθ', mul_comm (deriv φ t - x), mul_smul, ← hb, ← smul_sub, sub_sub_cancel]
  have h4 (j : Fin b.m) : F.sliceEquiv (v j) =ᵐ[volume] fun t =>
      Real.exp (φ t - x * t) • F.sliceEquiv (R.tgt ⟨b.ψ j, hψ j⟩) t := by
    filter_upwards [hv j, hR.sliceEquiv_tgt ⟨b.ψ j, hψ j⟩] with t e1 e2
    rw [e1, e2, smul_smul, ← Real.exp_add, sub_add_cancel]
  have h5 (k : Fin b.n) (t : ℝ) : Real.exp (φ t - x * t) • Real.exp (-φ t) • η k t =
      Real.exp (-(x * t)) • η k t := by
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  have h6 := isInvertible_iff_of_weight hγ hθ hK (fun t => (Real.exp_pos _).ne') h3 hF h4 h5 hℓ₀ hℓ
    b.M
  exact ⟨fun h => h6.1 (h1.isInvertible hD h2 h), fun h => h1.isFraming (h6.2 h) hD hQ⟩

/-- Operators between those for the weights `exp (x t)` and `exp (φ t)`, where `d` is the derivative
of `φ`, are Fredholm operators. -/
theorem isFredholm_lineMap [I.Boundaryless]
    {c b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {c₀ c₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁)) {d : ℝ → ℝ} {y₀ y₁ : ℝ}
    (hd₀ : Tendsto d atBot (𝓝 y₀)) (hd₁ : Tendsto d atTop (𝓝 y₁))
    (hb' : ∀ t, b' t = c t - d t • .id ℝ _) {x r : ℝ}
    (i₀ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
      (.const ℝ (c₀ - AffineMap.lineMap x y₀ r • .id ℝ _))).IsInvertible)
    (i₁ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
      (.const ℝ (c₁ - AffineMap.lineMap x y₁ r • .id ℝ _))).IsInvertible) :
    IsFredholm (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
      (AffineMap.lineMap (c - .const ℝ (x • .id ℝ _)) b' r)) := by
  have h1 (t : ℝ) : AffineMap.lineMap (c - .const ℝ (x • .id ℝ _)) b' r t =
      c t - AffineMap.lineMap x (d t) r • .id ℝ (Completion (SmoothSection F)) := by
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
    change (1 - r) • (c t - x • .id ℝ _) + r • b' t = _
    rw [hb']
    module
  refine isFredholm_lineOperator ?_ ?_ i₀ i₁
  · refine Tendsto.congr (fun t => (h1 t).symm) ?_
    exact h₀.sub ((tendsto_const_nhds.lineMap hd₀ tendsto_const_nhds).smul_const _)
  · refine Tendsto.congr (fun t => (h1 t).symm) ?_
    exact h₁.sub ((tendsto_const_nhds.lineMap hd₁ tendsto_const_nhds).smul_const _)

variable [I.Boundaryless] {𝒲 : Set ℝ} (h𝒲 : 𝒲.OrdConnected) (hγ : γ 0 = .id ℝ V)
  {c : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {c₀ c₁ : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  (h₀ : Tendsto c atBot (𝓝 c₀)) (h₁ : Tendsto c atTop (𝓝 c₁))
  (i₀ : ∀ ε ∈ 𝒲, (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
    (.const ℝ (c₀ - ε • .id ℝ _))).IsInvertible)
  (i₁ : ∀ ε ∈ 𝒲, (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
    (.const ℝ (c₁ - ε • .id ℝ _))).IsInvertible)
  {U' T' : ℝ → Submodule ℝ X}
  {R : ∀ ε, Realisation (U' ε) (T' ε) Q₀ F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  (hR : ∀ ε ∈ 𝒲, AreWeightedPaths (R ε) p τ ε) {D : ℝ → X → X}
  (hD : ∀ ε ∈ 𝒲, (R ε).Realises (D ε) (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V)
    (c - .const ℝ (ε • .id ℝ _)))) {b : Border X X}
  (hb : IsCompactBorder (⋃ ε ∈ 𝒲, U' ε) (⋂ ε ∈ 𝒲, T' ε) Q₀ p b) {ε ε' : ℝ} (hε : ε ∈ 𝒲)
  (hε' : ε' ∈ 𝒲)
include h𝒲 hγ h₀ h₁ i₀ i₁ hR hD hb hε hε'

/-- Framings for two weights. -/
private theorem isFraming_iff_of_le (hle : ε ≤ ε') :
    b.IsFraming (D ε) (U' ε) (T' ε) Q₀ ↔ b.IsFraming (D ε') (U' ε') (T' ε') Q₀ := by
  obtain ⟨φ, _, hφ, a₀, a₁, hφle⟩ := exists_weight hle
  obtain ⟨⟨C, hC⟩, hφ₀, hφ₁⟩ := deriv_of_affine hφ a₀ a₁
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F),
      ∀ t, b' t = c t - deriv φ t • .id ℝ _ :=
    ⟨c - .ofNormedAddCommGroup (fun t => deriv φ t • ContinuousLinearMap.id ℝ _)
      ((hφ.continuous_deriv (by simp)).smul (continuous_const
        (y := ContinuousLinearMap.id ℝ (Completion (SmoothSection F))))) C
      fun t => (norm_smul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        ContinuousLinearMap.norm_id_le).trans (hC t)), fun t => rfl⟩
  have hψ (x : ℝ) (hx : x ∈ 𝒲) (j : Fin b.m) : b.ψ j ∈ T' x :=
    mem_iInter₂.1 (hb.vector_mem j) x hx
  choose η hη hηc hηb using hb.form
  have hc (k : Fin b.n) : MemLp (fun t => Real.exp (-φ t) • η k t) 2 volume :=
    memLp_exp_smul hφ.continuous.neg (hη k) (hηc k)
  have hv (j : Fin b.m) : ∃ v, F.sliceEquiv v =ᵐ[volume] fun t => Real.exp (φ t) • p (b.ψ j) t := by
    obtain ⟨hθ, -, K, hK⟩ := contDiff_exp_sub hφ hC fun t => (hφle t).1
    have h1 := isBoundedCutoff_fst Ψ.frame hθ hK
    refine ⟨lpSmul V h1 ((R ε).tgt ⟨b.ψ j, hψ ε hε j⟩), ?_⟩
    filter_upwards [coeFn_sliceEquiv_smul (F := F) hθ (fun t => (hK t).1)
      (coeFn_lpSmul h1 ((R ε).tgt ⟨b.ψ j, hψ ε hε j⟩)), (hR ε hε).sliceEquiv_tgt _] with t e1 e2
    rw [e1, e2, smul_smul, ← Real.exp_add, sub_add_cancel]
  choose v hv using hv
  have key (x : ℝ) (hx : x ∈ 𝒲) (hφx : ∀ t, φ t ≤ x * t) : b.IsFraming (D x) (U' x) (T' x) Q₀ ↔
      (bordered (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) b') v
        (fun k => F.sliceInner (hc k).toLp) b.M).IsInvertible := by
    refine isFraming_iff_isInvertible hγ hφ hφx hC (fun t => ?_)
      (fun r hr => isFredholm_lineMap h₀ h₁ hφ₀ hφ₁ hb' (i₀ _ (h𝒲.convex.lineMap_mem hx hε' hr))
        (i₁ _ (h𝒲.convex.lineMap_mem hx hε hr))) (hR x hx) (hD x hx) (hψ x hx) hb.form_mem hη hηc
      (fun k u hu => hηb k u (mem_biUnion hx hu)) hv
      fun k => MetricBundle.sliceInner_apply (hc k).coeFn_toLp
    rw [hb', BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.const_apply,
      sub_smul, sub_sub_sub_cancel_left]
  exact (key ε hε fun t => (hφle t).1).trans (key ε' hε' fun t => (hφle t).2).symm

/-- **Framings do not depend on the weight** as long as the limits of the operator are regular. -/
theorem isFraming_of_isFraming_weight (h : b.IsFraming (D ε) (U' ε) (T' ε) Q₀) :
    b.IsFraming (D ε') (U' ε') (T' ε') Q₀ := by
  rcases le_total ε ε' with hle | hle
  · exact (isFraming_iff_of_le h𝒲 hγ h₀ h₁ i₀ i₁ hR hD hb hε hε' hle).1 h
  · exact (isFraming_iff_of_le h𝒲 hγ h₀ h₁ i₀ i₁ hR hD hb hε' hε hle).2 h

end Framing

end FurtherProofs.Orbifold
