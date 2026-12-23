/-
Framings over a bordism do not depend on the weight, and neither do their signs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.GivenLimits
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.BoundedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.DiracOver
import Canon.Lemmas.FurtherProofs.SingularSigns.Borders
import Canon.Lemmas.FurtherProofs.SingularSigns.Corresponding
import Canon.Lemmas.FurtherProofs.SingularSigns.ExponentialWeights

/-!
# Framings over a bordism for all weights

An elliptic operator over a four-orbifold with one incoming and one outgoing end acts on the forms
which have an exponential weight.  As long as no limit at an end becomes singular, its kernel and
its cokernel do not depend on the weight.  So a border of forms which are bounded in time is a
framing for all these weights if it is one for a single weight, and its sign is the same.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.isFraming_of_isFraming`: framings.
* `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.hasSign_of_hasSign`,
  `FurtherProofs.Orbifold.QuaternionBundle.Cobordism.eventually_hasSign`: signs.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory
open ContinuousLinearMap (IsFredholm)
open FloerAnalysis.Orientation (Realisation bordered isInvertible_bordered_iff)
open SingularInstanton (Border)
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm OrientsMoving imaginarySymbol)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M]

section Weight

variable {n : ℕ} {T : MetricFrame I M n} {τ : M → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- Functions of an exponent are exponents. -/
private theorem isExponent_comp (hτ : T.IsExponent τ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {C : ℝ}
    (hC : ∀ t, |deriv φ t| ≤ C) : T.IsExponent fun x => φ (τ x) := by
  obtain ⟨B, hB⟩ := hτ.exists_bound
  refine ⟨hφ.comp_contMDiff hτ.contMDiff, C * B, fun x i => ?_⟩
  rw [T.frameDeriv_fun_comp hτ.contMDiff (hφ.differentiable (by simp) _), abs_mul]
  exact mul_le_mul (hC _) (hB x i) (abs_nonneg _) ((abs_nonneg _).trans (hC 0))

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- Bounded functions of an exponent are cut-offs. -/
private theorem isBoundedCutoff_comp (hτ : T.IsExponent τ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {K : ℝ}
    (hK : ∀ t, |θ t| ≤ K ∧ |deriv θ t| ≤ K) : T.IsBoundedCutoff fun x => θ (τ x) := by
  obtain ⟨h1, B, hB⟩ := isExponent_comp hτ hθ fun t => (hK t).2
  exact ⟨h1, max K B, fun x => ⟨(hK _).1.trans (le_max_left _ _),
    fun i => (hB x i).trans (le_max_right _ _)⟩⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (γ : Fin n → V →L[ℝ] W)

omit [I.Boundaryless] in
/-- The symbol of the differential of a function of `τ`. -/
private theorem coeFn_weightTerm_comp (hτ : IsSmoothFunction I τ) {φ : ℝ → ℝ}
    (hφ : Differentiable ℝ φ) (h : T.IsExponent fun x => φ (τ x)) (f : Lp V 2 T.volume) :
    T.weightTerm γ h f =ᵐ[T.volume]
      fun x => deriv φ (τ x) • ∑ i, T.frameDeriv i τ x • γ i (f x) := by
  filter_upwards [T.coeFn_weightTerm γ h f] with x hx
  rw [hx, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [T.frameDeriv_fun_comp hτ (hφ _), mul_smul]

end Weight

namespace QuaternionBundle

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {τ : M → ℝ} {φ ψ : ℝ → ℝ}
  {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}

omit [I.Boundaryless] in
/-- **Products with functions of `τ`** change the weight. -/
private theorem withWeight_jetSmul (hL : F.IsDiracOver τ L) (hτ : IsSmoothFunction I τ)
    (dφ : Differentiable ℝ φ) (dψ : Differentiable ℝ ψ) (hφ : T.IsExponent fun x => φ (τ x))
    (hψ : T.IsExponent fun x => ψ (τ x)) {θ : ℝ → ℝ} (dθ : Differentiable ℝ θ)
    (hθ : T.IsBoundedCutoff fun x => θ (τ x))
    (h : ∀ t, deriv θ t = (deriv ψ t - deriv φ t) * θ t) (K : F.imaginaryForms.jets) :
    F.withWeight hψ L (F.imaginaryForms.jetSmul hθ K) =
      lpSmul (ImaginaryForm 4) hθ (F.withWeight hφ L K) := by
  obtain ⟨B, hB, rfl⟩ := hL
  set v := F.imaginaryForms.jetValue K
  simp only [withWeight, sub_apply, ContinuousLinearMap.comp_apply]
  rw [MetricBundle.diracOperator_jetSmul hθ K (hB hθ _), MetricBundle.jetValue_jetSmul, map_sub,
    add_sub_assoc, sub_eq_add_neg (lpSmul _ hθ _)]
  congr 1
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (T.lpSymbol imaginarySymbol hθ v)
      (T.weightTerm imaginarySymbol hψ (lpSmul (ImaginaryForm 4) hθ v)),
    T.coeFn_lpSymbol (γ := imaginarySymbol) hθ v,
    coeFn_weightTerm_comp imaginarySymbol hτ dψ hψ (lpSmul (ImaginaryForm 4) hθ v),
    coeFn_lpSmul hθ v,
    Lp.coeFn_neg (lpSmul (ImaginaryForm 4) hθ (T.weightTerm imaginarySymbol hφ v)),
    coeFn_lpSmul hθ (T.weightTerm imaginarySymbol hφ v),
    coeFn_weightTerm_comp imaginarySymbol hτ dφ hφ v] with x e1 e2 e3 e4 e5 e6 e7
  rw [e1, Pi.sub_apply, e2, e3, e5, Pi.neg_apply, e6, e7, e4]
  simp only [T.frameDeriv_fun_comp hτ (dθ _), h, map_smul, mul_smul, smul_comm _ (θ (τ x)),
    ← Finset.smul_sum]
  module

omit [I.Boundaryless] in
/-- Operators between two operators with a weight. -/
private theorem lineMap_withWeight (hτ : IsSmoothFunction I τ) (dφ : Differentiable ℝ φ)
    (dψ : Differentiable ℝ ψ) (hφ : T.IsExponent fun x => φ (τ x))
    (hψ : T.IsExponent fun x => ψ (τ x)) {r : ℝ}
    (h : T.IsExponent fun x => AffineMap.lineMap (φ (τ x)) (ψ (τ x)) r) :
    AffineMap.lineMap (F.withWeight hφ L) (F.withWeight hψ L) r = F.withWeight h L := by
  have h1 (t : ℝ) : HasDerivAt (fun t => AffineMap.lineMap (φ t) (ψ t) r)
      ((1 - r) * deriv φ t + r * deriv ψ t) t := by
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    exact ((dφ t).hasDerivAt.const_mul _).fun_add ((dψ t).hasDerivAt.const_mul _)
  have h2 : T.weightTerm imaginarySymbol h = (1 - r) • T.weightTerm imaginarySymbol hφ +
      r • T.weightTerm imaginarySymbol hψ := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_weightTerm_comp imaginarySymbol hτ (fun t => (h1 t).differentiableAt) h f,
      coeFn_weightTerm_comp imaginarySymbol hτ dφ hφ f,
      coeFn_weightTerm_comp imaginarySymbol hτ dψ hψ f,
      Lp.coeFn_add ((1 - r) • T.weightTerm imaginarySymbol hφ f)
        (r • T.weightTerm imaginarySymbol hψ f),
      Lp.coeFn_smul (1 - r) (T.weightTerm imaginarySymbol hφ f),
      Lp.coeFn_smul r (T.weightTerm imaginarySymbol hψ f)] with x e1 e2 e3 e4 e5 e6
    refine (e1.trans ?_).trans e4.symm
    rw [Pi.add_apply, e5, e6, Pi.smul_apply, Pi.smul_apply, e2, e3, (h1 _).deriv]
    module
  rw [AffineMap.lineMap_apply_module, withWeight, withWeight, withWeight, h2]
  ext K : 1
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply]
  module

variable (F) in
/-- The inner product with a square integrable form. -/
private def jetInner (g : Lp (ImaginaryForm 4) 2 T.volume) : F.imaginaryForms.jets →L[ℝ] ℝ :=
  innerSL ℝ g ∘L F.imaginaryForms.jetValue

omit [I.Boundaryless] in
private theorem jetInner_apply {g : Lp (ImaginaryForm 4) 2 T.volume} {η : M → ImaginaryForm 4}
    (h : g =ᵐ[T.volume] η) (u : F.imaginaryForms.jets) :
    F.jetInner g u = ∫ x, ⟪η x, F.imaginaryForms.jetValue u x⟫ ∂T.volume := by
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  filter_upwards [h] with x hx
  exact congrArg (⟪·, _⟫) hx

omit [I.Boundaryless] in
/-- The operator with a weight depends continuously on the weight. -/
theorem continuous_withWeight (hτ : T.IsExponent τ) :
    Continuous fun ε => F.withWeight (hτ.const_mul ε) L := by
  have h1 (ε : ℝ) : T.weightTerm imaginarySymbol (hτ.const_mul ε) =
      ε • T.weightTerm imaginarySymbol hτ := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [T.coeFn_weightTerm imaginarySymbol (hτ.const_mul ε) f,
      T.coeFn_weightTerm imaginarySymbol hτ f,
      Lp.coeFn_smul ε (T.weightTerm imaginarySymbol hτ f)] with x e1 e2 e3
    refine (e1.trans ?_).trans e3.symm
    rw [Pi.smul_apply, e2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [hτ.frameDeriv_const_mul, mul_smul]
  simp only [withWeight, h1]
  fun_prop

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U' T' : ℝ → Submodule ℝ X} {Q₀ : Set (X → ℝ)}

namespace Cobordism

variable [T2Space M] {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {c : Fin 1 ⊕ Fin 1 → ℝ}
  (hτ : Ends.IsClock W τ c) {β₁ : N₁.ZeroTerm} {β₀ : N₀.ZeroTerm} (hL : L ∈ W.operators β₁ β₀)

include hL

/-- Operators between those for the weights `exp (x t)` and `exp (φ t)` are Fredholm operators. -/
private theorem isFredholm_lineMap (hφ : ContDiff ℝ ∞ φ) {C : ℝ} (hC : ∀ t, |deriv φ t| ≤ C)
    {y₁ y₀ s x r : ℝ} (h₁ : ∀ t ≤ 0, φ t = y₁ * t + s) (h₀ : ∀ t, 1 ≤ t → φ t = y₀ * t + s)
    (i₁ : (N₁.line (.const ℝ (β₁ - AffineMap.lineMap x y₁ r • .id ℝ _))).IsInvertible)
    (i₀ : (N₀.line (.const ℝ (β₀ - AffineMap.lineMap x y₀ r • .id ℝ _))).IsInvertible) :
    IsFredholm (AffineMap.lineMap (F.withWeight (hτ.isExponent.const_mul x) L)
      (F.withWeight (isExponent_comp hτ.isExponent hφ hC) L) r) := by
  have h : T.IsExponent fun y => AffineMap.lineMap (x * τ y) (φ (τ y)) r := by
    have h1 := (hτ.isExponent.const_mul x).sub (((hτ.isExponent.const_mul x).sub
      (isExponent_comp hτ.isExponent hφ hC)).const_mul r)
    refine (congrArg T.IsExponent (funext fun y => ?_)).mp h1
    rw [AffineMap.lineMap_apply_module, smul_eq_mul, smul_eq_mul]
    ring
  rw [lineMap_withWeight hτ.contMDiff (φ := fun t => x * t) (by fun_prop)
    (hφ.differentiable (by simp)) (hτ.isExponent.const_mul x) _ h]
  let y : Fin 1 ⊕ Fin 1 → ℝ
    | .inl _ => AffineMap.lineMap x y₁ r
    | .inr _ => AffineMap.lineMap x y₀ r
  have h2 := Ends.withWeight_mem hL h (a := y) (c := fun k => y k * c k + r * s)
    (R := |c (.inl 0)| + |c (.inr 0)| + 1) fun k p hp => by
      have h3 := hτ.apply_map k p (lt_trans (by positivity) hp)
      rcases k with k | k
      · obtain rfl := Subsingleton.elim k 0
        rw [Sum.elim_inl] at hp
        rw [h3, h₁ _ (by linarith [le_abs_self (c (.inl 0)), abs_nonneg (c (.inr 0))])]
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul, y]
        ring
      · obtain rfl := Subsingleton.elim k 0
        rw [Sum.elim_inr] at hp
        rw [h3, h₀ _ (by linarith [neg_le_abs (c (.inr 0)), abs_nonneg (c (.inl 0))])]
        simp only [AffineMap.lineMap_apply_module, smul_eq_mul, y]
        ring
  refine (Ends.isOperatorClass_operators W fun k => ?_).isFredholm h2
  rcases k with k | k
  · exact i₁
  · exact i₀

variable {R : ∀ ε, Realisation (U' ε) (T' ε) Q₀ F.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 T.volume)} {𝒲 : Set ℝ} (h𝒲 : 𝒲.OrdConnected)
include h𝒲

section Framing

variable (hL' : F.IsDiracOver τ L)
  (hi : ∀ ε ∈ 𝒲, (N₁.line (.const ℝ (β₁ - ε • .id ℝ _))).IsInvertible ∧
    (N₀.line (.const ℝ (β₀ - ε • .id ℝ _))).IsInvertible) {D : ℝ → X → X}
  (hD : ∀ ε ∈ 𝒲, (R ε).Realises (D ε) (F.withWeight (hτ.isExponent.const_mul ε) L))
  {b : Border X X} (hb : F.IsBoundedBorder τ R b) {ε ε' : ℝ} (hε : ε ∈ 𝒲) (hε' : ε' ∈ 𝒲)
include hL' hi hD hb hε hε'

/-- Framings for two weights. -/
private theorem isFraming_iff_of_le (hle : ε ≤ ε') :
    b.IsFraming (D ε) (U' ε) (T' ε) Q₀ ↔ b.IsFraming (D ε') (U' ε') (T' ε') Q₀ := by
  obtain ⟨φ, s, hφ, h₁, h₀, hφle⟩ := exists_weight hle
  obtain ⟨⟨C, hC⟩, -⟩ := deriv_of_affine hφ h₁ h₀
  have mτ : AEStronglyMeasurable τ T.volume := hτ.contMDiff.continuous.aestronglyMeasurable
  choose g r hg hgR using hb.vector
  choose η t hη hηR using hb.form
  have mg (j : Fin b.m) := memLp_exp_comp_smul hφ.continuous mτ (Lp.memLp (g j)) (hg j)
  have mη {f : ℝ → ℝ} (hf : Continuous f) (k : Fin b.n) :=
    memLp_exp_comp_smul (f := fun t => -f t) hf.neg mτ (Lp.memLp (η k)) (hη k)
  have hℓ {f : ℝ → ℝ} (hf : Continuous f) (k : Fin b.n) :=
    jetInner_apply (F := F) (mη hf k).coeFn_toLp
  have key (x : ℝ) (hx : x ∈ 𝒲) (hφx : ∀ t, φ t ≤ x * t) : b.IsFraming (D x) (U' x) (T' x) Q₀ ↔
      (bordered (F.withWeight (isExponent_comp hτ.isExponent hφ hC) L) (fun j => (mg j).toLp)
        (fun k => F.jetInner (mη hφ.continuous k).toLp) b.M).IsInvertible := by
    obtain ⟨hθ, hθ', K, hK⟩ := contDiff_exp_sub hφ hC hφx
    have cθ := isBoundedCutoff_comp hτ.isExponent hθ hK
    have cx : Continuous fun t : ℝ => x * t := by fun_prop
    have h1 := Realisation.isExtension_bordered (hb.vector_mem x)
      (fun k u => (hηR k x u).trans (hℓ cx k _).symm)
      (F.withWeight (hτ.isExponent.const_mul x) L)
    have hF (q : ℝ) (hq : q ∈ Icc (0 : ℝ) 1) := isFredholm_lineMap hτ hL hφ hC h₁ h₀
      (hi _ (h𝒲.convex.lineMap_mem hx hε' hq)).1 (hi _ (h𝒲.convex.lineMap_mem hx hε hq)).2
    have h2 := isInvertible_bordered_iff AffineMap.lineMap_continuous hF
      (MetricBundle.injective_jetSmul cθ fun y => (Real.exp_pos _).ne')
      (denseRange_lpSmul cθ fun y => (Real.exp_pos _).ne') (fun u => ?_)
      (e := fun j => (R x).tgt ⟨b.ψ j, hb.vector_mem x j⟩) (e' := fun j => (mg j).toLp)
      (fun j => ?_) (ℓ := fun k => F.jetInner (mη cx k).toLp)
      (ℓ' := fun k => F.jetInner (mη hφ.continuous k).toLp) (fun k u => ?_) b.M
    · have h3 := hF 0 ⟨le_rfl, zero_le_one⟩
      rw [AffineMap.lineMap_apply_zero] at h2 h3
      rw [AffineMap.lineMap_apply_one] at h2
      exact ⟨fun h => h2.1 (h1.isInvertible (hD x hx) h3 h),
        fun h => h1.isFraming (h2.2 h) (hD x hx) hb.form_mem⟩
    · rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
      exact withWeight_jetSmul hL' hτ.contMDiff (by fun_prop) (hφ.differentiable (by simp))
        (hτ.isExponent.const_mul x) _ (hθ.differentiable (by simp)) cθ
        (fun t => by simpa using hθ' t) u
    · refine Lp.ext ?_
      filter_upwards [(mg j).coeFn_toLp, coeFn_lpSmul cθ ((R x).tgt ⟨b.ψ j, hb.vector_mem x j⟩),
        hgR j x] with y e1 e2 e3
      rw [e1, e2, e3, smul_smul, ← Real.exp_add, sub_add_cancel]
    · rw [hℓ hφ.continuous, hℓ cx]
      refine integral_congr_ae ?_
      filter_upwards [MetricBundle.coeFn_jetValue_jetSmul cθ u] with y hy
      rw [hy, real_inner_smul_right, ← real_inner_smul_left, smul_smul, ← Real.exp_add,
        sub_add_eq_add_sub, add_neg_cancel, zero_sub]
  exact (key ε hε fun t => (hφle t).1).trans (key ε' hε' fun t => (hφle t).2).symm

/-- **Framings do not depend on the weight** as long as the limits of the operator are regular. -/
theorem isFraming_of_isFraming (h : b.IsFraming (D ε) (U' ε) (T' ε) Q₀) :
    b.IsFraming (D ε') (U' ε') (T' ε') Q₀ := by
  rcases le_total ε ε' with hle | hle
  · exact (isFraming_iff_of_le hτ hL h𝒲 hL' hi hD hb hε hε' hle).1 h
  · exact (isFraming_iff_of_le hτ hL h𝒲 hL' hi hD hb hε' hε hle).2 h

end Framing

omit [T2Space M] hL h𝒲 in
/-- The extensions by a border depend continuously on the weight if its vectors do. -/
private theorem exists_isExtension {b : Border X X} (hv : ∀ (ε : 𝒲) (j : Fin b.m), b.ψ j ∈ T' ε)
    (hc : ∀ j, Continuous fun ε : 𝒲 => (R ε).tgt ⟨b.ψ j, hv ε j⟩)
    (hQ : ∀ k, F.IsBoundedFunction τ R fun u => b.Q u k) :
    ∃ S : 𝒲 → F.imaginaryForms.jets × (Fin b.m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin b.n → ℝ), Continuous S ∧
        ∀ ε : 𝒲, (R ε).IsExtension (F.withWeight (hτ.isExponent.const_mul ε) L) b (S ε) := by
  have mτ : AEStronglyMeasurable τ T.volume := hτ.contMDiff.continuous.aestronglyMeasurable
  choose η t hη hηR using hQ
  have mη (x : ℝ) (k : Fin b.n) := memLp_exp_comp_smul (f := fun t => -(x * t)) (by fun_prop) mτ
    (Lp.memLp (η k)) (hη k)
  refine ⟨fun x => bordered (F.withWeight (hτ.isExponent.const_mul x) L)
    (fun j => (R x).tgt ⟨b.ψ j, hv x j⟩) (fun k => F.jetInner (mη x k).toLp) b.M, ?_, fun x =>
      Realisation.isExtension_bordered (hv x)
        (fun k u => (hηR k x u).trans (jetInner_apply (F := F) (mη x k).coeFn_toLp _).symm) _⟩
  refine ((continuous_withWeight hτ.isExponent).comp continuous_subtype_val).bordered
    (continuous_pi hc) (continuous_pi fun k => ?_) b.M
  refine (by unfold jetInner; fun_prop : Continuous F.jetInner).comp (continuous_of_exp_smul
    (w := fun x : 𝒲 => -(x : ℝ)) continuous_subtype_val.neg (hη k) fun x => ?_)
  simpa only [neg_mul] using (mη x k).coeFn_toLp

section Sign

variable {δ : F.WeightSigns} {b : Border X X} {s : ℤ} {S : 𝒲 → F.imaginaryForms.jets ×
  (Fin b.m → ℝ) →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × (Fin b.n → ℝ)}

omit [T2Space M] hL h𝒲 in
/-- There is only one extension by a border. -/
private theorem eq_of_isExtension {ε : 𝒲} (hR : Function.Surjective (R ε).emb)
    (hS : (R ε).IsExtension (F.withWeight (hτ.isExponent.const_mul ε) L) b (S ε))
    {S' : F.imaginaryForms.jets × (Fin b.m → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Fin b.n → ℝ)}
    (h : (R ε).IsExtension (F.withWeight (hτ.isExponent.const_mul ε) L) b S') : S' = S ε := by
  refine ContinuousLinearMap.ext fun ⟨x, a⟩ => ?_
  obtain ⟨u, rfl⟩ := hR x
  exact Prod.ext ((h.fst_eq _ a).trans (hS.fst_eq _ a).symm)
    ((h.snd_eq u a).trans (hS.snd_eq u a).symm)

/-- Signs of invertible extensions which depend continuously on the weight. -/
private theorem hasSign_of_continuous (hδ : ∃ K, OrientsMoving K (fun ε : 𝒲 =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε)
    (hSc : Continuous S)
    (hS : ∀ ε : 𝒲, (R ε).IsExtension (F.withWeight (hτ.isExponent.const_mul ε) L) b (S ε))
    (hi : ∀ ε, (S ε).IsInvertible) {ε : 𝒲} (hR : Function.Surjective (R ε).emb) (ε' : 𝒲)
    (h : (R ε).HasSign (F.withWeight (hτ.isExponent.const_mul ε) L) (δ ε) b s) :
    (R ε').HasSign (F.withWeight (hτ.isExponent.const_mul ε') L) (δ ε') b s := by
  have := isPreconnected_iff_preconnectedSpace.1 h𝒲.isPreconnected
  obtain ⟨K, hδ⟩ := hδ
  obtain ⟨S', hS', -, rfl⟩ := h
  refine ⟨S ε', hS ε', hi ε', ?_⟩
  rw [eq_of_isExtension hτ hR (hS ε) hS']
  exact hδ.eq_of_continuous hSc (fun x => mem_of_eq_of_mem (hS x).corner_eq
    (Cobordism.withWeight_mem hτ hL x)) hi ε' ε

/-- **The sign of a framing does not depend on the weight.** -/
theorem hasSign_of_hasSign (hδ : ∃ K, OrientsMoving K (fun ε : 𝒲 =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε) {D : ℝ → X → X}
    (hD : ∀ ε ∈ 𝒲, (R ε).Realises (D ε) (F.withWeight (hτ.isExponent.const_mul ε) L))
    (hR : ∀ ε ∈ 𝒲, Function.Surjective (R ε).emb) (hb : F.IsBoundedBorder τ R b)
    (hf : ∀ ε ∈ 𝒲, b.IsFraming (D ε) (U' ε) (T' ε) Q₀) {ε ε' : ℝ} (hε : ε ∈ 𝒲) (hε' : ε' ∈ 𝒲)
    (h : (R ε).HasSign (F.withWeight (hτ.isExponent.const_mul ε) L) (δ ε) b s) :
    (R ε').HasSign (F.withWeight (hτ.isExponent.const_mul ε') L) (δ ε') b s := by
  obtain ⟨S, hSc, hS⟩ := exists_isExtension hτ (L := L) (fun ε : 𝒲 => hb.vector_mem ε) (fun j => by
    obtain ⟨g, r, hg, hgR⟩ := hb.vector j
    exact continuous_of_exp_smul continuous_subtype_val hg fun x => hgR x) hb.form
  refine hasSign_of_continuous hτ hL h𝒲 hδ hSc hS (fun x => ?_) (hR ε hε) ⟨ε', hε'⟩ (ε := ⟨ε, hε⟩) h
  obtain ⟨K, hδ⟩ := hδ
  exact (hS x).isInvertible (hD x x.2)
    ((hδ.isOperatorClass x).isFredholm (Cobordism.withWeight_mem hτ hL x)) (hf x x.2)

omit h𝒲 in
/-- **The sign of a border without a weight** is its sign for all small weights. -/
theorem eventually_hasSign {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hδ : ∃ K, OrientsMoving K (fun ε : Icc 0 ε₀ =>
      W.operators (β₁ - (ε : ℝ) • .id ℝ _) (β₀ - (ε : ℝ) • .id ℝ _)) fun ε => δ ε)
    (hR : Function.Surjective (R 0).emb) {g : Fin b.m → M → ImaginaryForm 4}
    (hg : ∀ j, ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∃ h : b.ψ j ∈ T' ε,
      (R ε).tgt ⟨b.ψ j, h⟩ =ᵐ[T.volume] fun x => Real.exp (ε * τ x) • g j x)
    (hQ : ∀ k, F.IsBoundedFunction τ R fun u => b.Q u k)
    (h : (R 0).HasSign (F.withWeight (hτ.isExponent.const_mul 0) L) (δ 0) b s) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (R ε).HasSign (F.withWeight (hτ.isExponent.const_mul ε) L) (δ ε) b s := by
  obtain ⟨a, ha, hag⟩ := mem_nhdsGE_iff_exists_Icc_subset.1
    ((eventually_all.2 hg).and (Icc_mem_nhdsGE hε₀))
  have h0 : (0 : ℝ) ∈ Icc 0 a := left_mem_Icc.2 (le_of_lt ha)
  obtain ⟨S, hSc, hS⟩ := exists_isExtension hτ (L := L) (𝒲 := Icc 0 a)
    (fun ε j => ((hag ε.2).1 j).1)
    (fun j => continuous_exp_smul_of_memLp fun ε => ((hag ε.2).1 j).2) hQ
  have h1 : (S ⟨0, h0⟩).IsInvertible := by
    obtain ⟨S', hS', i, -⟩ := h
    rwa [← eq_of_isExtension (ε := ⟨0, h0⟩) hτ hR (hS _) hS']
  have h2 : ∀ᶠ ε in 𝓝[≥] (0 : ℝ), ∀ hε : ε ∈ Icc 0 a, (S ⟨ε, hε⟩).IsInvertible := by
    rw [← nhdsWithin_Icc_eq_nhdsGE ha]
    exact (eventually_nhds_subtype_iff _ ⟨0, h0⟩ _).1
      ((hSc.continuousAt.eventually h1.eventually_nhds).mono fun ε hε _ => hε)
  obtain ⟨a', ha', h3⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (h2.and (Icc_mem_nhdsGE ha))
  have h4 : Icc 0 a' ⊆ Icc 0 a := fun ε hε => (h3 hε).2
  filter_upwards [Ioc_mem_nhdsGT ha'] with ε hε
  obtain ⟨K, hK⟩ := hδ
  have h5 := hK.comap (continuous_inclusion (h4.trans fun ε hε => (hag hε).2))
  have h6 := hSc.comp (continuous_inclusion h4)
  exact hasSign_of_continuous hτ hL ordConnected_Icc ⟨_, h5⟩ h6 (fun ε => hS (inclusion h4 ε))
    (fun ε => (h3 ε.2).1 _) (ε := ⟨0, left_mem_Icc.2 (le_of_lt ha')⟩) hR
    ⟨ε, Ioc_subset_Icc_self hε⟩ h

end Sign

end Cobordism

end QuaternionBundle

end FurtherProofs.Orbifold
