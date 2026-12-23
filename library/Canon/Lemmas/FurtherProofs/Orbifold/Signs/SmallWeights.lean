/-
The sign of a framing on slow paths for all small weights.
-/
import Canon.Lemmas.FloerAnalysis.GLUA.Pregluing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CommonBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowFramings
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.TimeProducts
import Canon.Lemmas.FurtherProofs.SingularSigns.Corresponding

/-!
# The sign of a framing for all small weights

A framing of the operator which orients a critical connection has a sign for each small exponential
weight.  These signs are the same for all small weights.

## Main result

* `FurtherProofs.Orbifold.SlowOperators.HasSign.eventually`
-/

open scoped BoundedContinuousFunction Topology
open Set Filter Manifold MeasureTheory UniformSpace
open FarTopology.InstantonClosed.Cylinder (toCompletion)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm IsSlowSpace OrientsMoving WeakSpaces carriedClass
  fasterPart fasterPart_le hasRates_mul)
open SpectralFlow (SolvableOperator)
open FloerAnalysis.Orientation (bordered bordered_apply)

section Abstract

variable {Z X E F : Type*} [TopologicalSpace Z] [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Z → Submodule ℝ X} {U' : Submodule ℝ X}

/-- The linear form `γ` is given by forms on the Banach spaces which depend continuously on the
parameter. -/
private def IsContinuousForm (W : ∀ z, WeakSpaces (U z) E F) (γ : X →ₗ[ℝ] ℝ) : Prop :=
  ∃ g : Z → E →L[ℝ] ℝ, Continuous g ∧
    ∀ z x (u : U z), (W z).incl x = (W z).value u → g z x = γ u

/-- If continuous forms separate the vectors, then each form on a space of finite dimension is one
of them. -/
private theorem exists_isContinuousForm {W : ∀ z, WeakSpaces (U z) E F}
    (hsep : ∀ u ∈ U', u ≠ 0 → ∃ γ, IsContinuousForm W γ ∧ γ u ≠ 0) {m : ℕ}
    {K : Submodule ℝ (U' × (Fin m → ℝ))} [FiniteDimensional ℝ K] (φ : K →ₗ[ℝ] ℝ) :
    ∃ γ, IsContinuousForm W γ ∧ ∃ c : (Fin m → ℝ) →ₗ[ℝ] ℝ, ∀ k : K, φ k = γ k.1.1 + c k.1.2 := by
  let 𝒢 : Submodule ℝ (Module.Dual ℝ K) :=
    { carrier := {φ | ∃ γ, IsContinuousForm W γ ∧ ∃ c : (Fin m → ℝ) →ₗ[ℝ] ℝ,
        ∀ k : K, φ k = γ k.1.1 + c k.1.2}
      zero_mem' := ⟨0, ⟨0, continuous_const, by simp⟩, 0, by simp⟩
      add_mem' := by
        rintro φ φ' ⟨γ, ⟨g, hg, h⟩, c, hc⟩ ⟨γ', ⟨g', hg', h'⟩, c', hc'⟩
        refine ⟨γ + γ', ⟨g + g', hg.add hg', fun z x u hu => ?_⟩, c + c', fun k => ?_⟩
        · simp [h z x u hu, h' z x u hu]
        · simp [hc, hc']
          ring
      smul_mem' := by
        rintro a φ ⟨γ, ⟨g, hg, h⟩, c, hc⟩
        refine ⟨a • γ, ⟨a • g, hg.const_smul a, fun z x u hu => ?_⟩, a • c, fun k => ?_⟩
        · simp [h z x u hu]
        · simp [hc, mul_add] }
  have h1 : 𝒢.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun k hk => by
    rw [Submodule.mem_dualCoannihilator] at hk
    have h2 : k.1.2 = 0 := funext fun j => hk (LinearMap.proj j ∘ₗ .snd ℝ _ _ ∘ₗ K.subtype)
      ⟨0, ⟨0, continuous_const, by simp⟩, .proj j, by simp⟩
    refine Subtype.ext (Prod.ext (by_contra fun h3 => ?_) h2)
    obtain ⟨γ, hγ, h4⟩ := hsep k.1.1 k.1.1.2 fun h => h3 (Subtype.ext h)
    exact h4 (hk (γ ∘ₗ U'.subtype ∘ₗ .fst ℝ _ _ ∘ₗ K.subtype) ⟨γ, hγ, 0, by simp⟩)
  have h2 : 𝒢 = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := 𝒢), h1,
      Submodule.dualAnnihilator_bot]
  exact (h2 ▸ Submodule.mem_top : φ ∈ 𝒢)

variable [CompleteSpace E] [CompleteSpace F] [PreconnectedSpace Z] {K L : Z → E →L[ℝ] F}
  {𝒟 : Z → Set (E →L[ℝ] F)} {σ : Z → BorderFunction E F} {W : ∀ z, WeakSpaces (U z) E F}
  {D : X → X} {b : Border X X} {Q₀ : Set (X → ℝ)} {s : ℤ}

/-- **The sign of a border** is the same for all parameters if its vectors depend continuously on
the parameter. -/
private theorem hasSign_of_hasSign (hσ : OrientsMoving K 𝒟 σ) (hL : Continuous L)
    (hL𝒟 : ∀ z, L z ∈ 𝒟 z) (hD : ∀ z, (W z).Realises D (L z)) (hU : ∀ z, U z ≤ U')
    (hlin : IsLinearMap ℝ fun u : U' => D u) (hb : b.IsFraming D U' U' Q₀)
    (hsep : ∀ u ∈ U', u ≠ 0 → ∃ γ, IsContinuousForm W γ ∧ γ u ≠ 0)
    (hψ : ∀ (j : Fin b.m) (f : ∀ z, U z), (∀ z, (f z : X) = b.ψ j) →
      Continuous fun z => (W z).value (f z))
    (hs : ∀ z, ∃ s, (W z).HasSign (L z) (σ z) b s) {z z' : Z}
    (h : (W z).HasSign (L z) (σ z) b s) : (W z').HasSign (L z') (σ z') b s := by
  choose r R hR hr using hs
  let T : U' × (Fin b.m → ℝ) →ₗ[ℝ] X := (hlin.mk' _).coprod (Fintype.linearCombination ℝ b.ψ)
  have hT (u : U') (p : Fin b.m → ℝ) : T (u, p) = D u + ∑ j, p j • b.ψ j := rfl
  let ev : LinearMap.ker T →ₗ[ℝ] Fin b.n → ℝ :=
    { toFun k := b.Q k.1.1 + b.M.mulVec k.1.2
      map_add' k k' := by
        have h1 := hb.2.2.1 k.1.1 k.1.1.2 k'.1.1 k'.1.1.2
        simp [h1, Matrix.mulVec_add, add_add_add_comm]
      map_smul' a k := by
        have h1 := hb.2.2.2.1 a k.1.1 k.1.1.2
        simp [h1, Matrix.mulVec_smul] }
  have h1 : Function.Injective ev := fun k k' h => by
    have h2 := (hb.2.2.2.2 0 U'.zero_mem (ev k')).unique (y₁ := ((k.1.1 : X), k.1.2))
      (y₂ := ((k'.1.1 : X), k'.1.2)) ⟨k.1.1.2, Prod.ext k.2 h⟩ ⟨k'.1.1.2, Prod.ext k'.2 rfl⟩
    exact Subtype.ext (Prod.ext (Subtype.ext (Prod.mk.inj h2).1) (Prod.mk.inj h2).2)
  have := FiniteDimensional.of_injective ev h1
  choose γ hγ c hc using fun i => exists_isContinuousForm hsep (LinearMap.proj i ∘ₗ ev)
  choose g hg hgγ using hγ
  let M := LinearMap.toMatrix' (LinearMap.pi c)
  let Q (u : X) (i : Fin b.n) : ℝ := γ i u
  let S (z : Z) := bordered (L z) (fun j => (W z).value ⟨b.ψ j, (hR z).mem j⟩) (fun i => g i z) M
  have hS (z : Z) : (W z).HasVectors (L z) b.ψ (S z) :=
    ⟨(hR z).mem, fun x p => by simp [S, bordered_apply]⟩
  have hQ (z : Z) (y : E × (Fin b.m → ℝ)) (u : U z) (hu : (W z).incl y.1 = (W z).value u) :
      (S z y).2 = Q u + M.mulVec y.2 := by
    rw [bordered_apply]
    exact congrArg (· + _) (funext fun i => hgγ i z y.1 u hu)
  have hR' (z : Z) : (W z).Reads (L z) b.ψ Q M (R z) := by
    obtain ⟨A, hA, h2⟩ := (hR z).exists_lastMap
    refine ⟨(hR z).toHasVectors, (hR z).isInvertible, A, hA, fun y u v hu hy => ?_⟩
    have h3 := ((hR z).fst_eq_iff (hD z) hu y.2 0).2
      ((congrArg Prod.fst hy).trans (map_zero _).symm)
    rw [← h2 y u v hu hy, LinearMap.toMatrix'_mulVec]
    exact funext fun i => (hc i ⟨(⟨u, hU z u.2⟩, y.2), h3⟩).symm
  have hi (z : Z) : (S z).IsInvertible := (hR' z).isInvertible_of_snd_eq (hD z) (hS z) (hQ z)
  have hS' (z : Z) : (W z).Reads (L z) b.ψ Q M (S z) := ⟨hS z, hi z, .id ℝ _, by
    simp [ContinuousLinearMap.det], fun y u v hu hy =>
      (hQ z y u hu).symm.trans (congrArg Prod.snd hy)⟩
  have hS₀ : Continuous S := hL.bordered
    (continuous_pi fun j => hψ j (fun z => ⟨b.ψ j, (hR z).mem j⟩) fun _ => rfl)
    (continuous_pi fun i => hg i) M
  obtain ⟨R₀, hR₀, rfl⟩ := h
  refine ⟨R z', hR z', ?_⟩
  rw [(hS' z').eq_of_orients (hR' z') (hD z') (hσ.orients z') (hL𝒟 z'),
    hσ.eq_of_continuous hS₀ (fun z => (hS z).corner_eq ▸ hL𝒟 z) hi z' z,
    (hR' z).eq_of_orients (hS' z) (hD z) (hσ.orients z) (hL𝒟 z),
    hR₀.eq_of_orients (hR z) (hD z) (hσ.orients z) (hL𝒟 z)]

end Abstract

/-- Products with exponential functions depend continuously on the exponent if they are square
integrable. -/
private theorem continuous_of_coeFn_eq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : ℝ → H} {δ : ℝ} {q : Ioo 0 δ → Lp H 2 (volume : Measure ℝ)}
    (hq : ∀ z, q z =ᵐ[volume] fun t => Real.exp (z * t) • f t) : Continuous q := by
  refine continuous_iff_continuousAt.2 fun z₀ => (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).2 ?_
  refine Tendsto.congr (fun z => (eLpNorm_congr_ae ((hq z).sub (hq z₀))).symm) ?_
  obtain ⟨a, ha, ha'⟩ := exists_between z₀.2.1
  obtain ⟨b, hb, hb'⟩ := exists_between z₀.2.2
  let a' : Ioo 0 δ := ⟨a, ha, ha'.trans z₀.2.2⟩
  let b' : Ioo 0 δ := ⟨b, z₀.2.1.trans hb, hb'⟩
  have h1 {z : ℝ} (hz : z ∈ Ioo a b) (t : ℝ) :
      Real.exp (z * t) ≤ Real.exp (a * t) + Real.exp (b * t) := by
    rcases le_total 0 t with ht | ht
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz.2.le ht)).trans
        (le_add_of_nonneg_left (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hz.1.le ht)).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
  refine FloerAnalysis.GLUA.tendsto_eLpNorm_zero_of_dominated (by simp) (by simp)
    ((Lp.memLp (q a')).norm.add (Lp.memLp (q b')).norm) (.of_forall fun z =>
      ((Lp.aestronglyMeasurable (q z)).congr (hq z)).sub
        ((Lp.aestronglyMeasurable (q z₀)).congr (hq z₀))) ?_ (.of_forall fun t => ?_)
  · filter_upwards [continuous_subtype_val.continuousAt.eventually_mem (Ioo_mem_nhds ha' hb)] with z
      hz
    filter_upwards [hq a', hq b'] with t hta htb
    simp only [Pi.add_apply, Pi.sub_apply, hta, htb, ← sub_smul, norm_smul, Real.norm_eq_abs,
      Real.abs_exp, ← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le_of_nonneg_of_le (Real.exp_pos _).le (h1 hz t)
      (Real.exp_pos _).le (h1 ⟨ha', hb⟩ t)) (norm_nonneg _)
  · have h2 : Continuous fun z : Ioo 0 δ => Real.exp (z * t) • f t - Real.exp (z₀ * t) • f t := by
      fun_prop
    exact h2.tendsto' _ _ (sub_self _)

section Slow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {A : Module.End ℝ (SmoothSection F)}
  {hA : SolvableOperator A} {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {δ : ℝ} {u : X}

/-- Evaluations separate the slow paths. -/
private theorem exists_isContinuousForm_ne_zero (h : IsSlowSpace hA Φ 0) (hu : u ∈ U) (h0 : u ≠ 0) :
    ∃ γ, IsContinuousForm (fun z : Ioo 0 δ => IsSlowSpace.fasterSpaces h z.2.1) γ ∧ γ u ≠ 0 := by
  obtain ⟨t, ht⟩ : ∃ t, Φ ⟨u, hu⟩ t ≠ 0 := by
    by_contra! h1
    exact h0 (congrArg Subtype.val (h.injective (a₁ := ⟨u, hu⟩) (a₂ := 0)
      ((funext h1).trans (map_zero _).symm)))
  let ev : U →ₗ[ℝ] Completion (SmoothSection F) := toCompletion ∘ₗ LinearMap.proj t ∘ₗ Φ
  obtain ⟨γ, hγ⟩ := LinearMap.exists_extend ((innerSL ℝ (ev ⟨u, hu⟩)).toLinearMap ∘ₗ ev)
  have h1 (y : U) : γ y = inner ℝ (ev ⟨u, hu⟩) (ev y) := LinearMap.congr_fun hγ y
  refine ⟨γ, ⟨fun z => Real.exp (-(z * t)) • (innerSL ℝ (ev ⟨u, hu⟩) ∘L
    BoundedContinuousFunction.evalCLM ℝ t ∘L F.slicePath), ?_, fun z x y hy => ?_⟩, ?_⟩
  · exact (Real.continuous_exp.comp (continuous_subtype_val.mul continuous_const).neg).smul
      continuous_const
  · have h2 : F.slicePath x t = Real.exp (z * t) • ev ⟨y, fasterPart_le y.2⟩ :=
      IsSquareSpace.slicePath_eq _ _ hy t
    have h3 : (Real.exp (-(z * t)) • (innerSL ℝ (ev ⟨u, hu⟩) ∘L
        BoundedContinuousFunction.evalCLM ℝ t ∘L F.slicePath)) x =
          Real.exp (-(z * t)) * inner ℝ (ev ⟨u, hu⟩) (F.slicePath x t) := rfl
    rw [h3, h2, real_inner_smul_right, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,
      one_mul]
    exact (h1 ⟨y, fasterPart_le y.2⟩).symm
  · rw [h1 ⟨u, hu⟩, inner_self_ne_zero]
    exact fun h2 => ht (Completion.coe_injective _ (h2.trans Completion.coe_zero.symm))

/-- The values of a slow path depend continuously on the weight. -/
private theorem continuous_value (h : IsSlowSpace hA Φ 0) (hu : u ∈ U)
    {f : ∀ z : Ioo 0 δ, fasterPart hA Φ z} (hf : ∀ z, (f z : X) = u) :
    Continuous fun z => (IsSlowSpace.fasterSpaces h z.2.1).value (f z) := by
  refine F.sliceEquiv.comp_continuous_iff.1 (continuous_of_coeFn_eq
    (f := fun t => (Φ ⟨u, hu⟩ t : Completion (SmoothSection F))) fun z => ?_)
  rw [← show Submodule.inclusion fasterPart_le (f z) = ⟨u, hu⟩ from Subtype.ext (hf z)]
  exact IsSquareSpace.coeFn_sliceEquiv_value _ _ (f z)

/-- **The sign of a border on slow paths** is the same for all small weights. -/
private theorem eventually_hasSign (h : IsSlowSpace hA Φ 0)
    {L : ℝ → F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume}
    {𝒟 : ℝ → Set (F.cylinder.jets →L[ℝ] Lp V 2 T.cylinder.volume)}
    {σ : ℝ → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)} {D : X → X}
    {b : Border X X} {Q₀ : Set (X → ℝ)} {s : ℤ} (hδ : 0 < δ)
    (hσ : ∃ K, OrientsMoving K (fun z : Ioc 0 δ => 𝒟 z) fun z => σ z) (hL : Continuous L)
    (hL𝒟 : ∀ z, L z ∈ 𝒟 z) (hb : b.IsFraming D U U Q₀)
    (hD : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ hz : 0 < z, (IsSlowSpace.fasterSpaces h hz).Realises D (L z))
    (hs : ∀ᶠ z in 𝓝[>] (0 : ℝ), ∀ (hz : 0 < z) σ, ∃ s,
      (IsSlowSpace.fasterSpaces h hz).HasSign (L z) σ b s)
    (hs' : ∃ᶠ z in 𝓝[>] (0 : ℝ), ∃ hz : 0 < z,
      (IsSlowSpace.fasterSpaces h hz).HasSign (L z) (σ z) b s) :
    ∀ᶠ z in 𝓝[>] (0 : ℝ), ∃ hz : 0 < z,
      (IsSlowSpace.fasterSpaces h hz).HasSign (L z) (σ z) b s := by
  have hlin : IsLinearMap ℝ fun u : U => D u := by
    refine ⟨fun u v => ?_, fun a u => ?_⟩
    · obtain ⟨z, ⟨h1, hz⟩, hu, hv⟩ := ((hD.and eventually_mem_nhdsWithin).and
        ((h.eventually_mem_fasterPart u.2).and (h.eventually_mem_fasterPart v.2))).exists
      exact (h1 hz).isLinearMap.map_add ⟨u, hu⟩ ⟨v, hv⟩
    · obtain ⟨z, ⟨h1, hz⟩, hu⟩ := ((hD.and eventually_mem_nhdsWithin).and
        (h.eventually_mem_fasterPart u.2)).exists
      exact (h1 hz).isLinearMap.map_smul a ⟨u, hu⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_forall_mem_Ioc ((hD.and hs).and (Ioc_mem_nhdsGT hδ))
  have : PreconnectedSpace (Ioo 0 δ₁) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  obtain ⟨z, ⟨hz, h2⟩, hz'⟩ := (hs'.and_eventually (Ioo_mem_nhdsGT hδ₁)).exists
  obtain ⟨K, hK⟩ := exists_orientsMoving_mono (s := Ioo 0 δ₁)
    (fun z hz => (h1 z (Ioo_subset_Ioc_self hz)).2) hσ
  filter_upwards [Ioo_mem_nhdsGT hδ₁] with z' hz''
  exact ⟨hz''.1, hasSign_of_hasSign (U := fun z : Ioo 0 δ₁ => fasterPart hA Φ z) (U' := U)
    (L := fun z : Ioo 0 δ₁ => L z) (W := fun z => IsSlowSpace.fasterSpaces h z.2.1) hK
    (hL.comp continuous_subtype_val) (fun z => hL𝒟 z)
    (fun z => (h1 z (Ioo_subset_Ioc_self z.2)).1.1 z.2.1) (fun _ => fasterPart_le) hlin hb
    (fun u hu h0 => exists_isContinuousForm_ne_zero h hu h0)
    (fun j f hf => continuous_value h (hb.1 j) hf)
    (fun z => (h1 z (Ioo_subset_Ioc_self z.2)).1.2 z.2.1 _) (z := ⟨z, hz'⟩) (z' := ⟨z', hz''⟩) h2⟩

end Slow

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm}

/-- Operators over the cylinder depend continuously on their terms. -/
private theorem continuous_pairLine : Continuous N.pairLine := by
  delta SliceDatum.pairLine
  exact continuous_lineOperator (Ψ := N.frame.cylinderEnd 1 (one_mul 1)) N.bundle.imaginaryPairs _

private theorem continuous_pairLine_sub_const (c : ℝ →ᵇ N.ZeroTerm) :
    Continuous fun δ : ℝ => N.pairLine (c - .const ℝ (δ • .id ℝ _)) :=
  have h := continuous_sub_const c (.id ℝ _)
  continuous_pairLine.comp h

namespace SlowOperators

open SliceDatum (AreEndSigns endLines)

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}

/-- **The sign of a framing** is the same for all small weights. -/
theorem HasSign.eventually {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {ς : ℝ → N.EndLabel → N.EndLabel →
      BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreEndSigns v (Ioc 0 ε₀) ς)
    {A : {B // N.term.IsCritical B}} {b : Border X X}
    (hb : b.IsFraming (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms) {s : ℤ}
    (hs : 𝒮.HasSign l (v.switch (N.term.limitTerm A.2.1)) (fun ε => ς ε (.inl A) (.inr A)) b s) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ hδ : 0 < δ, (𝒮.fasterSpaces hδ).HasSign
      (N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _)))
        ((ς δ (.inl A) (.inr A)).carried N.bundle.toPairJets (toPairs N.frame)) b s := by
  refine (hv.exists_isTrajectoryTerm A.2.isTrajectory).elim fun K hK => ?_
  refine (hς.orientsMoving (.inl A) (.inr A)).elim fun _ h1 => ?_
  have h2 := h1.carried (a := N.bundle.toPairJets) (b := toPairs N.frame)
  have h3 := continuous_pairLine_sub_const (v.switch (N.term.limitTerm A.2.1))
  have h4 := pairLine_switch_mem (v := v) (A := A)
  have h5 := 𝒮.endOperator_eq A.1
  have h6 := slidingOperator_zero_bot hK
  have h7 := (isFamily_pathOperator 𝒮 hK).eventually_realises
  have h8 := (isFamily_pathOperator 𝒮 hK).eventually_exists_hasSign (p := 0) (q := ⊥) (h5 ▸ hb)
  delta SlowOperators.HasSign at hs
  revert hs h7 h8
  delta SlowOperators.fasterSpaces
  intro hs h7 h8
  have key := eventually_hasSign (𝒮.isSlowSpace N.solvableOperator) (b := b) (s := s)
    (L := fun δ => N.pairLine (v.switch (N.term.limitTerm A.2.1) - .const ℝ (δ • .id ℝ _)))
    (𝒟 := fun δ => carriedClass N.bundle.toPairJets (toPairs N.frame)
      (endLines v δ (.inl A) (.inr A)))
    (σ := fun δ => (ς δ (.inl A) (.inr A)).carried N.bundle.toPairJets (toPairs N.frame))
    (D := 𝒮.endOperator A.1) (Q₀ := 𝒮.forms) hε₀
  refine key ⟨_, h2⟩ h3 h4 hb ?_ ?_ (hs.frequently.filter_mono hl)
  · exact h7.mono fun δ h hδ => Eq.mpr (congrArg₂ _ h5 (h6 δ).symm) (h hδ 0 ⊥).2
  · exact h8.mono fun δ h hδ σ => (h hδ σ).imp fun s hs =>
      Eq.mpr (congrArg (fun L => WeakSpaces.HasSign _ L σ b s) (h6 δ).symm) hs

end SlowOperators

end FurtherProofs.Orbifold
