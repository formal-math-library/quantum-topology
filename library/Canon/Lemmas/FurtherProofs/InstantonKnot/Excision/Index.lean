/-
The index of operators over manifolds which consist of the same parts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.CommuteCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.CutCompact
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Exchange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Excision.Pasting
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic

/-!
# Cutting and pasting of indices

Two manifolds with bundles are cut along a compact neck, and their parts are pasted crosswise to two
other manifolds.  If operators of first order with one constant symbol agree on the parts, then the
sum of their indices does not change.

## Main definitions

* `FurtherProofs.InstantonKnot.CommuteCut`: terms of order zero which agree on a common part.
* `FurtherProofs.InstantonKnot.IsBundlePasting`: manifolds with bundles which consist of the same
  parts.
* `FurtherProofs.InstantonKnot.IsBundlePasting.jetExchange`,
  `FurtherProofs.InstantonKnot.IsBundlePasting.lpExchange`: the pieces of their sections.

## Main result

* `FurtherProofs.InstantonKnot.IsBundlePasting.index_add_index`: the sums of the indices agree.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero neckLeft_eq_one contDiff_neckLeft
  neckLeft_mul_self_add)
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem neckLeft_sq_add (t : ℝ) : neckLeft t ^ 2 + neckLeft (-t) ^ 2 = 1 := by
  rw [← neckRight_eq, sq, sq]
  exact neckLeft_mul_self_add t

private theorem tsupport_neckLeft_comp_subset {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : tsupport (neckLeft ∘ f) ⊆ {x | f x < 1} := by
  refine (closure_minimal (t := {x | f x ≤ 1 / 2}) (fun x hx => ?_)
    (isClosed_le hf continuous_const)).trans fun x (hx : f x ≤ 1 / 2) => ?_
  · by_contra h
    exact hx (neckLeft_eq_zero (not_le.1 h).le)
  · exact hx.trans_lt (by norm_num)

/-- The products of cut-offs on both ways over the neck agree. -/
theorem IsPasting.neckLeft_mul_eq {N₁ N₂ N₃ N₄ : Type*} [TopologicalSpace N₁] [TopologicalSpace N₂]
    [TopologicalSpace N₃] [TopologicalSpace N₄] {h₁ : N₁ → ℝ} {h₂ : N₂ → ℝ} {h₃ : N₃ → ℝ}
    {h₄ : N₄ → ℝ} {lower₁₃ : OpenPartialHomeomorph N₁ N₃} {lower₂₄ : OpenPartialHomeomorph N₂ N₄}
    {upper₁₄ : OpenPartialHomeomorph N₁ N₄} {upper₂₃ : OpenPartialHomeomorph N₂ N₃}
    (h : IsPasting h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃) (y : N₂) :
    neckLeft (-h₂ y) * neckLeft (h₃ (upper₂₃ y)) = neckLeft (h₂ y) * neckLeft (-h₄ (lower₂₄ y)) ∧
      (neckLeft (h₂ y) * neckLeft (-h₄ (lower₂₄ y)) = 0 ∨
        lower₁₃.symm (upper₂₃ y) = upper₁₄.symm (lower₂₄ y)) := by
  have d1 (hy : -1 < h₂ y) : h₃ (upper₂₃ y) = h₂ y :=
    neg_injective (h.isLowerPart₂₃.apply_eq y (neg_lt.1 hy))
  have d2 (hy : h₂ y < 1) : h₄ (lower₂₄ y) = h₂ y := h.isLowerPart₂₄.apply_eq y hy
  rcases le_or_gt 1 (h₂ y) with h1 | h1
  · rw [d1 (by linarith), neckLeft_eq_zero (by linarith : 1 / 2 ≤ h₂ y), mul_zero, zero_mul]
    exact ⟨rfl, .inl rfl⟩
  · rcases le_or_gt (h₂ y) (-1) with h2 | h2
    · rw [d2 h1, neckLeft_eq_zero (by linarith : 1 / 2 ≤ -h₂ y), mul_zero, zero_mul]
      exact ⟨rfl, .inl rfl⟩
    · rw [d1 h2, d2 h1]
      exact ⟨mul_comm _ _, .inr (h.apply_eq (abs_lt.2 ⟨h2, h1⟩))⟩

section Pair

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {j : OpenPartialHomeomorph N M} {h : M → ℝ} {h' : N → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem MetricFrame.IsSharedCutoff.mono {δ δ' : ℝ} {χ : N → ℝ} {χ' : M → ℝ}
    (hχ : T'.IsSharedCutoff T j δ χ χ') (hδ : δ ≤ δ') : T'.IsSharedCutoff T j δ' χ χ' :=
  { hχ with
    nonneg := hχ.nonneg.trans hδ
    sum_sq_frameDeriv_le := fun y => (hχ.sum_sq_frameDeriv_le y).trans
      (pow_le_pow_left₀ hχ.nonneg hδ 2) }

/-- A function of the height as a cut-off on two manifolds which share their lower part. -/
theorem IsLowerPart.exists_isSharedCutoff (hj : IsLowerPart j h' h) (hT : T'.IsIdentification T j)
    (hh : ContMDiff I 𝓘(ℝ) ∞ h) (hh' : ContMDiff I' 𝓘(ℝ) ∞ h')
    (hK : IsCompact {y | |h y| ≤ 1 / 2}) :
    ∃ δ, T'.IsSharedCutoff T j δ (neckLeft ∘ h') (neckLeft ∘ h) := by
  have h1 : ContMDiff I 𝓘(ℝ) ∞ (neckLeft ∘ h) := contDiff_neckLeft.comp_contMDiff hh
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    ((MetricBundle.isSmooth_trivial (T := T)).2 h1).continuous_sum_sq_norm_deriv.continuousOn
  refine ⟨√(max C 0), hT, contDiff_neckLeft.comp_contMDiff hh', h1, ?_, ?_, fun x hx => ?_,
    fun y => Real.abs_cos_le_one _, Real.sqrt_nonneg _, fun y => ?_⟩
  · rw [hj.source_eq]
    exact tsupport_neckLeft_comp_subset hh'.continuous
  · rw [hj.target_eq]
    exact tsupport_neckLeft_comp_subset hh.continuous
  · rw [hj.source_eq] at hx
    exact congrArg neckLeft (hj.apply_eq x hx)
  · rw [Real.sq_sqrt (le_max_right _ _)]
    by_cases hy : |h y| ≤ 1 / 2
    · refine le_trans ?_ (((le_abs_self _).trans (hC y hy)).trans (le_max_left _ _))
      simp [MetricBundle.deriv_trivial]
    · simp [frameDeriv_neckLeft_comp hh.continuous (not_le.1 hy)]

section Terms

variable [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N]
  [BoundarylessManifold I' N] [SigmaCompactSpace N] [T2Space N]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T' V} (hF : F'.IsIdentification F j) {χ : N → ℝ} {χ' : M → ℝ}
  {b c : F.jets →L[ℝ] Lp W 2 T.volume} {b' c' : F'.jets →L[ℝ] Lp W 2 T'.volume}

variable {hF}

/-- Compact terms do not matter. -/
theorem commuteCut_of_isCompactOperator (hb : IsCompactOperator b) (hb' : IsCompactOperator b') :
    CommuteCut hF χ χ' b b' := fun _ s =>
  (hb'.comp_clm (s.cutJets hF)).sub (hb.clm_comp (s.cutLp W))

theorem CommuteCut.add (hb : CommuteCut hF χ χ' b b') (hc : CommuteCut hF χ χ' c c') :
    CommuteCut hF χ χ' (b + c) (b' + c') := fun δ s => by
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp ((hb s).add (hc s))
  show b' (s.cutJets hF J) - s.cutLp W (b J) + (c' (s.cutJets hF J) - s.cutLp W (c J)) =
    b' (s.cutJets hF J) + c' (s.cutJets hF J) - s.cutLp W (b J + c J)
  rw [map_add]
  abel

end Terms

end Pair

variable
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {N₁ : Type*} [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {N₂ : Type*} [TopologicalSpace N₂] [ChartedSpace H₂ N₂] [IsManifold I₂ ∞ N₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {N₃ : Type*} [TopologicalSpace N₃] [ChartedSpace H₃ N₃] [IsManifold I₃ ∞ N₃]
  {E₄ : Type*} [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
  {H₄ : Type*} [TopologicalSpace H₄] {I₄ : ModelWithCorners ℝ E₄ H₄}
  {N₄ : Type*} [TopologicalSpace N₄] [ChartedSpace H₄ N₄] [IsManifold I₄ ∞ N₄]
  {n : ℕ} {T₁ : MetricFrame I₁ N₁ n} {T₂ : MetricFrame I₂ N₂ n} {T₃ : MetricFrame I₃ N₃ n}
  {T₄ : MetricFrame I₄ N₄ n} {h₁ : N₁ → ℝ} {h₂ : N₂ → ℝ} {h₃ : N₃ → ℝ} {h₄ : N₄ → ℝ}
  {lower₁₃ : OpenPartialHomeomorph N₁ N₃} {lower₂₄ : OpenPartialHomeomorph N₂ N₄}
  {upper₁₄ : OpenPartialHomeomorph N₁ N₄} {upper₂₃ : OpenPartialHomeomorph N₂ N₃}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F₁ : MetricBundle T₁ V}
  {F₂ : MetricBundle T₂ V} {F₃ : MetricBundle T₃ V} {F₄ : MetricBundle T₄ V}

/-- Four manifolds with bundles which consist of the same parts, with a compact neck. -/
structure IsBundlePasting (F₁ : MetricBundle T₁ V) (F₂ : MetricBundle T₂ V)
    (F₃ : MetricBundle T₃ V) (F₄ : MetricBundle T₄ V) (h₁ : N₁ → ℝ) (h₂ : N₂ → ℝ) (h₃ : N₃ → ℝ)
    (h₄ : N₄ → ℝ) (lower₁₃ : OpenPartialHomeomorph N₁ N₃) (lower₂₄ : OpenPartialHomeomorph N₂ N₄)
    (upper₁₄ : OpenPartialHomeomorph N₁ N₄) (upper₂₃ : OpenPartialHomeomorph N₂ N₃) : Prop
    extends IsPasting h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃ where
  isIdentification₁₃ : F₁.IsIdentification F₃ lower₁₃
  isIdentification₂₄ : F₂.IsIdentification F₄ lower₂₄
  isIdentification₁₄ : F₁.IsIdentification F₄ upper₁₄
  isIdentification₂₃ : F₂.IsIdentification F₃ upper₂₃
  contMDiff₁ : ContMDiff I₁ 𝓘(ℝ) ∞ h₁
  contMDiff₂ : ContMDiff I₂ 𝓘(ℝ) ∞ h₂
  contMDiff₃ : ContMDiff I₃ 𝓘(ℝ) ∞ h₃
  contMDiff₄ : ContMDiff I₄ 𝓘(ℝ) ∞ h₄
  isCompact₁ : IsCompact {x | |h₁ x| ≤ 1 / 2}
  isCompact₂ : IsCompact {x | |h₂ x| ≤ 1 / 2}

namespace IsBundlePasting

variable (P : IsBundlePasting F₁ F₂ F₃ F₄ h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃)
include P

/-- Functions of the heights cut the sections over the four manifolds. -/
theorem exists_isSharedCutoff : ∃ δ,
    T₃.IsSharedCutoff T₁ lower₁₃.symm δ (neckLeft ∘ h₃) (neckLeft ∘ h₁) ∧
    T₄.IsSharedCutoff T₂ lower₂₄.symm δ (neckLeft ∘ h₄) (neckLeft ∘ h₂) ∧
    T₄.IsSharedCutoff T₁ upper₁₄.symm δ (neckLeft ∘ fun x => -h₄ x) (neckLeft ∘ fun x => -h₁ x) ∧
    T₃.IsSharedCutoff T₂ upper₂₃.symm δ (neckLeft ∘ fun x => -h₃ x)
      (neckLeft ∘ fun x => -h₂ x) := by
  obtain ⟨a, ha⟩ := P.isLowerPart₁₃.symm.exists_isSharedCutoff
    P.isIdentification₁₃.toIsIdentification.symm P.contMDiff₁ P.contMDiff₃ P.isCompact₁
  obtain ⟨b, hb⟩ := P.isLowerPart₂₄.symm.exists_isSharedCutoff
    P.isIdentification₂₄.toIsIdentification.symm P.contMDiff₂ P.contMDiff₄ P.isCompact₂
  obtain ⟨c, hc⟩ := P.isLowerPart₁₄.symm.exists_isSharedCutoff
    P.isIdentification₁₄.toIsIdentification.symm P.contMDiff₁.neg P.contMDiff₄.neg
      (by simpa only [abs_neg] using P.isCompact₁)
  obtain ⟨d, hd⟩ := P.isLowerPart₂₃.symm.exists_isSharedCutoff
    P.isIdentification₂₃.toIsIdentification.symm P.contMDiff₂.neg P.contMDiff₃.neg
      (by simpa only [abs_neg] using P.isCompact₂)
  have ha' := ha.nonneg
  have hb' := hb.nonneg
  have hc' := hc.nonneg
  have hd' := hd.nonneg
  exact ⟨a + b + c + d, ha.mono (by linarith), hb.mono (by linarith), hc.mono (by linarith),
    hd.mono (by linarith)⟩

/-- A bound for the gradients of these functions. -/
def slope : ℝ := P.exists_isSharedCutoff.choose

theorem isSharedCutoff₁₃ : T₃.IsSharedCutoff T₁ lower₁₃.symm P.slope (neckLeft ∘ h₃)
    (neckLeft ∘ h₁) := P.exists_isSharedCutoff.choose_spec.1

theorem isSharedCutoff₂₄ : T₄.IsSharedCutoff T₂ lower₂₄.symm P.slope (neckLeft ∘ h₄)
    (neckLeft ∘ h₂) := P.exists_isSharedCutoff.choose_spec.2.1

theorem isSharedCutoff₁₄ : T₄.IsSharedCutoff T₁ upper₁₄.symm P.slope (neckLeft ∘ fun x => -h₄ x)
    (neckLeft ∘ fun x => -h₁ x) := P.exists_isSharedCutoff.choose_spec.2.2.1

theorem isSharedCutoff₂₃ : T₃.IsSharedCutoff T₂ upper₂₃.symm P.slope (neckLeft ∘ fun x => -h₃ x)
    (neckLeft ∘ fun x => -h₂ x) := P.exists_isSharedCutoff.choose_spec.2.2.2

end IsBundlePasting

variable
  [MeasurableSpace E₁] [BorelSpace E₁] [MeasurableSpace N₁] [BorelSpace N₁]
  [BoundarylessManifold I₁ N₁] [SigmaCompactSpace N₁] [T2Space N₁]
  [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace N₂] [BorelSpace N₂]
  [BoundarylessManifold I₂ N₂] [SigmaCompactSpace N₂] [T2Space N₂]
  [FiniteDimensional ℝ E₃] [MeasurableSpace E₃] [BorelSpace E₃] [MeasurableSpace N₃] [BorelSpace N₃]
  [BoundarylessManifold I₃ N₃] [SigmaCompactSpace N₃] [T2Space N₃]
  [FiniteDimensional ℝ E₄] [MeasurableSpace E₄] [BorelSpace E₄] [MeasurableSpace N₄] [BorelSpace N₄]
  [BoundarylessManifold I₄ N₄] [SigmaCompactSpace N₄] [T2Space N₄]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

section Square

variable {j₃₁ : OpenPartialHomeomorph N₃ N₁} {j₂₃ : OpenPartialHomeomorph N₂ N₃}
  {j₄₁ : OpenPartialHomeomorph N₄ N₁} {j₂₄ : OpenPartialHomeomorph N₂ N₄} {δa δb δc δd : ℝ}
  {φ₁ ψ₁ : N₁ → ℝ} {φ₂ ψ₂ : N₂ → ℝ} {φ₃ ψ₃ : N₃ → ℝ} {φ₄ ψ₄ : N₄ → ℝ}
  (a : T₃.IsSharedCutoff T₁ j₃₁ δa φ₃ φ₁) (b : T₂.IsSharedCutoff T₃ j₂₃ δb ψ₂ ψ₃)
  (c : T₄.IsSharedCutoff T₁ j₄₁ δc ψ₄ ψ₁) (d : T₂.IsSharedCutoff T₄ j₂₄ δd φ₂ φ₄)
  (h : ∀ y, ψ₂ y * φ₃ (j₂₃ y) = φ₂ y * ψ₄ (j₂₄ y) ∧
    (φ₂ y * ψ₄ (j₂₄ y) = 0 ∨ j₃₁ (j₂₃ y) = j₄₁ (j₂₄ y)))
include h

omit [BoundarylessManifold I₁ N₁] [SigmaCompactSpace N₁] [T2Space N₁] [T2Space N₂] [T2Space N₃]
  [T2Space N₄] in
private theorem cutLp_cutLp_eq (f : Lp W 2 T₁.volume) :
    b.cutLp W (a.cutLp W f) = d.cutLp W (c.cutLp W f) := by
  refine Lp.ext ?_
  filter_upwards [a.coeFn_cutLp_cutLp b f, c.coeFn_cutLp_cutLp d f] with y h1 h2
  obtain ⟨h3, h4⟩ := h y
  rw [h1, h2, h3]
  rcases h4 with h4 | h4
  · rw [h4, zero_smul, zero_smul]
  · rw [h4]

omit [BoundarylessManifold I₁ N₁] [SigmaCompactSpace N₁] [T2Space N₁] in
private theorem cutJets_cutJets_eq (ha : F₃.IsIdentification F₁ j₃₁)
    (hb : F₂.IsIdentification F₃ j₂₃) (hc : F₄.IsIdentification F₁ j₄₁)
    (hd : F₂.IsIdentification F₄ j₂₄) (J : F₁.jets) :
    b.cutJets hb (a.cutJets ha J) = d.cutJets hd (c.cutJets hc J) := by
  refine MetricBundle.jets_induction (isClosed_eq ((b.cutJets hb).continuous.comp
    (a.cutJets ha).continuous) ((d.cutJets hd).continuous.comp (c.cutJets hc).continuous))
      (fun J w _ hJ => Subtype.ext (MetricBundle.IsJet.eq
        (b.isJet_cutJets hb (a.isJet_cutJets ha hJ)) ?_)) J
  refine (congrArg (F₂.IsJet _) (funext fun y => ?_)).mp
    (d.isJet_cutJets hd (c.isJet_cutJets hc hJ))
  obtain ⟨h3, h4⟩ := h y
  rw [smul_smul, smul_smul, h3]
  rcases h4 with h4 | h4
  · rw [h4, zero_smul, zero_smul]
  · rw [h4]

end Square

namespace IsBundlePasting

variable (P : IsBundlePasting F₁ F₂ F₃ F₄ h₁ h₂ h₃ h₄ lower₁₃ lower₂₄ upper₁₄ upper₂₃)

/-- **The pieces of sections** of class `L²_1` over the four manifolds. -/
def jetExchange : Exchange ℝ F₁.jets F₂.jets F₃.jets F₄.jets where
  outer₁₃ := P.isSharedCutoff₁₃.cutJets P.isIdentification₁₃.symm
  outer₃₁ := P.isSharedCutoff₁₃.symm.cutJets P.isIdentification₁₃
  outer₂₄ := P.isSharedCutoff₂₄.cutJets P.isIdentification₂₄.symm
  outer₄₂ := P.isSharedCutoff₂₄.symm.cutJets P.isIdentification₂₄
  inner₁₄ := P.isSharedCutoff₁₄.cutJets P.isIdentification₁₄.symm
  inner₄₁ := P.isSharedCutoff₁₄.symm.cutJets P.isIdentification₁₄
  inner₂₃ := P.isSharedCutoff₂₃.cutJets P.isIdentification₂₃.symm
  inner₃₂ := P.isSharedCutoff₂₃.symm.cutJets P.isIdentification₂₃
  add₁ := P.isSharedCutoff₁₃.cutJets_symm_cutJets_add _ P.isSharedCutoff₁₄
    P.isIdentification₁₄.symm fun x => neckLeft_sq_add (h₁ x)
  add₂ := P.isSharedCutoff₂₄.cutJets_symm_cutJets_add _ P.isSharedCutoff₂₃
    P.isIdentification₂₃.symm fun x => neckLeft_sq_add (h₂ x)
  add₃ := P.isSharedCutoff₁₃.symm.cutJets_symm_cutJets_add _ P.isSharedCutoff₂₃.symm
    P.isIdentification₂₃ fun x => neckLeft_sq_add (h₃ x)
  add₄ := P.isSharedCutoff₂₄.symm.cutJets_symm_cutJets_add _ P.isSharedCutoff₁₄.symm
    P.isIdentification₁₄ fun x => neckLeft_sq_add (h₄ x)
  comm₁₂ := cutJets_cutJets_eq P.isSharedCutoff₁₃ P.isSharedCutoff₂₃.symm P.isSharedCutoff₁₄
    P.isSharedCutoff₂₄.symm P.neckLeft_mul_eq _ _ _ _
  comm₂₁ x := (cutJets_cutJets_eq P.isSharedCutoff₂₄ P.isSharedCutoff₁₄.symm P.isSharedCutoff₂₃
    P.isSharedCutoff₁₃.symm P.swap.neckLeft_mul_eq _ _ _ _ x).symm
  comm₃₄ := cutJets_cutJets_eq P.isSharedCutoff₁₃.symm P.isSharedCutoff₁₄ P.isSharedCutoff₂₃.symm
    P.isSharedCutoff₂₄ P.turn.neckLeft_mul_eq _ _ _ _
  comm₄₃ x := (cutJets_cutJets_eq P.isSharedCutoff₂₄.symm P.isSharedCutoff₂₃
    P.isSharedCutoff₁₄.symm P.isSharedCutoff₁₃ P.swap.turn.neckLeft_mul_eq _ _ _ _ x).symm

variable (W) in
/-- **The pieces of square integrable functions** on the four manifolds. -/
def lpExchange : Exchange ℝ (Lp W 2 T₁.volume) (Lp W 2 T₂.volume) (Lp W 2 T₃.volume)
    (Lp W 2 T₄.volume) where
  outer₁₃ := P.isSharedCutoff₁₃.cutLp W
  outer₃₁ := P.isSharedCutoff₁₃.symm.cutLp W
  outer₂₄ := P.isSharedCutoff₂₄.cutLp W
  outer₄₂ := P.isSharedCutoff₂₄.symm.cutLp W
  inner₁₄ := P.isSharedCutoff₁₄.cutLp W
  inner₄₁ := P.isSharedCutoff₁₄.symm.cutLp W
  inner₂₃ := P.isSharedCutoff₂₃.cutLp W
  inner₃₂ := P.isSharedCutoff₂₃.symm.cutLp W
  add₁ := P.isSharedCutoff₁₃.cutLp_symm_cutLp_add P.isSharedCutoff₁₄ fun x => neckLeft_sq_add (h₁ x)
  add₂ := P.isSharedCutoff₂₄.cutLp_symm_cutLp_add P.isSharedCutoff₂₃ fun x => neckLeft_sq_add (h₂ x)
  add₃ := P.isSharedCutoff₁₃.symm.cutLp_symm_cutLp_add P.isSharedCutoff₂₃.symm
    fun x => neckLeft_sq_add (h₃ x)
  add₄ := P.isSharedCutoff₂₄.symm.cutLp_symm_cutLp_add P.isSharedCutoff₁₄.symm
    fun x => neckLeft_sq_add (h₄ x)
  comm₁₂ := cutLp_cutLp_eq P.isSharedCutoff₁₃ P.isSharedCutoff₂₃.symm P.isSharedCutoff₁₄
    P.isSharedCutoff₂₄.symm P.neckLeft_mul_eq
  comm₂₁ x := (cutLp_cutLp_eq P.isSharedCutoff₂₄ P.isSharedCutoff₁₄.symm P.isSharedCutoff₂₃
    P.isSharedCutoff₁₃.symm P.swap.neckLeft_mul_eq x).symm
  comm₃₄ := cutLp_cutLp_eq P.isSharedCutoff₁₃.symm P.isSharedCutoff₁₄ P.isSharedCutoff₂₃.symm
    P.isSharedCutoff₂₄ P.turn.neckLeft_mul_eq
  comm₄₃ x := (cutLp_cutLp_eq P.isSharedCutoff₂₄.symm P.isSharedCutoff₂₃ P.isSharedCutoff₁₄.symm
    P.isSharedCutoff₁₃ P.swap.turn.neckLeft_mul_eq x).symm

variable {σ : (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
  {D₁ b₁ : F₁.jets →L[ℝ] Lp W 2 T₁.volume} {D₂ b₂ : F₂.jets →L[ℝ] Lp W 2 T₂.volume}
  {D₃ b₃ : F₃.jets →L[ℝ] Lp W 2 T₃.volume} {D₄ b₄ : F₄.jets →L[ℝ] Lp W 2 T₄.volume}

/-- The first and the third operator agree on the part below. -/
theorem isCompactOperator_outer₁₃ (hD₁ : D₁ = σ.compLpL 2 T₁.volume ∘L F₁.jetGradient + b₁)
    (hD₃ : D₃ = σ.compLpL 2 T₃.volume ∘L F₃.jetGradient + b₃)
    (hb : CommuteCut P.isIdentification₁₃.symm (neckLeft ∘ h₃) (neckLeft ∘ h₁) b₁ b₃) :
    IsCompactOperator (D₃ ∘L P.jetExchange.outer₁₃ - (P.lpExchange W).outer₁₃ ∘L D₁) :=
  P.isSharedCutoff₁₃.isCompactOperator_comp_cutJets_sub _ P.isCompact₁
    (fun _ hy => frameDeriv_neckLeft_comp P.contMDiff₁.continuous (not_le.1 hy)) hD₁ hD₃ (hb _)

/-- The first and the fourth operator agree on the part above. -/
theorem isCompactOperator_inner₁₄ (hD₁ : D₁ = σ.compLpL 2 T₁.volume ∘L F₁.jetGradient + b₁)
    (hD₄ : D₄ = σ.compLpL 2 T₄.volume ∘L F₄.jetGradient + b₄)
    (hb : CommuteCut P.isIdentification₁₄.symm (neckLeft ∘ fun x => -h₄ x)
      (neckLeft ∘ fun x => -h₁ x) b₁ b₄) :
    IsCompactOperator (D₄ ∘L P.jetExchange.inner₁₄ - (P.lpExchange W).inner₁₄ ∘L D₁) :=
  P.isSharedCutoff₁₄.isCompactOperator_comp_cutJets_sub _ P.isCompact₁
    (fun _ hy => frameDeriv_neckLeft_comp P.contMDiff₁.continuous.neg
      ((not_le.1 hy).trans_eq (abs_neg _).symm)) hD₁ hD₄ (hb _)

/-- The second and the third operator agree on the part above. -/
theorem isCompactOperator_inner₂₃ (hD₂ : D₂ = σ.compLpL 2 T₂.volume ∘L F₂.jetGradient + b₂)
    (hD₃ : D₃ = σ.compLpL 2 T₃.volume ∘L F₃.jetGradient + b₃)
    (hb : CommuteCut P.isIdentification₂₃.symm (neckLeft ∘ fun x => -h₃ x)
      (neckLeft ∘ fun x => -h₂ x) b₂ b₃) :
    IsCompactOperator (D₃ ∘L P.jetExchange.inner₂₃ - (P.lpExchange W).inner₂₃ ∘L D₂) :=
  P.isSharedCutoff₂₃.isCompactOperator_comp_cutJets_sub _ P.isCompact₂
    (fun _ hy => frameDeriv_neckLeft_comp P.contMDiff₂.continuous.neg
      ((not_le.1 hy).trans_eq (abs_neg _).symm)) hD₂ hD₃ (hb _)

/-- The second and the fourth operator agree on the part below. -/
theorem isCompactOperator_outer₂₄ (hD₂ : D₂ = σ.compLpL 2 T₂.volume ∘L F₂.jetGradient + b₂)
    (hD₄ : D₄ = σ.compLpL 2 T₄.volume ∘L F₄.jetGradient + b₄)
    (hb : CommuteCut P.isIdentification₂₄.symm (neckLeft ∘ h₄) (neckLeft ∘ h₂) b₂ b₄) :
    IsCompactOperator (D₄ ∘L P.jetExchange.outer₂₄ - (P.lpExchange W).outer₂₄ ∘L D₂) :=
  P.isSharedCutoff₂₄.isCompactOperator_comp_cutJets_sub _ P.isCompact₂
    (fun _ hy => frameDeriv_neckLeft_comp P.contMDiff₂.continuous (not_le.1 hy)) hD₂ hD₄ (hb _)

/-- **Cutting and pasting of indices.** -/
theorem index_add_index [CompleteSpace W]
    (hD₁ : D₁ = σ.compLpL 2 T₁.volume ∘L F₁.jetGradient + b₁)
    (hD₂ : D₂ = σ.compLpL 2 T₂.volume ∘L F₂.jetGradient + b₂)
    (hD₃ : D₃ = σ.compLpL 2 T₃.volume ∘L F₃.jetGradient + b₃)
    (hD₄ : D₄ = σ.compLpL 2 T₄.volume ∘L F₄.jetGradient + b₄)
    (hb₁₃ : CommuteCut P.isIdentification₁₃.symm (neckLeft ∘ h₃) (neckLeft ∘ h₁) b₁ b₃)
    (hb₂₄ : CommuteCut P.isIdentification₂₄.symm (neckLeft ∘ h₄) (neckLeft ∘ h₂) b₂ b₄)
    (hb₁₄ : CommuteCut P.isIdentification₁₄.symm (neckLeft ∘ fun x => -h₄ x)
      (neckLeft ∘ fun x => -h₁ x) b₁ b₄)
    (hb₂₃ : CommuteCut P.isIdentification₂₃.symm (neckLeft ∘ fun x => -h₃ x)
      (neckLeft ∘ fun x => -h₂ x) b₂ b₃)
    (hf₁ : IsFredholm D₁) (hf₂ : IsFredholm D₂) (hf₃ : IsFredholm D₃) (hf₄ : IsFredholm D₄) :
    D₁.toLinearMap.index + D₂.toLinearMap.index = D₃.toLinearMap.index + D₄.toLinearMap.index :=
  P.jetExchange.index_add_index (P.lpExchange W) hf₁ hf₂ hf₃ hf₄
    (P.isCompactOperator_outer₁₃ hD₁ hD₃ hb₁₃) (P.isCompactOperator_inner₁₄ hD₁ hD₄ hb₁₄)
    (P.isCompactOperator_inner₂₃ hD₂ hD₃ hb₂₃) (P.isCompactOperator_outer₂₄ hD₂ hD₄ hb₂₄)

end IsBundlePasting

end FurtherProofs.InstantonKnot
