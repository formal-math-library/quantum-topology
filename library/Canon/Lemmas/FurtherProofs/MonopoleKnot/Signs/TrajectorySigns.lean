/-
The sign of a trajectory is the product of the signs of its borders.
-/
import Canon.Lemmas.Supplements.Monopole.GluingSign
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedBorders
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.CornerSigns

/-!
# The sign of a trajectory

The sign of a trajectory compares its border with the borders which orient its two ends.  Let
coherent signs be given for the operators over the cylinder, after a small exponential weight, which
are the complex signs where the operators are complex linear.  Then each border has a sign, and the
sign of the trajectory is their product.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.eventually_isGluingSign_iff`
-/

open Set Module Filter Topology UniformSpace MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff

universe u

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

private theorem tendsto_coe_add_bot {l : Filter ℝ} :
    Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
  tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm

private theorem tendsto_coe_add_top {l : Filter ℝ} :
    Tendsto (fun t : ℝ => (t : EReal) + ⊤) l (𝓝 ⊤) :=
  tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm

section Paths

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {γ : EReal → BlownUp Y}

/-- The linearised operator along a path is not switched. -/
theorem switchedOperator_top_zero : switchedOperator he u q γ ⊤ 0 =
    pathOperator he u q (fun t : ℝ => γ t) fun _ => 0 := by
  simp only [switchedOperator, add_zero, EReal.coe_add_top]
  rfl

theorem switchedOperator_bot_zero : switchedOperator he u q γ ⊥ 0 =
    pathOperator he u q (fun t : ℝ => γ t) fun _ => 1 := by
  simp only [switchedOperator, add_zero, EReal.add_bot]
  rfl

theorem switchedOperator_zero_bot : switchedOperator he u q γ 0 ⊥ = endOperator he u q (γ ⊥) := by
  simp only [switchedOperator, add_zero, EReal.add_bot]
  rfl

theorem switchedOperator_zero_top : switchedOperator he u q γ 0 ⊤ = endOperator he u q (γ ⊤) := by
  simp only [switchedOperator, add_zero, EReal.coe_add_top]
  rfl

private theorem even_of_isComplexEndFraming {γ : ℝ → BlownUp Y}
    {c : Border (ExtendedPath Y) (ExtendedPath Y)} (hc : IsComplexEndFraming he u q γ c) :
    Even c.m ∧ Even c.n := by
  obtain ⟨k, l, ψ, Q, M, rfl, -⟩ := hc
  exact ⟨even_two.mul_left k, even_two.mul_left l⟩

end Paths

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {γ : EReal → BlownUp D.Slice} {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {K N : EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {k' : EReal → EReal → End ℝ (FrameFields D.isLocalFrameOn SpinorPair)}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- **Complex framings exist.** -/
theorem exists_isComplexEndFraming (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v) :
    ∃ c, IsComplexEndFraming D.isLocalFrameOn D.field q (fun t : ℝ => γ t) c := by
  obtain ⟨δ, ⟨h2, h3⟩, hδ⟩ := (((eventually_realises_cylinderOperator h₀ h₁ h h').and
    (eventually_isFraming_zero h₀ h₁ h h')).and self_mem_nhdsWithin).exists
  obtain ⟨h4, h5⟩ := h2 hδ ⊥ 0
  have hQ {δ : ℝ} (l) (hl : l ∈ evalForms D.Slice) :
      IsLinearMap ℝ fun v : slowPaths D.Slice δ => l v :=
    ⟨fun v w => (isLinearMap_of_mem_evalForms hl).map_add v w,
      fun c v => (isLinearMap_of_mem_evalForms hl).map_smul c v⟩
  obtain ⟨b, hb⟩ := h5.exists_isFraming h4 hQ fun v _ hv => eq_zero_of_evalForms hv
  have hJ := isLinearMap_extendedI (he := D.isLocalFrameOn) (u := D.field)
  simp only [IsComplexEndFraming, ← switchedOperator_bot_zero]
  exact exists_isComplexFraming (h3 _ _ hb) (switchedOperator_eq_iff h₀ h₁ ⊥ 0).1
    ⟨fun v w => funext fun t => hJ.map_add _ _, fun c v => funext fun t => hJ.map_smul _ _⟩
    (fun v hv => extendedI_mem_slowPaths hn D.field_ne_zero hv)
    (fun v _ => funext fun t => extendedI_extendedI D.field_ne_zero (v t))
    (fun v hv => h₀.switchedOperator_extendedI D.field_ne_zero 0 hv) hQ
    (fun v _ hv => eq_zero_of_evalForms hv) fun l hl => neg_comp_extendedI_mem_evalForms hl

/-- Complex framings on the paths with a small rate have the sign one. -/
private theorem hasSign_complexSigns (h₀ : HaveOperators q γ hn 0 K)
    (h₁ : HaveOperators q γ hn 1 N)
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B) {δ : ℝ} (hδ : 0 < δ)
    (hL : (D.cylinderOperator B δ ⊥ 0).IsFredholm)
    (hR : (D.slowSpaces hδ (hasRates_mul δ)).Realises
      (switchedOperator D.isLocalFrameOn D.field q γ ⊥ 0) (D.cylinderOperator B δ ⊥ 0))
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : c.IsComplexFraming (switchedOperator D.isLocalFrameOn D.field q γ ⊥ 0)
      (fun v t => extendedI D.isLocalFrameOn D.field (v t))
      (fun v t => extendedI D.isLocalFrameOn D.field (v t)) (slowPaths D.Slice δ)
      (slowPaths D.Slice δ) (evalForms D.Slice)) :
    (D.slowSpaces hδ (hasRates_mul δ)).HasSign (D.cylinderOperator B δ ⊥ 0)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1 := by
  have h2 := isComplexTerm_weightedTerm h₀ h₁ h δ 0
  rw [cylinderOperator_eq] at hL hR ⊢
  have h3 := (isSquareSpace_slowSections hδ (hasRates_mul δ)).hasSign_complexSigns
    D.isComplexField (hasRates_mul δ).contDiff D.isParallelSymbol_slicePairSymbol
      inner_slicePairSymbol slicePairSymbol_slicePairSymbol h2 hL hR (c := c)
        (Q₀ := evalForms D.Slice) (J := fun v t => extendedI D.isLocalFrameOn D.field (v t))
  refine h3 (fun u => ⟨⟨_, extendedI_mem_slowPaths hn D.field_ne_zero u.2⟩, rfl, fun t => ?_⟩) hc
  refine (sections_sectionEquiv (v := slowSections D.isLocalFrameOn δ u t) ?_).symm
  rw [coe_slowSections, extendedSection.symm_apply_apply]
  rfl

/-- **Complex framings have the sign one** after a small weight. -/
theorem eventually_isSigned_complexSigns (h₀ : HaveOperators q γ hn 0 K)
    (h₁ : HaveOperators q γ hn 1 N)
    (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
    (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
      ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsComplexEndFraming D.isLocalFrameOn D.field q (fun t : ℝ => γ t) c) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ, IsSigned hδ (D.cylinderOperator B δ ⊥ 0)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1 := by
  rw [IsComplexEndFraming, ← switchedOperator_bot_zero] at hc
  obtain ⟨k, l, ψ, Q, M, hc', hQ, hf⟩ := hc
  filter_upwards [eventually_realises_cylinderOperator h₀ h₁ h h',
    eventually_gains_switchedOperator h₀ h₁ h h',
    eventually_all.2 fun j => eventually_mem_slowPaths (hf.1 j)] with δ h2 h3 h4 hδ
  obtain ⟨h5, h6⟩ := h2 hδ ⊥ 0
  exact ⟨hf.2.1, hasSign_complexSigns h₀ h₁ h hδ h5 h6 ⟨k, l, ψ, Q, M, hc',
    fun v hv => hQ v (slowPaths_le hδ.le hv), (h3 ⊥ 0).isFraming (slowPaths_le hδ.le) hf h4⟩⟩

/-- Operators which depend on two times are compared by the signs of their limits. -/
theorem cylinderOperator_mem {δ : ℝ} {p q p₀ q₀ p₁ q₁ : EReal}
    (hp : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₀))
    (hq : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₀))
    (hp' : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₁))
    (hq' : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₁)) {β₀ β₁ : D.ZeroTerm}
    (h₀ : β₀ = D.sliceTerms B δ (p₀, q₀)) (h₁ : β₁ = D.sliceTerms B δ (p₁, q₁)) :
    D.cylinderOperator B δ p q ∈ D.cylinderOperators β₀ β₁ := by
  subst h₀ h₁
  exact diagonalOperator_mem rfl hp hq hp' hq'

/-- Signs of borders are units. -/
private theorem IsSigned.isUnit {δ : ℝ} {hδ : 0 < δ} {𝓛 : Type*} {β : 𝓛 → D.ZeroTerm}
    {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    {x y : 𝓛} {p q : EReal} {b : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)} {s : ℤ}
    (hb : IsSigned hδ (D.cylinderOperator B δ p q) (σ x y) b s) (hσ : D.AreSigns β σ)
    (h : D.cylinderOperator B δ p q ∈ D.cylinderOperators (β x) (β y)) : IsUnit s :=
  .of_mul_eq_one _ (hb.hasSign.mul_self (hσ.orients x y) h)

/-- The sign of a complex framing for signs which are multiples of the complex signs. -/
private theorem IsSigned.of_complexSigns {δ : ℝ} {hδ : 0 < δ} {β₀ β₁ : D.ZeroTerm}
    {σ : BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    {c : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsSigned hδ (D.cylinderOperator B δ ⊥ 0)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1)
    (h₀ : β₀ = D.sliceTerms B δ (⊥, ⊤)) (h₁ : β₁ = D.sliceTerms B δ (⊥, ⊥)) {e : ℤ}
    (h : IsMultiple e (D.cylinderOperators β₀ β₁)
      (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) σ) :
    IsSigned hδ (D.cylinderOperator B δ ⊥ 0) σ c e :=
  ⟨hc.mem_evalForms, mul_one e ▸ hc.hasSign.of_isMultiple (cylinderOperator_mem
    tendsto_coe_add_bot (tendsto_coe_add_atTop EReal.zero_ne_bot) tendsto_coe_add_bot
      (tendsto_coe_add_atBot EReal.zero_ne_top) h₀ h₁) h⟩

section Framings

variable (h₀ : HaveOperators q γ hn 0 K) (h₁ : HaveOperators q γ hn 1 N)
  (h : IsSquareTerm hT (fun a b => K b + switchTime a • (N b - K b)) B)
  (h' : ∀ a b (v : FrameFields D.isLocalFrameOn SpinorPair),
    ContinuousLinearMap.adjoint (B (a, b)) v = k' a b v)
  (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
  {b f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
  (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
    (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
  (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))
  (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))

include h₀ h₁ h h' hb hf hg in
/-- The borders of a path and of its ends have signs after a small weight. -/
private theorem eventually_exists_isSigned₃ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ σ₁ σ₂,
    (∃ s, IsSigned hδ (D.cylinderOperator B δ ⊤ 0) σ b s) ∧
    (∃ s, IsSigned hδ (D.cylinderOperator B δ 0 ⊥) σ₁ f s) ∧
      ∃ s, IsSigned hδ (D.cylinderOperator B δ 0 ⊤) σ₂ g s := by
  rw [← switchedOperator_top_zero] at hb
  rw [← switchedOperator_zero_bot] at hf
  rw [← switchedOperator_zero_top] at hg
  filter_upwards [eventually_exists_isSigned h₀ h₁ h h' _ _ hb,
    eventually_exists_isSigned h₀ h₁ h h' _ _ hf, eventually_exists_isSigned h₀ h₁ h h' _ _ hg]
    with δ h1 h2 h3 hδ σ σ₁ σ₂ using ⟨h1 hδ σ, h2 hδ σ₁, h3 hδ σ₂⟩

include h₀ h₁ h h' hgap hb hf hg

/-- Complex framings glue with the same sign. -/
private theorem gluesWithSign_iff {c c' : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
    (hc : IsComplexEndFraming D.isLocalFrameOn D.field q (fun t : ℝ => γ t) c)
    (hc' : IsComplexEndFraming D.isLocalFrameOn D.field q (fun t : ℝ => γ t) c') (s : ℤ) :
    GluesWithSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b c f g s ↔
      GluesWithSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b c' f g s := by
  have h2 := eventually_gluesWithSign_iff.{0} h₀ h₁ h h' hgap
  have h3 := eventually_exists_areSigns h h' (𝓛 := Bool × Bool)
    fun z => (cond z.1 ⊤ ⊥, cond z.2 ⊤ ⊥)
  have h4 := eventually_exists_isSigned₃ h₀ h₁ h h' hb hf hg
  have h5 := eventually_isSigned_complexSigns h₀ h₁ h h' hc
  have h6 := eventually_isSigned_complexSigns h₀ h₁ h h' hc'
  obtain ⟨δ, ⟨h2, h3⟩, ⟨h4, h5⟩, h6, hδ⟩ :=
    ((h2.and h3).and ((h4.and h5).and (h6.and self_mem_nhdsWithin))).exists
  obtain ⟨σ, hσ⟩ := h3
  obtain ⟨e, h7⟩ := hσ.exists_isMultiple (s := (false, true)) (t := (false, false))
    (isComplexTerm_sliceTerms h₀ h₁ h δ ⊤) (isComplexTerm_sliceTerms h₀ h₁ h δ ⊥)
  obtain ⟨⟨sb, hsb⟩, ⟨sf, hsf⟩, sg, hsg⟩ := h4 hδ (σ (true, true) (true, false))
    (σ (true, false) (false, false)) (σ (true, true) (false, true))
  have h8 {c} (hc : IsComplexEndFraming D.isLocalFrameOn D.field q (fun t : ℝ => γ t) c)
      (hs : IsSigned hδ (D.cylinderOperator B δ ⊥ 0)
        (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) c 1) :=
    h2 hδ hσ (x := (true, false)) (x' := (false, false)) (y := (true, true)) (y' := (false, true))
      rfl rfl rfl rfl hsb (hs.of_complexSigns rfl rfl h7) hsf hsg (even_of_isComplexEndFraming hc).1
        (even_of_isComplexEndFraming hc).2 s
  exact (h8 hc (h5 hδ)).trans (h8 hc' (h6 hδ)).symm

/-- **The sign of a path** is the product of the signs of its borders. -/
theorem eventually_isGluingSign_iff :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type u} {β : 𝓛 → D.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets
        (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns β σ → ∀ {x x' y y' : 𝓛}, β x = D.sliceTerms B δ (⊤, ⊥) →
      β x' = D.sliceTerms B δ (⊥, ⊥) → β y = D.sliceTerms B δ (⊤, ⊤) →
      β y' = D.sliceTerms B δ (⊥, ⊤) →
      ∀ {e sb sf sg : ℤ}, IsMultiple e (D.cylinderOperators (β y') (β x'))
          (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) (σ y' x') →
        IsSigned hδ (D.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
        IsSigned hδ (D.cylinderOperator B δ 0 ⊤) (σ y y') g sg → ∀ s,
          IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b f g s ↔
            s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (e * sg)) := by
  refine (exists_isComplexEndFraming h₀ h₁ h h').elim fun c hc => ?_
  refine ((eventually_gluesWithSign_iff.{u} h₀ h₁ h h' hgap).and
    (eventually_isSigned_complexSigns h₀ h₁ h h' hc)).mono fun δ hδ' => ?_
  have h2 := hδ'.1
  have h3 := hδ'.2
  intro hδ 𝓛 β σ hσ x x' y y' hx hx' hy hy' e sb sf sg h4 hsb hsf hsg s
  have hsc := (h3 hδ).of_complexSigns hy' hx' h4
  have h6 (c') (hc' : IsComplexEndFraming D.isLocalFrameOn D.field q (fun t : ℝ => γ t) c') (s) :
      GluesWithSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b c' f g s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (e * sg)) :=
    (gluesWithSign_iff h₀ h₁ h h' hgap hb hf hg hc' hc s).trans (h2 hδ hσ hx hx' hy hy' hsb hsc
      hsf hsg (even_of_isComplexEndFraming hc).1 (even_of_isComplexEndFraming hc).2 s)
  have h7 : IsUnit ((-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (e * sg))) := by
    have t0 := tendsto_coe_add_atTop EReal.zero_ne_bot
    have t1 := tendsto_coe_add_atBot EReal.zero_ne_top
    have ub := hsb.isUnit hσ (cylinderOperator_mem tendsto_coe_add_top t0 tendsto_coe_add_top t1
      hy hx)
    have uf := hsf.isUnit hσ (cylinderOperator_mem t0 tendsto_coe_add_bot t1 tendsto_coe_add_bot
      hx hx')
    have uc := hsc.isUnit hσ (cylinderOperator_mem tendsto_coe_add_bot t0 tendsto_coe_add_bot t1
      hy' hx')
    have ug := hsg.isUnit hσ (cylinderOperator_mem t0 tendsto_coe_add_top t1 tendsto_coe_add_top
      hy hy')
    exact (isUnit_one.neg.pow _).mul ((ub.mul uf).mul (uc.mul ug))
  constructor
  · rintro ⟨-, ⟨c', hc', h8⟩, -⟩
    exact (h6 c' hc' s).1 h8
  · rintro rfl
    exact ⟨h7, ⟨c, hc, (h6 c hc _).2 rfl⟩, fun c' τ hc' _ h8 => (h6 c' hc' τ).1 h8⟩

end Framings

end SliceDatum

end FurtherProofs.MonopoleKnot
