/-
Complex orientations along families of complex linear operators over an orbifold.
-/
import Canon.Lemmas.Supplements.DeterminantLine.ComplexFraming
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlidingTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowFramings

/-!
# Families of complex linear operators

The terms of a family of operators on slow paths over a closed three-orbifold depend on two times.
If all of them are complex linear, then the operators at the limits of the first time have complex
orientations.  Transport along the family carries one of these orientations to the other.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.IsFamily.slidesWithSign_iff_relSign`: the sign of
  transport of framings is the product of their signs relative to complex framings.
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.exists_equiv_ray_of_comm`: **complex orientations
  slide.**
-/

open scoped BoundedContinuousFunction Manifold Topology
open Filter MeasureTheory Module Set
open SingularInstanton (Border relSign relSign_comm relSign_self)

noncomputable section

namespace FurtherProofs.Orbifold.SlowOperators

set_option maxSynthPendingDepth 3

open FarTopology.InstantonClosed (isUnit_relSign)
open FloerAnalysis.Orientation (relSign_trans)
open Supplements.DeterminantLine (IsComplexOrientation IsInducedBy Line exists_isInducedBy
  existsUnique_equiv_ray_of_sign isInducedBy_iff_isComplexOrientation)
open InstantonKnot (BorderFunction ImaginaryForm cylinderSymbol diagonal diagonal_apply
  fasterPart_le hessianMap_hessianMap inner_pairSymbol isFraming_of_isComplexFraming pairSymbol
  tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal)
open SliceDatum (AreCoherentSigns)

/-- The signs of framings relative to two given ones relate the orientations of two determinant
lines by exactly one bijection. -/
private theorem exists_equiv_ray_of_relSign {U T : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] {U₀ : Submodule ℝ U} {T₀ : Submodule ℝ T} {Q₀ : Set (U → ℝ)}
    {A B : U → T} (hA : IsLinearMap ℝ fun u : U₀ => A u) (hB : IsLinearMap ℝ fun u : U₀ => B u)
    (hQ : ∀ q ∈ Q₀, (fun u => -q u) ∈ Q₀) (h0 : (fun _ => 0) ∈ Q₀) {b₀ c₀ : Border U T}
    (hb₀ : b₀.IsFraming A U₀ T₀ Q₀) (hc₀ : c₀.IsFraming B U₀ T₀ Q₀)
    {P : Border U T → Border U T → Prop}
    (hP : ∀ {b c}, b.IsFraming A U₀ T₀ Q₀ → c.IsFraming B U₀ T₀ Q₀ →
      (P b c ↔ 1 = relSign A U₀ T₀ Q₀ b b₀ * relSign B U₀ T₀ Q₀ c c₀)) :
    ∃ e : Ray ℝ (Line hA T₀) ≃ Ray ℝ (Line hB T₀),
      (∀ o, IsInducedBy c₀ (e o) ↔ IsInducedBy b₀ o) ∧
      ∀ e' : Ray ℝ (Line hA T₀) ≃ Ray ℝ (Line hB T₀), (∀ {b c o}, b.IsFraming A U₀ T₀ Q₀ →
        c.IsFraming B U₀ T₀ Q₀ → IsInducedBy b o → (IsInducedBy c (e' o) ↔ P b c)) ↔ e' = e := by
  let s (b c : Border U T) : ℤˣ :=
    if 1 = relSign A U₀ T₀ Q₀ b b₀ * relSign B U₀ T₀ Q₀ c c₀ then 1 else -1
  have hs {b c} (hb : b.IsFraming A U₀ T₀ Q₀) (hc : c.IsFraming B U₀ T₀ Q₀) :
      (s b c : ℤ) = relSign A U₀ T₀ Q₀ b b₀ * relSign B U₀ T₀ Q₀ c c₀ := by
    have h := (isUnit_relSign hA hb hb₀).mul (isUnit_relSign hB hc hc₀)
    rcases Int.isUnit_iff.1 h with h | h <;> simp [s, h]
  have h1 {b b' : Border U T} (hb : b.IsFraming A U₀ T₀ Q₀) (hb' : b'.IsFraming A U₀ T₀ Q₀) :=
    relSign_trans hA hb hb₀ hb'
  have h2 {c c' : Border U T} (hc : c.IsFraming B U₀ T₀ Q₀) (hc' : c'.IsFraming B U₀ T₀ Q₀) :=
    relSign_trans hB hc hc₀ hc'
  have h3 {b c} (hb : b.IsFraming A U₀ T₀ Q₀) (hc : c.IsFraming B U₀ T₀ Q₀) :
      P b c ↔ s b c = 1 := by
    rw [hP hb hc, ← hs hb hc, ← Units.val_one, Units.val_inj, eq_comm]
  obtain ⟨e, he, hu⟩ := existsUnique_equiv_ray_of_sign hA hB hQ h0 hb₀ hc₀ (s := s)
    fun {b c b' c'} hb hc hb' hc' => by
      rw [Units.val_mul, hs hb hc, hs hb' hc', ← h1 hb hb', ← h2 hc hc', relSign_comm hA (f := b₀),
        relSign_comm hB (f := c₀)]
      ring
  have h4 := (h3 hb₀ hc₀).1 ((hP hb₀ hc₀).2 (by
    rw [relSign_self hb₀ U₀.zero_mem T₀.zero_mem hA.map_zero,
      relSign_self hc₀ U₀.zero_mem T₀.zero_mem hB.map_zero, mul_one]))
  refine ⟨e, fun o => ⟨fun h => ?_, fun h => (he hb₀ hc₀ h).2 h4⟩, fun e' => ⟨fun h => hu e'
    fun hb hc ho => (h hb hc ho).trans (h3 hb hc), ?_⟩⟩
  · obtain ⟨o', ho'⟩ := exists_isInducedBy (hD := hA) (f := b₀) ⟨hb₀.1, fun _ => trivial, hb₀.2.2⟩
    exact e.injective (h.unique hc₀ ((he hb₀ hc₀ ho').2 h4)) ▸ ho'
  · rintro rfl
    exact fun hb hc ho => (he hb hc ho).trans (h3 hb hc).symm

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth} {X : Type*} [AddCommGroup X]
  [Module ℝ X] {𝒮 : SlowOperators hv X}
  {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X}

/-- The operators over the cylinder have the limits of their terms. -/
private theorem line_mem_lines {p q p₀ q₀ p₁ q₁ : EReal} {β₀ β₁ : N.ZeroTerm} {δ : ℝ}
    (h₀ : β₀ = K (p₀, q₀) - δ • .id ℝ _) (h₁ : β₁ = K (p₁, q₁) - δ • .id ℝ _)
    (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₁)) :
    N.line (diagonal K p q - .const ℝ (δ • .id ℝ _)) ∈ N.lines (-1) β₀ β₁ := by
  subst h₀ h₁
  refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
  · exact ((tendsto_diagonal hp₀ hq₀).comp tendsto_neg_atBot_atTop).sub_const _
  · exact ((tendsto_diagonal hp₁ hq₁).comp tendsto_neg_atTop_atBot).sub_const _

private theorem hasSign_iff {δ : ℝ} {hδ : 0 < δ} {L} {σ : BorderFunction _ _} {b : Border X X}
    {s : ℤ} : (𝒮.fasterSpaces hδ).HasSign L σ b s ↔
      (IsSlowSpace.fasterSpaces (𝒮.isSlowSpace N.solvableOperator) hδ).HasSign L σ b s :=
  .rfl

variable (h : 𝒮.IsFamily k k' K D)
  (hJ : ∀ (p q : EReal) (u : SmoothSection N.bundle.imaginaryPairs),
    (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
        k p q (hv.isComplexField.sections u) =
      hv.isComplexField.sections ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k p q u))
  {b b₀ c c₀ f g : Border X X}

include h hJ

/-- The limits of complex linear operators have coherent signs. -/
private theorem IsFamily.eventually_exists_areCoherentSigns {ι : Type} [Finite ι]
    (z : ι → EReal × EReal) [Nonempty ι] : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, AreCoherentSigns v
      (fun i => K (z i) - δ • .id ℝ _) univ σ := by
  have h1 (z : EReal × EReal) : v.complexPart (K z) = K z := by
    simpa [diagonal_apply] using h.complexPart_diagonal (p := z.1) (q := z.2)
      (fun t u => hJ _ _ u) 0
  refine (eventually_all.2 fun i => SliceDatum.eventually_isInvertible_line_sub_smul
    (K (z i))).mono fun δ hδ => SliceDatum.exists_areCoherentSigns hδ (fun i _ => ?_) univ_nonempty
  rw [← h1]
  exact QuaternionBundle.Cobordism.line_sub_comp_jetStructure v _ δ

omit hJ in
/-- The relative sign of two framings is the product of their signs. -/
private theorem IsFamily.eventually_relSign_eq {p q p₀ q₀ p₁ q₁ : EReal}
    (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₁))
    (hb : b.IsFraming (D p q) 𝒮.space 𝒮.space 𝒮.forms)
    (hb₀ : b₀.IsFraming (D p q) 𝒮.space 𝒮.space 𝒮.forms) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {σ}, AreLineSigns
        (Ψ := N.frame.earlyEnd) (F := N.bundle.imaginaryPairs) (cylinderSymbol pairSymbol) (.id ℝ _)
          (.id ℝ _) N.bundle.imaginaryPairs.isIdentification_translate γ σ →
      ∀ {i j : 𝓛} {s s₀ : ℤ}, γ i = K (p₀, q₀) - δ • .id ℝ _ → γ j = K (p₁, q₁) - δ • .id ℝ _ →
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) (σ i j) b s →
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q) (σ i j) b₀ s₀ →
          relSign (D p q) 𝒮.space 𝒮.space 𝒮.forms b b₀ = s * s₀ :=
  h.eventually_realises.mono fun _ h1 hδ _ _ _ hσ i j _ _ hi hj hs hs₀ =>
    relSign_eq_mul_of_hasSign fasterPart_le (h1 hδ p q).symm (hσ.orients i j)
      (slidingOperator_mem hi hj hp₀ hq₀ hp₁ hq₁)
      (fun _ hq => ((𝒮.isLinearMap hq).mk' _ ∘ₗ Submodule.subtype _).isLinear) hb hb₀ hs hs₀

/-- Complex framings have the coherent sign one. -/
private theorem IsFamily.eventually_hasSign_one_of_areCoherentSigns {p q p₀ q₀ p₁ q₁ : EReal}
    (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₁))
    (hb₀ : b₀.IsComplexFraming (D p q) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, AreCoherentSigns v γ univ σ →
      ∀ {i j : 𝓛}, γ i = K (p₀, q₀) - δ • .id ℝ _ → γ j = K (p₁, q₁) - δ • .id ℝ _ →
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ p q)
          ((σ i j).carried N.bundle.toPairJets (toPairs N.frame)) b₀ 1 :=
  (h.eventually_hasSign_one (fun _ _ => hJ _ _ _) hb₀).mono fun _ h1 hδ _ _ _ hσ i j hi hj =>
    hasSign_iff.2 (hasWeightedSign_iff.1 (h1 hδ fun _ _ R hR =>
      hσ.isMultiple (mem_univ i) (mem_univ j) R (mem_of_eq_of_mem (mem_singleton_iff.1 hR)
        (line_mem_lines hi hj hp₀ hq₀ hp₁ hq₁))))

omit hJ in
/-- The transported sign of framings of operators whose terms depend on two times. -/
private theorem IsFamily.eventually_slidesWithSign_iff {O : ℝ → ℝ → X → X}
    (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
    (hb : ∀ k, (fun u => b.Q u k) ∈ 𝒮.forms) (hc : ∀ k, (fun u => c.Q u k) ∈ 𝒮.forms)
    (hf : ∀ k, (fun u => f.Q u k) ∈ 𝒮.forms) (hg : ∀ k, (fun u => g.Q u k) ∈ 𝒮.forms)
    (hf' : Even f.m ∧ Even f.n) (hg' : Even g.m ∧ Even g.n) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {σ}, AreLineSigns
        (Ψ := N.frame.earlyEnd) (F := N.bundle.imaginaryPairs) (cylinderSymbol pairSymbol) (.id ℝ _)
          (.id ℝ _) N.bundle.imaginaryPairs.isIdentification_translate γ σ →
      ∀ {x x' y y' : 𝓛}, γ x = K (⊤, ⊥) - δ • .id ℝ _ → γ x' = K (⊥, ⊥) - δ • .id ℝ _ →
      γ y = K (⊤, ⊤) - δ • .id ℝ _ → γ y' = K (⊥, ⊤) - δ • .id ℝ _ → ∀ {r t : ℤ},
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ ⊤ 0) (σ y x) b r →
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ ⊥ 0) (σ y' x') c t →
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ 0 ⊥) (σ x x') f 1 →
        (𝒮.fasterSpaces hδ).HasSign (slidingOperator pairSymbol K δ 0 ⊤) (σ y y') g 1 →
        ∀ s, SlidesWithSign O 𝒮.shift 𝒮.space 𝒮.forms b f c g s ↔ s = r * t := by
  refine (𝒮.exists_areLocalForms N.solvableOperator).elim fun m hQ => ?_
  have h1 := (IsSlidingTerm.eventually_slidesWithSign_iff h.isSlidingTerm h.adjoint_coe
    N.hasSmoothCore (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) hQ (τ := 𝒮.shift)
    (fun c u w => 𝒮.eq_shift) (fun q hq c => 𝒮.comp_shift_mem c hq) (fun u hu => 𝒮.eq_zero hu)
    𝒮.isTimeShift hO).mono fun δ h (hδ : 0 < δ) (𝓛 : Type) => @h hδ 𝓛
  refine h1.mono fun δ h2 hδ 𝓛 γ σ hσ x x' y y' hx hx' hy hy' r t hr ht h3 h4 s => ?_
  have h5 := h2 hδ 𝓛 hσ hx hx' hy hy' (hasSign_iff.1 hr) (hasSign_iff.1 ht) (hasSign_iff.1 h3)
    (hasSign_iff.1 h4) hb hc hf hg
    (((hf'.1.add hf'.2).mul_left _).add ((hg'.1.add hg'.2).mul_left _)) s
  rwa [mul_one, mul_one] at h5

/-- **The sign of transport** along complex linear operators is the product of the signs of the two
framings at the limits of the first time relative to complex framings, if the other two framings are
complex. -/
theorem IsFamily.slidesWithSign_iff_relSign {O : ℝ → ℝ → X → X} (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
    (hb : b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hb₀ : b₀.IsComplexFraming (D ⊤ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hc : c.IsFraming (D ⊥ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hc₀ : c₀.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hf : f.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hg : g.IsComplexFraming (D 0 ⊤) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) (s : ℤ) :
    SlidesWithSign O 𝒮.shift 𝒮.space 𝒮.forms b f c g s ↔
      s = relSign (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms b b₀ *
        relSign (D ⊥ 0) 𝒮.space 𝒮.space 𝒮.forms c c₀ := by
  have t₁ {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊤) l (𝓝 ⊤) :=
    tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm
  have t₂ {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  have t₃ := tendsto_coe_add_atTop EReal.zero_ne_bot
  have t₄ := tendsto_coe_add_atBot EReal.zero_ne_top
  have hb' := isFraming_of_isComplexFraming hb₀
  have hc' := isFraming_of_isComplexFraming hc₀
  have hf' := isFraming_of_isComplexFraming hf
  have hg' := isFraming_of_isComplexFraming hg
  have e₁ := h.eventually_hasSign_one_of_areCoherentSigns hJ t₁ t₃ t₁ t₄ hb₀
  have e₂ := h.eventually_hasSign_one_of_areCoherentSigns hJ t₂ t₃ t₂ t₄ hc₀
  have e₃ := h.eventually_hasSign_one_of_areCoherentSigns hJ t₃ t₂ t₄ t₂ hf
  have e₄ := h.eventually_hasSign_one_of_areCoherentSigns hJ t₃ t₁ t₄ t₁ hg
  have e₅ := h.eventually_relSign_eq t₁ t₃ t₁ t₄ hb hb'
  have e₆ := h.eventually_relSign_eq t₂ t₃ t₂ t₄ hc hc'
  have e₇ := h.eventually_slidesWithSign_iff hO hb.2.1 hc.2.1 hf'.2.1 hg'.2.1
    (even_of_isComplexFraming hf) (even_of_isComplexFraming hg)
  have e₈ := (h.eventually_exists_hasSign hb).and (h.eventually_exists_hasSign hc)
  have e₉ := h.eventually_exists_areCoherentSigns hJ
    ![((⊤, ⊥) : EReal × EReal), (⊥, ⊥), (⊤, ⊤), (⊥, ⊤)]
  refine ((((e₁.and e₂).and (e₃.and e₄)).and ((e₅.and e₆).and (e₇.and e₈))).and
    (e₉.and self_mem_nhdsWithin)).exists.elim fun δ h => ?_
  have hδ : 0 < δ := h.2.2
  refine h.2.1.elim fun σ hσ => ?_
  have hσ' := SliceDatum.areLineSigns_of_multiplies (N := N) (by norm_num) hσ.isInvertible
    hσ.orients hσ.multiplies
  obtain ⟨r, hr⟩ := h.1.2.2.2.1 hδ ((σ 2 0).carried N.bundle.toPairJets (toPairs N.frame))
  obtain ⟨t, ht⟩ := h.1.2.2.2.2 hδ ((σ 3 1).carried N.bundle.toPairJets (toPairs N.frame))
  rw [h.1.2.1.1 hδ hσ' (i := 2) (j := 0) rfl rfl hr (h.1.1.1.1 hδ hσ rfl rfl),
    h.1.2.1.2 hδ hσ' (i := 3) (j := 1) rfl rfl ht (h.1.1.1.2 hδ hσ rfl rfl), mul_one, mul_one]
  exact h.1.2.2.1 hδ hσ' (x := 0) (x' := 1) (y := 2) (y' := 3) rfl rfl rfl rfl hr ht
    (h.1.1.2.1 hδ hσ rfl rfl) (h.1.1.2.2 hδ hσ rfl rfl) s

/-- **Complex orientations slide.**  If all operators of a family are complex linear, then exactly
one bijection relates the orientations of the operators at the limits of the first time by the signs
of transport, and it carries the complex orientation to the complex orientation. -/
theorem IsFamily.exists_equiv_ray_of_comm {O : ℝ → ℝ → X → X} (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
    (L₁ : IsLinearMap ℝ fun u : 𝒮.space => D ⊤ 0 u) (L₂ : IsLinearMap ℝ fun u : 𝒮.space => D ⊥ 0 u)
    (h0 : (fun _ => 0) ∈ 𝒮.forms) (hJ' : IsLinearMap ℝ 𝒮.product) {I : 𝒮.space →ₗ[ℝ] 𝒮.space}
    (hI : ∀ u : 𝒮.space, 𝒮.product u = I u) (hI' : ∀ u, I (I u) = -u) :
    ∃ e : Ray ℝ (Line L₁ 𝒮.space) ≃ Ray ℝ (Line L₂ 𝒮.space),
      (∀ o, IsComplexOrientation I I (e o) ↔ IsComplexOrientation I I o) ∧
      ∀ e' : Ray ℝ (Line L₁ 𝒮.space) ≃ Ray ℝ (Line L₂ 𝒮.space), (∀ {b c o},
        b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms → c.IsFraming (D ⊥ 0) 𝒮.space 𝒮.space 𝒮.forms →
          IsInducedBy b o → (IsInducedBy c (e' o) ↔ ∃ f g,
            f.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
            g.IsComplexFraming (D 0 ⊤) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
            SlidesWithSign O 𝒮.shift 𝒮.space 𝒮.forms b f c g 1)) ↔ e' = e := by
  obtain ⟨b₀, hb₀⟩ := h.exists_isComplexFraming (p := ⊤) (q := 0) fun _ _ => hJ _ _ _
  obtain ⟨c₀, hc₀⟩ := h.exists_isComplexFraming (p := ⊥) (q := 0) fun _ _ => hJ _ _ _
  obtain ⟨f₀, hf₀⟩ := h.exists_isComplexFraming (p := 0) (q := ⊥) fun _ _ => hJ _ _ _
  obtain ⟨g₀, hg₀⟩ := h.exists_isComplexFraming (p := 0) (q := ⊤) fun _ _ => hJ _ _ _
  have key {p q : EReal} (L : IsLinearMap ℝ fun u : 𝒮.space => D p q u) {b : Border X X}
      (hb : b.IsComplexFraming (D p q) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
      (o : Ray ℝ (Line L 𝒮.space)) : IsInducedBy b o ↔ IsComplexOrientation I I o :=
    isInducedBy_iff_isComplexOrientation (K' := hJ'.mk' _) hI hI hI' hI' hI
      (fun u hu => h.apply_product (fun _ _ => hJ _ _ _) hu) hb o
  obtain ⟨e, he, hu⟩ := exists_equiv_ray_of_relSign L₁ L₂
    (fun q hq => by simpa using! 𝒮.smul_mem (-1) hq) h0 (isFraming_of_isComplexFraming hb₀)
      (isFraming_of_isComplexFraming hc₀) (P := fun b c => ∃ f g,
        f.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
        g.IsComplexFraming (D 0 ⊤) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms ∧
        SlidesWithSign O 𝒮.shift 𝒮.space 𝒮.forms b f c g 1) fun hb hc =>
    ⟨fun ⟨f, g, hf, hg, h1⟩ => (h.slidesWithSign_iff_relSign hJ hO hb hb₀ hc hc₀ hf hg 1).1 h1,
      fun h1 => ⟨f₀, g₀, hf₀, hg₀,
        (h.slidesWithSign_iff_relSign hJ hO hb hb₀ hc hc₀ hf₀ hg₀ 1).2 h1⟩⟩
  exact ⟨e, fun o => (key L₂ hc₀ _).symm.trans ((he o).trans (key L₁ hb₀ o)), hu⟩

end FurtherProofs.Orbifold.SlowOperators
