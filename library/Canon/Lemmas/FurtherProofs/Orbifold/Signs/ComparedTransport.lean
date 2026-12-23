/-
Transport of framings to different complex linear operators along a trajectory over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.EndLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FasterTransport

/-!
# Transport to different complex linear operators

The sign of a trajectory over a closed three-orbifold compares framings along a homotopy from the
linearised equation to a complex linear operator.  Several complex linear operators can be taken.
They give the same signs, for framings of the limits which have the same coherent signs.

## Main definitions

* `FurtherProofs.Orbifold.SlowOperators.Slides`: transport of glued framings.
* `FurtherProofs.Orbifold.SlowOperators.HaveOneSign`: framings with the same coherent signs.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.IsFamily.slides_iff`: **the signs are the same.**
* `FurtherProofs.Orbifold.SlowOperators.IsFamily.slides_iff_of_isComplexFraming`: complex framings
  are carried to each other with the sign one.
-/

open Filter MeasureTheory Module Set Topology UniformSpace
open SingularInstanton (Border TransportSign)
open scoped BoundedContinuousFunction Manifold Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm IsMultiple diagonal diagonal_apply
  hessianMap_hessianMap inner_pairSymbol isFraming_of_isComplexFraming pairSymbol
  tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_diagonal)

/-- Signs of one operator. -/
private theorem isMultiple_singleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℤ} {𝒟 : Set (E →L[ℝ] F)} {L : E →L[ℝ] F}
    {σ τ : BorderFunction E F} (h : IsMultiple r 𝒟 σ τ) (hL : L ∈ 𝒟) : IsMultiple r {L} σ τ :=
  fun _ _ R hR => h R (mem_singleton_iff.1 hR ▸ hL)

private theorem tendsto_coe_add_top (l : Filter ℝ) :
    Tendsto (fun t : ℝ => (t : EReal) + ⊤) l (𝓝 ⊤) :=
  tendsto_const_nhds.congr fun t => (EReal.coe_add_top t).symm

private theorem tendsto_coe_add_bot (l : Filter ℝ) :
    Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
  tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth}

/-- The sum of the term `k` and of the extended Hessian of the reference connection is complex
linear. -/
def SliceDatum.UnitForm.IsSmooth.IsComplexTerm (hv : v.IsSmooth)
    (k : End ℝ (SmoothSection N.bundle.imaginaryPairs)) : Prop :=
  ∀ u : SmoothSection N.bundle.imaginaryPairs,
    (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
        k (hv.isComplexField.sections u) =
      hv.isComplexField.sections ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k u)

/-- Coherent signs for all limits of isomorphisms over the cylinder. -/
private theorem exists_areCoherentSigns {β : N.ZeroTerm} (hi : (N.line (.const ℝ β)).IsInvertible)
    (hβ : N.line (.const ℝ β) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ β)) :
    ∃ σ, SliceDatum.AreCoherentSigns v
      (fun γ : {γ : N.ZeroTerm // (N.line (.const ℝ γ)).IsInvertible} => γ.1)
      {γ | N.line (.const ℝ γ.1) ∘L v.jetStructure = v.lpStructure ∘L N.line (.const ℝ γ.1)} σ :=
  SliceDatum.exists_areCoherentSigns (fun γ => γ.2) (fun _ h => h) ⟨⟨_, hi⟩, hβ⟩

private theorem exists_labels {f g h : Bool → N.ZeroTerm}
    (hf : ∀ i, (N.line (.const ℝ (f i))).IsInvertible)
    (hg : ∀ i, (N.line (.const ℝ (g i))).IsInvertible)
    (hh : ∀ i, (N.line (.const ℝ (h i))).IsInvertible)
    (hg' : ∀ i, N.line (.const ℝ (g i)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (g i)))
    (hh' : ∀ i, N.line (.const ℝ (h i)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (h i))) :
    ∃ (𝓛 : Type) (γ : 𝓛 → N.ZeroTerm) (𝒞 : Set 𝓛) (σ : 𝓛 → 𝓛 → BorderFunction
      N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)),
      SliceDatum.AreCoherentSigns v γ 𝒞 σ ∧
        ∀ i, ∃ x y z, (y ∈ 𝒞 ∧ z ∈ 𝒞) ∧ γ x = f i ∧ γ y = g i ∧ γ z = h i := by
  obtain ⟨σ, hσ⟩ := exists_areCoherentSigns (hg true) (hg' true)
  exact ⟨_, _, _, σ, hσ, fun i => ⟨⟨_, hf i⟩, ⟨_, hg i⟩, ⟨_, hh i⟩, ⟨hg' i, hh' i⟩, rfl, rfl, rfl⟩⟩

/-- The operators of a family as operators with given limits. -/
private theorem line_mem_lines {K : C(EReal × EReal, N.ZeroTerm)} {p q p₀ q₀ p₁ q₁ : EReal}
    (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₁)) {δ : ℝ} {x y : N.ZeroTerm}
    (hx : x = K (p₀, q₀) - δ • .id ℝ _) (hy : y = K (p₁, q₁) - δ • .id ℝ _) :
    N.line (diagonal K p q - .const ℝ (δ • .id ℝ _)) ∈ N.lines (-1) y x := by
  subst hx hy
  refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
  · exact ((tendsto_diagonal hp₁ hq₁).comp tendsto_neg_atBot_atTop).sub_const _
  · exact ((tendsto_diagonal hp₀ hq₀).comp tendsto_neg_atTop_atBot).sub_const _

namespace SlowOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}
  {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X} (h : 𝒮.IsFamily k k' K D)
  {O : ℝ → ℝ → X → X}

private theorem shift_mem (r : ℝ) {u : X} (hu : u ∈ 𝒮.space) : 𝒮.shift r u ∈ 𝒮.space := by
  obtain ⟨w, hw, -⟩ := ((𝒮.isSlowSpace N.solvableOperator).arePaths
    (fun c u w => 𝒮.eq_shift) 0).exists_move r ⟨u, hu⟩
  exact hw ▸ w.2

variable (𝒮) in
/-- For all large `T` transport along the operators `O T` carries the border `e`, placed late, and
`b`, placed early, to `c`, placed early, and `b'`, placed late, with the sign `τ`. -/
def Slides (O : ℝ → ℝ → X → X) (e b c b' : Border X X) (τ : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) 𝒮.space 𝒮.space 𝒮.forms
    ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append (b.transport (𝒮.shift (-T)) (𝒮.shift T)))
    ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append (b'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ

namespace IsFamily

include h

/-- **The transported sign** of borders of a family of operators is the product of their signs after
a small weight. -/
theorem eventually_slides_iff
    (hO : ∀ T r u, D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (O T r u)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, SliceDatum.AreCoherentSigns v γ 𝒞 σ →
      ∀ {x x' y y' : 𝓛}, γ x = K (⊤, ⊥) - δ • .id ℝ _ → γ x' = K (⊥, ⊥) - δ • .id ℝ _ →
      γ y = K (⊤, ⊤) - δ • .id ℝ _ → γ y' = K (⊥, ⊤) - δ • .id ℝ _ →
      ∀ {e b c b' : Border X X} {t s t' s' : ℤ},
        𝒮.HasWeightedSign hδ (diagonal K ⊤ 0) (σ y x) e t →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊥) (σ x x') b s →
        𝒮.HasWeightedSign hδ (diagonal K ⊥ 0) (σ y' x') c t' →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊤) (σ y y') b' s' →
        (∀ i, (fun u => e.Q u i) ∈ 𝒮.forms) → (∀ i, (fun u => b.Q u i) ∈ 𝒮.forms) →
        (∀ i, (fun u => c.Q u i) ∈ 𝒮.forms) → (∀ i, (fun u => b'.Q u i) ∈ 𝒮.forms) →
        Even e.m → Even c.m → Even c.n → ∀ τ, 𝒮.Slides O e b c b' τ ↔ τ = t * s * (t' * s') := by
  refine (𝒮.exists_areLocalForms N.solvableOperator).elim fun m hQ => ?_
  have h1 := (IsSlidingTerm.eventually_transportSign_iff_of_even h.isSlidingTerm h.adjoint_coe
    N.hasSmoothCore (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) hQ (τ := 𝒮.shift)
    (fun c u w => 𝒮.eq_shift) (fun q hq c => 𝒮.comp_shift_mem c hq) (fun u hu => 𝒮.eq_zero hu)
    𝒮.isTimeShift (fun c u => shift_mem c) hO).mono fun δ h (hδ : 0 < δ) (𝓛 : Type) => @h hδ 𝓛
  refine h1.mono fun δ h1 hδ 𝓛 γ 𝒞 σ hσ x x' y y' hx hx' hy hy' e b c b' t s t' s' he hb hc hb'
    hQe hQb hQc hQb' => ?_
  exact h1 hδ 𝓛 (SliceDatum.areLineSigns_of_multiplies (by norm_num) hσ.isInvertible hσ.orients
    hσ.multiplies) hx hx' hy hy' (hasWeightedSign_iff.1 he) (hasWeightedSign_iff.1 hc)
      (hasWeightedSign_iff.1 hb) (hasWeightedSign_iff.1 hb') hQe hQc hQb hQb'

/-- The limits of a family of operators after a small shift are limits of isomorphisms. -/
private theorem eventually_isInvertible (p q : EReal) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), (N.line (.const ℝ (K (p, q) - δ • .id ℝ _))).IsInvertible :=
  SliceDatum.eventually_isInvertible_line_sub_smul (K (p, q))

section Complex

variable {p q : EReal} (hJ : ∀ t : ℝ, hv.IsComplexTerm (k (t + p) (t + q)))
include hJ

/-- The limits of complex linear operators are complex linear. -/
private theorem complexPart_apply : v.complexPart (K (p, q)) = K (p, q) := by
  have h1 := h.complexPart_diagonal hJ 0
  rwa [diagonal_apply, EReal.coe_zero, zero_add, zero_add] at h1

private theorem line_comp_jetStructure (δ : ℝ) :
    N.line (.const ℝ (K (p, q) - δ • .id ℝ _)) ∘L v.jetStructure =
      v.lpStructure ∘L N.line (.const ℝ (K (p, q) - δ • .id ℝ _)) := by
  have h1 := QuaternionBundle.Cobordism.line_sub_comp_jetStructure v (K (p, q)) δ
  rwa [h.complexPart_apply hJ] at h1

/-- **Complex framings** have the sign one for coherent signs after a small weight. -/
private theorem eventually_hasWeightedSign_one {c : Border X X}
    (hc : c.IsComplexFraming (D p q) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    {p₀ q₀ p₁ q₁ : EReal} (hp₀ : Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 p₀))
    (hq₀ : Tendsto (fun t : ℝ => (t : EReal) + q) atBot (𝓝 q₀))
    (hp₁ : Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 p₁))
    (hq₁ : Tendsto (fun t : ℝ => (t : EReal) + q) atTop (𝓝 q₁)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, SliceDatum.AreCoherentSigns v γ 𝒞 σ →
      ∀ {x y : 𝓛}, x ∈ 𝒞 → y ∈ 𝒞 → γ x = K (p₀, q₀) - δ • .id ℝ _ →
        γ y = K (p₁, q₁) - δ • .id ℝ _ →
          𝒮.HasWeightedSign hδ (diagonal K p q) (σ y x) c 1 :=
  (h.eventually_hasSign_one hJ hc).mono fun _ h1 hδ _ _ _ _ hσ _ _ hx hy ex ey =>
    h1 hδ (isMultiple_singleton (hσ.isMultiple hy hx) (line_mem_lines hp₀ hq₀ hp₁ hq₁ ex ey))

end Complex

/-- **Complex framings** of complex linear operators are carried to each other with the sign one. -/
theorem slides_iff_of_isComplexFraming
    (hO : ∀ T r u, D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (O T r u)) (hJ : ∀ p q, hv.IsComplexTerm (k p q)) {e b c b' : Border X X}
    (he : e.IsComplexFraming (D ⊤ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hb : b.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hc : c.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hb' : b'.IsComplexFraming (D 0 ⊤) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) (τ : ℤ) :
    𝒮.Slides O e b c b' τ ↔ τ = 1 := by
  have hd := tendsto_coe_add_atBot EReal.zero_ne_top
  have hu := tendsto_coe_add_atTop EReal.zero_ne_bot
  have e1 := h.eventually_hasWeightedSign_one (fun t => hJ _ _) he (tendsto_coe_add_top _) hd
    (tendsto_coe_add_top _) hu
  have e2 := h.eventually_hasWeightedSign_one (fun t => hJ _ _) hb hd (tendsto_coe_add_bot _) hu
    (tendsto_coe_add_bot _)
  have e3 := h.eventually_hasWeightedSign_one (fun t => hJ _ _) hc (tendsto_coe_add_bot _) hd
    (tendsto_coe_add_bot _) hu
  have e4 := h.eventually_hasWeightedSign_one (fun t => hJ _ _) hb' hd (tendsto_coe_add_top _) hu
    (tendsto_coe_add_top _)
  have i (p q : EReal) := h.eventually_isInvertible p q
  have hm {p q : EReal} := h.line_comp_jetStructure (p := p) (q := q) fun t => hJ _ _
  obtain ⟨δ, ⟨⟨⟨h1, e1⟩, e2, e3⟩, e4, i1, i2⟩, ⟨i3, i4⟩, hδ⟩ := (((((h.eventually_slides_iff hO).and
    e1).and (e2.and e3)).and (e4.and ((i ⊤ ⊥).and (i ⊥ ⊥)))).and (((i ⊤ ⊤).and (i ⊥ ⊤)).and
      self_mem_nhdsWithin)).exists
  obtain ⟨σ, hσ⟩ := exists_areCoherentSigns i1 (hm δ)
  have h2 := h1 hδ hσ (x := ⟨_, i1⟩) (x' := ⟨_, i2⟩) (y := ⟨_, i3⟩) (y' := ⟨_, i4⟩) rfl rfl rfl rfl
    (e1 hδ hσ (hm δ) (hm δ) rfl rfl) (e2 hδ hσ (hm δ) (hm δ) rfl rfl)
    (e3 hδ hσ (hm δ) (hm δ) rfl rfl) (e4 hδ hσ (hm δ) (hm δ) rfl rfl)
    (isFraming_of_isComplexFraming he).2.1 (isFraming_of_isComplexFraming hb).2.1
    (isFraming_of_isComplexFraming hc).2.1 (isFraming_of_isComplexFraming hb').2.1
    (even_of_isComplexFraming he).1 (even_of_isComplexFraming hc).1
    (even_of_isComplexFraming hc).2 τ
  rwa [one_mul, one_mul] at h2

/-- **The transported sign** of a complex framing of complex linear operators. -/
private theorem eventually_slides_iff_mul
    (hO : ∀ T r u, D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (O T r u)) (hJ : ∀ t : ℝ, hv.IsComplexTerm (k (t + ⊥) (t + 0)))
    {e b c b' : Border X X}
    (hc : c.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (he : ∀ i, (fun u => e.Q u i) ∈ 𝒮.forms) (hb : ∀ i, (fun u => b.Q u i) ∈ 𝒮.forms)
    (hb' : ∀ i, (fun u => b'.Q u i) ∈ 𝒮.forms) (hm : Even e.m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, SliceDatum.AreCoherentSigns v γ 𝒞 σ →
      ∀ {x x' y y' : 𝓛}, x' ∈ 𝒞 → y' ∈ 𝒞 → γ x = K (⊤, ⊥) - δ • .id ℝ _ →
      γ x' = K (⊥, ⊥) - δ • .id ℝ _ → γ y = K (⊤, ⊤) - δ • .id ℝ _ →
      γ y' = K (⊥, ⊤) - δ • .id ℝ _ → ∀ {t s s' : ℤ},
        𝒮.HasWeightedSign hδ (diagonal K ⊤ 0) (σ y x) e t →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊥) (σ x x') b s →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊤) (σ y y') b' s' →
        ∀ τ, 𝒮.Slides O e b c b' τ ↔ τ = t * s * s' := by
  refine ((h.eventually_slides_iff hO).and (h.eventually_hasWeightedSign_one hJ hc
    (tendsto_coe_add_bot _) (tendsto_coe_add_atBot EReal.zero_ne_top) (tendsto_coe_add_bot _)
    (tendsto_coe_add_atTop EReal.zero_ne_bot))).mono fun δ h1 hδ 𝓛 γ 𝒞 σ hσ x x' y y' hx' hy' e1 e2
      e3 e4 t s s' ht hs hs' τ => ?_
  have h2 := even_of_isComplexFraming hc
  rw [h1.1 hδ hσ e1 e2 e3 e4 ht hs (h1.2 hδ hσ hx' hy' e2 e4) hs' he hb
    (isFraming_of_isComplexFraming hc).2.1 hb' hm h2.1 h2.2, one_mul]

end IsFamily

variable (𝒮) in
/-- The framings `b` and `f` of two operators with the terms `c` and `c'` have the same coherent
signs after small weights. The terms have the late limit `β` and the complex linear early limits
`κ` and `κ'`. -/
def HaveOneSign (c c' : ℝ →ᵇ N.ZeroTerm) (β κ κ' : N.ZeroTerm) (b f : Border X X) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
    {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, SliceDatum.AreCoherentSigns v γ 𝒞 σ →
    ∀ {x y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 → γ x = β - δ • .id ℝ _ → γ y = κ - δ • .id ℝ _ →
      γ z = κ' - δ • .id ℝ _ → ∃ s, 𝒮.HasWeightedSign hδ c (σ x y) b s ∧
        𝒮.HasWeightedSign hδ c' (σ x z) f s

private theorem isComplexTerm_add_bot (hk : ∀ q, hv.IsComplexTerm (k ⊥ q)) (q : EReal) (t : ℝ) :
    hv.IsComplexTerm (k (t + ⊥) (t + q)) := by
  rw [EReal.add_bot]
  exact hk _

section Two

variable {k₁ k₁' k₂ k₂' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K₁ K₂ : C(EReal × EReal, N.ZeroTerm)} {D₁ D₂ : EReal → EReal → X → X} {O₁ O₂ : ℝ → ℝ → X → X}

/-- Coherent signs for the limits of two families of operators. -/
private theorem eventually_exists_labels (h₁ : 𝒮.IsFamily k₁ k₁' K₁ D₁)
    (h₂ : 𝒮.IsFamily k₂ k₂' K₂ D₂) (hJ₁ : ∀ q, hv.IsComplexTerm (k₁ ⊥ q))
    (hJ₂ : ∀ q, hv.IsComplexTerm (k₂ ⊥ q)) (q : Bool → EReal) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∃ (𝓛 : Type) (γ : 𝓛 → N.ZeroTerm) (𝒞 : Set 𝓛) (σ : 𝓛 → 𝓛 → BorderFunction
        N.bundle.cylinder.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)),
        SliceDatum.AreCoherentSigns v γ 𝒞 σ ∧
          ∀ i, ∃ x y z, (y ∈ 𝒞 ∧ z ∈ 𝒞) ∧ γ x = K₁ (⊤, q i) - δ • .id ℝ _ ∧
            γ y = K₁ (⊥, q i) - δ • .id ℝ _ ∧ γ z = K₂ (⊥, q i) - δ • .id ℝ _ := by
  filter_upwards [eventually_all.2 fun i => h₁.eventually_isInvertible ⊤ (q i),
    eventually_all.2 fun i => h₁.eventually_isInvertible ⊥ (q i),
    eventually_all.2 fun i => h₂.eventually_isInvertible ⊥ (q i)] with δ i1 i2 i3
  exact exists_labels i1 i2 i3
    (fun i => h₁.line_comp_jetStructure (isComplexTerm_add_bot hJ₁ (q i)) δ)
    fun i => h₂.line_comp_jetStructure (isComplexTerm_add_bot hJ₂ (q i)) δ

/-- **Transport to different complex linear operators** gives the same signs. -/
theorem IsFamily.slides_iff (h₁ : 𝒮.IsFamily k₁ k₁' K₁ D₁) (h₂ : 𝒮.IsFamily k₂ k₂' K₂ D₂)
    (hO₁ : ∀ T r u, D₁ (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (O₁ T r u))
    (hO₂ : ∀ T r u, D₂ (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (O₂ T r u))
    (hJ₁ : ∀ q, hv.IsComplexTerm (k₁ ⊥ q)) (hJ₂ : ∀ q, hv.IsComplexTerm (k₂ ⊥ q))
    (hK : ∀ q, K₂ (⊤, q) = K₁ (⊤, q)) {e b b' f f' c₁ c₂ : Border X X}
    (he : e.IsFraming (D₁ ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms) (hm : Even e.m)
    (hc₁ : c₁.IsComplexFraming (D₁ ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hc₂ : c₂.IsComplexFraming (D₂ ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hb : ∀ i, (fun u => b.Q u i) ∈ 𝒮.forms) (hb' : ∀ i, (fun u => b'.Q u i) ∈ 𝒮.forms)
    (hf : ∀ i, (fun u => f.Q u i) ∈ 𝒮.forms) (hf' : ∀ i, (fun u => f'.Q u i) ∈ 𝒮.forms)
    (h : 𝒮.HaveOneSign (diagonal K₁ 0 ⊥) (diagonal K₂ 0 ⊥) (K₁ (⊤, ⊥)) (K₁ (⊥, ⊥)) (K₂ (⊥, ⊥)) b f)
    (h' : 𝒮.HaveOneSign (diagonal K₁ 0 ⊤) (diagonal K₂ 0 ⊤) (K₁ (⊤, ⊤)) (K₁ (⊥, ⊤)) (K₂ (⊥, ⊤))
      b' f') (τ : ℤ) :
    𝒮.Slides O₁ e b c₁ b' τ ↔ 𝒮.Slides O₂ e f c₂ f' τ := by
  have e₁ := h₁.eventually_slides_iff_mul hO₁ (isComplexTerm_add_bot hJ₁ 0) hc₁ he.2.1 hb hb' hm
  have e₂ := h₂.eventually_slides_iff_mul hO₂ (isComplexTerm_add_bot hJ₂ 0) hc₂ he.2.1 hf hf' hm
  have hK' : diagonal K₂ ⊤ 0 = diagonal K₁ ⊤ 0 := BoundedContinuousFunction.ext fun t => by
    rw [diagonal_apply, diagonal_apply, EReal.coe_add_top, hK]
  obtain ⟨δ, ⟨⟨e₁, e₂⟩, he', h, h'⟩, ⟨𝓛, γ, 𝒞, σ, hσ, hx⟩, hδ⟩ :=
    (((e₁.and e₂).and ((h₁.eventually_exists_hasSign he).and (h.and h'))).and
      ((eventually_exists_labels h₁ h₂ hJ₁ hJ₂ (Bool.rec ⊥ ⊤)).and self_mem_nhdsWithin)).exists
  obtain ⟨x, y, z, ⟨hy, hz⟩, ex, ey, ez⟩ := hx false
  obtain ⟨x', y', z', ⟨hy', hz'⟩, ex', ey', ez'⟩ := hx true
  obtain ⟨s, hs, ht⟩ := h hδ hσ hy hz ex ey ez
  obtain ⟨s', hs', ht'⟩ := h' hδ hσ hy' hz' ex' ey' ez'
  obtain ⟨t, he'⟩ := he' hδ ((σ x' x).carried N.bundle.toPairJets (toPairs N.frame))
  have he' : 𝒮.HasWeightedSign hδ (diagonal K₁ ⊤ 0) (σ x' x) e t := hasWeightedSign_iff.2 he'
  exact (e₁ hδ hσ hy hy' ex ey ex' ey' he' hs hs' τ).trans
    (e₂ hδ hσ hz hz' (ex.trans (congrArg (· - δ • .id ℝ _) (hK ⊥).symm)) ez
      (ex'.trans (congrArg (· - δ • .id ℝ _) (hK ⊤).symm)) ez' (hK' ▸ he') ht ht' τ).symm

end Two

end SlowOperators

end FurtherProofs.Orbifold
