/-
Transport of borders along equations over the cylinder of an orbifold which split.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTransport
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Switched

/-!
# Transport to equations which split

The terms `B (t + p, t + q)` of an equation over the cylinder depend on two times.  If the first
time runs from `p` to a late one, the equation splits into an early one and a late one.  So the sign
of the transport is the product of the signs of a border at the beginning and of two borders at the
end, and two transports differ by the relative signs of their framings.

## Main results

* `FurtherProofs.Orbifold.AreLineSigns.eventually_transportSign_split`: the product of the signs.
* `FurtherProofs.Orbifold.AreLineSigns.exists_transportSign_split`: two transports.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_exists_areLineSigns`: coherent signs exist
  after each small exponential weight.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory Module UniformSpace
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border TransportSign relSign)
open SpectralFlow (SolvableOperator)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction IsSlidingTerm append_form_mem continuous_diagonal cylinderSymbol
  diagonal_apply exists_isHyperbolic_sub_smul tendsto_coe_add_atBot tendsto_coe_add_atTop
  termCongr_refl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {𝓛 : Type*} {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X} {ε : ℝ} {D : EReal → EReal → X → X}

/-- **Transport to an equation which splits.**  If the first time runs from `a` to a late one, the
sign is the product of those of the border at the beginning and of the two borders at the end. -/
theorem AreLineSigns.eventually_transportSign_split
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    (hp : AreWeightedPaths R p τ ε) (hτ : ∀ u, τ 0 u = u)
    (hD : ∀ a b : ℝ, R.Realises (D a b) (diagonalOperator γ B a b)) {x y z : 𝓛}
    (hx : β x = B (⊤, ⊤)) (hy : β y = B (⊤, ⊥)) (hz : β z = B (⊥, ⊥)) {a : ℝ} {b c f : Border X X}
    {sb sc sf : ℤ} (hb : R.HasSign (diagonalOperator γ B ⊤ 0) (σ x y) b sb)
    (hc : R.HasSign (diagonalOperator γ B 0 ⊥) (σ y z) c sc)
    (hf : R.HasSign (diagonalOperator γ B a 0) (σ x z) f sf) (hb' : IsCompactBorder U₀ T₀ Q₀ p b)
    (hc' : IsCompactBorder U₀ T₀ Q₀ p c) (hf' : ∀ k, (fun u => f.Q u k) ∈ Q₀) (hm : Even c.m)
    (hn : Even c.n) : ∀ᶠ t : ℝ in atTop, ∀ s, TransportSign
      (fun r => D ((a + r * (t - a) : ℝ) : EReal) (0 : ℝ)) U₀ T₀ Q₀ f
        ((c.transport (τ (-t)) (τ t)).append b) s ↔ s = sf * (sc * sb) := by
  have h0 : τ 0 = id := funext hτ
  have hK (u v : ℝ) : diagonalOperator γ B u v ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β x) (β z) := by
    rw [hx, hz]
    exact diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot u))
      (tendsto_coe_add_atTop (EReal.coe_ne_bot v)) (tendsto_coe_add_atBot (EReal.coe_ne_top u))
      (tendsto_coe_add_atBot (EReal.coe_ne_top v))
  obtain ⟨a', -⟩ := (hσ.multiplies x y z).exists
  filter_upwards [hσ.eventually_hasSign_append_swap (B := B.comp .prodSwap) hs hp hz hx hy hc' hb'
    hc hb hm hn] with t h s
  have h1 := h 0
  rw [zero_sub, sub_zero, neg_zero, h0] at h1
  refine Realisation.transportSign_iff_of_hasSign
    (L := fun r => diagonalOperator γ B ((a + r * (t - a) : ℝ) : EReal) (0 : ℝ))
    (fun r _ => hD _ _) ?_ (MetricBundle.isGlueing_lineOperators F.isIdentification_translate
      hσ.isInvertible a' x y z).whole (hσ.orients x z) (fun r _ => hK _ _) ?_ ?_ hf'
    (append_form_mem (e := τ (-t)) (d := id) (d' := id)
      (fun k => hp.form_mem _ (hc'.form_mem k)) hb'.form_mem)
  · exact (continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
      ((continuous_diagonal B).comp (Continuous.prodMk (by fun_prop) continuous_const))).clm_comp
        continuous_const)).clm_comp continuous_const)).continuousOn
  · simpa using hf
  · simpa using! h1

/-- **Coherent signs exist** if the equations with constant terms are invertible. -/
theorem exists_areLineSigns {α : Fin n → V →L[ℝ] V}
    (hβ : ∀ s, (F.evolution α (.const ℝ (β s))).IsInvertible) :
    ∃ σ, AreLineSigns (cylinderSymbol α) (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ := by
  have h1 (s : 𝓛) : (F.lineOperator F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V)
      (.const ℝ (β s))).IsInvertible :=
    MetricBundle.evolution_eq_lineOperator (Ψ := Ψ) (F := F) α (.const ℝ (β s)) ▸ hβ s
  obtain ⟨σ, hσ, hσ'⟩ := MetricBundle.exists_lineSigns F.isIdentification_translate h1
    (χ := fun _ _ => 1) fun _ _ => one_mul 1
  exact ⟨σ, h1, hσ, hσ'⟩

section Sliding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {α : Fin n → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))} {δ : ℝ}

/-- **Transport to an equation which splits**, after an exponential weight: two transports differ by
the relative signs of their framings. -/
theorem AreLineSigns.exists_transportSign_split {𝓛 : Type*}
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    (hσ : AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V) (.id ℝ V)
      F.isIdentification_translate β σ) {X : Type*} [AddCommGroup X] [Module ℝ X]
    {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
    {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 T.cylinder.volume)}
    {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X} {ε : ℝ}
    (hp : AreWeightedPaths R p τ ε) (hτ : ∀ u, τ 0 u = u) {D : EReal → EReal → X → X}
    (hL : ∀ p q, (slidingOperator α B δ p q).IsFredholm)
    (hD : ∀ p q, R.Realises (D p q) (slidingOperator α B δ p q)) {x y z : 𝓛}
    (hx : β x = B (⊤, ⊤) - δ • .id ℝ _) (hy : β y = B (⊤, ⊥) - δ • .id ℝ _)
    (hz : β z = B (⊥, ⊥) - δ • .id ℝ _) {a : ℝ} {b b' c c' f f' : Border X X}
    (hb : b.IsFraming (D ⊤ 0) U₀ T₀ Q₀) (hb' : b'.IsFraming (D ⊤ 0) U₀ T₀ Q₀)
    (hc : c.IsFraming (D 0 ⊥) U₀ T₀ Q₀) (hc' : c'.IsFraming (D 0 ⊥) U₀ T₀ Q₀)
    (hf : f.IsFraming (D a 0) U₀ T₀ Q₀) (hf' : f'.IsFraming (D a 0) U₀ T₀ Q₀)
    (hM : ∀ h ∈ ({b, b', c, c'} : Set (Border X X)), IsCompactBorder U₀ T₀ Q₀ p h)
    (hm : Even c.m) (hn : Even c.n) (hm' : Even c'.m) (hn' : Even c'.n) : ∃ s s' : ℤ, s * s = 1 ∧
      s * s' = relSign (D a 0) U₀ T₀ Q₀ f f' * relSign (D 0 ⊥) U₀ T₀ Q₀ c c' *
        relSign (D ⊤ 0) U₀ T₀ Q₀ b b' ∧
      (∀ᶠ t : ℝ in atTop, ∀ r, TransportSign (fun x => D ((a + x * (t - a) : ℝ) : EReal) (0 : ℝ))
        U₀ T₀ Q₀ f ((c.transport (τ (-t)) (τ t)).append b) r ↔ r = s) ∧
      ∀ᶠ t : ℝ in atTop, ∀ r, TransportSign (fun x => D ((a + x * (t - a) : ℝ) : EReal) (0 : ℝ))
        U₀ T₀ Q₀ f' ((c'.transport (τ (-t)) (τ t)).append b') r ↔ r = s' := by
  have hw (z : EReal × EReal) : (B z - δ • .id ℝ _ :
      Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) =
        weightedTerms (Ψ := T.earlyEnd) (F := F) (.refl ℝ (SmoothSection F)) B δ z :=
    congrArg (· - _) (termCongr_refl (B z)).symm
  rw [hw] at hx hy hz
  have key {q q' : EReal} {u v : 𝓛} {g g' : Border X X} (hg : g.IsFraming (D q q') U₀ T₀ Q₀)
      (hg' : g'.IsFraming (D q q') U₀ T₀ Q₀) (h : slidingOperator α B δ q q' ∈ F.lineOperators
        (Ψ := T.earlyEnd) F.cylinder (cylinderSymbol α) (.id ℝ V) (.id ℝ V) (β u) (β v)) :
      ∃ s s' : ℤ, s * s = 1 ∧ R.HasSign (slidingOperator α B δ q q') (σ u v) g s ∧
        R.HasSign (slidingOperator α B δ q q') (σ u v) g' s' ∧
          relSign (D q q') U₀ T₀ Q₀ g g' = s * s' := by
    obtain ⟨S, hS⟩ := Realisation.exists_isExtension hg.1 hg.2.1 (slidingOperator α B δ q q')
    obtain ⟨S', hS'⟩ := Realisation.exists_isExtension hg'.1 hg'.2.1 (slidingOperator α B δ q q')
    have h₁ := hS.isInvertible (hD q q') (hL q q') hg
    have h₂ : R.HasSign _ (σ u v) g _ := ⟨S, hS, h₁, rfl⟩
    have h₃ : R.HasSign _ (σ u v) g' _ := ⟨S', hS', hS'.isInvertible (hD q q') (hL q q') hg', rfl⟩
    exact ⟨_, _, (hσ.orients u v).mul_self (hS.corner_eq.symm ▸ h) h₁, h₂, h₃,
      h₂.relSign_eq h₃ (hD q q') (hσ.orients u v) h hg.2.1 hg'.2.1⟩
  obtain ⟨sb, sb', b₀, b₁, b₂, b₃⟩ := key (u := x) (v := y) hb hb'
    (hx ▸ hy ▸ diagonalOperator_top_mem rfl)
  obtain ⟨sc, sc', c₀, c₁, c₂, c₃⟩ := key (u := y) (v := z) hc hc'
    (hy ▸ hz ▸ diagonalOperator_bot_mem rfl)
  obtain ⟨sf, sf', f₀, f₁, f₂, f₃⟩ := key (u := x) (v := z) hf hf' (hx ▸ hz ▸
    diagonalOperator_mem rfl (tendsto_coe_add_atTop (EReal.coe_ne_bot a))
      (tendsto_coe_add_atTop EReal.zero_ne_bot) (tendsto_coe_add_atBot (EReal.coe_ne_top a))
        (tendsto_coe_add_atBot EReal.zero_ne_top))
  refine ⟨sf * (sc * sb), sf' * (sc' * sb'), ?_, ?_, ?_, ?_⟩
  · linear_combination sb * sb * (sc * sc) * f₀ + sb * sb * c₀ + b₀
  · rw [b₃, c₃, f₃]
    ring
  · exact hσ.eventually_transportSign_split rfl hp hτ (fun p q => hD p q) hx hy hz b₁ c₁ f₁
      (hM b (by simp)) (hM c (by simp)) hf.2.1 hm hn
  · exact hσ.eventually_transportSign_split rfl hp hτ (fun p q => hD p q) hx hy hz b₂ c₂ f₂
      (hM b' (by simp)) (hM c' (by simp)) hf'.2.1 hm' hn'

/-- **Coherent signs exist** after each small exponential weight. -/
theorem IsSlidingTerm.eventually_exists_areLineSigns [Nonempty N] {A : End ℝ (SmoothSection F)}
    {hA : SolvableOperator A} {k k' : EReal → EReal → End ℝ (SmoothSection F)}
    (h : IsSlidingTerm hA k B)
    (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
    (hα : IsParallelSymbol F F α) (hs : ∀ i p q, ⟪α i p, q⟫ = -⟪p, α i q⟫)
    (hcl : ∀ i j p, α i (α j p) + α j (α i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hαA : -hα.operator = A) {𝓛 : Type*} [Finite 𝓛] (z : 𝓛 → EReal × EReal) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol α) (.id ℝ V)
      (.id ℝ V) F.isIdentification_translate (fun s => (B (z s) - δ • .id ℝ _ :
        Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))) σ := by
  have h0 (z : EReal × EReal) (v : SmoothSection F) : B z v = (k z.1 z.2 v : SmoothSection F) := by
    simpa [diagonal_apply] using (h.isOrderZero z.1 z.2).apply_coe 0 v
  choose η hη h1 using fun z : EReal × EReal =>
    exists_isHyperbolic_sub_smul hA.toRegularOperator.neg (h0 z) (h' z.1 z.2)
  filter_upwards [eventually_all.2 fun s => Ioc_mem_nhdsGT (hη (z s))] with δ hδ
  refine exists_areLineSigns (Ψ := T.earlyEnd) (F := F) fun s => ?_
  obtain ⟨c, hc, h2⟩ := h1 (z s) δ (hδ s).1 (hδ s).2
  rw [← hαA, neg_neg] at h2
  exact hα.isInvertible_evolution hs hcl hc h2

end Sliding

end FurtherProofs.Orbifold
