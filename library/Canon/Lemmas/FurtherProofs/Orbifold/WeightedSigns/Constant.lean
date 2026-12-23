/-
Transported signs of equations over a cylinder which are switched from one constant one to another.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineSigns
import Canon.Lemmas.FurtherProofs.Orbifold.WeightedSigns.Switched

/-!
# Signs of constant equations

An equation over a cylinder with constant terms has the sign `1` if it has exactly one solution.
Let the terms of an equation change from one constant one to another, and let the time of this
change run from late to early times.  Then transport along these equations gives the relative signs
of borders.

## Main results

* `FurtherProofs.Orbifold.AreLineSigns.hasSign_const`: constant equations.
* `FurtherProofs.Orbifold.AreLineSigns.eventually_transportSign_iff_of_switch`: **the transported
  sign.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction IsOperatorClass Orients corner diagonal)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {𝓛 : Type*} {γ : Fin (n + 1) → V →L[ℝ] V}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ T₀ : Submodule ℝ X} {Q₀ : Set (X → ℝ)}
  {R : Realisation U₀ T₀ Q₀ F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {p : X → ℝ → Completion (SmoothSection F)} {τ : ℝ → X → X} {ε : ℝ} {b e f g k : Border X X}

/-- A constant operator without further unknowns has the sign `1`. -/
private theorem AreLineSigns.apply_eq_one
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (s : 𝓛)
    {S : F.cylinder.jets × (Fin 0 → ℝ) →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume × (Fin 0 → ℝ)}
    (hS : corner S = F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (β s)))
    (hi : S.IsInvertible) : σ s s S = 1 := by
  obtain ⟨a, ha⟩ := (hσ.multiplies s s s).exists
  have hG := MetricBundle.isGlueing_lineOperators F.isIdentification_translate hσ.isInvertible a s
    s s
  have hm : corner S ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β s) (β s) :=
    hS ▸ MetricBundle.const_mem_lineOperators (β s)
  have h1 := (MetricBundle.isNeutral_lineOperators F.isIdentification_translate a hS hi hm
    hi).hasGluedSign hG.isExhausting (hσ.orients s s) hm hi hi
  have h2 := (hσ.orients s s).mul_self hm hi
  refine hG.multiplies_unique (hσ.orients s s) (hσ.orients s s) (hG.multiplies_of_pair
    (hσ.orients s s) (hσ.orients s s) (hσ.orients s s) hm hm hi hi ?_) ha
  rwa [h2, zero_mul, pow_zero, one_mul, mul_one]

/-- **Constant equations** without further unknowns have the sign `1`. -/
theorem AreLineSigns.hasSign_const
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (s : 𝓛)
    (he : e.m = 0 ∧ e.n = 0) : R.HasSign
      (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (β s))) (σ s s) e 1 := by
  obtain ⟨m, n, ψ, Q, A⟩ := e
  obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := he
  have hi : ((F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (β s))).prodMap
    (.id ℝ (Fin 0 → ℝ))).IsInvertible := (hσ.isInvertible s).prodMap ⟨.refl ℝ _, rfl⟩
  refine ⟨_, ⟨fun j => j.elim0, fun x y => ?_, fun u y => Subsingleton.elim _ _⟩, hi,
    hσ.apply_eq_one s rfl hi⟩
  simp

omit [I.Boundaryless] [J.Boundaryless] in
/-- Framings have signs. -/
private theorem exists_hasSign {D : X → X}
    {L : F.cylinder.jets →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume} {𝒟}
    {σ : BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)} (hD : R.Realises D L)
    (h𝒟 : IsOperatorClass 𝒟) (hL : L ∈ 𝒟) (hb : b.IsFraming D U₀ T₀ Q₀) :
    ∃ s, R.HasSign L σ b s := by
  obtain ⟨S, hS⟩ := R.exists_isExtension hb.1 hb.2.1 L
  exact ⟨_, S, hS, hS.isInvertible hD (h𝒟.isFredholm hL) hb, rfl⟩

/-- **The transported sign along a switch** from one constant equation to another is the product of
the relative signs of framings. -/
theorem AreLineSigns.eventually_transportSign_iff_of_switch
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ) (hs : Ψ.sign = -1)
    (hp : AreWeightedPaths R p τ ε)
    {c : C(EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
    {D : EReal → X → X}
    (hD : ∀ a, R.Realises (D a) (diagonalOperator γ (c.comp ⟨Prod.fst, continuous_fst⟩) a 0))
    {x y : 𝓛} (hx : β x = c ⊤) (hy : β y = c ⊥) (he : e.m = 0 ∧ e.n = 0)
    (hb' : IsCompactBorder U₀ T₀ Q₀ p b) (hk' : IsCompactBorder U₀ T₀ Q₀ p k)
    (hf' : IsCompactBorder U₀ T₀ Q₀ p f) (hg' : IsCompactBorder U₀ T₀ Q₀ p g)
    (hb : b.IsFraming (D ⊤) U₀ T₀ Q₀) (hk : k.IsFraming (D ⊥) U₀ T₀ Q₀)
    (hf : f.IsFraming (D 0) U₀ T₀ Q₀) (hg : g.IsFraming (D 0) U₀ T₀ Q₀)
    (hkm : Even k.m) (hkn : Even k.n) : ∀ᶠ t : ℝ in atTop, ∀ s, TransportSign
      (fun r => D (t * (1 - 2 * r) : ℝ)) U₀ T₀ Q₀
      ((b.transport (τ 0) (τ 0)).append (f.transport (τ (-t)) (τ t)))
      ((k.transport (τ 0) (τ 0)).append (g.transport (τ t) (τ (-t)))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n)) * (SingularInstanton.relSign (D ⊤) U₀ T₀ Q₀ e b *
          SingularInstanton.relSign (D ⊥) U₀ T₀ Q₀ e k *
            SingularInstanton.relSign (D 0) U₀ T₀ Q₀ f g) := by
  have h𝒟 (s t : 𝓛) := (MetricBundle.isGlueing_lineOperators F.isIdentification_translate
    hσ.isInvertible 0 s s t).second
  let K : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)) :=
    c.comp ⟨Prod.fst, continuous_fst⟩
  have hK (a b b' : EReal) : diagonalOperator γ K a b = diagonalOperator γ K a b' :=
    congrArg (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V))
      (BoundedContinuousFunction.ext fun _ => rfl)
  have h₁ : diagonalOperator γ K ⊤ 0 =
      F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (β x)) := by
    rw [hx]
    exact congrArg (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V))
      (BoundedContinuousFunction.ext fun t => congrArg c (EReal.coe_add_top t))
  have h₀ : diagonalOperator γ K ⊥ 0 =
      F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (β y)) := by
    rw [hy]
    exact congrArg (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V))
      (BoundedContinuousFunction.ext fun t => congrArg c (EReal.add_bot (t : EReal)))
  have m₁ := MetricBundle.const_mem_lineOperators (F := F) (F' := F.cylinder) (γ := γ)
    (L := .id ℝ V) (L' := .id ℝ V) (β x)
  have m₀ := MetricBundle.const_mem_lineOperators (F := F) (F' := F.cylinder) (γ := γ)
    (L := .id ℝ V) (L' := .id ℝ V) (β y)
  have m : diagonalOperator γ K 0 0 ∈
      F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (β x) (β y) := by
    rw [hK 0 0 ⊥, hx, hy]
    exact diagonalOperator_bot_mem (B := K) hs
  have d₁ := h₁ ▸ hD ⊤
  have d₀ := h₀ ▸ hD ⊥
  obtain ⟨sb, hsb⟩ := exists_hasSign (σ := σ x x) d₁ (h𝒟 x x) m₁ hb
  obtain ⟨sk, hsk⟩ := exists_hasSign (σ := σ y y) d₀ (h𝒟 y y) m₀ hk
  obtain ⟨sf, hsf⟩ := exists_hasSign (σ := σ x y) (hD 0) (h𝒟 x y) m hf
  obtain ⟨sg, hsg⟩ := exists_hasSign (σ := σ x y) (hD 0) (h𝒟 x y) m hg
  have hQ (i) : (fun u => e.Q u i) ∈ Q₀ := absurd i.2 (by omega)
  rw [(hσ.hasSign_const x he).relSign_eq hsb d₁ (hσ.orients x x) m₁ hQ hb.2.1,
    (hσ.hasSign_const y he).relSign_eq hsk d₀ (hσ.orients y y) m₀ hQ hk.2.1,
    hsf.relSign_eq hsg (hD 0) (hσ.orients x y) m hf.2.1 hg.2.1]
  rw [← h₁] at hsb
  rw [← h₀] at hsk
  filter_upwards [hσ.eventually_transportSign_iff_of_realises (B := K) (D := fun a _ => D a) hs hp
    (fun a b => hK a b 0 ▸ hD a) (x := x) (x' := y) (y := x) (y' := y) hx hy hx hy hb' hk' hf' hg'
    hsb hsk (hK 0 ⊥ 0 ▸ hsf) (hK 0 ⊤ 0 ▸ hsg) hkm hkn] with t ht s
  have h1 (r : ℝ) : (1 - r) * t - r * t = t * (1 - 2 * r) := by ring
  have h2 := ht 0 0 s
  simp only [sub_zero, zero_sub, zero_add, neg_zero, h1] at h2
  rw [h2, show 1 * sb * (1 * sk) * (sf * sg) = sb * sf * (sk * sg) by ring]

end FurtherProofs.Orbifold
