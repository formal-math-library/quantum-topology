/-
Signs of equations over orbifolds which are switched before or after they run along a path.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedBorders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DiagonalOperators
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SquareFamilies

/-!
# Switched equations

The terms of an equation on paths depend on two times.  In the second one they run along a path from
an early to a late end, in the first one they switch from one kind to another.  If this happens long
before, then the equation looks early like the one that switches at the early end, and late like the
one of the path.  If it happens long after, then it looks early like the equation of the path with
the terms of the other kind, and late like the one that switches at the late end.  So a border of
each of these four equations gives a sign, which is the product of their four signs.

## Main definition

* `FurtherProofs.Orbifold.IsSwitched`: equations with these terms.

## Main result

* `FurtherProofs.Orbifold.IsSwitched.eventually_transportSign_iff_neg_one_pow`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (AreLocalForms ArePaths BorderFunction IsExhausting IsSplitting LooksLike
  Multiplies Orients Pieces append_form_mem continuous_diagonal eventually_two_mul isFar_exp_mul
  neg_one_pow_val tendsto_coe_add_atBot tendsto_coe_add_atTop tendsto_coe_zero tendsto_neg_place
  tendsto_place)
open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {δ : ℝ} {h : IsSquareSpace Φ fun t => δ * t}
  {hφ : ContDiff ℝ ∞ fun t => δ * t} {ν : Seminorm ℝ (SmoothSection F)}

variable (h hφ ν γ B) in
/-- The maps `D p q` of paths are realised by the operators with the terms `B (t + p, t + q)`.  From
the time `c` they look like `D (p + c) (q + c)`. -/
structure IsSwitched (D : EReal → EReal → X → X) : Prop where
  realises (p q : EReal) : (h.weakSpaces hφ).Realises (D p q) (diagonalOperator γ B p q)
  looksLike {ι : Type} {l : Filter ι} {p q c : ι → ℝ} {p₀ q₀ : EReal} (r : ι → ℝ) :
    Tendsto (fun i => ((p i + c i : ℝ) : EReal)) l (𝓝 p₀) →
      Tendsto (fun i => ((q i + c i : ℝ) : EReal)) l (𝓝 q₀) →
        LooksLike Φ ν l (fun i => D (p i) (q i)) c r U (D p₀ q₀)

variable {D : EReal → EReal → X → X} {τ : ℝ → X → X} {Q₀ : Set (X → ℝ)}

/-- **The sign of two borders** at places where the equation looks like the two of them. -/
private theorem IsSwitched.eventually_hasSign (hD : IsSwitched γ B h hφ ν D) (hτ : ArePaths τ Φ ν)
    (hQ₀ : AreLocalForms Φ ν Q₀)
    (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
    {P : Ioi (0 : ℝ) → Pieces F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)
      (F.cylinder.jets × F.cylinder.jets)
      (Lp V 2 Ψ.frame.cylinder.volume × Lp V 2 Ψ.frame.cylinder.volume)}
    (hP : IsExhausting atTop P) {c₁ c₂ p q : Ioi (0 : ℝ) → ℝ} (hP₁ : LiesAt F atTop P c₁)
    (hP₂ : LiesAt F atTop (fun i => (P i).swap) c₂)
    (hc : Tendsto (fun i => c₁ i - c₂ i) atTop (Bornology.cobounded ℝ)) {p₁ q₁ p₂ q₂ : EReal}
    (hp₁ : Tendsto (fun i => ((p i + c₁ i : ℝ) : EReal)) atTop (𝓝 p₁))
    (hq₁ : Tendsto (fun i => ((q i + c₁ i : ℝ) : EReal)) atTop (𝓝 q₁))
    (hp₂ : Tendsto (fun i => ((p i + c₂ i : ℝ) : EReal)) atTop (𝓝 p₂))
    (hq₂ : Tendsto (fun i => ((q i + c₂ i : ℝ) : EReal)) atTop (𝓝 q₂))
    (hL : IsSplitting atTop P (fun i => diagonalOperator γ B (p i) (q i))
      ((diagonalOperator γ B p₁ q₁).prodMap (diagonalOperator γ B p₂ q₂))) {f₁ f₂ : Border X X}
    (hf₁ : ∀ k, (fun u => f₁.Q u k) ∈ Q₀) (hf₂ : ∀ k, (fun u => f₂.Q u k) ∈ Q₀)
    {σ σ₁ σ₂ : BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)} {χ s₁ s₂ : ℤ}
    (h₁ : (h.weakSpaces hφ).HasSign (diagonalOperator γ B p₁ q₁) σ₁ f₁ s₁)
    (h₂ : (h.weakSpaces hφ).HasSign (diagonalOperator γ B p₂ q₂) σ₂ f₂ s₂)
    {𝒟 𝒟₁ 𝒟₂ : Set (F.cylinder.jets →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume)} (hσ : Orients 𝒟 σ)
    (hχ : Multiplies atTop P χ 𝒟 σ 𝒟₁ σ₁ 𝒟₂ σ₂)
    (h𝒟 : ∀ i, diagonalOperator γ B (p i) (q i) ∈ 𝒟) (h𝒟₁ : diagonalOperator γ B p₁ q₁ ∈ 𝒟₁)
    (h𝒟₂ : diagonalOperator γ B p₂ q₂ ∈ 𝒟₂) :
    ∀ᶠ i in atTop, (h.weakSpaces hφ).HasSign (diagonalOperator γ B (p i) (q i)) σ
      ((f₁.transport (τ (c₁ i)) (τ (-c₁ i))).append (f₂.transport (τ (c₂ i)) (τ (-c₂ i))))
      ((-1) ^ (f₁.m * (f₂.m + f₂.n)) * (χ * (s₁ * s₂))) := by
  have hc' : Tendsto (fun i => c₂ i - c₁ i) atTop (Bornology.cobounded ℝ) := by
    simpa only [Function.comp_def, neg_sub] using Filter.tendsto_neg_cobounded.comp hc
  exact h₁.eventually_append h₂ hτ hQ₀ hP (h.isPlaced hφ hτ hP₁) (h.isPlaced hφ hτ hP₂)
    (isFar_exp_mul hfar hc) (isFar_exp_mul hfar hc') (.of_forall fun i => hD.realises _ _)
    (hD.realises _ _) (hD.realises _ _) (hD.looksLike _ hp₁ hq₁) (hD.looksLike _ hp₂ hq₂) hL hf₁
    hf₂ hσ hχ (.of_forall h𝒟) h𝒟₁ h𝒟₂

/-- The equation where both times run through the line. -/
theorem diagonalOperator_coe_mem (hs : Ψ.sign = -1) (p q : ℝ) :
    diagonalOperator γ B p q ∈ F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤))
      (B (⊥, ⊥)) :=
  diagonalOperator_mem hs (tendsto_coe_add_atTop (EReal.coe_ne_bot p))
    (tendsto_coe_add_atTop (EReal.coe_ne_bot q)) (tendsto_coe_add_atBot (EReal.coe_ne_top p))
      (tendsto_coe_add_atBot (EReal.coe_ne_top q))

variable [I.Boundaryless]

section Order

variable (hD : IsSwitched γ B h hφ ν D) (hs : Ψ.sign = -1) (hτ : ArePaths τ Φ ν)
  (hQ₀ : AreLocalForms Φ ν Q₀)
  (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
  {σ σ₁ σ₂ : BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  (hσ : Orients (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ)
  {a : ℝ} {f₁ f₂ : Border X X} {χ s₁ s₂ : ℤ}
  (h₁ : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊤ 0) σ₁ f₁ s₁)
  (h₂ : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊥) σ₂ f₂ s₂)
  (hf₁ : ∀ k, (fun u => f₁.Q u k) ∈ Q₀) (hf₂ : ∀ k, (fun u => f₂.Q u k) ∈ Q₀)

include hD hs hτ hQ₀ hfar hσ h₁ h₂ hf₁ hf₂

/-- The late border comes first. -/
private theorem IsSwitched.eventually_hasSign_append
    (hχ : Multiplies atTop (laterPieces V F.isIdentification_translate a) χ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊤, ⊥))) σ₁
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊥)) (B (⊥, ⊥))) σ₂) :
    ∀ᶠ T : ℝ in atTop, (h.weakSpaces hφ).HasSign (diagonalOperator γ B ((2 * T : ℝ) : EReal) 0) σ
      ((f₁.transport (τ 0) (τ (-0))).append (f₂.transport (τ (-(2 * T))) (τ (2 * T))))
      ((-1) ^ (f₁.m * (f₂.m + f₂.n)) * (χ * (s₁ * s₂))) := by
  refine eventually_two_mul (p := fun K => (h.weakSpaces hφ).HasSign
    (diagonalOperator γ B (K : EReal) 0) σ ((f₁.transport (τ 0) (τ (-0))).append
      (f₂.transport (τ (-K)) (τ K))) ((-1) ^ (f₁.m * (f₂.m + f₂.n)) * (χ * (s₁ * s₂)))) a ?_
  simpa only [hs, neg_one_mul, neg_neg, EReal.coe_zero] using hD.eventually_hasSign hτ hQ₀ hfar
    (MetricFrame.End.isExhausting_laterPieces V F.isIdentification_translate a)
    (c₁ := fun _ => 0) (p := fun i => 2 * i - 2 * a) (q := fun _ => 0) (p₁ := ⊤) (q₁ := 0)
    (p₂ := 0) (q₂ := ⊥) (liesAt_laterPieces F a) (liesAt_laterPieces_swap F a)
    ((tendsto_place a fun i => by rw [hs]; ring).mono_right IsOrderBornology.atTop_le_cobounded)
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_place a fun i => by ring))
    (tendsto_coe_zero fun i => by ring) (tendsto_coe_zero fun i => by rw [hs]; ring)
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_neg_place a fun i => by rw [hs]; ring))
    (isSplitting_diagonalOperator γ B hs a) hf₁ hf₂ h₁ h₂ hσ hχ
    (fun i => diagonalOperator_coe_mem hs _ _) (diagonalOperator_top_mem hs)
    (diagonalOperator_bot_mem hs)

/-- The early border comes first. -/
private theorem IsSwitched.eventually_hasSign_append_swap
    (hχ : Multiplies atTop (fun i => (laterPieces V F.isIdentification_translate a i).swap) χ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊥)) (B (⊥, ⊥))) σ₂
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊤, ⊥))) σ₁) :
    ∀ᶠ T : ℝ in atTop, (h.weakSpaces hφ).HasSign (diagonalOperator γ B ((2 * T : ℝ) : EReal) 0) σ
      ((f₂.transport (τ (-(2 * T))) (τ (2 * T))).append (f₁.transport (τ 0) (τ (-0))))
      ((-1) ^ (f₂.m * (f₁.m + f₁.n)) * (χ * (s₂ * s₁))) := by
  refine eventually_two_mul (p := fun K => (h.weakSpaces hφ).HasSign
    (diagonalOperator γ B (K : EReal) 0) σ ((f₂.transport (τ (-K)) (τ K)).append
      (f₁.transport (τ 0) (τ (-0)))) ((-1) ^ (f₂.m * (f₁.m + f₁.n)) * (χ * (s₂ * s₁)))) a ?_
  simpa only [hs, neg_one_mul, neg_neg, EReal.coe_zero] using hD.eventually_hasSign hτ hQ₀ hfar
    (MetricFrame.End.isExhausting_laterPieces V F.isIdentification_translate a).swap
    (c₂ := fun _ => 0) (p := fun i => 2 * i - 2 * a) (q := fun _ => 0) (p₁ := 0) (q₁ := ⊥)
    (p₂ := ⊤) (q₂ := 0) (liesAt_laterPieces_swap F a) (liesAt_laterPieces F a)
    ((tendsto_neg_place a fun i => by rw [hs]; ring).mono_right IsOrderBornology.atBot_le_cobounded)
    (tendsto_coe_zero fun i => by rw [hs]; ring)
    (EReal.tendsto_coe_nhds_bot_iff.2 (tendsto_neg_place a fun i => by rw [hs]; ring))
    (EReal.tendsto_coe_nhds_top_iff.2 (tendsto_place a fun i => by ring))
    (tendsto_coe_zero fun i => by ring)
    (fun ε hε => (isSplitting_diagonalOperator γ B hs a ε hε).mono fun _ h => h.swap) hf₂ hf₁ h₂ h₁
    hσ hχ (fun i => diagonalOperator_coe_mem hs _ _) (diagonalOperator_bot_mem hs)
    (diagonalOperator_top_mem hs)

end Order

/-- The equations with other times form a continuous family. -/
private theorem IsSwitched.realisesFamily (hD : IsSwitched γ B h hφ ν D) (hs : Ψ.sign = -1)
    (hQ₀ : AreLocalForms Φ ν Q₀) (hν : ∀ u, Continuous fun t => ν (Φ u t))
    (h₁ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊤, ⊤)))).IsInvertible)
    (h₀ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊥, ⊥)))).IsInvertible)
    {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    (h.weakSpaces hφ).RealisesFamily Q₀ (Icc 0 1) (fun x => D (p x) (q x))
      fun x => diagonalOperator γ B (p x) (q x) := by
  have hlim {f : ℝ → ℝ} (hf : Continuous f) {l : Filter ℝ} {x : ℝ} (hl : l ≤ 𝓝[Icc 0 1] x) :
      Tendsto (fun i => ((f i + 0 : ℝ) : EReal)) l (𝓝 (f x)) := by
    simp only [add_zero]
    exact ((continuous_coe_real_ereal.comp hf).tendsto x).mono_left (hl.trans nhdsWithin_le_nhds)
  refine h.realisesFamily hφ (fun x _ => hD.realises _ _) (fun x _ => ?_) ?_ hQ₀ hν
    fun x _ l hl => hD.looksLike _ (hlim hp hl) (hlim hq hl)
  · exact MetricBundle.isFredholm_of_mem_lineOperators F.isIdentification_translate h₁ h₀
      (diagonalOperator_coe_mem hs _ _)
  · exact (continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
      ((continuous_diagonal B).comp (hp.prodMk hq))).clm_comp continuous_const)).clm_comp
        continuous_const)).continuousOn

/-- **The sign of equations which switch early.**  Transport from an equation with the border `f` to
one which switches long before the path compares the sign of `f` with those of a border `c` of the
early equation and a border `b` of the path. -/
theorem IsSwitched.eventually_transportSign_iff_of_hasSign (hD : IsSwitched γ B h hφ ν D)
    (hs : Ψ.sign = -1) (hτ : ArePaths τ Φ ν) (hQ₀ : AreLocalForms Φ ν Q₀)
    (hQτ : ∀ q ∈ Q₀, ∀ c, (fun u => q (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
    (i₁ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊤, ⊤)))).IsInvertible)
    (i₂ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊤, ⊥)))).IsInvertible)
    (i₃ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊥, ⊥)))).IsInvertible)
    {σ σb σc : BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)} {a : ℝ}
    (hσ : Orients (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ)
    (hσ' : Multiplies atTop (laterPieces V F.isIdentification_translate a) 1
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊤, ⊥))) σb
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊥)) (B (⊥, ⊥))) σc)
    {b c : Border X X} {sb sc : ℤ}
    (hb : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊤ 0) σb b sb)
    (hc : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊥) σc c sc)
    (hbQ : ∀ k, (fun u => b.Q u k) ∈ Q₀) (hcQ : ∀ k, (fun u => c.Q u k) ∈ Q₀) :
    ∀ᶠ T : ℝ in atTop, ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q → p 1 = 2 * T → q 1 = 0 →
      ∀ {f : Border X X} {sf : ℤ}, (∀ k, (fun u => f.Q u k) ∈ Q₀) →
      (h.weakSpaces hφ).HasSign (diagonalOperator γ B (p 0) (q 0)) σ f sf → ∀ s, TransportSign
        (fun x => D (p x) (q x)) U U Q₀ f
        ((c.transport (τ (-(2 * T))) (τ (2 * T))).append (b.transport (τ 0) (τ (-0)))) s ↔
          s = (-1) ^ (c.m * (b.m + b.n) + (c.m + c.n) * (b.m + b.n)) * (sf * (sc * sb)) := by
  have hG := MetricBundle.isGlueing_lineOperators F.isIdentification_translate
    (𝓛 := {z // (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B z))).IsInvertible})
    (β := fun z => B z.1) (fun z => z.2) a ⟨_, i₁⟩ ⟨_, i₂⟩ ⟨_, i₃⟩
  have hb' := hb.hasParity hG.first (diagonalOperator_top_mem hs)
  have hc' := hc.hasParity hG.second (diagonalOperator_bot_mem hs)
  filter_upwards [hD.eventually_hasSign_append_swap hs hτ hQ₀ hfar hσ hb hc hbQ hcQ
    (hG.multiplies_swap hσ hb' hc' hσ')] with T h₁ p q hp hq hp₁ hq₁ f sf hfQ hf s
  refine ((hD.realisesFamily hs hQ₀ hτ.continuous_size i₁ i₃ hp hq).transportSign_iff_of_hasSign
    hG.whole hσ (fun x _ => diagonalOperator_coe_mem hs _ _) hsep hfQ
      (append_form_mem (fun k => hQτ _ (hcQ k) _) fun k => hQτ _ (hbQ k) _) hf
        (by rw [hp₁, hq₁]; exact h₁)).trans ?_
  rw [← Nat.cast_mul, neg_one_pow_val, pow_add, mul_comm (b.m + b.n)]
  refine Eq.congr_right ?_
  ring

/-- **The sign of switched equations.**  The equations that switch at the ends of the path have the
borders `f` and `g`, those of the path have the borders `b` and `c`.  Transport from the equations
which switch before the path to those which switch after it gives the product of the signs, up to
the order of the further unknowns and equations. -/
theorem IsSwitched.eventually_transportSign_iff_neg_one_pow (hD : IsSwitched γ B h hφ ν D)
    (hs : Ψ.sign = -1) (hτ : ArePaths τ Φ ν) (hQ₀ : AreLocalForms Φ ν Q₀)
    (hQτ : ∀ q ∈ Q₀, ∀ c, (fun u => q (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
    (i₁ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊤, ⊤)))).IsInvertible)
    (i₂ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊥, ⊤)))).IsInvertible)
    (i₃ : (F.lineOperator F.cylinder γ (.id ℝ V) (.id ℝ V) (.const ℝ (B (⊥, ⊥)))).IsInvertible)
    {σ σb σc σf σg : BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)} {a : ℝ}
    (hσ : Orients (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ)
    (hσ₀ : Multiplies atTop (laterPieces V F.isIdentification_translate a) 1
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊤, ⊥))) σb
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊥)) (B (⊥, ⊥))) σf)
    (hσ₁ : Multiplies atTop (laterPieces V F.isIdentification_translate a) 1
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊥))) σ
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊤, ⊤)) (B (⊥, ⊤))) σg
      (F.lineOperators F.cylinder γ (.id ℝ V) (.id ℝ V) (B (⊥, ⊤)) (B (⊥, ⊥))) σc)
    {b c f g : Border X X} {sb sc sf sg : ℤ}
    (hb : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊤ 0) σb b sb)
    (hc : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊥ 0) σc c sc)
    (hf : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊥) σf f sf)
    (hg : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊤) σg g sg)
    (hbQ : ∀ k, (fun u => b.Q u k) ∈ Q₀) (hcQ : ∀ k, (fun u => c.Q u k) ∈ Q₀)
    (hfQ : ∀ k, (fun u => f.Q u k) ∈ Q₀) (hgQ : ∀ k, (fun u => g.Q u k) ∈ Q₀) :
    ∀ᶠ T : ℝ in atTop, ∀ s, TransportSign
      (fun x => D ((2 * T * (1 - x) : ℝ) : EReal) ((2 * T * x : ℝ) : EReal)) U U Q₀
      ((b.transport (τ 0) (τ (-0))).append (f.transport (τ (-(2 * T))) (τ (2 * T))))
      ((c.transport (τ (-(2 * T))) (τ (2 * T))).append (g.transport (τ 0) (τ (-0)))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n) + c.m * (g.m + g.n) + (c.m + c.n) * (g.m + g.n)) *
          (sb * sf * (sc * sg)) := by
  have hD' : IsSwitched γ (B.comp .prodSwap) h hφ ν fun p q => D q p :=
    ⟨fun p q => hD.realises q p, fun r h h' => hD.looksLike r h' h⟩
  filter_upwards [hD.eventually_hasSign_append hs hτ hQ₀ hfar hσ hb hf hbQ hfQ hσ₀,
    hD'.eventually_transportSign_iff_of_hasSign hs hτ hQ₀ hQτ hsep hfar i₁ i₂ i₃ hσ hσ₁ hg hc hgQ
      hcQ] with T h₀ h₁ s
  refine (h₁ (p := fun x => 2 * T * x) (q := fun x => 2 * T * (1 - x)) (by fun_prop) (by fun_prop)
    (mul_one _) (by ring) (append_form_mem (fun k => hQτ _ (hbQ k) _) fun k => hQτ _ (hfQ k) _)
      (by rw [mul_zero, sub_zero, mul_one]; exact h₀) s).trans (Eq.congr_right ?_)
  ring

end FurtherProofs.Orbifold
