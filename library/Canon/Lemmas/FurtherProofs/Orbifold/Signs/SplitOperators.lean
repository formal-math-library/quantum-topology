/-
Orientations of an operator on slow paths over an orbifold and of the operator which is left when a
complex linear one splits off early.
-/
import Canon.Lemmas.FloerApplications.Taubes.ComplexFramingSign
import Canon.Lemmas.Supplements.DeterminantLine.PairedOrientations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexFramings
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowBorders
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.SlidingBorders

/-!
# Operators which split

The terms of an equation on slow paths depend on two times.  If the first time runs from a fixed one
to a late one, the operator splits into an early one and a late one.  If the early one is complex
linear, its complex framings relate the orientations of the determinant lines of the operator at the
beginning and of the late one.

## Main definition

* `FurtherProofs.Orbifold.SplitsWithSign`: the sign of the framings of the three operators.

## Main results

* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_splitsWithSign_iff`: the sign, by coherent
  signs.
* `FurtherProofs.Orbifold.IsSlidingTerm.eventually_exists_hasSign_of_splitsWithSign`: a common
  sign.
* `FurtherProofs.Orbifold.IsSlidingTerm.exists_splitsWithSign`: the signs.
* `FurtherProofs.Orbifold.IsSlidingTerm.existsUnique_equiv_ray`: the orientations.
-/

open Filter Manifold MeasureTheory Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open Supplements.DeterminantLine (IsInducedBy Line)
open SingularInstanton (Border TransportSign relSign relSign_self)
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (AreLocalForms BorderFunction HasSmoothCore IsPathOperator
  IsSlidingTerm IsSlowSpace IsWeakEigenvector Orients WeakSpaces cylinderSymbol fasterPart_le
  isFraming_of_isComplexFraming orderSize relSign_eq_of_le)
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Abstract

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X}
  {W : WeakSpaces U E F} {D : X → X} {L : E →L[ℝ] F} {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F}
  {Q₀ : Set (X → ℝ)} {b b' : Border X X} {s s' : ℤ}

/-- The sign of a framing is a unit. -/
theorem isUnit_of_hasSign (hσ : Orients 𝒟 σ) (hL𝒟 : L ∈ 𝒟) (hs : W.HasSign L σ b s) :
    IsUnit s := by
  obtain ⟨R, hR, rfl⟩ := hs
  exact .of_mul_eq_one _ (hσ.mul_self (hR.corner_eq ▸ hL𝒟) hR.isInvertible)

/-- The relative sign of two framings which have signs on fewer paths. -/
theorem relSign_eq_mul_of_hasSign [CompleteSpace E] [CompleteSpace F] {U' : Submodule ℝ X}
    (hU : U ≤ U') (h : W.Realises D L ∧ L.IsFredholm) (hσ : Orients 𝒟 σ) (hL𝒟 : L ∈ 𝒟)
    (hQ₀ : ∀ q ∈ Q₀, IsLinearMap ℝ fun u : U => q u) (hb : b.IsFraming D U' U' Q₀)
    (hb' : b'.IsFraming D U' U' Q₀) (hs : W.HasSign L σ b s) (hs' : W.HasSign L σ b' s') :
    relSign D U' U' Q₀ b b' = s * s' := by
  have h1 := hs.isFraming h.1 hb.2.1 hQ₀
  have h2 := hs'.isFraming h.1 hb'.2.1 hQ₀
  obtain ⟨R, hR, rfl⟩ := hs
  obtain ⟨R', hR', rfl⟩ := hs'
  rw [← relSign_eq_of_le hU hb hb' h1 h2, hR.relSign_eq h.1 h.2 h1 h2 hR',
    hσ.mul_eq_sign (hR.corner_eq ▸ hL𝒟) (hR'.corner_eq ▸ hL𝒟) hR.isInvertible hR'.isInvertible]

/-- Transport of the framing `f` of the operator `D p 0` to operators `D T 0`, which split for late
times `T`, compares it with the framings `c` of the early and `b` of the late operator, which are
moved by `τ` to their places.  The sign is `s`. -/
def SplitsWithSign (D : EReal → EReal → X → X) (τ : ℝ → X → X) (U : Set X) (Q₀ : Set (X → ℝ))
    (p : ℝ) (f c b : Border X X) (s : ℤ) : Prop :=
  ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (fun r => D ((p + r * (T - p) : ℝ) : EReal) (0 : ℝ)) U U Q₀ f
    ((c.transport (τ (-T)) (τ T)).append b) s

end Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  {A : End ℝ (SmoothSection F)} {hA : SolvableOperator A}
  {k k' : EReal → EReal → End ℝ (SmoothSection F)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {D : EReal → EReal → X → X}

namespace IsSlidingTerm

variable [Nonempty N] (h : IsSlidingTerm hA k B)
  (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hβA : -hβ.operator = A)

include h h' hs hcl hβA

omit [Nonempty N] h h' hs hcl hβA in
/-- The operators in terms of their limits. -/
private theorem slidingOperator_mem {δ : ℝ}
    {x y z : Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hx : x = B (⊤, ⊤) - δ • .id ℝ _) (hy : y = B (⊤, ⊥) - δ • .id ℝ _)
    (hz : z = B (⊥, ⊥) - δ • .id ℝ _) (p : ℝ) :
    slidingOperator β B δ p 0 ∈ F.lineOperators (Ψ := T.earlyEnd) F.cylinder (cylinderSymbol β)
        (.id ℝ V) (.id ℝ V) x z ∧
    slidingOperator β B δ ⊤ 0 ∈ F.lineOperators (Ψ := T.earlyEnd) F.cylinder (cylinderSymbol β)
        (.id ℝ V) (.id ℝ V) x y ∧
    slidingOperator β B δ 0 ⊥ ∈ F.lineOperators (Ψ := T.earlyEnd) F.cylinder (cylinderSymbol β)
        (.id ℝ V) (.id ℝ V) y z := by
  rw [hx, hy, hz]
  simp only [sub_smul_id_eq_weightedTerms]
  exact ⟨diagonalOperator_coe_mem rfl p 0, diagonalOperator_top_mem rfl,
    diagonalOperator_bot_mem rfl⟩

variable (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
  (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))
  (hgap : ∀ τ x y, IsWeakEigenvector (-A + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) {m : ℕ}
  {Q₀ : Set (X → ℝ)} (hQ₀ : AreLocalForms Φ (orderSize hA m) Q₀) {τ : ℝ → X → X}
  (hτ : ∀ c (v w : U), (∀ t, Φ v t = Φ w (t - c)) → v = τ c w)
  (hτ₀ : ∀ u, τ 0 u = u) (hQτ : ∀ l ∈ Q₀, ∀ c, (fun u => l (τ c u)) ∈ Q₀)
  (hQ : ∀ l ∈ Q₀, IsLinearMap ℝ fun u : U => l u)
  (hsep : ∀ u ∈ U, (∀ l ∈ Q₀, l u = 0) → u = 0) {p : ℝ} {f f' c c' b b' : Border X X}

include hc hΦ hD hgap hQ₀ hτ hτ₀ hQτ hsep

omit [Nonempty N] in
/-- **The sign of framings** of an operator which splits is the product of their coherent signs. -/
theorem eventually_splitsWithSign_iff :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {γ : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)},
      AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (.id ℝ V) (.id ℝ V)
        F.isIdentification_translate γ σ →
      ∀ {x y z : 𝓛}, γ x = B (⊤, ⊤) - δ • .id ℝ _ → γ y = B (⊤, ⊥) - δ • .id ℝ _ →
      γ z = B (⊥, ⊥) - δ • .id ℝ _ → ∀ {b c f : Border X X} {sb sc sf s : ℤ} {p : ℝ},
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊤ 0) (σ x y) b sb →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊥) (σ y z) c sc →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ p 0) (σ x z) f sf →
        (∀ k, (fun u => b.Q u k) ∈ Q₀) → (∀ k, (fun u => c.Q u k) ∈ Q₀) →
        (∀ k, (fun u => f.Q u k) ∈ Q₀) → Even c.m → Even c.n →
        (SplitsWithSign D τ U Q₀ p f c b s ↔ s = sf * (sc * sb)) := by
  have e (b : Border X X) : b.transport (τ 0) (τ (-0)) = b := by
    obtain ⟨m, n, ψ, Q, N⟩ := b
    have h0 : τ 0 = id := funext hτ₀
    simp only [Border.transport, neg_zero, h0, id]
    rfl
  filter_upwards [eventually_transportSign_of_hasSign h h' hc hΦ hD hβ hs hcl hβA hgap hQ₀ hτ hQτ
    hsep] with δ h1 hδ 𝓛 γ σ hσ x y z hx hy hz b c f sb sc sf s p hb hc₀ hf hbQ hcQ hfQ hm hn
  obtain ⟨m₁, m₂, m₃⟩ := slidingOperator_mem (β := β) hx hy hz p
  have h2 := h1 hδ hσ hx hy hz hb hc₀ hf hbQ hcQ hfQ hm hn
    ((isUnit_of_hasSign (hσ.orients x z) m₁ hf).mul
      ((isUnit_of_hasSign (hσ.orients y z) m₃ hc₀).mul
        (isUnit_of_hasSign (hσ.orients x y) m₂ hb))).ne_zero
  rw [e] at h2
  constructor
  · rintro ⟨T₀, h3⟩
    obtain ⟨T, h4, h5⟩ := (h2.and (eventually_ge_atTop T₀)).exists
    exact (h3 T h5).eq_sign h4
  · rintro rfl
    exact eventually_atTop.1 h2

omit [Nonempty N] in
/-- **Framings which are related** by framings of the early operator with the sign one have the same
coherent sign. -/
theorem eventually_exists_hasSign_of_splitsWithSign (hb : b.IsFraming (D ⊤ 0) U U Q₀)
    (hf : f.IsFraming (D p 0) U U Q₀) (hcQ : ∀ k, (fun u => c.Q u k) ∈ Q₀) (hm : Even c.m)
    (hn : Even c.n) (h₁ : SplitsWithSign D τ U Q₀ p f c b 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type*}
      {γ : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
      {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 T.cylinder.volume)},
      AreLineSigns (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β) (.id ℝ V) (.id ℝ V)
        F.isIdentification_translate γ σ →
      ∀ {x y z : 𝓛}, γ x = B (⊤, ⊤) - δ • .id ℝ _ → γ y = B (⊤, ⊥) - δ • .id ℝ _ →
      γ z = B (⊥, ⊥) - δ • .id ℝ _ →
        (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ 0 ⊥) (σ y z) c 1 →
        ∃ s, (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ ⊤ 0) (σ x y) b s ∧
          (IsSlowSpace.fasterSpaces hΦ hδ).HasSign (slidingOperator β B δ p 0) (σ x z) f s := by
  filter_upwards [eventually_splitsWithSign_iff h h' hβ hs hcl hβA hc hΦ hD hgap hQ₀ hτ hτ₀ hQτ
    hsep, eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hb,
    eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hf] with δ h2 h3 h4 hδ 𝓛 γ σ hσ x y z hx
      hy hz hc₁
  obtain ⟨s, h5⟩ := h3 hδ (σ x y)
  obtain ⟨s', h6⟩ := h4 hδ (σ x z)
  have h7 := (h2 hδ hσ hx hy hz h5 hc₁ h6 hb.2.1 hcQ hf.2.1 hm hn).1 h₁
  rw [one_mul] at h7
  exact ⟨s, h5, Int.eq_of_mul_eq_one h7.symm ▸ h6⟩

include hQ

/-- **The signs of framings** of an operator which splits: framings of the three operators have a
sign, and the signs change by the relative signs of the framings. -/
theorem exists_splitsWithSign (hf : f.IsFraming (D p 0) U U Q₀) (hf' : f'.IsFraming (D p 0) U U Q₀)
    (hc₀ : c.IsFraming (D 0 ⊥) U U Q₀) (hc' : c'.IsFraming (D 0 ⊥) U U Q₀)
    (hb : b.IsFraming (D ⊤ 0) U U Q₀) (hb' : b'.IsFraming (D ⊤ 0) U U Q₀) (hm : Even c.m)
    (hn : Even c.n) (hm' : Even c'.m) (hn' : Even c'.n) : ∃ s s' : ℤˣ,
      (s * s' : ℤˣ) = relSign (D p 0) U U Q₀ f f' * relSign (D 0 ⊥) U U Q₀ c c' *
        relSign (D ⊤ 0) U U Q₀ b b' ∧
      (∀ t, SplitsWithSign D τ U Q₀ p f c b t ↔ t = s) ∧
        ∀ t, SplitsWithSign D τ U Q₀ p f' c' b' t ↔ t = s' := by
  obtain ⟨δ, ⟨⟨⟨σ, hσ⟩, h1⟩, h2, ⟨h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩, hδ⟩ :=
    (((eventually_exists_areLineSigns h h' hβ hs hcl hβA ![(⊤, ⊤), (⊤, ⊥), (⊥, ⊥)]).and
      (eventually_splitsWithSign_iff h h' hβ hs hcl hβA hc hΦ hD hgap hQ₀ hτ hτ₀ hQτ hsep)).and
        ((eventually_realises h h' hc hΦ hD hβ hs hcl hβA).and
          (((eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hf).and
            (eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hf')).and
              (((eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hc₀).and
                (eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hc')).and
                  ((eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hb).and
                    (eventually_exists_hasSign h h' hc hΦ hD hβ hs hcl hβA hb')))))).and
      self_mem_nhdsWithin |>.exists
  obtain ⟨m₁, m₂, m₃⟩ := slidingOperator_mem (β := β) (B := B) (δ := δ) rfl rfl rfl p
  have key {D' : X → X} {L} {𝒟} {ς}
      (hL : L.IsFredholm ∧ (IsSlowSpace.fasterSpaces hΦ hδ).Realises D' L) (hς : Orients 𝒟 ς)
      (h𝒟 : L ∈ 𝒟) {b b' : Border X X} (hb : b.IsFraming D' U U Q₀) (hb' : b'.IsFraming D' U U Q₀)
      {s s'} (h1 : (IsSlowSpace.fasterSpaces hΦ hδ).HasSign L ς b s)
      (h2 : (IsSlowSpace.fasterSpaces hΦ hδ).HasSign L ς b' s') : ∃ t t' : ℤˣ, s = t ∧ s' = t' ∧
        relSign D' U U Q₀ b b' = t * t' := by
    obtain ⟨t, rfl⟩ := isUnit_of_hasSign hς h𝒟 h1
    obtain ⟨t', rfl⟩ := isUnit_of_hasSign hς h𝒟 h2
    exact ⟨t, t', rfl, rfl, relSign_eq_mul_of_hasSign fasterPart_le hL.symm hς h𝒟 (fun l hl =>
      ((hQ l hl).mk' _ ∘ₗ Submodule.inclusion fasterPart_le).isLinear) hb hb' h1 h2⟩
  obtain ⟨sf, hsf⟩ := h3 hδ (σ 0 2)
  obtain ⟨sf', hsf'⟩ := h4 hδ (σ 0 2)
  obtain ⟨sc, hsc⟩ := h5 hδ (σ 1 2)
  obtain ⟨sc', hsc'⟩ := h6 hδ (σ 1 2)
  obtain ⟨sb, hsb⟩ := h7 hδ (σ 0 1)
  obtain ⟨sb', hsb'⟩ := h8 hδ (σ 0 1)
  obtain ⟨sf, sf', rfl, rfl, e₁⟩ := key (h2 hδ p 0) (hσ.orients 0 2) m₁ hf hf' hsf hsf'
  obtain ⟨sc, sc', rfl, rfl, e₂⟩ := key (h2 hδ 0 ⊥) (hσ.orients 1 2) m₃ hc₀ hc' hsc hsc'
  obtain ⟨sb, sb', rfl, rfl, e₃⟩ := key (h2 hδ ⊤ 0) (hσ.orients 0 1) m₂ hb hb' hsb hsb'
  refine ⟨sf * (sc * sb), sf' * (sc' * sb'), ?_, fun t => ?_, fun t => ?_⟩
  · rw [e₁, e₂, e₃]
    push_cast
    ring
  · exact_mod_cast h1 hδ hσ (x := 0) (y := 1) (z := 2) rfl rfl rfl hsb hsc hsf hb.2.1 hc₀.2.1 hf.2.1
      hm hn
  · exact_mod_cast h1 hδ hσ (x := 0) (y := 1) (z := 2) rfl rfl rfl hsb' hsc' hsf' hb'.2.1 hc'.2.1
      hf'.2.1 hm' hn'

omit [Nonempty N] hgap hQ₀ hτ hτ₀ hQτ in
/-- **Framings exist.** -/
theorem exists_isFraming (p q : EReal) : ∃ b : Border X X, b.IsFraming (D p q) U U Q₀ := by
  obtain ⟨δ, ⟨h1, h2⟩, hδ⟩ := ((eventually_realises h h' hc hΦ hD hβ hs hcl hβA).and
    (eventually_isFraming h h' hc hΦ hD hβ hs hcl hβA hQ)).and self_mem_nhdsWithin |>.exists
  obtain ⟨h3, h4⟩ := h1 hδ p q
  exact (h4.exists_isFraming h3
    (fun l hl => ((hQ l hl).mk' _ ∘ₗ Submodule.inclusion fasterPart_le).isLinear)
    fun u hu => hsep u (fasterPart_le hu)).imp fun _ => h2 p q

/-- Let the framings in `𝒞` of the early operator have relative signs one.  Then they relate the
orientations of the determinant lines of the late operator and of the operator which splits by
exactly one bijection. -/
private theorem existsUnique_equiv_ray_of_mem (L₁ : IsLinearMap ℝ fun u : U => D ⊤ 0 u)
    (L₂ : IsLinearMap ℝ fun u : U => D p 0 u) (hQ' : ∀ q ∈ Q₀, (fun u => -q u) ∈ Q₀)
    (h0 : (fun _ => 0) ∈ Q₀) {𝒞 : Set (Border X X)} (h𝒞 : 𝒞.Nonempty)
    (hc₁ : ∀ c ∈ 𝒞, c.IsFraming (D 0 ⊥) U U Q₀ ∧ Even c.m ∧ Even c.n)
    (hc₂ : ∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, relSign (D 0 ⊥) U U Q₀ c c' = 1) :
    ∃! e : Ray ℝ (Line L₁ U) ≃ Ray ℝ (Line L₂ U), ∀ {b f o}, b.IsFraming (D ⊤ 0) U U Q₀ →
      f.IsFraming (D p 0) U U Q₀ → IsInducedBy b o →
        (IsInducedBy f (e o) ↔ ∃ c ∈ 𝒞, SplitsWithSign D τ U Q₀ p f c b 1) := by
  have key {b b' f f' c c' : Border X X} (hb : b.IsFraming (D ⊤ 0) U U Q₀)
      (hb' : b'.IsFraming (D ⊤ 0) U U Q₀) (hf : f.IsFraming (D p 0) U U Q₀)
      (hf' : f'.IsFraming (D p 0) U U Q₀) (hc₀ : c ∈ 𝒞) (hc' : c' ∈ 𝒞) :=
    exists_splitsWithSign h h' hβ hs hcl hβA hc hΦ hD hgap hQ₀ hτ hτ₀ hQτ hQ hsep hf hf'
      (hc₁ c hc₀).1 (hc₁ c' hc').1 hb hb' (hc₁ c hc₀).2.1 (hc₁ c hc₀).2.2 (hc₁ c' hc').2.1
      (hc₁ c' hc').2.2
  have r₁ {b : Border X X} (hb : b.IsFraming (D ⊤ 0) U U Q₀) : relSign (D ⊤ 0) U U Q₀ b b = 1 :=
    relSign_self hb U.zero_mem U.zero_mem L₁.map_zero
  have r₂ {f : Border X X} (hf : f.IsFraming (D p 0) U U Q₀) : relSign (D p 0) U U Q₀ f f = 1 :=
    relSign_self hf U.zero_mem U.zero_mem L₂.map_zero
  obtain ⟨c₀, hc₀⟩ := h𝒞
  obtain ⟨b₀, hb₀⟩ := exists_isFraming h h' hβ hs hcl hβA hc hΦ hD hQ hsep ⊤ 0
  obtain ⟨f₀, hf₀⟩ := exists_isFraming h h' hβ hs hcl hβA hc hΦ hD hQ hsep p 0
  classical
  let s (b f : Border X X) : ℤˣ :=
    if h : ∃ s : ℤˣ, ∀ t, SplitsWithSign D τ U Q₀ p f c₀ b t ↔ t = s then h.choose else 1
  have hs' {b f : Border X X} (hb : b.IsFraming (D ⊤ 0) U U Q₀) (hf : f.IsFraming (D p 0) U U Q₀)
      (t : ℤ) : SplitsWithSign D τ U Q₀ p f c₀ b t ↔ t = s b f := by
    obtain ⟨s₁, -, -, h1, -⟩ := key hb hb hf hf hc₀ hc₀
    have h2 : ∃ s : ℤˣ, ∀ t, SplitsWithSign D τ U Q₀ p f c₀ b t ↔ t = s := ⟨s₁, h1⟩
    simp only [s, dif_pos h2]
    exact h2.choose_spec t
  have h1 := Supplements.DeterminantLine.existsUnique_equiv_ray_of_sign L₁ L₂ hQ' h0 hb₀ hf₀
    (s := s) fun {b f b' f'} hb hf hb' hf' => by
      obtain ⟨s₁, s₂, h1, h2, h3⟩ := key hb hb' hf hf' hc₀ hc₀
      rw [Units.ext ((hs' hb hf _).1 ((h2 s₁).2 rfl)),
        Units.ext ((hs' hb' hf' _).1 ((h3 s₂).2 rfl))] at h1
      rw [h1, hc₂ c₀ hc₀ c₀ hc₀, mul_one, mul_comm]
  have h2 {b f c : Border X X} (hb : b.IsFraming (D ⊤ 0) U U Q₀) (hf : f.IsFraming (D p 0) U U Q₀)
      (hc : c ∈ 𝒞) : SplitsWithSign D τ U Q₀ p f c b 1 ↔ s b f = 1 := by
    obtain ⟨s₁, s₂, h1, h2, h3⟩ := key hb hb hf hf hc hc₀
    rw [r₁ hb, r₂ hf, hc₂ c hc c₀ hc₀, Units.ext ((hs' hb hf _).1 ((h3 s₂).2 rfl))] at h1
    rw [h2, ← Units.val_one, Units.val_inj, eq_comm]
    clear h2 h3
    generalize s b f = x at h1 ⊢
    revert s₁ x
    decide
  have h3 {b f : Border X X} (hb : b.IsFraming (D ⊤ 0) U U Q₀) (hf : f.IsFraming (D p 0) U U Q₀) :
      (∃ c ∈ 𝒞, SplitsWithSign D τ U Q₀ p f c b 1) ↔ s b f = 1 :=
    ⟨fun ⟨_, hc, h⟩ => (h2 hb hf hc).1 h, fun h => ⟨c₀, hc₀, (h2 hb hf hc₀).2 h⟩⟩
  exact (existsUnique_congr fun e => ⟨fun he _ _ _ hb hf ho => (he hb hf ho).trans (h3 hb hf).symm,
    fun he _ _ _ hb hf ho => (he hb hf ho).trans (h3 hb hf)⟩).1 h1

/-- **Orientations of an operator which splits.**  If the early operator is complex linear, then its
complex framings relate the orientations of the determinant lines of the late operator and of the
operator which splits by exactly one bijection. -/
theorem existsUnique_equiv_ray (L₁ : IsLinearMap ℝ fun u : U => D ⊤ 0 u)
    (L₂ : IsLinearMap ℝ fun u : U => D p 0 u) (hQ' : ∀ q ∈ Q₀, (fun u => -q u) ∈ Q₀)
    (h0 : (fun _ => 0) ∈ Q₀) {J : X →ₗ[ℝ] X} (hJU : ∀ u ∈ U, J u ∈ U)
    (hJJ : ∀ u ∈ U, J (J u) = -u) (hDJ : ∀ u ∈ U, D 0 ⊥ (J u) = J (D 0 ⊥ u))
    (hQJ : ∀ q ∈ Q₀, (fun u => -q (J u)) ∈ Q₀) :
    ∃! e : Ray ℝ (Line L₁ U) ≃ Ray ℝ (Line L₂ U), ∀ {b f o}, b.IsFraming (D ⊤ 0) U U Q₀ →
      f.IsFraming (D p 0) U U Q₀ → IsInducedBy b o → (IsInducedBy f (e o) ↔
        ∃ c, c.IsComplexFraming (D 0 ⊥) J J U U Q₀ ∧ SplitsWithSign D τ U Q₀ p f c b 1) := by
  have L₀ := hΦ.isLinearMap hc (h.isOrderZero 0 ⊥) (hD 0 ⊥)
  obtain ⟨b₀, hb₀⟩ := exists_isFraming h h' hβ hs hcl hβA hc hΦ hD hQ hsep 0 ⊥
  refine existsUnique_equiv_ray_of_mem h h' hβ hs hcl hβA hc hΦ hD hgap hQ₀ hτ hτ₀ hQτ hQ hsep L₁ L₂
    hQ' h0 (𝒞 := {c | c.IsComplexFraming (D 0 ⊥) J J U U Q₀})
    (InstantonKnot.exists_isComplexFraming hb₀ L₀ (J ∘ₗ U.subtype).isLinear hJU hJJ hDJ hQ hsep hQJ)
    (fun c hc => ⟨isFraming_of_isComplexFraming hc, ?_⟩) fun c hc c' hc' =>
      FarFloer.Taubes.relSign_eq_one_of_isComplexFraming_of_mem L₀ hJU hDJ hJU hJJ hc hc'
        ((isFraming_of_isComplexFraming hc).index_eq L₀ (isFraming_of_isComplexFraming hc'))
  obtain ⟨k, l, ψ, Q, M, rfl, -⟩ := hc
  exact ⟨even_two.mul_left k, even_two.mul_left l⟩

end IsSlidingTerm

end FurtherProofs.Orbifold
