/-
Signs over a cylinder which multiply when the cylinder is cut.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedSigns

/-!
# Coherent signs over a cylinder

Signs for the operators over a cylinder with given limits are coherent if they multiply whenever the
cylinder is cut at a late place.  They compare the borders of switched equations.

## Main definition

* `FurtherProofs.InstantonKnot.AreLineSigns γ L L' hF' β σ`

## Main result

* `FurtherProofs.InstantonKnot.AreLineSigns.eventually_transportSign_iff`
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.PropertyP
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open MetricFrame.End (laterPieces)

section Border

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ X} {W : WeakSpaces U E F}
  {L : E →L[ℝ] F} {σ : BorderFunction E F} {b : Border X X}

/-- The sign of a border is a unit. -/
theorem WeakSpaces.HasSign.mul_self {𝒟 : Set (E →L[ℝ] F)} {s : ℤ} (h : W.HasSign L σ b s)
    (hσ : Orients 𝒟 σ) (hL : L ∈ 𝒟) : s * s = 1 := by
  obtain ⟨R, hR, rfl⟩ := h
  exact hσ.mul_self (hR.toHasVectors.corner_eq.symm ▸ hL) hR.isInvertible

/-- **Framings have signs.** -/
theorem WeakSpaces.Realises.exists_hasSign [CompleteSpace E] [CompleteSpace F] {D : X → X}
    (h : W.Realises D L) (hL : L.IsFredholm) {Q₀ : Set (X → ℝ)} (hb : b.IsFraming D U U Q₀)
    (σ : BorderFunction E F) : ∃ s, W.HasSign L σ b s := by
  let V : Submodule ℝ U := .span ℝ (range fun j => ⟨b.ψ j, hb.1 j⟩)
  have : FiniteDimensional ℝ V := .span_of_finite ℝ (finite_range _)
  obtain ⟨S, hS, -⟩ := h.exists_reads hL ⟨hb.1, ⟨fun u v => hb.2.2.1 u u.2 v v.2,
    fun c u => hb.2.2.2.1 c u u.2⟩, hb.2.2.2.2⟩ V fun j => Submodule.subset_span ⟨j, rfl⟩
  exact ⟨_, S, hS, rfl⟩

end Border

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'} {𝓛 : Type*}

/-- The signs `σ s t` of the operators over a cylinder with the limits `β s` and `β t` are
**coherent**: they multiply if the cylinder is cut at a late place. -/
structure AreLineSigns (γ : Fin (n + 1) → V' →L[ℝ] W) (L : V' →L[ℝ] V) (L' : V →L[ℝ] W)
    (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))
    (σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)) : Prop where
  isInvertible (s : 𝓛) : (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible
  orients (s t : 𝓛) : Orients (F.lineOperators F' γ L L' (β s) (β t)) (σ s t)
  multiplies (r s t : 𝓛) : ∀ᶠ a : Ioi (0 : ℝ) in atTop,
    Multiplies atTop (laterPieces W hF' a) 1 (F.lineOperators F' γ L L' (β r) (β t)) (σ r t)
      (F.lineOperators F' γ L L' (β r) (β s)) (σ r s) (F.lineOperators F' γ L L' (β s) (β t))
        (σ s t)

variable {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {δ : ℝ} {h : IsSquareSpace Φ fun t => δ * t}
  {hφ : ContDiff ℝ ∞ fun t => δ * t} {ν : Seminorm ℝ (SmoothSection F)}
  {D : EReal → EReal → X → X} {τ : ℝ → X → X} {Q₀ : Set (X → ℝ)}

/-- **The sign of switched equations** is the product of the signs of four borders up to the order
of their unknowns and equations, and it is not zero. -/
theorem AreLineSigns.eventually_transportSign_iff
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ)
    (hD : IsSwitched γ B h hφ ν D) (hs : Ψ.sign = -1) (hτ : ArePaths τ Φ ν)
    (hQ₀ : AreLocalForms Φ ν Q₀) (hQτ : ∀ q ∈ Q₀, ∀ c, (fun u => q (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
    {x x' y y' : 𝓛} (hx : β x = B (⊤, ⊥)) (hx' : β x' = B (⊥, ⊥)) (hy : β y = B (⊤, ⊤))
    (hy' : β y' = B (⊥, ⊤)) {b c f g : Border X X} {sb sc sf sg : ℤ}
    (hb : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊤ 0) (σ y x) b sb)
    (hc : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊥ 0) (σ y' x') c sc)
    (hf : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊥) (σ x x') f sf)
    (hg : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊤) (σ y y') g sg)
    (hbQ : ∀ k, (fun u => b.Q u k) ∈ Q₀) (hcQ : ∀ k, (fun u => c.Q u k) ∈ Q₀)
    (hfQ : ∀ k, (fun u => f.Q u k) ∈ Q₀) (hgQ : ∀ k, (fun u => g.Q u k) ∈ Q₀) :
    sb * sf * (sc * sg) ≠ 0 ∧ ∀ᶠ T : ℝ in atTop, ∀ s, TransportSign
      (fun x => D ((2 * T * (1 - x) : ℝ) : EReal) ((2 * T * x : ℝ) : EReal)) U U Q₀
      ((b.transport (τ 0) (τ (-0))).append (f.transport (τ (-(2 * T))) (τ (2 * T))))
      ((c.transport (τ (-(2 * T))) (τ (2 * T))).append (g.transport (τ 0) (τ (-0)))) s ↔
        s = (-1) ^ (b.m * (f.m + f.n) + c.m * (g.m + g.n) + (c.m + c.n) * (g.m + g.n)) *
          (sb * sf * (sc * sg)) := by
  let e : Bool → Bool → 𝓛 := fun a b => cond a (cond b y x) (cond b y' x')
  let t : Bool → EReal := fun a => cond a ⊤ ⊥
  have h1 : (fun z : Bool × Bool => β (e z.1 z.2)) = fun z => B (t z.1, t z.2) :=
    funext fun ⟨a, b⟩ => by cases a <;> cases b <;> assumption
  have h2 : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate
      (fun z : Bool × Bool => β (e z.1 z.2)) fun z w => σ (e z.1 z.2) (e w.1 w.2) :=
    ⟨fun s => hσ.isInvertible _, fun s t => hσ.orients _ _, fun r s t => hσ.multiplies _ _ _⟩
  rw [h1] at h2
  obtain ⟨a, h3, h4⟩ := ((h2.multiplies (true, true) (true, false) (false, false)).and
    (h2.multiplies (true, true) (false, true) (false, false))).exists
  refine ⟨?_, hD.eventually_transportSign_iff_neg_one_pow hs hτ hQ₀ hQτ hsep hfar
    (h2.isInvertible (true, true)) (h2.isInvertible (false, true)) (h2.isInvertible (false, false))
      (h2.orients (true, true) (false, false)) h3 h4 hb hc hf hg hbQ hcQ hfQ hgQ⟩
  have h5 := hb.mul_self (h2.orients (true, true) (true, false)) (diagonalOperator_top_mem hs)
  have h6 := hf.mul_self (h2.orients (true, false) (false, false)) (diagonalOperator_bot_mem hs)
  have h7 := hc.mul_self (h2.orients (false, true) (false, false))
    (diagonalOperator_bot_mem (B := B.comp .prodSwap) hs)
  have h8 := hg.mul_self (h2.orients (true, true) (false, true))
    (diagonalOperator_top_mem (B := B.comp .prodSwap) hs)
  exact mul_ne_zero (mul_ne_zero (left_ne_zero_of_mul_eq_one h5) (left_ne_zero_of_mul_eq_one h6))
    (mul_ne_zero (left_ne_zero_of_mul_eq_one h7) (left_ne_zero_of_mul_eq_one h8))

end FurtherProofs.InstantonKnot
