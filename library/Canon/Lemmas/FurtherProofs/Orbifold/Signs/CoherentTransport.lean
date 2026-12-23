/-
Transported signs of switched equations over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedSigns

/-!
# Coherent signs and switched equations

Coherent signs over a cylinder compare the borders of switched equations.

## Main results

* `FurtherProofs.Orbifold.AreLineSigns.eventually_transportSign_iff_of_hasSign`: one switch moves.
* `FurtherProofs.Orbifold.AreLineSigns.eventually_transportSign_iff`: two switches move.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open SingularInstanton (Border TransportSign)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open InstantonKnot (AreLocalForms ArePaths BorderFunction)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {𝓛 : Type*} {γ : Fin (n + 1) → V →L[ℝ] V}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {δ : ℝ} {h : IsSquareSpace Φ fun t => δ * t}
  {hφ : ContDiff ℝ ∞ fun t => δ * t} {ν : Seminorm ℝ (SmoothSection F)}
  {D : EReal → EReal → X → X} {τ : ℝ → X → X} {Q₀ : Set (X → ℝ)}

/-- **The sign of equations which switch early** is the product of the signs of three borders, if
one of them has even numbers of unknowns and equations. -/
theorem AreLineSigns.eventually_transportSign_iff_of_hasSign
    (hσ : AreLineSigns γ (.id ℝ V) (.id ℝ V) F.isIdentification_translate β σ)
    (hD : IsSwitched γ B h hφ ν D) (hs : Ψ.sign = -1) (hτ : ArePaths τ Φ ν)
    (hQ₀ : AreLocalForms Φ ν Q₀) (hQτ : ∀ q ∈ Q₀, ∀ c, (fun u => q (τ c u)) ∈ Q₀)
    (hsep : ∀ u ∈ U, (∀ q ∈ Q₀, q u = 0) → u = 0)
    (hfar : ∀ w, Tendsto (fun t => Real.exp (δ * t) * ν (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0))
    {x y z : 𝓛} (hx : β x = B (⊤, ⊤)) (hy : β y = B (⊤, ⊥)) (hz : β z = B (⊥, ⊥))
    {b c : Border X X} {sb sc : ℤ}
    (hb : (h.weakSpaces hφ).HasSign (diagonalOperator γ B ⊤ 0) (σ x y) b sb)
    (hc : (h.weakSpaces hφ).HasSign (diagonalOperator γ B 0 ⊥) (σ y z) c sc)
    (hbQ : ∀ k, (fun u => b.Q u k) ∈ Q₀) (hcQ : ∀ k, (fun u => c.Q u k) ∈ Q₀) (hcm : Even c.m)
    (hcn : Even c.n) :
    ∀ᶠ T : ℝ in atTop, ∀ {p q : ℝ → ℝ}, Continuous p → Continuous q → p 1 = 2 * T → q 1 = 0 →
      ∀ {f : Border X X} {sf : ℤ}, (∀ k, (fun u => f.Q u k) ∈ Q₀) →
      (h.weakSpaces hφ).HasSign (diagonalOperator γ B (p 0) (q 0)) (σ x z) f sf → ∀ s,
        TransportSign (fun x => D (p x) (q x)) U U Q₀ f
          ((c.transport (τ (-(2 * T))) (τ (2 * T))).append (b.transport (τ 0) (τ (-0)))) s ↔
            s = sf * (sc * sb) := by
  obtain ⟨a, h1⟩ := (hσ.multiplies x y z).exists
  have i₁ := hσ.isInvertible x
  have i₂ := hσ.isInvertible y
  have i₃ := hσ.isInvertible z
  have h2 := hσ.orients x z
  rw [hx, hy, hz] at h1
  rw [hx] at i₁ h2
  rw [hy] at i₂
  rw [hz] at i₃ h2
  simpa only [pow_add, (hcm.mul_right _).neg_one_pow, ((hcm.add hcn).mul_right _).neg_one_pow,
    one_mul] using hD.eventually_transportSign_iff_of_hasSign hs hτ hQ₀ hQτ hsep hfar i₁ i₂ i₃ h2 h1
      hb hc hbQ hcQ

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

end FurtherProofs.Orbifold
