/-
Normal form of the signs over a cylinder with complex linear limits, over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SquareSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexLines

/-!
# Normal form of the signs with complex linear limits over orbifolds

A group acts on the operators over a cylinder and on their limits.  Some of the limits are complex
linear, and the group keeps the complex structures.  Then there are coherent signs which the group
keeps, and which are the complex signs for these limits.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isNormalLine`: **the normal form** exists.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace
open FurtherProofs.InstantonKnot
  (BorderFunction IsLineAction IsMultiple IsNormalLine Multiplies Orients complexSigns
  isMultiple_complexSigns translate)
open FurtherProofs.PropertyP

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {T : MetricFrame I M (n + 1)} {Ψ : T.End J} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {V' : Type*} [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {W : Type*} [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle Ψ.frame V}
  {F' : MetricBundle Ψ.frame.cylinder V'} {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V}
  {L' : V →L[ℝ] W} (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
  {A : F'.jets →L[ℝ] F'.jets}
  {A' : Lp W 2 Ψ.frame.cylinder.volume →L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
  {Y : Ψ.Slice → V' →L[ℝ] V'} {Y' : Ψ.Slice → W →L[ℝ] W}
  (hA : ∀ u, F'.jetValue (A u) =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (F'.jetValue u p))
  (hA' : ∀ f, A' f =ᵐ[Ψ.frame.cylinder.volume] fun p => Y' p.2 (f p))
  (hAA : A ∘L A = -.id ℝ F'.jets) (hAA' : A' ∘L A' = -.id ℝ _)

include hA hA' hAA hAA'

/-- Coherent signs which are complex where the limits are complex linear, up to one sign for each
limit. -/
private theorem exists_complexLine {𝓛 : Type*}
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hi : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible) {C : Set 𝓛}
    (hβ : ∀ s ∈ C, F.lineOperator F' γ L L' (.const ℝ (β s)) ∘L A =
      A' ∘L F.lineOperator F' γ L L' (.const ℝ (β s))) :
    ∃ σ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume),
      (∀ s t, Orients (F.lineOperators F' γ L L' (β s) (β t)) (σ s t)) ∧
      (∀ r s t, ∀ᶠ i : Ioi (0 : ℝ) in atTop, Multiplies atTop (laterPieces W hF' i) 1
        (F.lineOperators F' γ L L' (β r) (β t)) (σ r t) (F.lineOperators F' γ L L' (β r) (β s))
        (σ r s) (F.lineOperators F' γ L L' (β s) (β t)) (σ s t)) ∧
      ∃ ρ : C → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t : C, IsMultiple (ρ s * ρ t)
        (F.lineOperators F' γ L L' (β s) (β t)) (σ s t) (complexSigns A A') := by
  obtain ⟨σ, hσ, hσ'⟩ := MetricBundle.exists_lineSigns hF' hi (χ := fun _ _ => 1)
    (fun _ _ => one_mul 1)
  exact ⟨σ, hσ, hσ', MetricBundle.exists_isMultiple_complexSigns hF' hA hA' hAA hAA'
    (β := fun s : C => β s) (fun s => hi s) (fun s => hβ s s.2) (σ := fun s t => σ s t)
    (fun s t => hσ s t) fun r s t => hσ' r s t⟩

/-- **The normal form of the signs over a cylinder** with complex linear limits. -/
theorem MetricBundle.exists_isNormalLine {𝓛 Γ : Type*} [Group Γ] [MulAction Γ 𝓛]
    {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hi : ∀ s, (F.lineOperator F' γ L L' (.const ℝ (β s))).IsInvertible)
    {a : Γ →* F'.jets ≃L[ℝ] F'.jets}
    {b : Γ →* Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (h : IsLineAction atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β s) (β t)) a b) {C : Set 𝓛} (hC : C.Nonempty)
    (hΓ : ∀ (g : Γ), ∀ s ∈ C, g • s ∈ C)
    (hβ : ∀ s ∈ C, F.lineOperator F' γ L L' (.const ℝ (β s)) ∘L A =
      A' ∘L F.lineOperator F' γ L L' (.const ℝ (β s)))
    (ha : ∀ g u, a g (A u) = A (a g u)) (hb : ∀ g f, b g (A' f) = A' (b g f))
    (hs : ∀ s ∉ C, ∀ g : Γ, g • s = s → a g = 1 ∧ b g = 1 ∧ ∀ t : 𝓛, g • t = t) :
    ∃ σ, IsNormalLine atTop (fun r : Ioi (0 : ℝ) => laterPieces W hF' r)
      (fun s t => F.lineOperators F' γ L L' (β s) (β t)) a b C (fun _ _ => complexSigns A A')
        σ := by
  obtain ⟨σ, hσ, hσ', ρ, hρ, hρ'⟩ := exists_complexLine hF' hA hA' hAA hAA' hi hβ
  obtain ⟨c, hc⟩ := hC
  exact h.exists_isNormalLine (fun r s t => .of_forall fun i =>
    MetricBundle.isGlueing_lineOperators hF' hi i r s t) hσ hσ' hc hΓ hρ hρ'
      (fun g s hs t ht => isMultiple_complexSigns hAA hAA' (ha g) (hb g) fun K hK =>
        MetricBundle.isAlmostComplex_of_mem_lineOperators hF' hA hA' hAA hAA' (hβ s hs) (hβ t ht)
          hK) hs

end FurtherProofs.Orbifold
