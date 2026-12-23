/-
A stage at a given point for every value of the invariant of framed manifolds.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.BasedStagesMoved
import Canon.Lemmas.Hennings.SignOrder.Proofs.Framed
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.KuperbergFramed.PinnedCode
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.LooseStage

/-!
# Stages of framed manifolds

A scalar of a framed three-manifold is the scalar of a framed Heegaard diagram, and this diagram
presents its framing loosely. The marked point of a stage can be carried to any other point.

## Main results

* `FurtherProofs.KuperbergFramed.exists_isLooseElement`: the scalar of a diagram which presents
  its framing is a loose scalar.
* `FurtherProofs.KuperbergFramed.exists_isLooseElement_of_isFramedValue`: a diagram of the scalar.
* `FurtherProofs.KuperbergFramed.exists_isCarriedKeeping_isAtPoint`: the marked point is carried.
-/

open CategoryTheory MonoidalCategory Set Kuperberg FloerAnalysis.MOV AdditionalLemmas.Hennings
open AdditionalLemmas.SignOrder IsPresentedFraming
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {X : Canon.ClosedOrientedManifold 3}

/-- The marked point of a stage can be carried to any point. -/
theorem exists_isCarriedKeeping_isAtPoint [ConnectedSpace X.carrier] {A : Stage X} {p : X.carrier}
    (hA : A.IsAtPoint p) (w : X.carrier) :
    ∃ A' : Stage X, A'.IsAtPoint w ∧ Stage.IsCarriedKeeping univ A A' := by
  obtain ⟨φ, rfl, -, -, hi⟩ := Manifold.exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 3)
    isOpen_univ isPreconnected_univ (fun x _ => BoundarylessManifold.isInteriorPoint)
    (mem_univ p) (mem_univ w)
  obtain ⟨Ψ, hΨ, h0, h1⟩ := hi.exists_family
  have ho := isOrientationPreserving_of_family hΨ h0
  exact ⟨A.moved (Ψ 1) ho, h1 p ▸ hA.moved ho, Ψ, Diffeomorph.refl 𝓘(ℝ, ℂ) A.diagram.Surface ∞, hΨ,
    h0, fun t => image_univ_of_surjective (Ψ t).surjective,
    ⟨isOrientationPreservingOn_refl A.diagram, rfl, rfl, image_id _⟩, rfl, rfl⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [Preadditive C]
  {H L : C} [HopfObj H] {P : TypedIntegrals H L}
  {k : Type*} [Field k] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {z : k}

section

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin g → Circle → M} {χ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A presented framing is loosely presented.** -/
theorem isLooselyPresented_of_isPresentedIn {h : M → ℝ} {θl θu : Fin g → ℝ}
    {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} (hc : IsCombed o F H₁ H₂ α β h θl ϑl ψl θu ϑu ψu)
    {χ' : EuclideanSpace ℝ (Fin 3) → M} (hχ' : IsOppositePair o F h χ')
    (hmem : ∀ p, h p = 0 → IsCombingZero F h p →
      (∃ i, p = α i 1) ∨ (∃ j, p = β j 1) ∨ p ∈ χ' '' unitDisc)
    (hp : IsPresentedIn o F H₁ H₂ α β χ) : IsLooselyPresented o F h α β χ := by
  obtain rfl := hc.eq_lower
  obtain rfl := hc.eq_upper
  refine ⟨⟨hp.1, hp.2.1, hp.2.2.1, fun v => ?_⟩, hp.2.2.2.2.1,
    hasLooseFan_lower hc ⟨χ', hχ', fun p hp hz => or_left_comm.1 (hmem p hp hz)⟩ hp,
    hasLooseFan_upper hc ⟨χ', hχ', hmem⟩ hp⟩
  have h1 : h (χ v) ≤ 0 ↔ v 2 ≤ 0 := (hp.2.2.2.1 v).1
  have h2 : 0 ≤ h (χ v) ↔ 0 ≤ v 2 := (hp.2.2.2.1 v).2
  rcases lt_trichotomy (v 2) 0 with h3 | h3 | h3
  · rw [sign_neg h3, sign_neg (not_le.1 (h2.not.2 h3.not_ge))]
  · rw [h3, le_antisymm (h1.2 h3.le) (h2.2 h3.ge)]
  · rw [sign_pos h3, sign_pos (not_le.1 (h1.not.2 h3.not_ge))]

/-- **The scalar of a framed diagram which presents its framing is a loose scalar.** -/
theorem exists_isLooseElement
    (hz : Integrals.IsDiagramValue P k o F H₁ H₂ α β z) (hp : IsPresentedIn o F H₁ H₂ α β χ) :
    ∃ h : M → ℝ, H₁ = {p | h p ≤ 0} ∧ H₂ = {p | 0 ≤ h p} ∧
      IsLooseElement P o F h α β χ (z • 1) := by
  classical
  have := hz.1
  obtain ⟨h, θl, ϑl, ψl, θu, ϑu, ψu, hc, hr, ⟨_, _, _, _, _, hcode, hread⟩, χ', hχ', hmem⟩ :=
    exists_isCombed_of_isDiagramValue hz
  obtain rfl := hc.eq_lower
  obtain rfl := hc.eq_upper
  have hF := isLooselyPresented_of_isPresentedIn hc hχ' hmem hp
  have hs : (if IsSignOrdered o {p | h p ≤ 0} {p | 0 ≤ h p} α β then 1 else -1) =
      pairSign o {p | h p ≤ 0} {p | 0 ≤ h p} α β := by
    simp only [isSignOrdered_iff_pairSign_eq_one hcode hF hc hread]
    split_ifs with h1
    exacts [h1.symm, ((Int.units_eq_one_or _).resolve_left h1).symm]
  exact ⟨h, rfl, rfl, hF, θl, ϑl, ψl, θu, ϑu, ψu, hc, hs ▸ hr⟩

end

variable {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- A scalar of a framed manifold is the scalar of a diagram which presents a homotopic framing
loosely. -/
theorem exists_isLooseElement_of_isFramedValue
    (h : P.IsFramedValue k (.ofOther X.orientation) F z) :
    ∃ (F' : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (g : ℕ)
      (f : X.carrier → ℝ) (α β : Fin g → Circle → X.carrier)
      (χ : EuclideanSpace ℝ (Fin 3) → X.carrier),
      Manifold.FramingHomotopic (.ofOther X.orientation) F F' ∧
        IsLooseElement P (.ofOther X.orientation) F' f α β χ (z • 1) := by
  obtain ⟨F', -, g, H₁, H₂, α, β, hF, ⟨-, -, -, χ, -, hχ, -⟩, hz⟩ := h
  obtain ⟨f, -, -, hf⟩ := exists_isLooseElement hz hχ
  exact ⟨F', g, f, α, β, χ, hF, hf⟩

end FurtherProofs.KuperbergFramed
