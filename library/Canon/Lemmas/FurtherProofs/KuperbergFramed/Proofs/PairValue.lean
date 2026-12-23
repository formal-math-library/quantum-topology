/-
The scalars of two families of circles on the surface of a stage.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFan
import Canon.Lemmas.FurtherProofs.KuperbergFramed.CarriedFraming
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Duality
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Isotopy.SideDiffeotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.StageValue

/-!
# Scalars of pairs of families of circles

While the circles of a stage move, the pairs of families on the way are compared on one surface. A
pair has a scalar in the same sense as the stage. The first family bounds discs on either of the two
sides of the surface, so that the two families play the same role.

## Main definitions

* `IsSidePair A H₁ H₂`: the two closed sides of the surface of the stage `A`.
* `HasPairValue P F A H₁ H₂ a b z`: the circles `a` and `b` on the surface of `A` have the scalar
  `z`.

## Main results

* `isStageValue_iff`: the scalars of a stage.
* `hasPairValue_op_iff`: the scalars of the two families in the other order.
* `HasPairValue.diffeotopy`: the scalar stays when both families are carried along.
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory Manifold FloerAnalysis.MOV
open AdditionalLemmas.Hennings (opEnd)
open Supplements.TypedSystem (opSystem)
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergFramed

variable {X : Canon.ClosedOrientedManifold 3} {A : Stage X} {H₁ H₂ : Set X.carrier}

/-- The sets `H₁` and `H₂` are the two closed sides of the surface of the stage `A`, in one of the
two orders. -/
def IsSidePair (A : Stage X) (H₁ H₂ : Set X.carrier) : Prop :=
  H₁ = closure A.side ∧ H₂ = A.sideᶜ ∨ H₁ = A.sideᶜ ∧ H₂ = closure A.side

theorem IsSidePair.symm (h : IsSidePair A H₁ H₂) : IsSidePair A H₂ H₁ :=
  h.elim (fun h => .inr ⟨h.2, h.1⟩) fun h => .inl ⟨h.2, h.1⟩

/-- The surface lies in both sides. -/
theorem IsSidePair.map_mem (h : IsSidePair A H₁ H₂) (x : A.diagram.Surface) :
    A.map x ∈ H₁ ∧ A.map x ∈ H₂ := by
  have h1 : A.map x ∈ frontier A.side := A.placed.range_eq ▸ mem_range_self x
  rw [A.isOpen_side.frontier_eq] at h1
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [h1, And.symm h1]

/-- Homeomorphisms which keep one side keep both. -/
theorem IsSidePair.apply_mem_iff (h : IsSidePair A H₁ H₂) {Ψ : X.carrier ≃ₜ X.carrier}
    (hΨ : ∀ q, Ψ q ∈ A.side ↔ q ∈ A.side) (q : X.carrier) :
    (Ψ q ∈ H₁ ↔ q ∈ H₁) ∧ (Ψ q ∈ H₂ ↔ q ∈ H₂) := by
  have h1 : Ψ q ∈ closure A.side ↔ q ∈ closure A.side := by
    rw [← mem_preimage, Ψ.preimage_closure, show Ψ ⁻¹' A.side = A.side from ext hΨ]
  have h2 : Ψ q ∈ A.sideᶜ ↔ q ∈ A.sideᶜ := not_congr (hΨ q)
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨h1, h2⟩, ⟨h2, h1⟩]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H]

/-- The circles `a` and `b` on the surface of the stage `A`, with some base points, directions and
numbers, loosely present a framing homotopic to `F`, with discs of `a` on the side `H₁` and discs of
`b` on the side `H₂` and with the singular point at the marked point of `A`, and give it the scalar
`z`. -/
def HasPairValue (P : Kuperberg.TypedIntegrals H L)
    (F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (A : Stage X)
    (H₁ H₂ : Set X.carrier) {n : ℕ} (a b : Fin n → Set A.diagram.Surface) (z : End (𝟙_ C)) : Prop :=
  IsSidePair A H₁ H₂ ∧
  ∃ (F' : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (h : X.carrier → ℝ)
    (α β : Fin n → Circle → X.carrier) (χ : EuclideanSpace ℝ (Fin 3) → X.carrier),
    FramingHomotopic (.ofOther X.orientation) F F' ∧ H₁ = {p | h p ≤ 0} ∧ H₂ = {p | 0 ≤ h p} ∧
      (range fun i => range (α i)) = (range fun i => A.map '' a i) ∧
      (range fun i => range (β i)) = (range fun i => A.map '' b i) ∧
      A.IsAtPoint (χ 0) ∧ IsLooseElement P (.ofOther X.orientation) F' h α β χ z

variable {P : Kuperberg.TypedIntegrals H L}
  {F : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {z : End (𝟙_ C)}
  {n : ℕ} {a a' b b' : Fin n → Set A.diagram.Surface}

/-- The scalars of a stage are those of its two families of circles. -/
theorem isStageValue_iff : IsStageValue P F A z ↔ HasPairValue P F A (closure A.side) A.sideᶜ
    (fun i => range (A.diagram.lower i)) (fun i => range (A.diagram.upper i)) z := by
  simp only [IsStageValue, HasPairValue, IsSidePair, range_comp, true_and, true_or]

/-- The scalar depends on the two sets of circles only. -/
theorem HasPairValue.congr (hz : HasPairValue P F A H₁ H₂ a b z) (ha : range a' = range a)
    (hb : range b' = range b) : HasPairValue P F A H₁ H₂ a' b' z := by
  have key : ∀ {c c' : Fin n → Set A.diagram.Surface}, range c' = range c →
      (range fun i => A.map '' c i) = range fun i => A.map '' c' i := fun {c c'} h => by
    rw [show (fun i => A.map '' c i) = image A.map ∘ c from rfl, range_comp, ← h, ← range_comp]
    rfl
  obtain ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα, hβ, hw, hL⟩ := hz
  exact ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα.trans (key ha), hβ.trans (key hb), hw, hL⟩

section Dual

attribute [local instance] Kuperberg.opHopfObj

/-- **The scalars of the two families in the other order**, for the dual Hopf object. -/
theorem hasPairValue_op_iff :
    HasPairValue (opSystem P) F A H₂ H₁ b a (opEnd z) ↔ HasPairValue P F A H₁ H₂ a b z := by
  have hturn : ∀ {F' : (p : X.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p},
      FramingHomotopic (.ofOther X.orientation) F F' →
        FramingHomotopic (.ofOther X.orientation) F (turnFrame F') := fun h =>
    h.trans (framingHomotopic_turnFrame h.isFraming_right)
  have h0 : ∀ {χ : EuclideanSpace ℝ (Fin 3) → X.carrier}, A.IsAtPoint (χ 0) →
      A.IsAtPoint ((χ ∘ halfTurn) 0) := fun h => by rwa [Function.comp_apply, map_zero]
  constructor
  · rintro ⟨hH, F', h, β, α, χ, hF', hneg, hpos, hβ, hα, hw, hL⟩
    refine ⟨hH.symm, turnFrame F', fun p => -h p, α, β, χ ∘ halfTurn, hturn hF',
      by simpa only [neg_nonpos] using hpos, by simpa only [neg_nonneg] using hneg, hα, hβ,
      h0 hw, isLooseElement_op_iff.1 ?_⟩
    have hχ : (χ ∘ halfTurn) ∘ halfTurn = χ := funext fun v => congrArg χ (halfTurn_halfTurn v)
    simpa only [turnFrame_turnFrame, neg_neg, hχ] using hL
  · rintro ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα, hβ, hw, hL⟩
    exact ⟨hH.symm, turnFrame F', fun p => -h p, β, α, χ ∘ halfTurn, hturn hF',
      by simpa only [neg_nonpos] using hpos, by simpa only [neg_nonneg] using hneg, hβ, hα,
      h0 hw, isLooseElement_op_iff.2 hL⟩

end Dual

/-- **The scalar of carried circles.** The scalar stays when both families are carried along by an
isotopy of the manifold which keeps the surface and its marked point. -/
theorem HasPairValue.carried (hz : HasPairValue P F A H₁ H₂ a b z)
    {Ψ : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × X.carrier => Ψ p.1 p.2)
    (h0 : ∀ p, Ψ 0 p = p) (hside : ∀ q, Ψ 1 q ∈ A.side ↔ q ∈ A.side)
    {φ : A.diagram.Surface → A.diagram.Surface} (hφ : ∀ x, Ψ 1 (A.map x) = A.map (φ x))
    (hw : ∀ x ∈ range A.diagram.w, φ x = x) :
    HasPairValue P F A H₁ H₂ (fun i => φ '' a i) (fun i => φ '' b i) z := by
  obtain ⟨hH, F', h, α, β, χ, hF', hneg, hpos, hα, hβ, hpt, hL⟩ := hz
  obtain ⟨G, hG⟩ := exists_frame_map_diffeomorph (Ψ 1) F'
  have hL' := hL.map_diffeomorph (Ψ 1)
    (Orientation.preserves_of_diffeomorph_family _ Ψ hΨ (Diffeomorph.ext h0) 1) hG
  have hside' : ∀ q, ((Ψ 1).symm q ∈ H₁ ↔ q ∈ H₁) ∧ ((Ψ 1).symm q ∈ H₂ ↔ q ∈ H₂) := fun q =>
    hH.apply_mem_iff (Ψ := (Ψ 1).symm.toHomeomorph) (fun q => by
      rw [← hside]
      exact iff_of_eq (congrArg (· ∈ A.side) ((Ψ 1).apply_symm_apply q))) q
  have hcirc : ∀ {γ : Fin n → Circle → X.carrier} {c : Fin n → Set A.diagram.Surface},
      (range fun i => range (γ i)) = (range fun i => A.map '' c i) →
      (range fun i => range fun w => Ψ 1 (γ i w)) = range fun i => A.map '' (φ '' c i) :=
    fun {γ c} hγ => by
      have h1 : (fun i => range fun w => Ψ 1 (γ i w)) = image (Ψ 1) ∘ fun i => range (γ i) :=
        funext fun i => range_comp (Ψ 1) (γ i)
      have h2 : (fun i => A.map '' (φ '' c i)) = image (Ψ 1) ∘ fun i => A.map '' c i :=
        funext fun i => by
          rw [Function.comp_apply, ← image_comp, ← image_comp]
          exact congrFun (congrArg image (funext fun x => (hφ x).symm)) (c i)
      rw [h1, h2, range_comp, hγ, ← range_comp]
  refine ⟨hH, G, _, _, _, _, hF'.trans (framingHomotopic_of_family hΨ h0 hF'.isFraming_right hG),
    ?_, ?_, hcirc hα, hcirc hβ, ?_, hL'⟩
  · exact ext fun q => (hside' q).1.symm.trans (Set.ext_iff.1 hneg _)
  · exact ext fun q => (hside' q).2.symm.trans (Set.ext_iff.1 hpos _)
  · obtain ⟨x, hx, hxχ⟩ : χ 0 ∈ A.map '' range A.diagram.w := hpt ▸ mem_singleton _
    have h1 : Ψ 1 (χ 0) = χ 0 := by rw [← hxχ, hφ, hw x hx]
    rwa [h1]

/-- The scalar stays when the circles are moved by a diffeotopy of the surface which keeps the
marked point. -/
theorem HasPairValue.diffeotopy (hz : HasPairValue P F A H₁ H₂ a b z) (hside : IsSide A.side)
    {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => (Φ p.1).symm p.2)
    (h0 : ∀ x, Φ 0 x = x) (hw : ∀ x ∈ range A.diagram.w, Φ 1 x = x) :
    HasPairValue P F A H₁ H₂ (fun i => Φ 1 '' a i) (fun i => Φ 1 '' b i) z := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨs, hΨA, -⟩ := exists_sideDiffeotopy hside hΦ hΦ' h0 isOpen_empty
    fun _ _ => False.elim
  exact hz.carried hΨ hΨ0 (hΨs 1) (hΨA 1) hw

end FurtherProofs.KuperbergFramed
