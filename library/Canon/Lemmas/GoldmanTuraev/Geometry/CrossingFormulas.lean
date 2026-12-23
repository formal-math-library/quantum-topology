/-
Free coordinates of a planar surface in which the crossing sums are the gap formulas.
-/
import Canon.Lemmas.GoldmanTuraev.Geometry.PairFormula
import Canon.Lemmas.GoldmanTuraev.Geometry.RayCoordinates
import Canon.Lemmas.GoldmanTuraev.Geometry.SelfFormula
import Canon.Lemmas.GoldmanTuraev.Surface.Operations

/-!
# Crossing formulas

A planar surface has free coordinates in which the boundary loops are the generators and their
product and in which the crossing sums of generic curves are the gap formulas of their words.  So
Goldman's bracket and Turaev's cobrackets exist, are unique and are given by these formulas.

## Main results

* `GoldmanTuraev.exists_crossingCoordinates`: the coordinates.
* `GoldmanTuraev.exists_operations`: the operations in a standard system.
-/

open scoped Manifold ContDiff TensorProduct
open FreeGroup (of)

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

variable (K : Type*) [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}

/-- **Crossing coordinates.** -/
theorem exists_crossingCoordinates :
    ∃ (σ : Fin n → Fin n) (e : P.Pi ≃* FreeGroup (Fin n)),
      (∀ i, P.classOf (e.symm (of (σ i))) = P.holeClass i) ∧
      P.classOf (e.symm (List.ofFn of).prod) = P.classOf P.outerLoop ∧
      (∀ α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, Goldman.IsGenericPair α β →
        ∃ w v : List (Gap.Letter n),
          interiorClass ⟨α, α.contMDiff.continuous⟩ =
              classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
          interiorClass ⟨β, β.contMDiff.continuous⟩ =
              classMap e.symm.toMonoidHom (Gap.wordClass v) ∧
          ((Goldman.loopBracket P.orientation α β).sum fun c k =>
            (k : K) • Finsupp.single (Quotient.map
              (fun f : C(Circle, P.openPart) => P.inclusion.comp f)
              (fun _ _ h => (ContinuousMap.Homotopic.refl P.inclusion).comp h) c) 1) =
            Finsupp.mapDomain (classMap e.symm.toMonoidHom) (Gap.bracket K w v)) ∧
      ∀ α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯, IsGenericImmersion α →
        ∃ w : List (Gap.Letter n),
          interiorClass ⟨α, α.contMDiff.continuous⟩ =
              classMap e.symm.toMonoidHom (Gap.wordClass w) ∧
          selfCobracket K α - classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w) ∈
              trivialPairs K P ∧
          (HasRotationNumberZero α →
            selfCobracket K α =
              classPairs K (classMap e.symm.toMonoidHom) (Gap.cobracket K w)) := by
  obtain ⟨rank, e, lo, hi, hhole, houter, hlh, hrays⟩ := exists_rayCoordinates P
  exact ⟨rank, e, hhole, houter, loopBracket_eq_gap_bracket K hlh hrays,
    selfCobracket_eq_gap_cobracket K hlh hrays⟩

/-- **The operations of a standard system.**  They exist, are unique and are the gap formulas. -/
theorem exists_operations (hγ : P.IsStandardSystem γ) :
    ∃ (br : LoopModule K P →ₗ[K] LoopModule K P →ₗ[K] LoopModule K P)
      (δ : LoopModule K P →ₗ[K] LoopModule K P ⊗[K] LoopModule K P),
      IsGoldmanBracket K br ∧ (∀ br', IsGoldmanBracket K br' → br' = br) ∧
      IsFramedTuraevCobracket K δ ∧ (∀ δ', IsFramedTuraevCobracket K δ' → δ' = δ) ∧
      δ (trivialLoop K P) = 0 ∧
      IsTuraevCobracket K ((trivialPairs K P).mkQ ∘ₗ δ) ∧
      (∀ δ', IsTuraevCobracket K δ' → δ' = (trivialPairs K P).mkQ ∘ₗ δ) ∧
      (∀ x y, br (Finsupp.single (classMap (FreeGroup.lift γ) x) 1)
          (Finsupp.single (classMap (FreeGroup.lift γ) y) 1) =
        Finsupp.mapDomain (classMap (FreeGroup.lift γ)) (Gap.classBracket K x y)) ∧
      ∀ x, δ (Finsupp.single (classMap (FreeGroup.lift γ) x) 1) =
        classPairs K (classMap (FreeGroup.lift γ)) (Gap.classCobracket K x) := by
  obtain ⟨σ, e, hhole, houter, hpair, hself⟩ := exists_crossingCoordinates (P := P) K
  exact exists_operations_of_coordinates K hγ hhole houter hpair hself

end GoldmanTuraev

end
