/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.Multiplication
import Canon.Lemmas.KTheory.PushForward.Powers
import Canon.Lemmas.KTheory.PushForward.TensorPowers

/-!
# Products of classes of a group acting on itself by conjugation

Products of `k` classes present the tensor power if this is so after multiplication with a twisting
of a point.

## Main results

* `KTheory.Twisting.exists_powerMultiplication`: products of classes and of their multiples.
-/

noncomputable section

open Topology
open scoped TensorProduct

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **Multiplication by the class of the trivial representation** at a point. -/
theorem CompactOperatorBundle.Pairing.exists_suspensionEquiv {X H K P P' Q : Type}
    [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K]
    [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
    [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G X H P}
    {τ' : CompactOperatorBundle G X K P'}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}
    (ν : Pairing τ κ τ' EquivariantMap.fst) {c : equivariantK0 κ.action}
    (hc : κ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c) (d : ℕ) :
    ∃ s : τ.TwistedKDegree d ≃+ τ'.TwistedKDegree d,
      ∀ x, (ν.suspension d).IsProduct x.val c (s x).val := by
  obtain ⟨q, -, χ, -, -, -, hχ⟩ := IsSplitRepresentationClass.exists_isRepresentationClass
    (c := ⟨c, hc.augmentation_eq_zero⟩) hc
  let S : Stabilization (τ.suspension d) (τ'.suspension d) :=
    { Space := K
      Frames := Q
      point := κ
      frame := q
      character := χ
      unit := ⟨c, hc.augmentation_eq_zero⟩
      isRepresentationClass_unit := hχ
      pairing := ν.suspension d }
  exact ⟨S.equiv, fun x => (S.equiv_eq_iff x _).1 rfl⟩

/-- **Products of classes and of their multiples** with a twisting of a point. -/
theorem Twisting.exists_powerMultiplication (τ : Twisting G (Conjugation G)) {K P' Q : Type}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P'] [MulAction G P'] [TopologicalSpace Q] [MulAction G Q]
    {τ' : CompactOperatorBundle G (Conjugation G) K P'}
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}
    (ν : Pairing τ.bundle κ τ' EquivariantMap.fst) {q : Q} (hq : ∀ g : G, g • q = q)
    {c : equivariantK0 κ.action}
    (hc : κ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤) {d : ℕ}
    (T : ConjugationTwisting.PowerSystem τ' d)
    (s : τ.bundle.TwistedKDegree d ≃+ τ'.TwistedKDegree d)
    (hs : ∀ x, (ν.suspension d).IsProduct x.val c (s x).val) {k : ℕ}
    (Ψ : (⨂[ℤ]^k (τ'.TwistedKDegree d)) ≃+ T.CirclesK k)
    (hΨ : ∀ x, T.IsPowerClass k x (Ψ (PiTensorProduct.tprod ℤ x))) :
    ∃ (R : Type) (_ : TopologicalSpace R) (_ : MulAction (Fin k → G) R)
      (σ : CompactOperatorBundle (Fin k → G) (WithTrivialAction (Fin k → G) PUnit.{1}) K R) (r : R)
      (e : equivariantK0 σ.action)
      (ρ : Pairing ((τ.power k).bundle.suspension (d * k)) σ (T.twisting k)
        ((circlesMap G d k).compMap EquivariantMap.fst))
      (E : (τ.power k).bundle.TwistedKDegree (d * k) →+ T.CirclesK k),
      (∀ g : Fin k → G, g • r = r) ∧
      σ.IsSplitRepresentationClass (1 : (Fin k → G) →* Matrix (Fin 1) (Fin 1) ℂ) e ∧
      Function.Injective E ∧ (∀ x, ρ.IsProduct x.1 e (E x).val) ∧
      Function.Bijective (PiTensorProduct.lift (τ.powerProduct d k)) ∧
      ∀ v, E (PiTensorProduct.lift (τ.powerProduct d k) v) =
        Ψ (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) v) := by
  obtain ⟨R, iR, aR, σ, r, e, ρ, hr, he, hρ⟩ := exists_power τ ν hq hc hM hd T k
  obtain ⟨E, hE, hE'⟩ := ρ.exists_multiplication (isHomeomorph_circlesMap G d k) he
  obtain ⟨hb, hv⟩ := bijective_lift_of_tprod (τ.powerProduct d k) s Ψ (E := E) hE fun x =>
    (hE' _ _).2 (hρ x _ (fun i => hs (x i)) _ (hΨ _))
  exact ⟨R, iR, aR, σ, r, e, ρ, E, hr, he, hE, fun x => (hE' x _).1 rfl, hb, hv⟩

end KTheory
