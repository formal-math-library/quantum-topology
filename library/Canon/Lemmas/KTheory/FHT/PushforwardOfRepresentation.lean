/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardAdditive
import Canon.Lemmas.KTheory.FHT.Trivialisation.Exists
import Canon.Lemmas.FurtherNotions.RepresentationClass.AtOne

/-!
# The push-forward of a representation

Each representation of a compact group has at most one push-forward along the inclusion of the
identity element, and the push-forward is a homomorphism of the representation ring.  On a simply
connected group, for a multiplicative twisting of a level that is nowhere zero, each continuous
representation has one.

## Main results

* `KTheory.ConjugationTwisting.existsUnique_isPushforwardFromOne`: on a simply connected group each
  continuous representation has exactly one push-forward.
* `KTheory.ConjugationTwisting.IsPushforwardFromOne.exists_representationRing`: the push-forward is
  a homomorphism of the representation ring.
-/

noncomputable section

open KTheory.CompactOperatorBundle FurtherNotions.RepresentationClass
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section compact

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {d : ℕ} {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) H P} {μ : MultiplicationIso τ}
  {S : SpinOrientation G d} {k l : ℕ} {V : G →* Matrix (Fin k) (Fin k) ℂ}
  {W : G →* Matrix (Fin l) (Fin l) ℂ} {x y : τ.TwistedKDegree d}

/-- **The push-forward is a homomorphism of the representation ring**, which is defined as soon as
one representation has a push-forward. -/
theorem IsPushforwardFromOne.exists_representationRing (h : IsPushforwardFromOne μ S V x) :
    ∃ Ψ : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)) →+ τ.TwistedKDegree d,
      ∀ {l : ℕ} (W : G →* Matrix (Fin l) (Fin l) ℂ) (hW : Continuous W) (y : τ.TwistedKDegree d),
        IsPushforwardFromOne μ S W y ↔
          y = Ψ (equivariantK0.of (EquivariantIdempotent.ofRep 1 W hW)) := by
  refine (isPushforwardFromOne_iff_isFibreClass.1 h).elim fun c h => ?_
  refine h.2.exists_addMonoidHom.elim fun Ψ hΨ => (exists_addEquiv_isFibreClass μ).elim fun Φ hΦ =>
    ⟨Ψ.comp Φ.toAddMonoidHom, fun W hW y => isPushforwardFromOne_iff_isFibreClass.trans ?_⟩
  refine ⟨fun h => h.elim fun c' h => ?_, fun h => ⟨_, (hΦ W hW _).2 rfl, (hΨ _ _).2 h⟩⟩
  exact ((hΨ c' y).1 h.2).trans (congrArg Ψ ((hΦ W hW c').1 h.1))

/-- A representation that has a push-forward is continuous. -/
theorem IsPushforwardFromOne.continuous (h : IsPushforwardFromOne μ S V x) : Continuous V :=
  (isPushforwardFromOne_iff_isFibreClass.1 h).elim fun _ h => continuous_of_isFibreClass h.1

/-- **A representation has at most one push-forward**, and it depends only on the character. -/
theorem IsPushforwardFromOne.unique (hx : IsPushforwardFromOne μ S V x)
    (hy : IsPushforwardFromOne μ S W y) (h : ∀ g, (V g).trace = (W g).trace) : x = y := by
  refine hx.exists_representationRing.elim fun Ψ hΨ => ((hΨ V hx.continuous x).1 hx).trans
    ((congrArg Ψ (equivariantK0.eq_of_character_eq fun g => ?_)).trans
      ((hΨ W hy.continuous y).1 hy).symm)
  rw [equivariantK0.character_of_ofRep, equivariantK0.character_of_ofRep, h]

/-- If each class has one push-forward, then so have the continuous representations. -/
theorem existsUnique_isPushforwardFromOne_iff
    (h : ∀ c : (fibreTwisting τ).twistedK, ∃! x, IsFibrePushforward S.lie c x) :
    (∃! x, IsPushforwardFromOne μ S V x) ↔ Continuous V := by
  refine ⟨fun h => h.exists.elim fun _ hx => hx.continuous, fun hV => ?_⟩
  refine (existsUnique_isFibreClass μ hV).exists.elim fun c hc => (h c).exists.elim fun x hx => ?_
  have hx : IsPushforwardFromOne μ S V x := isPushforwardFromOne_iff_isFibreClass.2 ⟨c, hc, hx⟩
  exact ⟨x, hx, fun y hy => hy.unique hx fun _ => rfl⟩

end compact

section simplyConnected

open LieAlgebra LieAlgebra.IsKilling QuantumGroup

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {r : ℕ}
  {N : Fin r → ℕ} {C : ∀ j, CartanDatum (Fin (N j))} {e : (Σ j, Fin (N j)) ≃ ↥b.support}
  {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  {P : Type} [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P}

/-- On a simply connected group every class at the identity element has exactly one push-forward,
for a multiplicative twisting of a level that is nowhere zero. -/
theorem existsUnique_isFibrePushforward (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {ℓ : Fin r → ℤ} (hℓ : ∀ j, ℓ j ≠ 0)
    (hτ : HasLevel φ H C e τ ℓ) (μ : MultiplicationIso τ) {d : ℕ}
    (S : SpinorModule G (ThomSpace G d) thomForm) (c : (fibreTwisting τ).twistedK) :
    ∃! x, IsFibrePushforward S c x := by
  obtain ⟨ε, p, π, s, hε, hπ, hinj, hs⟩ := MultiplicationIso.exists_isFrameSection hG h hℓ hτ μ
  exact hs.existsUnique_isFibrePushforward hε S c

/-- **On a simply connected group each continuous representation has exactly one push-forward**
along the inclusion of the identity element, for a multiplicative twisting of a level that is
nowhere zero, and no others have one. -/
theorem existsUnique_isPushforwardFromOne (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {ℓ : Fin r → ℤ} (hℓ : ∀ j, ℓ j ≠ 0)
    (hτ : HasLevel φ H C e τ ℓ) (μ : MultiplicationIso τ) {d k : ℕ} (S : SpinOrientation G d)
    (V : G →* Matrix (Fin k) (Fin k) ℂ) :
    (∃! x, IsPushforwardFromOne μ S V x) ↔ Continuous V :=
  existsUnique_isPushforwardFromOne_iff fun c =>
    existsUnique_isFibrePushforward h hG hℓ hτ μ S.lie c

end simplyConnected

end KTheory.ConjugationTwisting

end
