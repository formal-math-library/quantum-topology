/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.PowerSystem
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.LieAlgebra
import Canon.Lemmas.FurtherProofs.PushForward.RepAction
import Canon.Lemmas.FurtherProofs.PushForward.StablePush
import Canon.Lemmas.FurtherProofs.PushForward.ThomGenerator
import Canon.Lemmas.FurtherProofs.PushForward.TubeActions

/-!
# Products of Thom classes

The only units of the representation ring of a power of a simply connected compact group are `1` and
`-1`, so free generators of the classes on a representation differ by a sign.  In particular the
Thom class of the Lie algebras of `k + 1` circles is, up to a sign, the product of that of `k`
circles with that of one.

## Main definitions

* `KTheory.SpinorModule.along`: spinors along a homomorphism.

## Main results

* `KTheory.IsFreeGenerator.exists_eq_smul`: free generators differ by a sign.
* `FurtherProofs.PushForward.exists_thomClass_snoc`: the Thom class of `k + 1` circles.
-/

noncomputable section

open Topology LieAlgebra.IsKilling
open scoped DirectSum Matrix.Norms.L2Operator

namespace KTheory

open ConjugationTwisting QuantisationTheory.SurfaceCorrespondence

section along

variable {G K V : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] {q : V → ℝ}

/-- **Spinors along a homomorphism.** -/
def SpinorModule.along (S : SpinorModule G V q) (φ : K →ₜ* G) :
    SpinorModule K (Along φ V) fun v => q v.out :=
  letI : MulAction K V := MulAction.compHom V φ.toMonoidHom
  S.comap φ.toMonoidHom (map_continuous φ) fun _ _ => rfl

/-- The Thom class of the spinors along a homomorphism. -/
theorem SpinorModule.scalarPull_thomClass [ContinuousSMul G V] (S : SpinorModule G V q)
    (φ : K →ₜ* G) : scalarPull (W := Along φ V) (v := Along.out) (map_continuous φ)
      isProperMap_id (fun _ _ => rfl) S.thomClass = (S.along φ).thomClass :=
  letI : MulAction K V := MulAction.compHom V φ.toMonoidHom
  haveI : ContinuousSMul K V := inferInstanceAs (ContinuousSMul K (Along φ V))
  S.restrictMap_thomClass φ.toMonoidHom (map_continuous φ) fun _ _ => rfl

end along

/-- **Free generators differ by a sign**, if the units of the representation ring are signs. -/
theorem IsFreeGenerator.exists_eq_smul {K V : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace V] [MulAction K V]
    [ContinuousSMul K V] (h : ∀ r r' : equivariantK0 (1 : K →* (ℂ →ₐ[ℂ] ℂ)),
      repAct r r' = repOne K → r = repOne K ∨ r = -repOne K) {u u' : ScalarK K V}
    (hu : IsFreeGenerator u) (hu' : IsFreeGenerator u') : ∃ η : ℤˣ, u = (η : ℤ) • u' := by
  obtain ⟨r, hr, -⟩ := hu'.2 u hu.1
  obtain ⟨r', hr', -⟩ := hu.2 u' hu'.1
  have h1 : repAct r r' = repOne K := (hu.2 u hu.1).unique
    (((repAct_repAct r r' u).symm.trans (congrArg (repAct r) hr')).trans hr) (repAct_repOne u)
  rcases h r r' h1 with rfl | rfl
  · exact ⟨1, hr.symm.trans ((repAct_repOne u').trans (one_smul ℤ u').symm)⟩
  · refine ⟨-1, hr.symm.trans ?_⟩
    rw [map_neg, AddMonoidHom.neg_apply, repAct_repOne, Units.val_neg, Units.val_one, neg_smul,
      one_smul]

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The units of the representation ring** of a power of a simply connected compact group are `1`
and `-1`. -/
theorem eq_repOne_or_neg_pi (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {k : ℕ}
    {r r' : equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ))}
    (h : repAct r r' = repOne (Fin k → G)) : r = repOne (Fin k → G) ∨ r = -repOne (Fin k → G) := by
  have : LieAlgebra.HasTrivialRadical ℂ (⨁ _ : Fin k, L) :=
    LieAlgebra.hasTrivialRadical_directSum (Fin k)
  have := compactSpace_blockGroup (G := G) (ι := Fin k)
  let ψ : blockGroup G (Fin k) →* (Fin k → G) := (blockEquiv G (Fin k)).symm.toMonoidHom
  have hψ : Continuous ψ := continuous_blockEquiv_symm
  have hc : ∀ (x : equivariantK0 (1 : (Fin k → G) →* (ℂ →ₐ[ℂ] ℂ))) g,
      equivariantK0.character g x =
        equivariantK0.character (blockEquiv G (Fin k) g) (repRestrict hψ x) := fun x g =>
    (congrArg (fun g => equivariantK0.character g x)
      ((blockEquiv G (Fin k)).symm_apply_apply g).symm).trans (character_repRestrict hψ _ x).symm
  have h1 : repAct (repRestrict hψ r) (repRestrict hψ r') = repOne (blockGroup G (Fin k)) :=
    equivariantK0.eq_of_character_eq fun g => by
      rw [character_repAct, character_repRestrict, character_repRestrict, ← character_repAct, h,
        character_repOne, character_repOne]
  rcases eq_repOne_or_neg (isSimplyConnectedCompactForm_blockGroup hG) h1 with h2 | h2
  · exact .inl (equivariantK0.eq_of_character_eq fun g => by
      rw [hc, h2, character_repOne, character_repOne])
  · exact .inr (equivariantK0.eq_of_character_eq fun g => by
      rw [hc, h2, map_neg, map_neg, character_repOne, character_repOne])

end KTheory

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ}

/-- **The product of two Thom classes** is the Thom class of the product, up to a sign. -/
theorem exists_scalarPush_thomClass (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {k : ℕ} {V₁ V₂ V : Type} [AddCommGroup V₁] [Module ℝ V₁] [TopologicalSpace V₁] [T2Space V₁]
    [MulAction (Fin k → G) V₁] [ContinuousSMul (Fin k → G) V₁] [AddCommGroup V₂] [Module ℝ V₂]
    [TopologicalSpace V₂] [T2Space V₂] [MulAction (Fin k → G) V₂] [ContinuousSMul (Fin k → G) V₂]
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction (Fin k → G) V]
    [ContinuousSMul (Fin k → G) V] {q₁ : V₁ → ℝ} {q₂ : V₂ → ℝ} {q : V → ℝ}
    {S₁ : SpinorModule (Fin k → G) V₁ q₁} {S₂ : SpinorModule (Fin k → G) V₂ q₂}
    {u₁ : ScalarK (Fin k → G) V₁} (hu₁ : u₁ = S₁.thomClass) {u₂ : ScalarK (Fin k → G) V₂}
    (hu₂ : u₂ = S₂.thomClass) (S : SpinorModule (Fin k → G) V q)
    (s : EquivariantMap (Fin k → G) (V₁ × V₂) V) (hs : IsOpenEmbedding s.1)
    (hs' : Function.Surjective s.1) :
    ∃ η : ℤˣ, ∀ u, (trivialPairing (Fin k → G) V₁ V₂).IsProduct u₁ u₂ u →
      scalarPush s hs u = (η : ℤ) • S.thomClass := by
  subst hu₁ hu₂
  let e := hs.toHomeomorphOfSurjective hs'
  let s' : EquivariantMap (Fin k → G) V (V₁ × V₂) := ⟨e.symm, fun g v => e.injective
    ((e.apply_symm_apply _).trans ((congrArg (g • ·) (e.apply_symm_apply v)).symm.trans
      (s.2 g (e.symm v)).symm))⟩
  have h₁ := isFreeGenerator_thomClass hG S₁
  obtain ⟨u, hu, hu'⟩ := (trivialPairing (Fin k → G) V₁ V₂).existsUnique_isProduct
    IsHomeomorph.id h₁.1 (isFreeGenerator_thomClass hG S₂).1
  have h₂ : scalarPush s' e.symm.isHomeomorph.isOpenEmbedding (scalarPush s hs u) = u :=
    (scalarPush_scalarPush hs _ (J'' := s'.compMap s)
      (e.symm.isHomeomorph.isOpenEmbedding.comp hs) (fun _ => rfl) u).trans
        (scalarPush_id _ (fun v => e.symm_apply_apply v) u)
  obtain ⟨η, hη⟩ := IsFreeGenerator.exists_eq_smul (fun _ _ => eq_repOne_or_neg_pi hG)
    (IsFreeGenerator.of_scalarPush (e := s') e.symm.isHomeomorph.isOpenEmbedding hs
      e.apply_symm_apply (h₂.symm ▸ h₁.mul_thomClass hG hu)) (isFreeGenerator_thomClass hG S)
  exact ⟨η, fun v hv => hu' v hv ▸ hη⟩

attribute [local instance 10000] baseGroup baseMonoid powerMonoid tubeAction tubeSMul
  continuousSMul_tube

/-- **The product of the Thom classes of `k` circles and of one** is that of `k + 1`, up to a
sign. -/
theorem exists_thomClass_snoc (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) {d k : ℕ}
    (S₁ : SpinorModule G (ThomSpace G d) thomForm)
    (S : SpinorModule (Fin k → G) (Fin k → ThomSpace G d) powerForm)
    (S' : SpinorModule (Fin (k + 1) → G) (Fin (k + 1) → ThomSpace G d) powerForm)
    (s : EquivariantMap (Fin (k + 1) → G)
      (Along (powerHom G (Fin.castSucc (n := k))) (Fin k → ThomSpace G d) ×
        Along (factorHom G (Fin.last k)) (ThomSpace G d)) (Fin (k + 1) → ThomSpace G d))
    (hs : IsOpenEmbedding s.1) (hs' : ∀ q, s.1 q = Fin.snoc q.1.out q.2.out) :
    ∃ η : ℤˣ, ∀ u, (trivialPairing (Fin (k + 1) → G) _ _).IsProduct
      (scalarPull (W := Along (powerHom G (Fin.castSucc (n := k))) (Fin k → ThomSpace G d))
        (v := Along.out) (map_continuous (powerHom G Fin.castSucc)) isProperMap_id
          (fun _ _ => rfl) S.thomClass)
      (scalarPull (W := Along (factorHom G (Fin.last k)) (ThomSpace G d)) (v := Along.out)
        (map_continuous (factorHom G (Fin.last k))) isProperMap_id (fun _ _ => rfl)
          S₁.thomClass) u → scalarPush s hs u = (η : ℤ) • S'.thomClass :=
  exists_scalarPush_thomClass hG (S.scalarPull_thomClass _) (S₁.scalarPull_thomClass _) S' s hs
    fun v => ⟨(Along.mk _ fun i => v i.castSucc, Along.mk _ (v (Fin.last k))),
      (hs' _).trans (Fin.snoc_init_self v)⟩

end FurtherProofs.PushForward
