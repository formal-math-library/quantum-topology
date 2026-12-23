/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.CircleValue
import Canon.Lemmas.FurtherProofs.PushForward.DistinctValues
import Canon.Lemmas.FurtherProofs.PushForward.FrameTorus
import Canon.Lemmas.FurtherProofs.PushForward.LevelNumbers
import Canon.Lemmas.FurtherProofs.PushForward.LevelPointExists
import Canon.Lemmas.FurtherProofs.PushForward.Powers
import Canon.Lemmas.FurtherProofs.PushForward.PowerSpinors
import Canon.Lemmas.FurtherProofs.PushForward.PushPullExists
import Canon.Lemmas.FurtherProofs.PushForward.SurfaceCharacter
import Canon.Lemmas.QuantisationTheory.SurfaceCorrespondence.Orientations

/-!
# The unit class of circles at the level points

A surface of genus zero with one outgoing circle takes the unit class of the incoming circles to a
class that is not zero at the points of the torus where the Verlinde ring is evaluated.  So the unit
class is not zero there.

## Main results

* `FurtherProofs.PushForward.isDetected`: this statement.
-/

noncomputable section

open Topology LieAlgebra.IsKilling QuantumGroup Module
open scoped Matrix.Norms.L2Operator

namespace KTheory.CompactOperatorBundle

/-- A multiple of a class is zero at `t` if the class is, after a multiplication. -/
theorem IsZeroAlong.of_repAct {A G Z H Q : Type*} [Group A] [IsMulCommutative A]
    [TopologicalSpace A] [Group G] [TopologicalSpace G] [TopologicalSpace Z] [T2Space Z]
    [MulAction G Z] [ContinuousSMul G Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [TopologicalSpace Q] [MulAction G Q]
    {τ : CompactOperatorBundle G Z H Q} {φ : A →ₜ* G} {t : A}
    {f : equivariantK0 (1 : A →* (ℂ →ₐ[ℂ] ℂ))} {q : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))}
    {z : equivariantK0 τ.action} (h : τ.IsZeroAlong φ t f (repAct q z)) :
    τ.IsZeroAlong φ t (repAct f (repRestrict (map_continuous φ) q)) z :=
  (congrArg ((τ.along φ).IsZeroAt t) ((congrArg (repAct f) (τ.alongK0_repAct φ q z)).trans
    (repAct_repAct _ _ _))).mp h

end KTheory.CompactOperatorBundle

namespace FurtherProofs.PushForward

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle LieStrata PushPull

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b₀ : (rootSystem H).Base} {n : Type} [Fintype n]
  [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G]
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {N : ℕ} {C : CartanDatum (Fin N)}
  {e : (Σ _ : Unit, Fin N) ≃ ↥b₀.support} {h : ℕ} {K P : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G (Conjugation G) K P} {T : PowerSystem τ (finrank ℂ L)}
  {b : LieAlgebra.Basis b₀.support H} {θ : L →ₛₗ[starRingEnd ℂ] L}

omit [CompactSpace G] in
/-- The fibres of a twisting of a level have infinite dimension. -/
theorem not_finiteDimensional_of_hasLevel (hC : IsFactorDecomposition H b₀ (fun _ => C) e)
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (h : ℤ) + C.dualCoxeterNumber) :
    ¬ FiniteDimensional ℂ K :=
  hτ.not_finiteDimensional (j := ()) (hC.isFiniteType ()) (hC.isIndecomposable ())
    (hC.isIndecomposable ()).1.some (by simp only [CartanDatum.dualCoxeterNumber]; omega)

/-- **The unit class of circles is not zero at the level points.** -/
theorem isDetected (hF : IsCompactFrame (matrixSubmonoid G) φ b θ) (hA : b.A = b₀.cartanMatrix)
    (hb : ∀ i, b.h i = ((coroot ((i : H.root) : LieModule.Weight ℂ H L) : H) : L))
    (hC : IsFactorDecomposition H b₀ (fun _ => C) e)
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (h : ℤ) + C.dualCoxeterNumber) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε₁ : IsOpenEmbedding (unitTube G (finrank ℂ L) ε₀).1)
    (hε : ∀ k, IsOpenEmbedding (circlesTube G (finrank ℂ L) ε₀ k).1) {k : ℕ}
    (S : SpinorModule (Fin k → G) (Fin k → ThomSpace G (finrank ℂ L)) powerForm) {w : Point C h}
    {t : hF.torusGroup} (ht : IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => w.1) t.1) :
    IsDetected hF T (hε k) S t := by
  classical
  have hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ := hF.isCompactForm
  have hcor := coroot_mem_lieAlgebra hF hb
  have hK := not_finiteDimensional_of_hasLevel hC hτ
  obtain ⟨B, -, hB, hlev⟩ := exists_monodromies_prod_rootForms hF hA hb hC hτ
  obtain ⟨v, hv, hroots, -, -⟩ := hlev w t.1 ht
  obtain rfl : (⟨hF.torusElement v, hF.torusElement_mem v⟩ : hF.torusGroup) = t := Subtype.ext hv
  -- the unit class of one circle
  have S' : ∀ k, SpinorModule (Fin k → G) (Fin k → ThomSpace G (finrank ℂ L)) powerForm := fun k =>
    (nonempty_powerSpinors G L φ hG k).some
  have hdet := isDetected_one (T := T) hF hb hC hτ hε₀ (hε 1) (S' 1) ht
  choose t' ht' using fun w : Point C h => exists_levelPoint hcor (fun _ => C) e (fun _ => h)
    fun _ => w.1
  obtain ⟨_, Ψ, E₁, -, hE₁, hgen, -⟩ := (exists_powers G L φ hG hε₀ hε₁ hε S').choose_spec H b₀ N C
    e hC hcor h K P τ hτ T t' ht'
  -- the surface
  obtain ⟨O⟩ := QuantisationTheory.SurfaceCorrespondence.nonempty_normalSpinors_of_compactForm
    (g := 0) (p := k) (m := 0) hG
  obtain ⟨η, hη⟩ := exists_isCharacterSign hG hF hε S (S' 1) O
  intro E hE f hz
  obtain ⟨y, hy⟩ := exists_isTubePush hG hK T O E
  obtain ⟨q, hq⟩ := hgen 1 ((Ψ 1).symm y)
  have hq' : y.val = repAct q (E₁ 1).val :=
    (congrArg Subtype.val ((Ψ 1).apply_symm_apply y)).symm.trans hq
  have hval := hη K P τ T B v E E y (E₁ 1) (repOne _) q hK hB hroots hE (repAct_repOne _).symm
    (hE₁ 1) hq' hy hdet
  have := hF.connectedSpace_torusGroup
  have := isCompact_iff_compactSpace.1 hF.isCompact_torusGroup
  have h₀ := hdet (E₁ 1) (hE₁ 1) _ ((congrArg ((T.twisting 1).IsZeroAlong
    ((diagonalHom G 1).comp hF.torusInclusion) _ f) hq').mp (hy.isZeroAlong hz)).of_repAct
  rw [character_repAct, character_repRestrict] at h₀
  refine (mul_eq_zero.1 h₀).resolve_right fun h₁ => ?_
  change equivariantK0.character (fun _ => hF.torusElement v) q = 0 at h₁
  rw [h₁, character_repOne] at hval
  simp only [zero_add, pow_zero, mul_one, mul_zero] at hval
  exact η.ne_zero (by exact_mod_cast hval.symm)

end FurtherProofs.PushForward
