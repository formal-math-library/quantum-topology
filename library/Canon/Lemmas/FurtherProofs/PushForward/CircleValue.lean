/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.Detected
import Canon.Lemmas.FurtherProofs.PushForward.Localise.Product
import Canon.Lemmas.FurtherProofs.PushForward.OneCircle
import Canon.Lemmas.FurtherProofs.PushForward.TorusAnnihilator
import Canon.Lemmas.FurtherProofs.PushForward.Twisting.InfiniteFibre
import Canon.Lemmas.FurtherProofs.PushForward.UnitPush
import Canon.Lemmas.FurtherProofs.PushPull.Verlinde.Values

/-!
# The unit class of one circle at the level points

The unit class of one circle is not zero at the points of the maximal torus where the Verlinde ring
is evaluated: in a multiple of the twisting it is the push-forward of the trivial representation
from the unit element.

## Main results

* `FurtherProofs.PushForward.isDetected_one`: this statement.
-/

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

open Module Topology KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
  LieAlgebra.IsKilling QuantumGroup LieStrata PushPull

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

/-- **The unit class of one circle is not zero at the level points.** -/
theorem isDetected_one (hF : IsCompactFrame (matrixSubmonoid G) φ b θ)
    (hb : ∀ i, b.h i = ((coroot ((i : H.root) : LieModule.Weight ℂ H L) : H) : L))
    (hC : IsFactorDecomposition H b₀ (fun _ => C) e)
    (hτ : HasLevel φ H (fun _ => C) e τ fun _ => (h : ℤ) + C.dualCoxeterNumber) {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hε : IsOpenEmbedding (circlesTube G (finrank ℂ L) ε₀ 1).1)
    (S : SpinorModule (Fin 1 → G) (Fin 1 → ThomSpace G (finrank ℂ L)) powerForm) {w : Point C h}
    {t : hF.torusGroup} (ht : IsLevelPoint φ H (fun _ => C) e (fun _ => h) (fun _ => w.1) t.1) :
    IsDetected hF T hε S t := by
  classical
  intro E hE f hz
  have hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ := hF.isCompactForm
  have := locallyPathConnectedSpace_group (G := G)
  have := simplyConnectedSpace_group hG.simplyConnectedSpace
  have hdir : ∀ y : b₀.support → ℝ, torusDir b φ y = ∑ i, y i • ((2 * Real.pi * Complex.I : ℂ) •
      φ ((rootSystem H).coroot (i : H.root) : H)) := fun y => by
    show φ ((2 * Real.pi * Complex.I : ℂ) • ∑ i, (y i : ℂ) • b.h i) = _
    rw [map_smul, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hb, smul_comm, Complex.coe_smul]
    rfl
  have hA : IsAdaptedDecomposition G φ H b₀ (fun _ => C) e :=
    { hC with
      coroot_mem := fun x => by
        have h := hF.torusDir_mem (Pi.single (e x) 1)
        rw [hdir] at h
        simpa [Pi.single_apply, ite_smul] using h }
  have := hG.simplyConnectedSpace
  obtain ⟨S₁⟩ := Spinors.nonempty_spinOrientation hG
  have hx := exists_isStablePush_unitTube hG S₁.lie S (isOpenEmbedding_unitTube hε) hε hE
  obtain ⟨x, hx, hxz⟩ := hx
  have hK : ¬ FiniteDimensional ℂ K := by
    obtain ⟨i⟩ := (hC.isIndecomposable ()).1
    refine hτ.not_finiteDimensional (j := ()) (hC.isFiniteType ()) (hC.isIndecomposable ()) i ?_
    simp only [CartanDatum.dualCoxeterNumber]
    omega
  have hst := exists_isPushforwardOfSplitClass_of_isStablePush
    (fun _ hχ => monoidHom_circle_eq_one hχ) hK hε₀ hx
  obtain ⟨Q₀, _, _, σ₀, c₀, Q, _, _, τ', ν, p, π, s, z, hc₀, hπ, hs, hw, hprod⟩ := hst
  have hz' := (isZeroAlong_iff_of_isProduct (φ := hF.torusInclusion) (t := t) (f := f) hc₀ _ x.2
    hprod).2 (hxz hz)
  refine character_eq_zero_of_isPushforwardOfSplitClass hA hG (hasLevel_of_pairing hG hτ ν) hs hε₀
    hπ (injOn_expGroup_of_unitTube (isOpenEmbedding_unitTube hε).injective) hw (fun g => ?_) hz'
    (σ := fun _ => w) ht
  have key : ∀ y : b₀.support → ℝ, toMatrix G (hF.torusElement y) = NormedSpace.exp (∑ x, y (e x) •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))) := fun y =>
    (hF.toMatrix_torusElement y).trans (congrArg NormedSpace.exp ((hdir y).trans
      (Equiv.sum_comp e fun i => y i • ((2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot (i : H.root) : H))).symm))
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨fun x => y (e x), key y⟩
  · rintro ⟨y, hy⟩
    refine ⟨fun i => y (e.symm i), toMatrix_injective ((key _).trans (Eq.trans ?_ hy.symm))⟩
    simp only [Equiv.symm_apply_apply]

end FurtherProofs.PushForward
