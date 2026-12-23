/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.LevelMonodromy
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.PowerMonodromy
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.PullbackMonodromy
import Canon.Lemmas.FurtherProofs.PushForward.BlockGroup.Twisting

/-!
# The level of the powers of a twisting

The `k`-th power of a twisting of level `κ` is, on the group of block diagonal matrices, the
suspension of a twisting which has the level `κ` in each block.

## Main definitions

* `FurtherProofs.PushForward.blockTorus`: a torus of the group in each block.

## Main results

* `FurtherProofs.PushForward.exists_blockTwisting`: **the powers of a twisting have its level.**
-/

noncomputable section

open Module LieAlgebra.IsKilling QuantumGroup
open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle
open QuantisationTheory.SurfaceCorrespondence
open scoped Matrix.Norms.L2Operator

namespace FurtherProofs.PushForward

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section level

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {N : ℕ}

/-- A torus of the group in each block. -/
def blockTorus (k : ℕ) (a : ((Σ _ : Unit, Fin N) → ℝ) → G) (y : (Σ _ : Fin k, Fin N) → ℝ) :
    blockGroup G (Fin k) :=
  blockEquiv G (Fin k) fun i => a fun x => y ⟨i, x.2⟩

section torus

variable {k : ℕ} {a : ((Σ _ : Unit, Fin N) → ℝ) → G} (hadd : ∀ y y', a (y + y') = a y * a y')
  (hint : ∀ m : (Σ _ : Unit, Fin N) → ℤ, a (fun x => (m x : ℝ)) = 1)

include hadd in
/-- It is additive. -/
theorem blockTorus_add (y y' : (Σ _ : Fin k, Fin N) → ℝ) :
    blockTorus k a (y + y') = blockTorus k a y * blockTorus k a y' :=
  (congrArg (blockEquiv G (Fin k)) (funext fun _ => hadd _ _)).trans (map_mul _ _ _)

include hint in
/-- It is trivial at the integers. -/
theorem blockTorus_intCast (m : (Σ _ : Fin k, Fin N) → ℤ) :
    blockTorus k a (fun x => (m x : ℝ)) = 1 :=
  (congrArg (blockEquiv G (Fin k)) (funext fun i => hint fun x => m ⟨i, x.2⟩)).trans (map_one _)

include hadd hint in
/-- **The monodromy of the coroots of one block.** -/
theorem hasLoopMonodromy_blockTwisting [CompactSpace G] {K P : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {d : ℕ} (T : PowerSystem τ d)
    (hcont : Continuous (blockTorus k a)) {i : Fin N} {ℓ : (Σ _ : Unit, Fin N) → ℝ}
    {_ : DecidableEq (Σ _ : Unit, Fin N)} {_ : DecidableEq (Σ _ : Fin k, Fin N)}
    (h : τ.HasLoopMonodromy a (fun s => Conjugation.mk (a (Pi.single ⟨(), i⟩ s))) ℓ) (j : Fin k) :
    (blockTwisting k T).HasLoopMonodromy (blockTorus k a)
      (fun s => Conjugation.mk (blockTorus k a (Pi.single ⟨j, i⟩ s)))
      fun x => if x.1 = j then ℓ ⟨(), x.2⟩ else 0 := by
  have hs (l : Fin k) (s : ℝ) : (fun x : Σ _ : Unit, Fin N => (Pi.single ⟨j, i⟩ s :
      (Σ _ : Fin k, Fin N) → ℝ) ⟨l, x.2⟩) = Pi.single ⟨(), i⟩ (if l = j then s else 0) := by
    funext ⟨_, x⟩
    by_cases hl : l = j <;> by_cases hx : x = i <;> simp [hl, hx]
  have hM := T.hasLoopMonodromy h (fun i x => (⟨i, x.2⟩ : Σ _ : Fin k, Fin N)) j
    (ℓ' := fun x => if x.1 = j then ℓ ⟨(), x.2⟩ else 0) fun y => by
      refine Eq.trans ?_ ((Fintype.sum_sigma _).trans (Fintype.sum_unique _)).symm
      rw [Fintype.sum_sigma, Finset.sum_eq_single j (fun l _ hl =>
        Finset.sum_eq_zero fun x _ => by rw [if_neg hl, zero_mul]) (by simp)]
      exact Finset.sum_congr rfl fun x _ => by rw [if_pos rfl]
  refine HasLoopMonodromy.along_pullback (blockTuple G d k)
    (hcont.comp (continuous_single (A := fun _ : Σ _ : Fin k, Fin N => ℝ) ⟨j, i⟩)) ?_
    (fun y s => ?_) ?_
  · have h (m : ℤ) : blockTorus k a (Pi.single ⟨j, i⟩ (m : ℝ)) = 1 := by
      rw [← blockTorus_intCast hint (Pi.single ⟨j, i⟩ m)]
      exact congrArg _ (funext fun x => (Pi.apply_single (fun _ (m : ℤ) => (m : ℝ))
        (fun _ => Int.cast_zero) _ m x).symm)
    have h' := (h 1).trans (h 0).symm
    rwa [Int.cast_one, Int.cast_zero] at h'
  · change blockTorus k a y * blockTorus k a _ * (blockTorus k a y)⁻¹ = blockTorus k a _
    rw [← blockTorus_add hadd, add_comm, blockTorus_add hadd, mul_inv_cancel_right]
  · convert hM using 1
    · exact funext fun y => (blockEquiv G (Fin k)).symm_apply_apply _
    · refine funext fun s => funext fun l => Prod.ext ?_ rfl
      exact (congrFun ((blockEquiv G (Fin k)).symm_apply_apply _) l).trans (congrArg a (hs l s))

end torus

variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base}
  {e : (Σ _ : Unit, Fin N) ≃ ↥b.support} {k : ℕ} {L' : Type} [LieRing L'] [LieAlgebra ℂ L']
  [LieAlgebra.IsKilling ℂ L'] [FiniteDimensional ℂ L']
  {φ' : L' →ₗ[ℂ] Matrix (n × Fin k) (n × Fin k) ℂ} {H' : LieSubalgebra ℂ L'}
  [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H' L'] {b' : (rootSystem H').Base}
  {e' : (Σ _ : Fin k, Fin N) ≃ ↥b'.support}
  (he' : ∀ j i, φ' ((rootSystem H').coroot (e' ⟨j, i⟩ : H'.root) : H') =
    Matrix.blockDiagonal (Pi.single j (φ ((rootSystem H).coroot (e ⟨(), i⟩ : H.root) : H))))

include he' in
/-- The matrices of the torus in each block. -/
theorem toMatrix_blockTorus {a : ((Σ _ : Unit, Fin N) → ℝ) → G}
    (ha : ∀ y, toMatrix G (a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))))
    (y : (Σ _ : Fin k, Fin N) → ℝ) :
    toMatrix (blockGroup G (Fin k)) (blockTorus k a y) = NormedSpace.exp (∑ x, y x •
      ((2 * Real.pi * Complex.I : ℂ) • φ' ((rootSystem H').coroot (e' x : H'.root) : H'))) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  let A (i : Fin k) : Matrix n n ℂ := ∑ x : Σ _ : Unit, Fin N, y ⟨i, x.2⟩ •
    ((2 * Real.pi * Complex.I : ℂ) • φ ((rootSystem H).coroot (e x : H.root) : H))
  have hA : ∑ x, y x • ((2 * Real.pi * Complex.I : ℂ) •
      φ' ((rootSystem H').coroot (e' x : H'.root) : H')) = Matrix.blockDiagonal A := by
    have h (x : Σ _ : Fin k, Fin N) : y x • ((2 * Real.pi * Complex.I : ℂ) •
        φ' ((rootSystem H').coroot (e' x : H'.root) : H')) =
          Matrix.blockDiagonalAddMonoidHom n n (Fin k) ℂ (Pi.single x.1 (y x •
            ((2 * Real.pi * Complex.I : ℂ) •
              φ ((rootSystem H).coroot (e ⟨(), x.2⟩ : H.root) : H)))) := by
      rw [he' x.1 x.2, Pi.single_smul, Pi.single_smul]
      exact (congrArg _ (Matrix.blockDiagonal_smul _ _).symm).trans
        (Matrix.blockDiagonal_smul _ _).symm
    rw [Finset.sum_congr rfl fun x _ => h x, ← map_sum]
    refine congrArg Matrix.blockDiagonal (funext fun i => ?_)
    rw [Finset.sum_apply, Fintype.sum_sigma, Finset.sum_eq_single i (fun j _ hj =>
      Finset.sum_eq_zero fun x _ => Pi.single_eq_of_ne hj.symm _) (by simp)]
    have hA : A i = ∑ x, y ⟨i, x⟩ • ((2 * Real.pi * Complex.I : ℂ) •
        φ ((rootSystem H).coroot (e ⟨(), x⟩ : H.root) : H)) :=
      (Fintype.sum_sigma _).trans (Fintype.sum_unique _)
    exact (Finset.sum_congr rfl fun x _ => Pi.single_eq_same _ _).trans hA.symm
  rw [hA, Matrix.exp_blockDiagonal]
  exact congrArg Matrix.blockDiagonal (funext fun i => (ha _).trans (Pi.coe_exp A i).symm)

variable [CompactSpace G] {C : CartanDatum (Fin N)} {K : Type} [NormedAddCommGroup K]
  [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] {P : Type} [TopologicalSpace P]
  [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) K P} {κ : ℤ}
  (hτ : HasLevel φ H (fun _ => C) e τ (fun _ => κ)) {d : ℕ} (T : PowerSystem τ d)

include hτ he' in
/-- The level in each block. -/
theorem hasLevel_blockTwisting
    (hG' : IsSimplyConnectedCompactForm (matrixSubmonoid (blockGroup G (Fin k))) φ')
    (hC' : IsFactorDecomposition H' b' (fun _ => C) e') :
    HasLevel φ' H' (fun _ => C) e' (blockTwisting k T) (fun _ => κ) := by
  obtain ⟨a, ha, hadd, hint, hm⟩ := hτ.exists_monodromy
  have ha' := toMatrix_blockTorus he' ha
  have hcont : Continuous (blockTorus k a) := by
    let +nondep : NormedAlgebra ℚ (Matrix (n × Fin k) (n × Fin k) ℂ) := .restrictScalars ℚ ℝ _
    have h : Continuous fun y => toMatrix (blockGroup G (Fin k)) (blockTorus k a y) :=
      (NormedSpace.exp_continuous.comp (by fun_prop)).congr fun y => (ha' y).symm
    exact (h.subtype_mk _).subtype_mk _
  refine hasLevel_of_monodromies hG' hC' ha' fun j i => ?_
  obtain ⟨ℓ, hℓ, -, hmon⟩ := hm () i
  exact ⟨fun x => if x.1 = j then ℓ ⟨(), x.2⟩ else 0, fun i' => (if_pos rfl).trans (hℓ i'),
    fun j' hj i' => if_neg hj, hasLoopMonodromy_blockTwisting hadd hint T hcont hmon j⟩

end level

/-- **The powers of a twisting have its level** on the group of block diagonal matrices. -/
theorem exists_blockTwisting {n : Type} [Fintype n] [DecidableEq n]
    {G : Subgroup (Matrix.unitaryGroup n ℂ)} [CompactSpace G] {L : Type} [LieRing L]
    [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L] [FiniteDimensional ℂ L]
    {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable ℂ H L] {b : (rootSystem H).Base} {N : ℕ}
    {C : CartanDatum (Fin N)} {e : (Σ _ : Unit, Fin N) ≃ ↥b.support}
    {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    {P : Type} [TopologicalSpace P] [MulAction G P]
    {τ : CompactOperatorBundle G (Conjugation G) K P} {κ : ℤ}
    (hτ : HasLevel φ H (fun _ => C) e τ (fun _ => κ)) {d : ℕ} (T : PowerSystem τ d) (k : ℕ)
    {L' : Type} [LieRing L'] [LieAlgebra ℂ L'] [LieAlgebra.IsKilling ℂ L'] [FiniteDimensional ℂ L']
    {φ' : L' →ₗ[ℂ] Matrix (n × Fin k) (n × Fin k) ℂ} {H' : LieSubalgebra ℂ L'}
    [H'.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H' L'] {b' : (rootSystem H').Base}
    {e' : (Σ _ : Fin k, Fin N) ≃ ↥b'.support}
    (he' : ∀ j i, φ' ((rootSystem H').coroot (e' ⟨j, i⟩ : H'.root) : H') =
      Matrix.blockDiagonal (Pi.single j (φ ((rootSystem H).coroot (e ⟨(), i⟩ : H.root) : H))))
    (hG' : IsSimplyConnectedCompactForm (matrixSubmonoid (blockGroup G (Fin k))) φ')
    (hC' : IsFactorDecomposition H' b' (fun _ => C) e') :
    ∃ (P' : Type) (_ : TopologicalSpace P') (_ : MulAction (blockGroup G (Fin k)) P')
      (τ' : CompactOperatorBundle (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) K P')
      (F : τ'.PullbackFrames (EquivariantMap.fst : EquivariantMap (blockGroup G (Fin k))
        (Suspended (blockGroup G (Fin k)) (Conjugation (blockGroup G (Fin k))) (k * d)) _) →
          T.Frames k),
      HasLevel φ' H' (fun _ => C) e' τ' (fun _ => κ) ∧
      IsBundleMapAlong (blockEquiv G (Fin k)).symm.toMonoidHom (τ'.suspension (k * d))
        (T.twisting k) (blockCircles G d k) F := by
  obtain ⟨F, hF⟩ := exists_isBundleMapAlong_blockTwisting k T
  exact ⟨_, _, _, blockTwisting k T, F, hasLevel_blockTwisting he' hτ T hG' hC', hF⟩

end FurtherProofs.PushForward
