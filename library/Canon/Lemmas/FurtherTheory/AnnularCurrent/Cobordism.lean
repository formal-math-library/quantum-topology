/-
The action of the current algebra is functorial for annular link cobordisms.
-/
import Canon.Lemmas.FurtherTheory.AnnularCurrent.AddCircle
import Canon.Lemmas.FurtherTheory.AnnularCurrent.SaddleParts

/-!
# Functoriality of the action of `sl₂(∧)` for annular cobordisms

An annular link cobordism is presented by annular diagrams of which consecutive ones differ by an
isotopy, by the birth or the death of a circle, or by a saddle.  Khovanov's chain map of a saddle
is the sum of a part that keeps the annular degree and of one that lowers it by two.  The former
induces a map of representations of `sl₂(∧)` on sutured annular Khovanov homology, the latter being
one of the homotopies; so do the maps of births and deaths
(`FurtherTheory.AnnularCurrent.isCurrentMap_birthMap`,
`FurtherTheory.AnnularCurrent.isCurrentMap_deathMap`) and all composites.

## Main results

* `FurtherTheory.AnnularCurrent.isCurrentMap_saddlePart`: a saddle gives a map of representations.
* `FurtherTheory.AnnularCurrent.saddleMap_eq_add`: the two parts of Khovanov's map.
* `FurtherTheory.AnnularCurrent.IsCurrentMap.comp`: composites.
-/

noncomputable section

namespace FurtherTheory.AnnularCurrent

open KhovanovB Diagram Matrix

variable {A : AnnularPD} {c : A.toPD.Crossing}

/-- Matrices with the same action on rows are equal. -/
theorem vecMulLinear_injective {m n : Type*} [Fintype m] [DecidableEq m] :
    Function.Injective (Matrix.vecMulLinear : Matrix m n ℂ → _) :=
  fun M N h => Matrix.ext fun i j => by
    simpa using congrFun (LinearMap.congr_fun h (Pi.single i 1)) j

/-- The operators of matrices compose in the opposite order. -/
theorem vecMulLinear_mul {n : Type*} [Fintype n] (M N : Matrix n n ℂ) :
    (Matrix.vecMulLinear M : Module.End ℂ (n → ℂ)) * Matrix.vecMulLinear N =
      Matrix.vecMulLinear (N * M) :=
  LinearMap.ext fun v => Matrix.vecMul_vecMul v N M

/-- Matrices anticommute if their operators do. -/
theorem anticomm_of_vecMulLinear {n : Type*} [Fintype n] [DecidableEq n] {M N : Matrix n n ℂ}
    (h : (Matrix.vecMulLinear M : Module.End ℂ (n → ℂ)) * Matrix.vecMulLinear N +
      Matrix.vecMulLinear N * Matrix.vecMulLinear M = 0) : M * N + N * M = 0 := by
  rw [vecMulLinear_mul, vecMulLinear_mul] at h
  refine vecMulLinear_injective (LinearMap.ext fun v => ?_)
  have h1 := LinearMap.congr_fun h v
  simp only [LinearMap.add_apply, Matrix.vecMulLinear_apply, LinearMap.zero_apply] at h1
  rw [Matrix.vecMulLinear_apply, Matrix.vecMul_add, add_comm, h1, Matrix.vecMulLinear_apply,
    Matrix.vecMul_zero]

/-- **The saddle map is a map of representations.**  The part of the saddle map between the two
smoothings of a crossing that keeps the annular degree. -/
theorem isCurrentMap_saddlePart (P : Smoothing A c false) (Q : Smoothing A c true) :
    IsCurrentMap P.diagram Q.diagram (saddlePart mulCoeff comulCoeff P Q 0) := by
  have r := annular_relations A
  have hm : ∀ a b c, mulCoeff a b c = mulCoeff b a c := by decide
  have hΔ : ∀ a b c, comulCoeff a b c = comulCoeff a c b := by decide
  have hm' : ∀ a b c, phiMulCoeff a b c = phiMulCoeff b a c := by decide
  have hΔ' : ∀ a b c, phiComulCoeff a b c = phiComulCoeff a c b := by decide
  have hp : ∀ (C : AnnularPD) (m Δ) (k : ℤ) (z : EnhancedState C.toPD → ℂ),
      kComponent ℂ m Δ C k z = Matrix.vecMul z (partMatrix m Δ C k) := fun _ _ _ _ _ => rfl
  have hs : ∀ (m Δ) (k : ℤ) (z : EnhancedState P.diagram.toPD → ℂ),
      saddlePart m Δ P Q k z = Matrix.vecMul z (saddleMatrix m Δ P Q k) := fun _ _ _ _ => rfl
  have s0 := saddleMatrix_comm P Q hm hΔ hm hΔ 0 0 (anticomm_of_vecMulLinear (by
    change annularDifferential ℂ A * annularDifferential ℂ A +
      annularDifferential ℂ A * annularDifferential ℂ A = 0
    rw [r.d₀_d₀, add_zero]))
  have s1 := saddleMatrix_comm P Q hm hΔ hm hΔ 0 (-2) (anticomm_of_vecMulLinear r.d₀_dMinus)
  have s2 := saddleMatrix_comm P Q hm hΔ hm' hΔ' 0 2 (anticomm_of_vecMulLinear r.d₀_leePlus)
  have comm : partMatrix mulCoeff comulCoeff P.diagram 0 * saddleMatrix mulCoeff comulCoeff P Q 0 =
      saddleMatrix mulCoeff comulCoeff P Q 0 * partMatrix mulCoeff comulCoeff Q.diagram 0 := by
    rw [← two_smul ℂ, ← two_smul ℂ] at s0
    exact smul_right_injective _ (two_ne_zero' ℂ) s0
  refine ⟨fun z => ?_, fun M hM z => ?_,
    fun z hz => ⟨saddlePart mulCoeff comulCoeff P Q (-2) z, ?_⟩,
    fun z hz => ⟨saddlePart phiMulCoeff phiComulCoeff P Q 2 z, ?_⟩⟩
  · rw [annularDifferential, annularDifferential, hp, hp, hs, hs, Matrix.vecMul_vecMul, comm,
      Matrix.vecMul_vecMul]
  · have he : evenOperator ℂ A M * annularDifferential ℂ A =
        annularDifferential ℂ A * evenOperator ℂ A M := by
      rw [evenOperator_eq_combination ℂ A M hM]
      exact (r.even_d₀ M).eq
    have h := saddleMatrix_even P Q mulCoeff comulCoeff 0 M (vecMulLinear_injective (by
      rw [← vecMulLinear_mul, ← vecMulLinear_mul]
      exact he.symm))
    have hE : ∀ (C : AnnularPD) (z : EnhancedState C.toPD → ℂ),
      evenOperator ℂ C M z = Matrix.vecMul z (evenMatrix ℂ C M) := fun _ _ => rfl
    rw [hE, hE, hs, hs, Matrix.vecMul_vecMul, h, Matrix.vecMul_vecMul]
  · have h := congrArg (Matrix.vecMul z) s1
    rw [Matrix.vecMul_add, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at h
    have hz' : Matrix.vecMul z (partMatrix mulCoeff comulCoeff P.diagram 0) = 0 := hz
    rw [hz', Matrix.zero_vecMul, zero_add] at h
    rw [annularDifferential, lowerOperator, lowerOperator, hp, hp, hp, hs, hs, hs, h]
    abel
  · have h := congrArg (Matrix.vecMul z) s2
    rw [Matrix.vecMul_add, Matrix.vecMul_add, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul] at h
    have hz' : Matrix.vecMul z (partMatrix mulCoeff comulCoeff P.diagram 0) = 0 := hz
    rw [hz', Matrix.zero_vecMul, zero_add] at h
    rw [annularDifferential, raiseOperator, raiseOperator, hp, hp, hp, hs, hs, hs, h]
    abel

/-- An entry of the Khovanov cube keeps the annular degree or lowers it by two. -/
theorem kDegree_of_cubeIncidence_ne_zero {x y : EnhancedState A.toPD}
    (h : cubeIncidence mulCoeff comulCoeff A.toPD x y ≠ 0) :
    kDegree A y = kDegree A x ∨ kDegree A y = kDegree A x + -2 := by
  have hw := isAnnularWeight_arcSign A
  rw [cubeIncidence_mul_eq] at h
  by_cases hq : y.qDegree = x.qDegree
  · rw [if_pos hq] at h
    have hd := (isLeeCube_planar A.toPD A.arcSign hw.abs_le).degree_mem _ _ h
    simp only [CircleWeight.biDeg, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff,
      Prod.fst_sub, Prod.snd_sub, hw.kDegree_eq, ← qDegree_eq_cube] at hd
    omega
  · exact absurd (if_neg hq) h

/-- Khovanov's chain map of a saddle is the sum of the part that keeps the annular degree and of
the part that lowers it by two. -/
theorem saddleMap_eq_add (P : Smoothing A c false) (Q : Smoothing A c true) :
    saddleMap ℂ A.toPD c = saddlePart mulCoeff comulCoeff P Q 0 +
      saddlePart mulCoeff comulCoeff P Q (-2) := by
  refine LinearMap.ext fun v => funext fun y => ?_
  rw [saddleMap_apply, LinearMap.add_apply]
  have hs : ∀ k, saddlePart mulCoeff comulCoeff P Q k v y =
      ∑ x, v x * saddleMatrix mulCoeff comulCoeff P Q k x y := fun _ => rfl
  rw [Pi.add_apply, hs, hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_add]
  refine congrArg (v x * ·) ?_
  simp only [saddleMatrix, Matrix.of_apply]
  by_cases h0 : edgeIncidence mulCoeff comulCoeff A.toPD c x.lift y.lift = 0
  · simp [h0]
  · have h1 : cubeIncidence mulCoeff comulCoeff A.toPD x.lift y.lift ≠ 0 := by
      rw [cubeIncidence_of_ne (c := c) _ _ _ _ (by simp [EnhancedState.lift_state_self])]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h0
    have h2 := kDegree_of_cubeIncidence_ne_zero h1
    rw [P.kDegree_lift, Q.kDegree_lift] at h2
    rcases h2 with h2 | h2
    · rw [if_pos (by omega), if_neg (by omega), add_zero]
    · rw [if_neg (by omega), if_pos (by omega), zero_add]

/-- Maps of representations can be composed. -/
theorem IsCurrentMap.comp {A B C : AnnularPD}
    {φ : (EnhancedState A.toPD → ℂ) →ₗ[ℂ] (EnhancedState B.toPD → ℂ)}
    {ψ : (EnhancedState B.toPD → ℂ) →ₗ[ℂ] (EnhancedState C.toPD → ℂ)}
    (hφ : IsCurrentMap A B φ) (hψ : IsCurrentMap B C ψ) : IsCurrentMap A C (ψ ∘ₗ φ) := by
  have key : ∀ (X : ∀ D : AnnularPD, Module.End ℂ (EnhancedState D.toPD → ℂ))
      (z : EnhancedState A.toPD → ℂ),
      φ (X A z) - X B (φ z) ∈ LinearMap.range (annularDifferential ℂ B) →
      ψ (X B (φ z)) - X C (ψ (φ z)) ∈ LinearMap.range (annularDifferential ℂ C) →
      ψ (φ (X A z)) - X C (ψ (φ z)) ∈ LinearMap.range (annularDifferential ℂ C) := by
    rintro X z ⟨u, hu⟩ h
    have h1 := add_mem (⟨ψ u, rfl⟩ : annularDifferential ℂ C (ψ u) ∈ LinearMap.range _) h
    rwa [← hψ.differential, hu, map_sub, sub_add_sub_cancel] at h1
  have hz : ∀ z, annularDifferential ℂ A z = 0 → annularDifferential ℂ B (φ z) = 0 :=
    fun z hz => by rw [← hφ.differential, hz, map_zero]
  refine ⟨fun z => ?_, fun M hM z => ?_, fun z h => key lowerOperator z (hφ.lower z h)
    (hψ.lower _ (hz z h)), fun z h => key raiseOperator z (hφ.raise z h) (hψ.raise _ (hz z h))⟩
  · rw [LinearMap.comp_apply, hφ.differential, hψ.differential, LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, hφ.even M hM, hψ.even M hM, LinearMap.comp_apply]

end FurtherTheory.AnnularCurrent

end
