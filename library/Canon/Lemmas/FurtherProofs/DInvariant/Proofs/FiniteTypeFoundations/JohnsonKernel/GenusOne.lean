import Canon.Lemmas.GroupTheory.ModularGroupPresentation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.JohnsonKernel.WordCheck
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.JohnsonKernel.Words
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FiniteTypeFoundations.MoritaCore.HandleTwist

/-!
# The twists of one handle

The twists `alpha 0` and `(beta 0)⁻¹` of genus one act on the classes by two transvections that
present the modular group.  They satisfy the braid relation, and the sixth power of their product
is a power of the conjugation by the surface word, so a product of twists that is trivial on the
classes is such a power.

## Main results

*
  `FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel.mem_zpowers_relatorConj_of_classMatrix_eq_one`:
  the kernel. -/

open Matrix MatrixGroups

namespace FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel

open FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore (Aut classMatrix relatorConj)

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer genA genB)

/-- The two twists of genus one as a map of the free group on two letters. -/
def oneHandleTwists : FreeGroup (Fin 2) →* wordStabilizer 1 :=
  FreeGroup.lift ![alpha (0 : Fin 1), (beta (0 : Fin 1))⁻¹]

/-- The two transvections. -/
def oneHandleMatrices : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift ![⟨!![1, 1; 0, 1], by decide⟩, ⟨!![1, 0; -1, 1], by decide⟩]

/-- The handle and its two letters. -/
def oneHandleEquiv : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
  (finSumFinEquiv (m := 1) (n := 1)).symm

/-- The matrices of the twists are the transvections. -/
theorem submatrix_classMatrix_oneHandleTwists (w : FreeGroup (Fin 2)) :
    (classMatrix (oneHandleTwists w : Aut 1)).submatrix oneHandleEquiv oneHandleEquiv =
      (oneHandleMatrices w : Matrix (Fin 2) (Fin 2) ℤ) := by
  let f : FreeGroup (Fin 2) →* Matrix (Fin 2) (Fin 2) ℤ :=
    (Matrix.reindexRingEquiv ℤ oneHandleEquiv.symm).toMonoidHom.comp
      ((MoritaCore.classHom.comp (wordStabilizer 1).subtype).comp oneHandleTwists)
  suffices f w = (oneHandleMatrices w : Matrix (Fin 2) (Fin 2) ℤ) by
    rw [← this]
    rfl
  let m : FreeGroup (Fin 2) →* Matrix (Fin 2) (Fin 2) ℤ :=
    { toFun := fun u => (oneHandleMatrices u : Matrix (Fin 2) (Fin 2) ℤ)
      map_one' := by simp
      map_mul' := fun u v => by simp }
  exact congrArg Units.val (DFunLike.congr_fun (FreeGroup.ext_hom f.toHomUnits m.toHomUnits
    fun a => Units.ext (by
      show f (FreeGroup.of a) = m (FreeGroup.of a)
      obtain ⟨ha, hb, hc, hd⟩ := alpha_beta_gen (0 : Fin 1) 0
      simp only [if_pos] at hb hc
      have hβ : (beta (0 : Fin 1) : Aut 1)⁻¹ (genA 0) = genA 0 * (genB 0)⁻¹ := by
        apply (beta (0 : Fin 1) : Aut 1).injective
        rw [MulAut.apply_inv_self, map_mul, map_inv, hc, hd, mul_inv_cancel_right]
      have hβ' : (beta (0 : Fin 1) : Aut 1)⁻¹ (genB 0) = genB 0 := by
        apply (beta (0 : Fin 1) : Aut 1).injective
        rw [MulAut.apply_inv_self, hd]
      ext i j
      fin_cases a <;> fin_cases i <;> fin_cases j <;>
        simp [f, m, oneHandleTwists, oneHandleMatrices, MoritaCore.classHom, classMatrix,
          oneHandleEquiv, finSumFinEquiv, Fin.addCases, genA, genB, ha, hb, hβ, hβ',
          Pi.single_apply])) w)

/-- **A product of twists of genus one that is trivial on the classes is a power of the
conjugation by the word.** -/
theorem mem_zpowers_relatorConj_of_classMatrix_eq_one {θ : wordStabilizer 1}
    (hθ : θ ∈ Subgroup.closure {alpha (0 : Fin 1), beta 0})
    (h1 : classMatrix (θ : Aut 1) = 1) : θ ∈ Subgroup.zpowers (relatorConj 1) := by
  obtain ⟨w, rfl⟩ : θ ∈ oneHandleTwists.range := by
    refine (Subgroup.closure_le _).2 ?_ hθ
    rintro _ (rfl | rfl)
    · exact ⟨FreeGroup.of 0, by simp [oneHandleTwists]⟩
    · exact ⟨(FreeGroup.of 1)⁻¹, by simp [oneHandleTwists]⟩
  have hw : oneHandleMatrices w = 1 := Subtype.ext (by
    rw [← submatrix_classMatrix_oneHandleTwists, h1]
    simp)
  have hN : (Subgroup.zpowers (relatorConj 1)).Normal := ⟨fun n hn ψ => by
    obtain ⟨k, rfl⟩ := hn
    have hc : Commute ψ (relatorConj 1) := Subtype.ext (MulEquiv.ext fun x => by
      have hz : (ψ : Aut 1) (Surface.surfaceRelator 1) = Surface.surfaceRelator 1 := ψ.2
      simp [relatorConj, hz])
    rw [(hc.zpow_right k).eq, mul_inv_cancel_right]
    exact ⟨k, rfl⟩⟩
  rw [← MonoidHom.mem_ker] at hw
  rw [Matrix.SpecialLinearGroup.ker_eq_normalClosure_of_transvections (φ := oneHandleMatrices)
    (by simp [oneHandleMatrices]) (by simp [oneHandleMatrices])] at hw
  refine Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers (relatorConj 1)).comap
    oneHandleTwists) ?_ hw
  rintro _ (rfl | rfl)
  · refine SetLike.mem_coe.2 (Subgroup.mem_comap.2 ?_)
    convert one_mem (Subgroup.zpowers (relatorConj 1))
    rw [map_mul, map_inv, mul_inv_eq_one]
    simpa [oneHandleTwists, mul_assoc] using prod_eq_prod
      (l := [alpha (0 : Fin 1), (beta 0)⁻¹, alpha 0])
      (r := [(beta (0 : Fin 1))⁻¹, alpha 0, (beta 0)⁻¹]) (by decide +kernel)
  · refine SetLike.mem_coe.2 (Subgroup.mem_comap.2 ⟨-1, ?_⟩)
    simpa [oneHandleTwists, pow_succ, mul_assoc] using prod_eq_prod
      (l := [(relatorConj 1)⁻¹])
      (r := [alpha (0 : Fin 1), (beta 0)⁻¹, alpha 0, (beta 0)⁻¹, alpha 0, (beta 0)⁻¹,
        alpha 0, (beta 0)⁻¹, alpha 0, (beta 0)⁻¹, alpha 0, (beta 0)⁻¹]) (by decide +kernel)

end FurtherProofs.DInvariant.FiniteTypeFoundations.JohnsonKernel
