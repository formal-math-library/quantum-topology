import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.MappingClassProduct
import Canon.Lemmas.FurtherTheory.QuantumTeichmuller.TorusTranslation

/-!
# The operators of the translation of the torus with one puncture

## Main results

* `FareySet.Modular.apply_of_isMappingClassIntertwiner_shift`: every operator of a homeomorphism
  with the lift `z ↦ z + 1` shifts the generators of the Farey triangulation by one index.
-/

noncomputable section

open QuantumTeichmuller

namespace FareySet.Modular

open IdealTriangulation

/-- The operators `u` of a homeomorphism of the torus with the lift `z ↦ z + 1` exist and satisfy
`u x_{i+1} = x_i u`, and none satisfies `u x_i = x_{i+1} u`. -/
theorem apply_of_isMappingClassIntertwiner_shift
    {V : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3) → Type*}
    [∀ T, NormedAddCommGroup (V T)] [∀ T, InnerProductSpace ℂ (V T)] [∀ T, CompleteSpace (V T)]
    {ħ a : ℝ} (hħ : 0 < ħ) {W : ∀ T, (Fin 3 → ℝ) → V T →L[ℂ] V T}
    (hW : ∀ T : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3),
      T.1.IsHeisenbergRepresentation ħ (fun _ => a) (W T))
    {T : NondegenerateTriangulation torusGroup (modelProj torusGroup Cusp (Fin 3))
      (modelCusp torusGroup Cusp (Fin 3)) (Fin 3)} (hT : T.1 = puncturedTorus)
    {φ : ModelSurface torusGroup Cusp (Fin 3) ≃ₜ ModelSurface torusGroup Cusp (Fin 3)}
    (hφ : IsSymmetryOver (modelProj torusGroup Cusp (Fin 3)) (modelCusp torusGroup Cusp (Fin 3)) φ
      (MulAction.toPerm shift)) :
    (∃ u, IsMappingClassIntertwiner hW T φ u) ∧ ∀ u, IsMappingClassIntertwiner hW T φ u →
      (∀ (i : Fin 3) (t : ℝ) x,
        u (W T (t • Pi.single (i + 1) 1) x) = W T (t • Pi.single i 1) (u x)) ∧
      ¬ ∀ (i : Fin 3) (t : ℝ) x,
        u (W T (t • Pi.single i 1) x) = W T (t • Pi.single (i + 1) 1) (u x) := by
  have hin : ∀ (A : ModelTriangulation torusGroup Cusp (Fin 3)) i, A.IsInnerEdge i :=
    fun A i _ _ h => exists_sbtw_of_ne (A.isEdge_of_label_eq_some h).ne
  let Φ : orderNormalizer torusGroup Cusp :=
    ⟨MulAction.toPerm shift, toPerm_mem_orderNormalizer_of_normal torusGroup shift⟩
  have hΦ : T.1 = (Φ • T.1).reindex (Equiv.addRight 1) := by
    rw [hT]
    exact puncturedTorus_eq_reindex_shift
  refine ⟨exists_isMappingClassIntertwiner hħ hW hin T (Φ := Φ) hφ fun _ => rfl, fun u hu => ?_⟩
  have hshift := hu.apply_of_eq_reindex hħ hin (Φ := Φ) hφ hΦ
  refine ⟨hshift, fun hrev => ?_⟩
  -- then the groups of two different generators would be equal
  obtain ⟨U, hU⟩ := hu.exists_linearIsometryEquiv hħ
  have key : ∀ t : ℝ, W T (t • Pi.single 1 1) = W T (t • Pi.single 2 1) := fun t =>
    ContinuousLinearMap.ext fun x => U.injective
      ((hU _).symm.trans (((hshift 0 t x).trans (hrev 2 t x).symm).trans (hU _)))
  have hweyl := (hW T).weylSystem T.2
  have := (hW T).nontrivial
  have h := hweyl.form_eq_zero_of_forall_smul_one (r := Pi.single 1 1 - Pi.single 2 1)
    (fun t => ?_) (Pi.single 0 1)
  · have hσ : ∀ i j, T.1.signedAdjacency i j =
        if i = j + 1 then 2 else if j = i + 1 then -2 else 0 := fun i j => by
      rw [T.2.signedAdjacency_apply, hT, adjacency_puncturedTorus]
    simp [xForm_one_apply, hσ, Fin.sum_univ_three, Pi.single_apply] at h
    exact hħ.ne' h
  · have e := hweyl.map_mul (t • Pi.single 1 1) (-(t • Pi.single 2 1))
    rw [key, hweyl.map_mul, add_neg_cancel, hweyl.map_zero, ← sub_eq_add_neg, ← smul_sub] at e
    exact ⟨_, ((inv_smul_eq_iff₀ (Complex.exp_ne_zero _)).2 e).symm.trans (smul_smul _ _ _)⟩

end FareySet.Modular

end
