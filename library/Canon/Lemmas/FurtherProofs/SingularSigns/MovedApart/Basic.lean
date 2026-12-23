/-
Positive factors of the further unknowns and equations do not change the sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.InverseFunction
import Canon.Lemmas.FurtherProofs.SingularSigns.Extension

/-!
# Positive factors of the further unknowns and equations do not change the sign

## Main results

* `FurtherProofs.InstantonKnot.exists_scaled`: Positive factors of the further unknowns and
  equations do not change the sign.
* `FurtherProofs.InstantonKnot.single_castAdd`: the unit vectors of the first one of two groups of
  unknowns.
* `FurtherProofs.InstantonKnot.single_natAdd`: the unit vectors of the second group.
* `FurtherProofs.InstantonKnot.IsExhausting.exists_vectors`: Glued operators with other vectors,
  which tend to the glued ones.
-/

open Set Filter Topology SingularInstanton
open FloerAnalysis.Orientation (bordered bordered_apply)
open FurtherProofs.InstantonKnot FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {p q : ℕ}

/-- The diagonal map with positive entries. -/
private theorem exists_diag {k : ℕ} {a : Fin k → ℝ} (ha : ∀ j, 0 < a j) :
    ∃ A : (Fin k → ℝ) →L[ℝ] Fin k → ℝ, A.IsInvertible ∧ 0 < LinearMap.det A.toLinearMap ∧
      ∀ v, A v = a * v := by
  have h : 0 < LinearMap.det (Matrix.toLin' (Matrix.diagonal a)) := by
    rw [LinearMap.det_toLin', Matrix.det_diagonal]
    exact Finset.prod_pos fun j _ => ha j
  refine ⟨LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal a)),
    ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ h.ne'⟩, h, fun v => ?_⟩
  ext j
  simp [Matrix.mulVec_diagonal]

/-- Positive factors of the further unknowns and equations do not change the sign. -/
theorem exists_scaled {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)} (hS : S.IsInvertible)
    {a : Fin p → ℝ} (ha : ∀ j, 0 < a j) {b : Fin q → ℝ} (hb : ∀ k, 0 < b k) :
    ∃ S' : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ), S'.IsInvertible ∧ sign S S' = 1 ∧
      ∀ x y, S' (x, y) = ((S (x, a * y)).1, b * (S (x, a * y)).2) := by
  obtain ⟨A, hA, hA0, hAa⟩ := exists_diag ha
  obtain ⟨B, hB, hB0, hBb⟩ := exists_diag hb
  refine ⟨(ContinuousLinearMap.id ℝ F).prodMap B ∘L S ∘L (ContinuousLinearMap.id ℝ E).prodMap A,
    ((isInvertible_id F).prodMap hB).comp (hS.comp ((isInvertible_id E).prodMap hA)), ?_,
    fun x y => ?_⟩
  · rw [sign_comp_id_prodMap hS hA hB, sign_pos hA0, sign_pos hB0]
    rfl
  · rw [← hAa, ← hBb]
    rfl

/-- The unit vectors of the first one of two groups of unknowns. -/
theorem single_castAdd {m n : ℕ} (j : Fin m) :
    Pi.single (Fin.castAdd n j) 1 = append m n (Pi.single j 1, 0) := by
  funext k
  refine k.addCases (fun k => ?_) fun k => ?_
  · simp [append_apply, Pi.single_apply]
  · simpa [append_apply, Pi.single_apply, Fin.ext_iff] using by omega

/-- The unit vectors of the second group. -/
theorem single_natAdd {m n : ℕ} (j : Fin n) :
    Pi.single (Fin.natAdd m j) 1 = append m n (0, Pi.single j 1) := by
  funext k
  refine k.addCases (fun k => ?_) fun k => ?_
  · simpa [append_apply, Pi.single_apply, Fin.ext_iff] using by omega
  · simp [append_apply, Pi.single_apply]

section Vectors

variable {ι : Type*} {l : Filter ι} {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] {P : ι → Pieces E F E' F'} {m n : ℕ}

/-- **Glued operators with other vectors**, which tend to the glued ones: in the end they have the
same sign. -/
theorem IsExhausting.exists_vectors [CompleteSpace E] [CompleteSpace F] [CompleteSpace E']
    (hP : IsExhausting l P) {L : ι → E →L[ℝ] F}
    {S : E' × (Fin m → ℝ) →L[ℝ] F' × (Fin n → ℝ)} (hL : IsSplitting l P L (corner S))
    (hS : S.IsInvertible) {v : ι → Fin m → F}
    (hv : ∀ j, Tendsto (fun i => v i j - (P i).glueF (S (0, Pi.single j 1)).1) l (𝓝 0)) :
    ∃ T : ι → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ),
      (∀ i x p, T i (x, p) = (L i x + ∑ j, p j • v i j, (S ((P i).cut x, p)).2)) ∧
      IsSplitting l (fun i => (P i).extend (Fin m → ℝ) (Fin n → ℝ)) T S ∧
      ∀ᶠ i in l, (T i).IsInvertible ∧ ((P i).glued (L i) S).IsInvertible ∧
        sign ((P i).glued (L i) S) (T i) = 1 := by
  have hG := hP.isSplitting_glued hL (S := S)
    ⟨mem_approximable_of_finiteDimensional _ (.inl inferInstance),
      mem_approximable_of_finiteDimensional _ (.inr inferInstance)⟩
  let w : ι → Fin m → F := fun i j => v i j - (P i).glueF (S (0, Pi.single j 1)).1
  let V : ι → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) := fun i => bordered 0 (w i) 0 0
  have hV : ∀ i x, V i x = (∑ j, x.2 j • w i j, 0) := fun i x => by
    simp only [V, bordered_apply]
    refine Prod.ext (by simp) ?_
    ext k
    simp
  let T : ι → E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ) := fun i => (P i).glued (L i) S + V i
  have hT : IsSplitting l (fun i => (P i).extend (Fin m → ℝ) (Fin n → ℝ)) T S := by
    refine hG.of_sub hP.extend fun ε hε => ?_
    have h1 := tendsto_finsetSum Finset.univ fun j _ => (hv j).norm
    simp only [norm_zero, Finset.sum_const_zero] at h1
    filter_upwards [(tendsto_order.1 h1).2 ε hε] with i hi x
    rw [show T i x - (P i).glued (L i) S x = V i x from add_sub_cancel_left _ _, hV]
    have h2 : ‖∑ j, x.2 j • w i j‖ ≤ ∑ j, ‖w i j‖ * ‖x‖ := norm_sum_le_of_le _ fun j _ => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x.2 j).trans (norm_snd_le x))
        (norm_nonneg _)
    rw [← Finset.sum_mul] at h2
    refine max_le (h2.trans (mul_le_mul_of_nonneg_right hi.le (norm_nonneg x))) ?_
    rw [norm_zero]
    positivity
  refine ⟨T, fun i x p => ?_, hT, ?_⟩
  · have h1 : (P i).glueF (S (0, p)).1 = ∑ j, p j • (P i).glueF (S (0, Pi.single j 1)).1 := by
      have h2 := ((P i).glueF ∘L .fst ℝ F' (Fin n → ℝ) ∘L S ∘L .inr ℝ E' (Fin m → ℝ)).toLinearMap
        |>.pi_apply_eq_sum_univ p
      simpa [← Pi.single_apply, Pi.single_comm] using h2
    refine (congrArg ((P i).glued (L i) S (x, p) + ·) (hV i (x, p))).trans
      (Prod.ext ?_ (add_zero _))
    change L i x + (P i).glueF (S (0, p)).1 + ∑ j, p j • w i j = _
    rw [h1, add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (L i x + ·) (Finset.sum_congr rfl fun j _ => ?_)
    rw [← smul_add, add_sub_cancel]
  · have h1 : ∀ i, T i - (P i).glued (L i) S ∈ approximable _ _ := fun i => by
      rw [show T i - (P i).glued (L i) S = V i from add_sub_cancel_left _ _]
      have h2 : V i = (V i ∘L .inr ℝ E (Fin m → ℝ)) ∘L .snd ℝ E (Fin m → ℝ) :=
        ContinuousLinearMap.ext fun x => by simp [hV]
      rw [h2]
      exact mem_approximable_comp (mem_approximable_of_finiteDimensional _ (.inl inferInstance)) _
    filter_upwards [hP.extend.eventually_isInvertible hG hS,
      hP.extend.eventually_isInvertible hT hS, hP.extend.eventually_relSign_eq hG hT hS hS
        (by rw [sub_self]; exact zero_mem _) (.of_forall h1)] with i h2 h3 h4
    exact ⟨h3, h2, (sign_eq_relSign h2 h3 (h1 i)).trans (h4.trans (relSign_self S))⟩

end Vectors

end FurtherProofs.InstantonKnot
