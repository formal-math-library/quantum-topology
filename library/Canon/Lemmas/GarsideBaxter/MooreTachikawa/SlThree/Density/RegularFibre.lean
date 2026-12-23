/-
The fibres of a regular moment of the trinion of SL₃.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.OrbitBound
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Identities

/-!
# Fibres over a regular value of a moment of the trinion of `SL₃`

At a point of the trinion over a field where some vector `α` is cyclic for the transpose of the
third moment, all coordinates are algebraic over that moment, the slice of the tensor at `α` and
the first moment.  The slice has a known non-zero determinant, hence eight freedoms, and the first
moment has those of its orbit, six: fourteen in all.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Triple.exists_regularFibre_params`: the bound.
-/

open AlgebraicIndependent Matrix

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {L : Type*} [Field L] [Algebra ℂ L] {K : IntermediateField ℂ L}

namespace Density

/-- The product of a matrix and a vector over a subfield. -/
theorem mulVec_mem {F : Matrix (Fin 3) (Fin 3) L} {y : Fin 3 → L} (hF : ∀ i j, F i j ∈ K)
    (hy : ∀ i, y i ∈ K) (i : Fin 3) : (F *ᵥ y) i ∈ K := by
  rw [mulVec, dotProduct]
  exact sum_mem fun j _ ↦ mul_mem (hF i j) (hy j)

/-- The product of two matrices over a subfield. -/
theorem mul_mem_entries {F G : Matrix (Fin 3) (Fin 3) L} (hF : ∀ i j, F i j ∈ K)
    (hG : ∀ i j, G i j ∈ K) (i j : Fin 3) : (F * G) i j ∈ K := by
  rw [mul_apply]
  exact sum_mem fun l _ ↦ mul_mem (hF i l) (hG l j)

/-- The determinant over a subfield. -/
theorem det_mem {F : Matrix (Fin 3) (Fin 3) L} (hF : ∀ i j, F i j ∈ K) : F.det ∈ K := by
  rw [show F.det = ∑ j, F 0 j * F.adjugate j 0 by
    rw [← mul_apply, mul_adjugate, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]]
  exact sum_mem fun j _ ↦ mul_mem (hF 0 j) (adjugate_mem (S := K.toSubalgebra) hF j 0)

/-- A system of three equations over a subfield has its solution there. -/
theorem mem_of_mulVec_mem {F : Matrix (Fin 3) (Fin 3) L} {y : Fin 3 → L}
    (hF : ∀ i j, F i j ∈ K) (hdet : F.det ≠ 0) (hy : ∀ i, (F *ᵥ y) i ∈ K) (i : Fin 3) :
    y i ∈ K := by
  have h := congrFun (mulVec_mulVec y F.adjugate F) i
  rw [adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul] at h
  rw [show y i = (F.adjugate *ᵥ F *ᵥ y) i / F.det by rw [h, mul_div_cancel_left₀ _ hdet]]
  exact div_mem (mulVec_mem (adjugate_mem (S := K.toSubalgebra) hF) hy i) (det_mem hF)

end Density

open Density

namespace Triple

variable {x : Triple L} {α : Fin 3 → L} {k : Fin 3}

/-- The coordinates lie in the subfield spanned by the third moment, the first moment and the
slice of the tensor at a cyclic vector. -/
theorem mem_of_regularSlice (hx : x.Relations) (hα : ∀ i, α i ∈ K)
    (h : (cyclicFrame (x.moment 2)ᵀ α).det ≠ 0) (h₂ : ∀ i j, x.moment 2 i j ∈ K)
    (h₀ : ∀ i j, x.moment 0 i j ∈ K) (hM : ∀ i j, slice x.tensor α i j ∈ K) :
    (∀ l i j, x.moment l i j ∈ K) ∧ (∀ i j l, x.tensor i j l ∈ K) ∧
      ∀ i j l, x.cotensor i j l ∈ K := by
  set N := (x.moment 2)ᵀ
  have hN : ∀ i j, N i j ∈ K := fun i j ↦ h₂ j i
  set α₁ := N *ᵥ α
  set α₂ := N *ᵥ α₁
  have hα₁ : ∀ i, α₁ i ∈ K := mulVec_mem hN hα
  have hα₂ : ∀ i, α₂ i ∈ K := mulVec_mem hN hα₁
  have hF : ∀ i j, (cyclicFrame N α)ᵀ i j ∈ K := fun i j ↦ by
    fin_cases i <;> simp [cyclicFrame, -mulVec_mulVec] <;>
      first | exact hα j | exact hα₁ j | exact hα₂ j
  have hM₁ : ∀ i j, slice x.tensor α₁ i j ∈ K := fun i j ↦ by
    rw [← hx.moment_mul_slice α]
    exact mul_mem_entries h₀ hM i j
  have hM₂ : ∀ i j, slice x.tensor α₂ i j ∈ K := fun i j ↦ by
    rw [← hx.moment_mul_slice α₁]
    exact mul_mem_entries h₀ hM₁ i j
  have hdet : (cyclicFrame N α).det = α₂ ⬝ᵥ (α ⨯₃ α₁) := by
    simp [cyclicFrame, det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three, α₂, α₁]
    ring
  have hM0 : (slice x.tensor α).det ≠ 0 := by
    rw [hx.det_slice α, neg_ne_zero, ← hdet]
    exact h
  have h₁ : ∀ i j, x.moment 1 i j ∈ K := by
    intro i j
    refine mem_of_mulVec_mem (y := fun l ↦ x.moment 1 i l) hM hM0 (fun m ↦ ?_) j
    have e : (slice x.tensor α * (x.moment 1)ᵀ) m i ∈ K := by
      rw [hx.slice_mul_moment]
      exact hM₁ m i
    rw [mul_apply] at e
    simpa [mulVec, dotProduct] using e
  set w := α ⨯₃ α₁
  have hw : ∀ i, w i ∈ K := fun i ↦ by
    fin_cases i <;> simp [w, cross_apply] <;>
      exact sub_mem (mul_mem (hα _) (hα₁ _)) (mul_mem (hα _) (hα₁ _))
  set w₁ := x.moment 2 *ᵥ w
  have hw₁ : ∀ i, w₁ i ∈ K := mulVec_mem h₂ hw
  have hP₀ : ∀ i j, slice x.cotensor w i j ∈ K := fun i j ↦ by
    rw [← hx.adjugate_slice α]
    exact adjugate_mem (S := K.toSubalgebra) hM j i
  have hP₁ : ∀ i j, slice x.cotensor w₁ i j ∈ K := fun i j ↦ by
    rw [← hx.moment_mul_coslice w]
    exact mul_mem_entries (fun a b ↦ h₀ b a) hP₀ i j
  have hP₂ : ∀ i j, slice x.cotensor (x.moment 2 *ᵥ w₁) i j ∈ K := fun i j ↦ by
    rw [← hx.moment_mul_coslice w₁]
    exact mul_mem_entries (fun a b ↦ h₀ b a) hP₁ i j
  have hG : (cyclicFrame (x.moment 2) w).det ≠ 0 := by
    have hpair : ∀ a b : Fin 3 → L, N *ᵥ a ⬝ᵥ b = a ⬝ᵥ x.moment 2 *ᵥ b := fun a b ↦ by
      simp only [N, mulVec_transpose, ← dotProduct_mulVec]
    have e₀ : α ⬝ᵥ w = 0 := dot_self_cross _ _
    have e₁ : α₁ ⬝ᵥ w = 0 := dot_cross_self _ _
    have hprod : (cyclicFrame N α)ᵀ * cyclicFrame (x.moment 2) w =
        !![0, 0, α₂ ⬝ᵥ w; 0, α₂ ⬝ᵥ w, N *ᵥ α₂ ⬝ᵥ w;
          α₂ ⬝ᵥ w, N *ᵥ α₂ ⬝ᵥ w, N *ᵥ N *ᵥ α₂ ⬝ᵥ w] := by
      ext i j
      rw [mul_apply]
      change (cyclicFrame N α)ᵀ i ⬝ᵥ (cyclicFrame (x.moment 2) w)ᵀ j = _
      fin_cases i <;> fin_cases j
      exacts [e₀, (hpair α w).symm.trans e₁, (hpair α w₁).symm.trans (hpair α₁ w).symm, e₁,
        (hpair α₁ w).symm, (hpair α₁ w₁).symm.trans (hpair α₂ w).symm, rfl, (hpair α₂ w).symm,
        (hpair α₂ w₁).symm.trans (hpair (N *ᵥ α₂) w).symm]
    intro hz
    have := congrArg det hprod
    rw [det_mul, hz, mul_zero, ← hdet, det_fin_three] at this
    simp at this
    exact h this
  refine ⟨fun l ↦ by fin_cases l <;> assumption, fun i j l ↦ ?_, fun i j l ↦ ?_⟩
  · refine mem_of_mulVec_mem (y := fun a ↦ x.tensor i j a) hF (by rwa [det_transpose])
      (fun m ↦ ?_) l
    rw [mulVec, dotProduct_comm]
    fin_cases m <;> simp [cyclicFrame, -mulVec_mulVec]
    exacts [hM i j, hM₁ i j, hM₂ i j]
  · refine mem_of_mulVec_mem (F := (cyclicFrame (x.moment 2) w)ᵀ) (y := fun a ↦ x.cotensor i j a)
      (fun a b ↦ ?_) (by rwa [det_transpose]) (fun m ↦ ?_) l
    · fin_cases a <;> simp [cyclicFrame, -mulVec_mulVec] <;>
        first | exact hw b | exact hw₁ b | exact mulVec_mem h₂ hw₁ b
    · rw [mulVec, dotProduct_comm]
      fin_cases m <;> simp [cyclicFrame, -mulVec_mulVec]
      exacts [hP₀ i j, hP₁ i j, hP₂ i j]

/-- **Fibres over a regular value**: at a cyclic vector with scalar entries all coordinates are
algebraic over the third moment and eight elements more than the first moment needs. -/
theorem exists_regularFibre_params (hx : x.Relations) {α : Fin 3 → ℂ}
    (h : (cyclicFrame (x.moment 2)ᵀ (algebraMap ℂ L ∘ α)).det ≠ 0) {s : Set L}
    (hs : ∀ i j, x.moment 0 i j ∈
      algebraicSpan ℂ (Set.range (fun p : Fin 3 × Fin 3 ↦ x.moment 2 p.1 p.2) ∪ s)) :
    ∃ t : Set L, t.encard ≤ s.encard + 8 ∧
      let K := algebraicSpan ℂ (Set.range (fun p : Fin 3 × Fin 3 ↦ x.moment 2 p.1 p.2) ∪ t)
      (∀ l i j, x.moment l i j ∈ K) ∧ (∀ i j l, x.tensor i j l ∈ K) ∧
        ∀ i j l, x.cotensor i j l ∈ K := by
  classical
  set M := slice x.tensor (algebraMap ℂ L ∘ α)
  have hdet : (slice x.tensor (algebraMap ℂ L ∘ α)).det ≠ 0 := by
    rw [hx.det_slice, neg_ne_zero]
    convert! h using 1
    simp [cyclicFrame, det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  obtain ⟨a, b, hab⟩ : ∃ a b, M.adjugate b a ≠ 0 := by
    by_contra! hc
    have : M.det = ∑ j, M 0 j * M.adjugate j 0 := by
      rw [← mul_apply, mul_adjugate, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    exact hdet (by rw [this]; simp [hc])
  let e : Finset L := (Finset.univ.erase (a, b)).image fun p ↦ M p.1 p.2
  refine ⟨s ∪ e, (Set.encard_union_le _ _).trans (add_le_add le_rfl ?_), ?_⟩
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans (by simp)
  intro K
  have hmono : algebraicSpan ℂ (Set.range (fun p : Fin 3 × Fin 3 ↦ x.moment 2 p.1 p.2) ∪ s) ≤ K :=
    algebraicSpan_mono (Set.union_subset_union_right _ Set.subset_union_left)
  have h₂ : ∀ i j, x.moment 2 i j ∈ K := fun i j ↦ subset_algebraicSpan _ (Or.inl ⟨(i, j), rfl⟩)
  have hα : ∀ i, (algebraMap ℂ L ∘ α) i ∈ K := fun i ↦ K.algebraMap_mem _
  have hMne : ∀ p : Fin 3 × Fin 3, p ≠ (a, b) → M p.1 p.2 ∈ K := fun p hp ↦
    subset_algebraicSpan _ (Or.inr (Or.inr
      (Finset.mem_coe.2 (Finset.mem_image.2 ⟨p, by simp [hp], rfl⟩))))
  have hdetK : M.det ∈ K := by
    rw [hx.det_slice]
    refine neg_mem (sum_mem fun i _ ↦ mul_mem (mulVec_mem (fun u v ↦ h₂ v u)
      (mulVec_mem (fun u v ↦ h₂ v u) hα) i) ?_)
    have h' := mulVec_mem (F := (x.moment 2)ᵀ) (fun u v ↦ h₂ v u) hα
    fin_cases i <;> simp [cross_apply] <;>
      exact sub_mem (mul_mem (hα _) (h' _)) (mul_mem (hα _) (h' _))
  have hMab : M a b ∈ K := by
    have e₁ : M.det = ∑ j, M a j * M.adjugate j a := by
      rw [← mul_apply, mul_adjugate, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at e₁
    have hadj : ∀ j, M.adjugate j a ∈ K := fun j ↦ by
      rw [adjugate_apply]
      have hu : ∀ u v, M.updateRow a (Pi.single j 1) u v ∈ K := fun u v ↦ by
        rw [updateRow_apply]
        split_ifs with hu
        · rw [Pi.single_apply]; split_ifs <;> [exact one_mem K; exact zero_mem K]
        · exact hMne (u, v) fun he ↦ hu (congrArg Prod.fst he)
      exact det_mem hu
    refine mem_algebraicSpan_of_mul_eq (hadj b) hab
      (sub_mem hdetK (sum_mem (t := Finset.univ.erase b)
        (f := fun j ↦ M a j * M.adjugate j a) fun j hj ↦ mul_mem (hMne (a, j) ?_) (hadj j))) ?_
    · exact fun he ↦ (Finset.mem_erase.1 hj).1 (congrArg Prod.snd he)
    · rw [e₁]; ring
  refine mem_of_regularSlice hx hα h h₂ (fun i j ↦ hmono (hs i j)) fun i j ↦ ?_
  rcases eq_or_ne (i, j) (a, b) with he | he
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hMab
  · exact hMne (i, j) he

end Triple

end GarsideBaxter.MooreTachikawa.SlThree
