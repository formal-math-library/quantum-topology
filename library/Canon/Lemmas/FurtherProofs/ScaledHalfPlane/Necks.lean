/-
Patching operators on marked half planes at long necks.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NeckCuts
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Partition

/-!
# Patching at necks

An operator on a marked half plane that is near given ones at small scales about some points, and
near another one away from them, is invertible if these are and the necks between them are long.

## Main results

* `ScaledHalfPlane.BorderedOperator.exists_isInvertible_of_necks`
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane.BorderedOperator

/-- Families indexed by one more element. -/
private def sigmaOption {ι V₀ : Type*} {V : ι → Type*} {V' : Option ι → Type*} (e₀ : V' none ≃ V₀)
    (e : ∀ i, V' (some i) ≃ V i) : (Σ k, V' k) ≃ V₀ ⊕ Σ i, V i where
  toFun
    | ⟨none, j⟩ => .inl (e₀ j)
    | ⟨some i, j⟩ => .inr ⟨i, e i j⟩
  invFun
    | .inl j => ⟨none, e₀.symm j⟩
    | .inr ⟨i, j⟩ => ⟨some i, (e i).symm j⟩
  left_inv := by rintro ⟨_ | i, j⟩ <;> simp
  right_inv := by rintro (j | ⟨i, j⟩) <;> simp

/-- **Patching at necks.**  An operator that is near `P₀` away from the points `x i` and near `P i`
about `x i`, and has the added unknowns and equations of all of these, is invertible if they are.
The bound of the inverse does not depend on the radii `ρ i` of the necks. -/
theorem exists_isInvertible_of_necks {ι U₀ Q₀ : Type*} {U Q : ι → Type*} [Fintype ι] [Fintype U₀]
    [Fintype Q₀] [∀ i, Fintype (U i)] [∀ i, Fintype (Q i)] (d N : ℕ) (C κ M : ℝ) :
    ∃ Λ η M' : ℝ, 0 < η ∧ ∀ (P₀ : BorderedOperator d U₀ Q₀)
      (P : ∀ i, BorderedOperator d (U i) (Q i))
      (R : BorderedOperator d (U₀ ⊕ Σ i, U i) (Q₀ ⊕ Σ i, Q i)) (x ρ : ι → ℝ),
      P₀.IsAdmissible N C → (∀ i, (P i).IsAdmissible N C) → R.IsAdmissible N C →
      P₀.IsInvertible M → (∀ i, (P i).IsInvertible M) →
      (∀ i, (x i : ℂ) ∈ P₀.marks ∧ 0 < ρ i) →
      (∀ i j, i ≠ j → Real.exp Λ * (ρ i + ρ j) ≤ |x i - x j|) →
      P₀.IsNear R {z | ∀ i, Real.exp (-Λ) * ρ i < ‖z - x i‖} κ η →
      (∀ i, (P i).IsNear R {z | ‖z - x i‖ < Real.exp Λ * ρ i} κ η) →
      (∀ i j, ∀ z ∈ upperHalf, ‖z - x i‖ < Real.exp Λ * ρ i → P₀.vector j z = 0) →
      (∀ i j, ∀ z ∈ upperHalf, Real.exp (-Λ) * ρ i < ‖z - x i‖ → (P i).vector j z = 0) →
      (∀ i j, ∀ z ∈ (P₀.form j).support, Real.exp Λ * ρ i ≤ ‖z - x i‖) →
      (∀ i j, ∀ z ∈ ((P i).form j).support, ‖z - x i‖ ≤ Real.exp (-Λ) * ρ i) →
      (∀ j, eLpNorm (fun z => scale R.marks z •
          (R.vector j z - j.elim (P₀.vector · z) fun k => (P k.1).vector k.2 z)) 4
        (area R.marks R.weight) ≤ ENNReal.ofReal η) →
      (R.form = Sum.elim P₀.form fun k => (P k.1).form k.2) →
      R.IsInvertible M' := by
  let n : Option ι → ℕ := fun k => k.elim (Fintype.card U₀) fun i => Fintype.card (U i)
  let m : Option ι → ℕ := fun k => k.elim (Fintype.card Q₀) fun i => Fintype.card (Q i)
  obtain ⟨ε, M', hε, h⟩ :=
    exists_isInvertible_of_partition (fun k => Fin (n k)) (fun k => Fin (m k)) d N C κ M
  obtain ⟨κ', hκ', hκκ'⟩ : ∃ κ', 1 ≤ κ' ∧ κ ≤ κ' := ⟨max 1 κ, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨Λ, hΛ, hcut⟩ := exists_neckCuts ι (δ := ε / κ' ^ 2) (by positivity)
  refine ⟨Λ, ε, M', hε, fun P₀ P R x ρ hP₀ hP hR hM₀ hM hx hxx hN₀ hN hv₀ hv hf₀ hf hRv hRf => ?_⟩
  obtain ⟨β, β', hβ, hβ', hββ', hsum⟩ := hcut x ρ (fun i => (hx i).2) hxx
  let u₀ : Fin (n none) ≃ U₀ := (Fintype.equivFin U₀).symm
  let u (i) : Fin (n (some i)) ≃ U i := (Fintype.equivFin (U i)).symm
  let q₀ : Fin (m none) ≃ Q₀ := (Fintype.equivFin Q₀).symm
  let q (i) : Fin (m (some i)) ≃ Q i := (Fintype.equivFin (Q i)).symm
  let P' : ∀ k, BorderedOperator d (Fin (n k)) (Fin (m k))
    | none => P₀.reindex u₀ q₀
    | some i => (P i).reindex (u i) (q i)
  let R' : BorderedOperator d (Σ k, Fin (n k)) (Σ k, Fin (m k)) :=
    R.reindex (sigmaOption u₀ u) (sigmaOption q₀ q)
  have hP' (k) : (P' k).IsAdmissible N C := by
    cases k
    exacts [hP₀.reindex _ _, (hP _).reindex _ _]
  have hR' : R'.IsAdmissible N C := hR.reindex _ _
  have hN' (k) : (P' k).IsNear R' (neckSet Λ x ρ k) κ ε := by
    cases k
    exacts [hN₀, hN _]
  have hcomp (k) := (isNear_iff.1 (hN' k)).1.mono (hP' k) hR' hκκ'
  have hfar {i l : ι} (hil : l ≠ i) {z : ℂ} (hz : z ∈ neckSet Λ x ρ (some l)) :
      Real.exp (-Λ) * ρ i < ‖z - x i‖ :=
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) (hx i).2).trans_le
      (le_norm_sub_of_necks hxx hil (le_of_lt hz))
  -- the scales in the necks
  have hscale (k) {z : ℂ} (hz : z ∈ upperHalf) (hzR : z ∉ R.marks) (hzP : z ∉ (P' k).marks) (i)
      (hk : z ∈ neckSet Λ x ρ k) (h0 : z ∈ neckSet Λ x ρ none) :
      scale R.marks z / κ' ^ 2 ≤ ‖z - x i‖ ∧ scale (P' k).marks z / κ' ^ 2 ≤ ‖z - x i‖ := by
    have hz₀ : z ∉ P₀.marks := fun h' => hzR
      ((hcomp none).mem_marks hR.isMarking (isOpen_neckSet none) ⟨h0, hz⟩ h')
    have h₁ : scale P₀.marks z ≤ ‖z - x i‖ := scale_le (hx i).1 fun h' => hz₀ (h' ▸ (hx i).1)
    have h₂ : scale R.marks z ≤ κ' * scale P₀.marks z :=
      (hcomp none z ⟨⟨h0, hz⟩, by simpa using! ⟨hz₀, hzR⟩⟩).2.1
    have h₃ : scale (P' k).marks z ≤ κ' * scale R.marks z :=
      (hcomp k z ⟨⟨hk, hz⟩, by simpa using! ⟨hzP, hzR⟩⟩).1
    have h₄ : scale R.marks z ≤ κ' * ‖z - x i‖ := h₂.trans (by gcongr)
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    refine ⟨h₄.trans ?_,
      (h₃.trans (mul_le_mul_of_nonneg_left h₄ (by positivity))).trans_eq (by ring)⟩
    rw [mul_comm]
    gcongr
    exact le_self_pow₀ hκ' two_ne_zero
  have hslope {k} {s : ℝ} {b : ℂ → ℝ} (hb : IsNeckCut Λ x ρ k (ε / κ' ^ 2) b) {z : ℂ} (hs : 0 ≤ s)
      (h' : ∀ i, z ∈ neckSet Λ x ρ k → z ∈ neckSet Λ x ρ none → s / κ' ^ 2 ≤ ‖z - x i‖) :
      s * ‖fderiv ℝ b z‖ ≤ ε := by
    have h₁ := hb.slope z (s / κ' ^ 2) (by positivity) fun i h₁ h₂ _ => h' i h₁ h₂
    rwa [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)] at h₁
  have hz' {k} {z : ℂ} (hz : z ∉ R.marks ∪ (P' k).marks) : z ∉ R.marks ∧ z ∉ (P' k).marks := by
    simpa [not_or] using hz
  have key : R'.IsInvertible M' := h P' R' (neckSet Λ x ρ) β β' hP' hR'
    (fun k => by cases k; exacts [hM₀.reindex _ _, (hM _).reindex _ _]) isOpen_neckSet hN'
    (fun k => ⟨(hβ k).contDiff, (hβ k).mem_Icc, (hβ k).tsupport_subset, fun z hz => ?_⟩)
    (fun k => ⟨(hβ' k).contDiff, (hβ' k).mem_Icc, (hβ' k).tsupport_subset, fun z hz => ?_⟩)
    hββ' (fun z _ => hsum z) (fun k l hkl j z hz => ?_) (fun k l hkl j z hz hl => ?_)
    (fun k j => ?_) (fun k j => ?_)
  · have := key.reindex (sigmaOption u₀ u).symm (sigmaOption q₀ q).symm
    simpa [R', reindex, Function.comp_assoc] using this
  · exact hslope (hβ k) (scale_pos hR.isMarking.1 (hz' hz.2).1).le fun i h₁ h₂ =>
      (hscale k hz.1 (hz' hz.2).1 (hz' hz.2).2 i h₁ h₂).1
  · rw [Finset.union_comm] at hz
    exact hslope (hβ' k) (scale_pos (hP' k).isMarking.1 (hz' hz.2).2).le fun i h₁ h₂ =>
      (hscale k hz.1 (hz' hz.2).1 (hz' hz.2).2 i h₁ h₂).2
  · rcases k with _ | i <;> rcases l with _ | l
    · exact (hkl rfl).elim
    · exact hv₀ l _ z hz.2 hz.1
    · exact hv i _ z hz.2 (hz.1 i)
    · exact hv i _ z hz.2 (hfar (fun h => hkl (congrArg some h)) hz.1)
  · rcases k with _ | i <;> rcases l with _ | l
    · exact (hkl rfl).elim
    · exact (hf₀ l _ z hz).not_gt hl
    · exact (hf i _ z hz).not_gt (hl i)
    · exact (hf i _ z hz).not_gt (hfar (fun h => hkl (congrArg some h)) hl)
  · cases k
    exacts [hRv (.inl _), hRv (.inr ⟨_, _⟩)]
  · cases k
    exacts [congrFun hRf (.inl _), congrFun hRf (.inr ⟨_, _⟩)]

end ScaledHalfPlane.BorderedOperator

end
