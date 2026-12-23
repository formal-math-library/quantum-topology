/-
Every drawn diagram gives a complex.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainPartInternal
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexCommute
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree

/-!
# The complex of a diagram

Two steps at one crossing compose to zero.  Two steps at different crossings can be taken in
either order with the same composite and opposite signs.  So the differential squares to zero,
and it keeps the degrees.

* `GlFoam.DrawnDiagram.differential_comp`: the differential squares to zero.
* `GlFoam.DrawnDiagram.differential_eq_zero`: it is zero unless the degree grows by one.
* `GlFoam.DrawnDiagram.isComplex`: every drawn diagram gives a complex.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable (D : DrawnDiagram) {c d : Fin D.numCrossings} {r r₁ r' : D.State}

/-- A step at a crossing changes the signs at the later crossings and keeps the others. -/
theorem stepSign_step (h : D.IsStepAt c r r₁) (d : Fin D.numCrossings) :
    D.stepSign d r₁ = if c < d then -D.stepSign d r else D.stepSign d r := by
  classical
  by_cases hcd : c < d
  · have e : (∑ x ∈ Finset.univ.filter (· < d), ((r₁ x : ℕ) : ℤ)) =
        (∑ x ∈ Finset.univ.filter (· < d), ((r x : ℕ) : ℤ)) + (((r₁ c : ℕ) : ℤ) - (r c : ℕ)) := by
      rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
      exact Finset.sum_eq_single c (fun x _ hx => by rw [h.1 x hx, sub_self])
        fun hn => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ c, hcd⟩) hn
    have hu : (((r₁ c : ℕ) : ℤ) - (r c : ℕ)).negOnePow = -1 := by
      have hstep := h.2
      split_ifs at hstep with hp <;> rw [hstep] <;> push_cast <;> simp
    rw [if_pos hcd]
    unfold stepSign
    rw [e, Int.negOnePow_add, hu]
    simp
  · rw [if_neg hcd]
    unfold stepSign
    rw [Finset.sum_congr rfl fun x hx => by
      rw [h.1 x fun e => hcd (e ▸ (Finset.mem_filter.1 hx).2)]]

/-- The choice between two steps at different crossings taken in the other order. -/
theorem isStepAt_exchange (hcd : c ≠ d) (h : D.IsStepAt c r r₁) (h' : D.IsStepAt d r₁ r') :
    D.IsStepAt d r (Function.update r d (r' d)) ∧ D.IsStepAt c (Function.update r d (r' d)) r' ∧
      Function.update r c (r' c) = r₁ := by
  refine ⟨⟨fun x hx => Function.update_of_ne hx _ _, ?_⟩, ⟨fun x hx => ?_, ?_⟩, ?_⟩
  · rw [Function.update_self, ← h.1 d hcd.symm]
    exact h'.2
  · rcases eq_or_ne x d with rfl | hxd
    · rw [Function.update_self]
    · rw [Function.update_of_ne hxd, h'.1 x hxd, h.1 x hx]
  · rw [Function.update_of_ne hcd, h'.1 c hcd]
    exact h.2
  · funext x
    rcases eq_or_ne x c with rfl | hxc
    · rw [Function.update_self, h'.1 x hcd]
    · rw [Function.update_of_ne hxc, h.1 x hxc]

variable (N : ℕ) (k : Type) [CommRing k]

open Classical in
/-- The composite of two steps with their signs, on a class. -/
noncomputable def signedSteps (r r' : D.State) (x : StateSpace N k (D.resolution r))
    (a : D.State × Fin D.numCrossings × Fin D.numCrossings) :
    StateSpace N k (D.resolution r') :=
  if h : D.IsStepAt a.2.1 r a.1 then
    if h' : D.IsStepAt a.2.2 a.1 r' then
      (D.stepSign a.2.2 a.1 * D.stepSign a.2.1 r) •
        StateSpace.foamMap N k (D.stepFoam h') (StateSpace.foamMap N k (D.stepFoam h) x)
    else 0
  else 0

/-- The composites over all intermediate choices cancel. -/
theorem sum_signedSteps (r r' : D.State) (x : StateSpace N k (D.resolution r)) :
    ∑ a, D.signedSteps N k r r' x a = 0 := by
  classical
  let S := Finset.univ.filter fun a : D.State × Fin D.numCrossings × Fin D.numCrossings =>
    a.2.1 ≠ a.2.2 ∧ D.IsStepAt a.2.1 r a.1 ∧ D.IsStepAt a.2.2 a.1 r'
  rw [← Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_]
  · refine Finset.sum_involution
      (fun a _ => (Function.update r a.2.2 (r' a.2.2), a.2.2, a.2.1)) (fun a ha => ?_)
      (fun a ha _ e => (Finset.mem_filter.1 ha).2.1
        (congrArg (fun b => b.2.1) e).symm) (fun a ha => ?_) fun a ha => ?_
    · obtain ⟨r₁, c, d⟩ := a
      obtain ⟨-, hcd, h, h'⟩ := Finset.mem_filter.1 ha
      obtain ⟨h₂, h₂', -⟩ := D.isStepAt_exchange hcd h h'
      dsimp only at hcd h h' h₂ h₂' ⊢
      have hsign : D.stepSign d r₁ * D.stepSign c r =
          -(D.stepSign c (Function.update r d (r' d)) * D.stepSign d r) := by
        rw [D.stepSign_step h d, D.stepSign_step h₂ c]
        rcases hcd.lt_or_gt with hl | hl
        · rw [if_pos hl, if_neg hl.not_gt]; ring
        · rw [if_neg hl.not_gt, if_pos hl]; ring
      have hmap := LinearMap.congr_fun (foamMap_stepFoam_comm N k hcd h h' h₂ h₂') x
      simp only [LinearMap.comp_apply] at hmap
      simp only [signedSteps, dif_pos h, dif_pos h', dif_pos h₂, dif_pos h₂', hmap, hsign,
        neg_smul, neg_add_cancel]
    · obtain ⟨r₁, c, d⟩ := a
      obtain ⟨-, hcd, h, h'⟩ := Finset.mem_filter.1 ha
      obtain ⟨h₂, h₂', -⟩ := D.isStepAt_exchange hcd h h'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hcd.symm, h₂, h₂'⟩
    · obtain ⟨r₁, c, d⟩ := a
      obtain ⟨-, hcd, h, h'⟩ := Finset.mem_filter.1 ha
      obtain ⟨-, -, e⟩ := D.isStepAt_exchange hcd h h'
      exact Prod.ext e rfl
  · obtain ⟨r₁, c, d⟩ := a
    unfold signedSteps
    split_ifs with h h'
    · obtain rfl : c = d :=
        by_contra fun e => ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, e, h, h'⟩)
      have h0 := LinearMap.congr_fun (D.foamMap_stepFoam_comp (N := N) k h h') x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
      rw [h0, smul_zero]
    · rfl
    · rfl

/-- A step raises the homological degree by one. -/
theorem stateDegree_step (h : D.IsStepAt c r r') :
    D.stateDegree r' = D.stateDegree r + 1 := by
  classical
  have key : (∑ x, D.crossingSign x * ((r' x : ℕ) : ℤ)) - ∑ x, D.crossingSign x * ((r x : ℕ) : ℤ) =
      D.crossingSign c * (((r' c : ℕ) : ℤ) - (r c : ℕ)) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.sum_eq_single c (fun x _ hx => by rw [h.1 x hx, sub_self]) (by simp)).trans ?_
    ring
  have hc := h.2
  simp only [stateDegree] at key ⊢
  unfold crossingSign at key ⊢
  split_ifs at hc key with hp <;> rw [hc] at key <;> push_cast at key <;> linarith

/-- **The differential squares to zero.** -/
theorem differential_comp (i : ℤ) :
    (D.differential N k (i + 1) (i + 1 + 1)).comp (D.differential N k i (i + 1)) = 0 := by
  classical
  refine LinearMap.ext fun x => funext fun r'' => ?_
  simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply, Pi.zero_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r _ => ?_
  have key : ∀ r₁, D.transition N k r₁ r''.1 (D.transition N k r.1 r₁ (x r)) =
      ∑ p : Fin D.numCrossings × Fin D.numCrossings,
        D.signedSteps N k r.1 r''.1 (x r) (r₁, p) := fun r₁ => by
    simp only [transition, LinearMap.coe_sum, Finset.sum_apply, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    unfold signedSteps
    dsimp only
    split_ifs <;> simp [map_zsmul, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl fun r₁ _ => key r₁.1]
  refine Eq.trans ?_ (D.sum_signedSteps N k r.1 r''.1 (x r))
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_of_injective _ Subtype.val_injective _ _ (fun r₁ hr₁ => ?_) fun _ => rfl
  refine Finset.sum_eq_zero fun p _ => ?_
  unfold signedSteps
  split_ifs with h h'
  · refine absurd ⟨⟨r₁, ?_⟩, rfl⟩ hr₁
    rw [D.stateDegree_step h, r.2]
  · rfl
  · rfl

/-- The differential is zero unless the degree grows by one. -/
theorem differential_eq_zero {i i' : ℤ} (h : i' ≠ i + 1) : D.differential N k i i' = 0 := by
  classical
  refine LinearMap.ext fun x => funext fun r' => ?_
  simp only [differential, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [transition, Finset.sum_eq_zero, LinearMap.zero_apply]
  intro c _
  rw [dif_neg]
  intro hs
  exact h (by rw [← r'.2, ← r.2, D.stateDegree_step hs])

/-- **Every drawn diagram gives a complex.** -/
theorem isComplex : IsGradedComplex (D.differential N k) (D.chainPart N k) :=
  ⟨D.differential_comp N k, fun i j => D.map_chainPart_le k N i j, D.isInternal_chainPart N k,
    fun _ _ h => D.differential_eq_zero N k h⟩

end DrawnDiagram

end GlFoam
