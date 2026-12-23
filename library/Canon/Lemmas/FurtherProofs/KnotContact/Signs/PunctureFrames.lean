/-
The linear problem of a disc does not depend on the boundary frames at the punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndProblem

/-!
# Boundary frames at the punctures

The boundary condition of a linear problem is read off the punctures only, and the operators that
are glued in at small scales replace it at the punctures.  So neither the regularity of a problem
nor its sign depends on the frames there.

## Main results

* `KnotContact.FramedTarget.isRegular_congr_boundary`,
  `KnotContact.FramedTarget.hasSign_congr_boundary`: two frames of the boundary spaces that agree
  along the boundary of a map.
-/

open Filter Function Set Topology

noncomputable section

namespace KnotContact

/-- The admitted sections do not depend on the frames at the punctures. -/
theorem discSections_congr {k : ℕ} {x : Fin k → ℝ} {F F' : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
    (h : ∀ s, (∀ i, s ≠ x i) → F s = F' s) (r : Vec) :
    discSections x F r = discSections x F' r := by
  ext ξ
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ =>
    forall₂_congr fun s hs => ?_
  rw [h s hs]

namespace DiscProblem

variable {P : DiscProblem} {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec}
  (h : ∀ s, (∀ i, s ≠ P.puncture i) → F s = P.frame s)
include h

/-- The frames with operators glued in at a small scale do not depend on those at the punctures. -/
theorem eventually_cappedFrame_eq (hx : Injective P.puncture) (top : EndOperator)
    (C : Fin P.arity → EndOperator) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ({ P with frame := F } : DiscProblem).cappedFrame top C ε = P.cappedFrame top C ε := by
  have h0 : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, (∀ j, j ≠ i → 2 - |P.puncture i - P.puncture j| / ε ≤ 0) ∧
      2 * |P.puncture i| * ε - 1 ≤ 0 := by
    refine eventually_all.2 fun i => (eventually_all.2 fun j => ?_).and ?_
    · by_cases hj : j = i
      · exact Eventually.of_forall fun ε h => absurd hj h
      · have h2 : 0 < |P.puncture i - P.puncture j| :=
          abs_pos.2 (sub_ne_zero.2 fun h => hj (hx h).symm)
        filter_upwards [(h0.const_mul_atTop h2).eventually_ge_atTop 2] with ε hε _
        rw [div_eq_mul_inv]
        linarith
    · have h2 : Tendsto (fun ε : ℝ => 2 * |P.puncture i| * ε - 1) (𝓝[>] 0) (𝓝 (-1)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact (h2.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  filter_upwards [h1] with ε hε
  funext s
  by_cases hs : ∀ i, s ≠ P.puncture i
  · simp only [cappedFrame, h s hs]
  · push Not at hs
    obtain ⟨i, rfl⟩ := hs
    have key (G : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) :
        ({ P with frame := G } : DiscProblem).cappedFrame top C ε (P.puncture i) =
          (C i).frame (insertedCoord (P.puncture i) ε (P.puncture i)).re := by
      have h2 (A : (Fin 3 → ℝ) →L[ℝ] Vec) : (0 : ℝ) • A = 0 := zero_smul ℝ A
      simp only [cappedFrame]
      rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [Real.smoothTransition.zero_of_nonpos ((hε i).1 j hj), h2]) (by simp), sub_self,
        abs_zero, zero_div, sub_zero, Real.smoothTransition.one_of_one_le one_le_two,
        Real.smoothTransition.zero_of_nonpos (hε i).2, h2, one_smul, add_zero, add_sub_cancel]
    exact (key F).trans (key P.frame).symm

/-- **The sign does not depend on the frames at the punctures.** -/
theorem hasSign_congr (hx : Injective P.puncture) (top : EndOperator)
    (C : Fin P.arity → EndOperator) {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (σ : ℤˣ) :
    ({ P with frame := F } : DiscProblem).HasSign top C Q σ ↔ P.HasSign top C Q σ := by
  have key (P : DiscProblem) (C : Fin P.arity → EndOperator) : P.HasSign top C Q σ ↔
      ∀ᶠ ε : ℝ in 𝓝[>] 0, (P.capped top C Q ε).HasSign top P.radial σ :=
    (P.hasSign_iff top C Q σ).trans mem_nhdsGT_iff_exists_Ioo_subset.symm
  rw [key, key]
  refine eventually_congr ((eventually_cappedFrame_eq h hx top C).mono fun ε hε => ?_)
  rw [capped, hε]
  rfl

end DiscProblem

namespace FramedTarget

variable {T : FramedTarget} {B : Phase → (Fin 3 → ℝ) →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ}
  {u : ℂ → Phase} (h : ∀ s : ℝ, (∀ i, s ≠ x i) → B (u s) = T.boundary (u s)) (r : Vec)
include h

/-- The admitted sections depend on the frames along the boundary of the map only. -/
theorem sections_congr : (({ T with boundary := B } : FramedTarget).problem x u r).sections =
    (T.problem x u r).sections :=
  discSections_congr (fun s hs => congrArg (T.frame (u s)).inverse.comp (h s hs)) r

/-- So does regularity. -/
theorem isRegular_congr_boundary :
    (({ T with boundary := B } : FramedTarget).problem x u r).IsRegular ↔
      (T.problem x u r).IsRegular := by
  unfold DiscProblem.IsRegular
  rw [sections_congr h]
  rfl

/-- **So does the sign.** -/
theorem hasSign_congr_boundary (hx : Injective x) {n : ℕ} (v : Fin n → ℂ → Vec) (top : EndOperator)
    (E : Fin k → EndOperator) (σ : ℤˣ) :
    ({ T with boundary := B } : FramedTarget).HasSign x u r v top E σ ↔
      T.HasSign x u r v top E σ := by
  have key (Q : Fin n → (ℂ → Vec) → ℝ) :
      ({ T with boundary := B } : FramedTarget).IsPositiveFraming x u r v Q ↔
        T.IsPositiveFraming x u r v Q := by
    unfold IsPositiveFraming DiscProblem.IsFramedBy
    rw [sections_congr h]
    rfl
  refine and_congr (exists_congr key) (forall_congr' fun Q => imp_congr (key Q) ?_)
  exact DiscProblem.hasSign_congr (P := T.problem x u r)
    (fun s hs => congrArg (T.frame (u s)).inverse.comp (h s hs)) hx top E Q σ

end FramedTarget

end KnotContact

end
