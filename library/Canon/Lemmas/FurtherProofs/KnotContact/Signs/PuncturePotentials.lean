/-
The linear problem of a disc does not depend on its term of order zero at the punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.PlaneDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.ExpDecay
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Solutions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndProblem
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Star

/-!
# Terms of order zero at the punctures

The operator of a linear problem is read off the punctures only, and the operators that are glued in
at small scales replace it at the punctures.  So neither the index nor the ends nor the sign of a
problem depend on the term of order zero there.

## Main results

* `KnotContact.DiscProblem.HasIndex.congr_potential`,
  `KnotContact.DiscProblem.HasEnds.congr_potential`: the index and the ends.
* `KnotContact.DiscProblem.isFramedBy_congr_potential`,
  `KnotContact.DiscProblem.hasSign_congr_potential`: framings and the sign.
* `KnotContact.FramedTarget.problem_congr`, `KnotContact.FramedTarget.hasSign_congr_problem`: maps
  to framed targets whose linearised equations agree off the punctures.
-/

open Filter Function Set Topology

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {B : ℂ → Vec →L[ℝ] Vec}
  (h : ∀ z : ℂ, (∀ i, z ≠ P.puncture i) → B z = P.potential z)
include h

theorem operator_congr_potential :
    ({ P with potential := B } : DiscProblem).operator = P.operator := by
  funext ξ z
  simp only [operator, dbarOperator]
  split_ifs with hz
  · rw [h z hz.2]
  · rfl

/-- The index does not depend on the term of order zero at the punctures. -/
theorem HasIndex.congr_potential {m : ℤ} (hP : P.HasIndex m) :
    ({ P with potential := B } : DiscProblem).HasIndex m := by
  obtain ⟨⟨hr, η, hη, hη', hη''⟩, hi, Φ, T, n, hΦ, hs, hm⟩ := hP
  have key {z : ℂ} (hz : z ∈ puncturedHalf P.puncture) :
      gaugePotential Φ B z = gaugePotential Φ P.potential z := by
    rw [gaugePotential, gaugePotential, h z hz.2]
  refine ⟨⟨hr, η, hη, ?_, hη''⟩, hi, Φ, T, n, ⟨hΦ.injective_puncture,
    hΦ.contDiffOn_potential.congr fun z hz => h z hz.2, hΦ.contDiffOn, hΦ.bijective,
    hΦ.range_frame, hΦ.contDiffOn_term, hΦ.limit, hΦ.limit_top, fun i => ?_, ?_⟩, hs, hm⟩
  · rw [operator_congr_potential h]
    exact hη'
  · obtain ⟨R, hR⟩ := exists_mem_puncturedHalf P.puncture (P.puncture i) (σ := -1) (by simp)
    exact (hΦ.term i).congr (R := R) fun w hw hw' => by rw [← key (hR w hw hw'.le)]
  · obtain ⟨R, hR⟩ := exists_mem_puncturedHalf P.puncture 0 (σ := 1) one_ne_zero
    simp only [Complex.ofReal_zero, zero_add] at hR
    exact hΦ.term_top.congr (R := R) fun w hw hw' => by rw [← key (hR w hw hw'.le)]

/-- An end does not depend on the term of order zero at the punctures. -/
theorem HasEnd.congr_potential {x σ : ℝ} (hσ : σ ≠ 0) {C : EndOperator} (hP : P.HasEnd x σ C) :
    ({ P with potential := B } : DiscProblem).HasEnd x σ C := by
  obtain ⟨R, hC, h1, h2, h3⟩ := hP
  obtain ⟨R', hR'⟩ := exists_mem_puncturedHalf P.puncture x hσ
  exact ⟨R, hC, h1, h2, h3.congr (R := R') fun w hw hw' => by rw [← h _ (hR' w hw hw'.le).2]⟩

/-- The ends do not depend on the term of order zero at the punctures. -/
theorem HasEnds.congr_potential {top : EndOperator} {C : Fin P.arity → EndOperator}
    (hP : P.HasEnds top C) : ({ P with potential := B } : DiscProblem).HasEnds top C :=
  ⟨hP.contDiffOn_frame, hP.totallyReal, hP.top.congr_potential h one_ne_zero,
    fun i => (hP.hasEnd i).congr_potential h (by simp), hP.image_eq_zero⟩

theorem isFramedBy_congr_potential {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ} :
    ({ P with potential := B } : DiscProblem).IsFramedBy Q ↔ P.IsFramedBy Q := by
  unfold IsFramedBy
  rw [operator_congr_potential h]
  rfl

/-- The terms with operators glued in at a small scale do not depend on those at the punctures. -/
theorem eventually_cappedPotential_eq (hx : Injective P.puncture) (top : EndOperator)
    (C : Fin P.arity → EndOperator) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ({ P with potential := B } : DiscProblem).cappedPotential top C ε =
        P.cappedPotential top C ε := by
  have h0 : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i,
      (∀ j, j ≠ i → 2 - ‖(P.puncture i : ℂ) - P.puncture j‖ / ε ≤ 0) ∧
        2 * ‖(P.puncture i : ℂ)‖ * ε - 1 ≤ 0 := by
    refine eventually_all.2 fun i => (eventually_all.2 fun j => ?_).and ?_
    · by_cases hj : j = i
      · exact Eventually.of_forall fun ε h => absurd hj h
      · have h2 : 0 < ‖(P.puncture i : ℂ) - P.puncture j‖ :=
          norm_pos_iff.2 (sub_ne_zero.2 fun h => hj (hx (Complex.ofReal_injective h)).symm)
        filter_upwards [(h0.const_mul_atTop h2).eventually_ge_atTop 2] with ε hε _
        rw [div_eq_mul_inv]
        linarith
    · have h2 : Tendsto (fun ε : ℝ => 2 * ‖(P.puncture i : ℂ)‖ * ε - 1) (𝓝[>] 0) (𝓝 (-1)) :=
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
      exact (h2.eventually_lt_const (by norm_num)).mono fun _ h => h.le
  filter_upwards [h1] with ε hε
  funext z
  by_cases hz : ∀ i, z ≠ P.puncture i
  · simp only [cappedPotential, h z hz]
  · push Not at hz
    obtain ⟨i, rfl⟩ := hz
    have key (G : ℂ → Vec →L[ℝ] Vec) :
        ({ P with potential := G } : DiscProblem).cappedPotential top C ε (P.puncture i) =
          insertedPotential (P.puncture i) ε (C i).potential (P.puncture i) := by
      have h2 (A : Vec →L[ℝ] Vec) : (0 : ℝ) • A = 0 := zero_smul ℝ A
      simp only [cappedPotential]
      rw [Finset.sum_eq_single i (fun j _ hj => by
          rw [Real.smoothTransition.zero_of_nonpos ((hε i).1 j hj), h2]) (by simp), sub_self,
        norm_zero, zero_div, sub_zero, Real.smoothTransition.one_of_one_le one_le_two,
        Real.smoothTransition.zero_of_nonpos (hε i).2, h2, one_smul, add_zero, add_sub_cancel]
    exact (key B).trans (key P.potential).symm

/-- **The sign does not depend on the term of order zero at the punctures.** -/
theorem hasSign_congr_potential (hx : Injective P.puncture) (top : EndOperator)
    (C : Fin P.arity → EndOperator) {n : ℕ} (Q : Fin n → (ℂ → Vec) → ℝ) (σ : ℤˣ) :
    ({ P with potential := B } : DiscProblem).HasSign top C Q σ ↔ P.HasSign top C Q σ := by
  have key (P : DiscProblem) (C : Fin P.arity → EndOperator) : P.HasSign top C Q σ ↔
      ∀ᶠ ε : ℝ in 𝓝[>] 0, (P.capped top C Q ε).HasSign top P.radial σ :=
    (P.hasSign_iff top C Q σ).trans mem_nhdsGT_iff_exists_Ioo_subset.symm
  rw [key, key]
  refine eventually_congr ((eventually_cappedPotential_eq h hx top C).mono fun ε hε => ?_)
  rw [capped, hε]
  rfl

end KnotContact.DiscProblem

namespace KnotContact.FramedTarget

variable {F F' : FramedTarget} {k : ℕ} {x : Fin k → ℝ} {u v : ℂ → Phase} {r : Vec}
  (hb : F'.boundaryFrame v = F.boundaryFrame u)
  (hB : ∀ z : ℂ, (∀ i, z ≠ x i) → F'.potential v z = F.potential u z)
  (he : F'.endVariation x v = F.endVariation x u)
include hb hB he

/-- Linearised equations that agree off the punctures. -/
theorem problem_congr : F'.problem x v r =
    { F.problem x u r with potential := F'.potential v } := by
  have h1 : dbarOperator x (F'.potential v) = dbarOperator x (F.potential u) :=
    DiscProblem.operator_congr_potential (P := F.problem x u r) hB
  rw [problem, problem, h1, hb, he]

theorem isRegular_congr_problem (h : (F.problem x u r).IsRegular) :
    (F'.problem x v r).IsRegular := by
  rw [problem_congr hb hB he]
  intro f hf
  obtain ⟨ξ, hξ, c, hc⟩ := h f hf
  exact ⟨ξ, hξ, c, (congrArg (· + _) (congrFun (DiscProblem.operator_congr_potential
    (P := F.problem x u r) hB) ξ)).trans hc⟩

theorem hasIndex_congr_problem {m : ℤ} (h : (F.problem x u r).HasIndex m) :
    (F'.problem x v r).HasIndex m :=
  problem_congr hb hB he ▸ h.congr_potential hB

theorem hasEnds_congr_problem {top : EndOperator} {E : Fin k → EndOperator}
    (h : (F.problem x u r).HasEnds top E) : (F'.problem x v r).HasEnds top E := by
  have h1 : dbarOperator x (F'.potential v) = dbarOperator x (F.potential u) :=
    DiscProblem.operator_congr_potential (P := F.problem x u r) hB
  unfold problem
  rw [h1, hb, he]
  exact h.congr_potential hB

theorem isSolution_congr_problem {V : ℂ → Vec} (h : F.IsSolution x u r V) :
    F'.IsSolution x v r V := by
  have h1 : dbarOperator x (F'.potential v) = dbarOperator x (F.potential u) :=
    DiscProblem.operator_congr_potential (P := F.problem x u r) hB
  obtain ⟨h2, c, hc⟩ := h
  refine ⟨h1 ▸ h2, c, ?_⟩
  rw [problem_congr hb hB he, he]
  exact hc

theorem isPositiveFraming_congr_problem {n : ℕ} {V : Fin n → ℂ → Vec}
    {Q : Fin n → (ℂ → Vec) → ℝ} :
    F'.IsPositiveFraming x v r V Q ↔ F.IsPositiveFraming x u r V Q := by
  rw [IsPositiveFraming, IsPositiveFraming, he, problem_congr hb hB he]
  exact and_congr_right fun _ => and_congr_left fun _ => DiscProblem.isFramedBy_congr_potential hB

theorem hasSign_congr_problem (hx : Injective x) {n : ℕ} {V : Fin n → ℂ → Vec} {top : EndOperator}
    {E : Fin k → EndOperator} {σ : ℤˣ} (h : F.HasSign x u r V top E σ) :
    F'.HasSign x v r V top E σ := by
  have h1 : dbarOperator x (F'.potential v) = dbarOperator x (F.potential u) :=
    DiscProblem.operator_congr_potential (P := F.problem x u r) hB
  refine ⟨h.1.imp fun Q => (isPositiveFraming_congr_problem hb hB he).2, fun Q hQ => ?_⟩
  have h2 := (DiscProblem.hasSign_congr_potential (P := F.problem x u r) hB hx top E Q σ).2
    (h.2 Q ((isPositiveFraming_congr_problem hb hB he).1 hQ))
  unfold problem
  rw [h1, hb, he]
  exact h2

end KnotContact.FramedTarget

end
