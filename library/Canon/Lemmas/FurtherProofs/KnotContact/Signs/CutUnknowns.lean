/-
The linearised equation of a disc with other variations at the punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CutMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.OtherUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SolutionSpace

/-!
# Other variations at the punctures

The unknowns added to the linearised equation of a disc move its punctures and scale the covectors
there.  Motions of the domain that are cut off about given points near the punctures serve as well.

## Main definitions

* `KnotContact.FramedTarget.cutVariation`, `KnotContact.FramedTarget.cutProblem`: these motions, and
  the linearised equation with them.

## Main results

* `KnotContact.DiscProblem.HasIndex.of_image`, `KnotContact.DiscProblem.IsRegular.of_image`:
  problems with other images of the added unknowns.
* `KnotContact.FramedTarget.HasEndSpeeds.cutVariation_sub_mem`: comparison of the unknowns.
* `KnotContact.FramedTarget.hasEnds_cutProblem`: the ends of the equation.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact

open Gluing (bump)

namespace DiscProblem

variable {P : DiscProblem} {φ : Fin P.unknowns → ℂ → Vec}

/-- The index does not depend on the images of the added unknowns. -/
theorem HasIndex.of_image {m : ℤ} (h : P.HasIndex m) (hφ : ∀ j, φ j ∈ discTargets P.puncture) :
    ({ P with image := φ } : DiscProblem).HasIndex m := by
  obtain ⟨h1, -, Φ, T, n, h2, h3⟩ := h
  exact ⟨h1, hφ, Φ, T, n, ⟨h2.1, h2.2, h2.3, h2.4, h2.5, h2.6, h2.7, h2.8, h2.9, h2.10⟩, h3⟩

/-- Regularity does not see changes of the added unknowns by sections. -/
theorem IsRegular.of_image (h : P.IsRegular) {ξ : Fin P.unknowns → ℂ → Vec}
    (hξ : ∀ j, ξ j ∈ P.sections) (hφ : ∀ j, φ j = P.image j + P.operator (ξ j)) :
    ({ P with image := φ } : DiscProblem).IsRegular := fun f hf => by
  obtain ⟨η, hη, v, rfl⟩ := h f hf
  have h1 := dbarOperator_sum (B := P.potential) (s := Finset.univ) (fun j => (hξ j).2.1) v
  refine ⟨η - ∑ j, v j • ξ j, (discSectionSpace P.puncture P.frame P.radial).sub_mem hη
    ((discSectionSpace P.puncture P.frame P.radial).sum_mem fun j _ =>
      (discSectionSpace P.puncture P.frame P.radial).smul_mem _ (hξ j)), v, ?_⟩
  have h2 : dbarOperator P.puncture P.potential (η - ∑ j, v j • ξ j) =
      P.operator η - ∑ j, v j • P.operator (ξ j) :=
    (dbarOperator_sub hη.2.1 h1.1).trans (congrArg (P.operator η - ·) h1.2)
  simp only [operator] at hφ h2 ⊢
  simp only [h2, hφ, smul_add, Finset.sum_add_distrib]
  abel

end DiscProblem

namespace FramedTarget

variable (T : FramedTarget) {k : ℕ} (κ : Option (Fin k) → ℝ) (b : Fin k → ℝ) (ρ : ℝ)
  (x : Fin k → ℝ) (u : ℂ → Phase)

/-- The variations at the punctures as motions of the domain that are cut off about the points
`b i`. -/
def cutVariation (j : Fin (k * 2)) : ℂ → Vec :=
  T.motionField x u fun z => bump (b j.divNat) ρ z •
    if (j.modNat : ℕ) = 0 then (κ (some j.divNat))⁻¹ • (z - x j.divNat) else 1

/-- The linearised equation with these variations. -/
def cutProblem (r : Vec) : DiscProblem :=
  { T.problem x u r with
    image := fun j => dbarOperator x (T.potential u) (T.cutVariation κ b ρ x u j) }

variable {T κ b ρ x u} {r : Vec} {L : Set Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase}

theorem motionField_smul (a : ℝ) (c : ℂ → ℂ) :
    T.motionField x u (fun z => a • c z) = a • T.motionField x u c := by
  ext1 z
  simp only [motionField, field, Pi.smul_apply, map_smul, smul_ite, smul_zero]

/-- Near the points `x j` the cutoffs are constant. -/
theorem eventually_bump_eq_of_lt (hρ : 0 < ρ) (hb : ∀ i j, i ≠ j → 4 * ρ < |b i - b j|)
    (hx : ∀ i, |x i - b i| < ρ) (i j : Fin k) :
    ∀ᶠ z in 𝓝 (x j : ℂ), bump (b i) ρ z = if i = j then 1 else 0 := by
  have hn : Tendsto (fun z : ℂ => ‖z - b i‖) (𝓝 (x j : ℂ)) (𝓝 |x j - b i|) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    exact Continuous.tendsto (by fun_prop) _
  split_ifs with h
  · subst h
    filter_upwards [hn.eventually (eventually_lt_nhds (hx i))] with z hz
    exact Gluing.bump_eq_one hρ hz.le
  · have h1 : 2 * ρ < |x j - b i| := by
      have h2 := abs_sub_le (b i) (x j) (b j)
      rw [abs_sub_comm (b i) (x j)] at h2
      linarith [hb i j h, hx j]
    filter_upwards [hn.eventually (eventually_gt_nhds h1)] with z hz
    exact Gluing.bump_eq_zero hρ hz.le

/-- Up to admitted sections these are the variations at the punctures. -/
theorem HasEndSpeeds.cutVariation_sub_mem (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) (hρ : 0 < ρ)
    (hb : ∀ i j, i ≠ j → 4 * ρ < |b i - b j|) (hx : ∀ i, |x i - b i| < ρ) (j : Fin (k * 2)) :
    T.cutVariation κ b ρ x u j - T.endVariation x u j ∈ (T.problem x u r).sections := by
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hi : (finProdFinEquiv (i, l)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, l))
  have hl : (finProdFinEquiv (i, l)).modNat = l :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, l))
  have h1 := eventually_bump_eq_of_lt hρ hb hx i
  have h2 := Gluing.eventually_bump_eq_zero hρ (b i)
  simp only [cutVariation, hi, hl]
  fin_cases l
  · have h3 := (discSectionSpace x (T.boundaryFrame u) r).smul_mem (κ (some i))⁻¹
      (h.cut_dilation_mem hu hT (Gluing.contDiff_bump hρ) h1 h2)
    rw [smul_sub, inv_smul_smul₀ (h.ne_zero _), ← motionField_smul] at h3
    simp only [smul_comm (κ (some i))⁻¹] at h3
    exact h3
  · exact h.cut_shift_mem hu hT (Gluing.contDiff_bump hρ) h1 h2

/-- The images of the unknowns differ by those of sections. -/
theorem HasEndSpeeds.image_cutProblem (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) (hρ : 0 < ρ)
    (hb : ∀ i j, i ≠ j → 4 * ρ < |b i - b j|) (hx : ∀ i, |x i - b i| < ρ) (j : Fin (k * 2)) :
    (T.cutProblem κ b ρ x u r).image j = (T.problem x u r).image j +
      (T.problem x u r).operator (T.cutVariation κ b ρ x u j - T.endVariation x u j) := by
  have h1 := dbarOperator_add (x := x) (B := T.potential u) (hu.contDiffOn_endVariation hT j)
    (h.cutVariation_sub_mem hu hT hρ hb hx j).2.1
  rw [add_sub_cancel] at h1
  exact h1

section Disc

variable (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex) (hρ : 0 < ρ)

include hu hT hρ

/-- The images of these variations vanish off the half annuli where the cutoffs change. -/
theorem image_cutProblem_eq_zero {j : Fin (k * 2)} {z : ℂ}
    (hz : ‖z - b j.divNat‖ < ρ ∨ 2 * ρ < ‖z - b j.divNat‖) :
    (T.cutProblem κ b ρ x u r).image j z = 0 := by
  by_cases hzx : z ∈ puncturedHalf x
  · have hn : Tendsto (fun w : ℂ => ‖w - b j.divNat‖) (𝓝 z) (𝓝 ‖z - b j.divNat‖) :=
      Continuous.tendsto (by fun_prop) _
    obtain ⟨a, ha⟩ : ∃ a : ℝ, bump (b j.divNat) ρ =ᶠ[𝓝 z] fun _ => a := by
      rcases hz with hz | hz
      · exact ⟨1, (hn.eventually (eventually_lt_nhds hz)).mono fun w hw =>
          Gluing.bump_eq_one hρ hw.le⟩
      · exact ⟨0, (hn.eventually (eventually_gt_nhds hz)).mono fun w hw =>
          Gluing.bump_eq_zero hρ hw.le⟩
    refine (hu.dbarOperator_cut hT hzx ((Gluing.contDiff_bump hρ).differentiable (by simp) z)
      ?_).trans ?_
    · split_ifs <;> fun_prop
    · rw [ha.fderiv_eq]
      simp
  · exact if_neg hzx

variable (hb : ∀ i j, i ≠ j → 4 * ρ < |b i - b j|) (hx : ∀ i, |x i - b i| < ρ)

include hb hx

/-- The images of the unknowns are admitted right-hand sides. -/
theorem image_cutProblem_mem (j : Fin (k * 2)) :
    (T.cutProblem κ b ρ x u r).image j ∈ discTargets x := by
  refine hu.dbarOperator_cut_mem hT (Gluing.contDiff_bump hρ)
    (eventually_bump_eq_of_lt hρ hb hx _) (Gluing.eventually_bump_eq_zero hρ _) ?_
  split_ifs <;> fun_prop

/-- The problem has the ends of the linearised equation. -/
theorem hasEnds_cutProblem {E₀ : EndOperator} {E : Fin k → EndOperator}
    (h : (T.problem x u r).HasEnds E₀ E) : (T.cutProblem κ b ρ x u r).HasEnds E₀ E := by
  refine ⟨h.contDiffOn_frame, h.totallyReal, h.top, h.hasEnd, ?_⟩
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ i, |x i - b i| + η < ρ ∧ η * (|b i| + 2 * ρ) < 1 :=
    eventually_all.2 fun i => by
      have h2 : Tendsto (fun η : ℝ => |x i - b i| + η) (𝓝[>] 0) (𝓝 |x i - b i|) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (add_zero _))
      have h3 : Tendsto (fun η : ℝ => η * (|b i| + 2 * ρ)) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (zero_mul _))
      exact (h2.eventually (eventually_lt_nhds (hx i))).and
        (h3.eventually (eventually_lt_nhds one_pos))
  obtain ⟨η, h1, hη⟩ := (h1.and self_mem_nhdsWithin).exists
  have hη : 0 < η := hη
  refine ⟨η, hη, fun j z hz => image_cutProblem_eq_zero hu hT hρ ?_⟩
  rcases hz with hz | ⟨i, hz⟩
  · have h2 := norm_sub_norm_le z (b j.divNat : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 := lt_of_mul_lt_mul_left ((h1 j.divNat).2.trans_le hz) hη.le
    exact .inr (by linarith)
  · have hz : ‖z - x i‖ ≤ η := hz
    have h2 : ‖z - b i‖ < ρ := by
      have h3 := norm_sub_le_norm_sub_add_norm_sub z (x i) (b i)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h3
      linarith [(h1 i).1]
    by_cases hi : j.divNat = i
    · exact .inl (hi ▸ h2)
    · have h3 := norm_sub_le_norm_sub_add_norm_sub (b j.divNat : ℂ) z (b i)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev] at h3
      exact .inr (by linarith [hb _ _ hi])

end Disc

end FramedTarget

end KnotContact

end
