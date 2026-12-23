/-
The motions of glued pieces, and the unknowns of their linearised equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.FramedGlue.Scales
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MotionFamilies
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SmoothSections

/-!
# Unknowns of glued pieces

A glued piece has the motions of all pieces, at their scales.  In its linearised equation they are
the unknowns of the pieces: the motions of a piece live where the glued map is a copy of this piece.

## Main results

* `KnotContact.Gluing.IsNest.isMotion_glue`: the motions.
* `KnotContact.Gluing.IsGluedMap.vector_inl`, `KnotContact.Gluing.IsGluedMap.vector_inr`: the
  unknowns.
-/

open Set Topology

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target relDist)
open ScaledHalfPlane (mul_sub_div_add)

namespace Motion

variable {ι U : Type*} [Fintype ι] {U' : ι → Type*} {m : Motion U} {m' : ∀ i, Motion (U' i)}
  {x r s : ι → ℝ}

theorem glue_part_apply (z : ℂ) (q : U ⊕ (Σ i, U' i) → ℝ) :
    (m.glue m' x r s).part z q = (m.part z fun j => q (.inl j)) +
      ∑ i, (m' i).part ((z - x i) / r i) fun j => s i * q (.inr ⟨i, j⟩) := by
  rw [Motion.glue, add_apply, sum_apply]
  rfl

theorem norm_glue_part_le [Fintype U] [∀ i, Fintype (U' i)] {C : ℝ} (h : ∀ z, ‖m.part z‖ ≤ C)
    (h' : ∀ i z, ‖(m' i).part z‖ ≤ C) (hs : ∀ i, |s i| ≤ 1) (z : ℂ) :
    ‖(m.glue m' x r s).part z‖ ≤ C + Fintype.card ι * C := by
  have hC := (norm_nonneg _).trans (h 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  have h₁ : ‖fun j => q (.inl j)‖ ≤ ‖q‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm q _
  have h₂ (i : ι) : ‖fun j => s i * q (.inr ⟨i, j⟩)‖ ≤ ‖q‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
      rw [norm_mul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hs i)).trans (norm_le_pi_norm q _)
  rw [glue_part_apply, add_mul, mul_assoc, ← nsmul_eq_mul]
  refine norm_add_le_of_le (ContinuousLinearMap.le_of_opNorm_le_of_le _ (h z) h₁)
    ((norm_sum_le_of_le Finset.univ fun i _ =>
      ContinuousLinearMap.le_of_opNorm_le_of_le _ (h' i _) (h₂ i)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ]

variable [DecidableEq U] [DecidableEq ι] [∀ i, DecidableEq (U' i)]

theorem glue_part_inl (z : ℂ) (j : U) :
    (m.glue m' x r s).part z (Pi.single (.inl j) 1) = m.part z (Pi.single j 1) := by
  have h₁ : (fun j' => (Pi.single (.inl j) 1 : U ⊕ (Σ i, U' i) → ℝ) (.inl j')) = Pi.single j 1 := by
    ext j'
    simp [Pi.single_apply]
  have h₂ (i : ι) :
      (fun j' => s i * (Pi.single (.inl j) 1 : U ⊕ (Σ i, U' i) → ℝ) (.inr ⟨i, j'⟩)) = 0 := by
    ext j'
    simp
  rw [glue_part_apply, h₁, Finset.sum_eq_zero fun i _ => by rw [h₂, map_zero], add_zero]

theorem glue_part_inr (z : ℂ) (i : ι) (j : U' i) :
    (m.glue m' x r s).part z (Pi.single (.inr ⟨i, j⟩) 1) =
      s i • (m' i).part ((z - x i) / r i) (Pi.single j 1) := by
  have h₁ : (fun j' => (Pi.single (.inr ⟨i, j⟩) 1 : U ⊕ (Σ i, U' i) → ℝ) (.inl j')) = 0 := by
    ext j'
    simp
  have h₂ (k : ι) (hk : k ≠ i) :
      (fun j' => s k * (Pi.single (.inr ⟨i, j⟩) 1 : U ⊕ (Σ i, U' i) → ℝ) (.inr ⟨k, j'⟩)) = 0 := by
    ext j'
    rw [Pi.single_eq_of_ne fun h => hk (congrArg Sigma.fst (Sum.inr_injective h)), mul_zero]
    rfl
  have h₃ : (fun j' => s i * (Pi.single (.inr ⟨i, j⟩) 1 : U ⊕ (Σ i, U' i) → ℝ) (.inr ⟨i, j'⟩)) =
      s i • Pi.single j 1 := by
    ext j'
    simp [Pi.single_apply]
  rw [glue_part_apply, h₁, map_zero, zero_add, Finset.sum_eq_single i
    (fun k _ hk => by rw [h₂ k hk, map_zero]) (by simp), h₃, map_smul]

end Motion

variable {ι U Q : Type*} [Fintype ι] {U' Q' : ι → Type*} {P₀ : Piece U Q}
  {P : ∀ i, Piece (U' i) (Q' i)} {x lam c : ι → ℝ} {r C Λ η δ : ℝ} {T : Target} {u : ℂ → Phase}
  {z : ℂ}

namespace Piece

theorem mem_punctures {a : ℝ} : a ∈ P₀.punctures ↔ (a : ℂ) ∈ P₀.marks := by
  simp only [punctures, Finset.mem_image, Finset.mem_filter]
  refine ⟨?_, fun h => ⟨a, ⟨h, Complex.ofReal_im a⟩, Complex.ofReal_re a⟩⟩
  rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
  rwa [show (b.re : ℂ) = b from Complex.ext rfl hb'.symm]

theorem punctures_glue [DecidableEq ι] (hl : ∀ i, 0 < lam i) : (P₀.glue P x lam δ T u).punctures =
    (P₀.punctures \ Finset.univ.image x) ∪
      Finset.univ.biUnion fun i => (P i).punctures.image fun a => x i + lam i * a := by
  ext a
  simp only [mem_punctures, mem_marks_glue, Finset.mem_union, Finset.mem_sdiff, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_biUnion, not_exists]
  refine or_congr (and_congr_right fun _ => forall_congr' fun i => ?_) (exists_congr fun i => ?_)
  · rw [ne_eq, Complex.ofReal_inj, eq_comm]
  · refine ⟨?_, ?_⟩
    · rintro ⟨b, hb, h⟩
      have h₁ : b.im = 0 := by simpa [(hl i).ne'] using congrArg Complex.im h
      have h₂ : lam i * b.re + x i = a := by simpa using congrArg Complex.re h
      refine ⟨b.re, ?_, by rw [add_comm, h₂]⟩
      rwa [show (b.re : ℂ) = b from Complex.ext rfl h₁.symm]
    · rintro ⟨b, hb, rfl⟩
      exact ⟨b, hb, by push_cast; ring⟩

end Piece

/-- The motions of a glued piece are motions. -/
theorem IsNest.isMotion_glue [DecidableEq ι] (h : IsNest P₀ P x r C) (hr : 0 < r)
    (h₀ : P₀.motion.IsMotion P₀.punctures) (h' : ∀ i, (P i).motion.IsMotion (P i).punctures)
    (hl : ∀ i, 0 < lam i ∧ 2 * (C * lam i) ≤ r) :
    (P₀.glue P x lam δ T u).motion.IsMotion (P₀.glue P x lam δ T u).punctures := by
  rw [Piece.punctures_glue fun i => (hl i).1]
  have hn (a b : ℝ) : ‖(a - b : ℂ)‖ = |a - b| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine h₀.glue_of_lt h' h.injective (fun i => Piece.mem_punctures.2 (h.mem i)) hr
    (fun i z hz => h.part_eq_zero i z hz.le) (fun i a ha hai => ?_) (fun i q hq => ?_)
    h.map_eq h.part_eq_zero_top (fun i a ha => ?_) _ fun i => ⟨(hl i).1, by linarith [(hl i).2]⟩
  · have h₁ := h.apart i a (Piece.mem_punctures.1 ha) fun h₁ => hai (Complex.ofReal_injective h₁)
    rw [hn] at h₁
    linarith
  · obtain ⟨b, c, hc, h₁⟩ := h.affine i q hq
    exact ⟨b, c, hc, fun z hz hzx => h₁ z hz hzx.le⟩
  · simpa using h.norm_le_marks i a (Piece.mem_punctures.1 ha)

variable {L : Set Phase} {N : Phase → Phase} {w w' : ℂ → ℝ} [DecidableEq ι] [DecidableEq U]
  [∀ i, DecidableEq (U' i)]

namespace Piece

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (U' i)]

theorem operator_vector (j : U) : (P₀.operator N w).vector j z =
    (Complex.I * (P₀.motion.part z (Pi.single j 1)).1 - (P₀.motion.part z (Pi.single j 1)).2) •
      (complexFrame P₀.target.acs (P₀.map z)).inverse
        (fderivWithin ℝ P₀.map upperHalf z Complex.I) :=
  rfl

theorem vector_eq_zero (h : P₀.motion.part z = 0) (j : U) : (P₀.operator N w).vector j z = 0 := by
  simp [operator_vector, h]

end Piece

/-- The unknowns of the first piece. -/
theorem IsGluedMap.vector_inl (h : IsNest P₀ P x r C)
    (h' : IsGluedMap L P₀ P x lam c r C Λ η δ T u) (hr : 0 ≤ r)
    (hl : ∀ i, Real.exp (-Λ) * √(lam i) ≤ r)
    (hz : z ∈ upperHalf \ (P₀.glue P x lam δ T u).marks) (j : U) :
    ((P₀.glue P x lam δ T u).operator N w).vector (.inl j) z = (P₀.operator N w').vector j z := by
  rw [Piece.operator_vector, Piece.operator_vector,
    show (P₀.glue P x lam δ T u).motion.part z (Pi.single (.inl j) 1) = _ from
      Motion.glue_part_inl z j]
  change _ • (complexFrame T.acs (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I) = _
  by_cases h₁ : ∃ i, ‖z - x i‖ ≤ r
  · obtain ⟨i, hi⟩ := h₁
    simp [h.part_eq_zero i z hi]
  · push Not at h₁
    have h₂ : u =ᶠ[𝓝 z] P₀.map := by
      have : ∀ᶠ y : ℂ in 𝓝 z, ∀ i, r < ‖y - x i‖ := Filter.eventually_all.2 fun i =>
        (by fun_prop : Continuous fun y : ℂ => ‖y - x i‖).continuousAt.eventually_const_lt (h₁ i)
      filter_upwards [this] with y hy using h'.eq_outer y fun i => (hy i).le
    have h₃ : z ∉ P₀.marks := fun h₃ => hz.2 (Piece.mem_marks_glue.2 (.inl ⟨h₃, fun i h₄ => by
      have := h₁ i
      rw [h₄, sub_self, norm_zero] at this
      exact this.not_ge hr⟩))
    have h₄ : P₀.target.acs (P₀.map z) = T.acs (P₀.map z) :=
      h'.agree_outer z ⟨⟨hz.1, h₃⟩, fun i => (hl i).trans_lt (h₁ i)⟩ _ (by simp [relDist])
    rw [h₂.self_of_nhds, h₂.fderivWithin_eq_of_nhds]
    simp only [complexFrame, h₄]

/-- The unknowns of the other pieces. -/
theorem IsGluedMap.vector_inr (h : IsNest P₀ P x r C)
    (h' : IsGluedMap L P₀ P x lam c r C Λ η δ T u) {i : ι} (hl : 0 < lam i) (hc : 0 < c i)
    (hΛ : √(lam i) * C ≤ Real.exp Λ) (hz : z ∈ upperHalf \ (P₀.glue P x lam δ T u).marks)
    (j : U' i) : ((P₀.glue P x lam δ T u).operator N w).vector (.inr ⟨i, j⟩) z =
      (((P i).operator N w').placed (x i) (lam i) (lam i ^ δ)).vector j z := by
  set ζ : ℂ := (z - x i) / lam i with hζ
  have h₀ : (((P i).operator N w').placed (x i) (lam i) (lam i ^ δ)).vector j z =
    (lam i ^ δ * (lam i)⁻¹) • ((P i).operator N w').vector j ζ := rfl
  rw [h₀, Piece.operator_vector, Piece.operator_vector,
    show (P₀.glue P x lam δ T u).motion.part z (Pi.single (.inr ⟨i, j⟩) 1) = _ from
      Motion.glue_part_inr z i j, ← hζ]
  change _ • (complexFrame T.acs (u z)).inverse (fderivWithin ℝ u upperHalf z Complex.I) = _
  have hzζ : (x i + lam i * ζ : ℂ) = z := by
    rw [add_comm]
    exact mul_sub_div_add hl (x i) z
  obtain h₁ | h₁ := le_or_gt C ‖ζ‖
  · simp [h.part_eq_zero_top i ζ h₁]
  · have h₂ : (P i).map =ᶠ[𝓝 ζ] fun y => scaleFibre (c i)⁻¹ (u (x i + lam i * y)) := by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h₁] with y hy
      rw [h'.eq_inner i y hy.le, Compactness.scaleFibre_inv_scaleFibre hc.ne']
    have hm : ζ ∉ (P i).marks := fun h₃ => hz.2 (Piece.mem_marks_glue.2 (.inr ⟨i,
      Finset.mem_image.2 ⟨ζ, h₃, mul_sub_div_add hl (x i) z⟩⟩))
    have hζu : ζ ∈ upperHalf := ScaledHalfPlane.mapsTo_affine hl (x i) hz.1
    have h₃ := fderivWithin_scaleFibre_comp_affine hl (inv_pos.2 hc) (x := x i) (u := u) hζu
      ((ScaledHalfPlane.contDiffWithinAt_of_sdiff h'.contDiffOn
        (hzζ ▸ hz)).differentiableWithinAt (by simp))
    have h₄ : (P i).target.acs ((P i).map ζ) = (T.scale (c i)).acs ((P i).map ζ) := by
      refine h'.agree_inner i ζ ⟨⟨hζu, hm⟩, ?_⟩ _ (by simp [relDist])
      exact (mul_lt_mul_of_pos_left h₁ (Real.sqrt_pos.2 hl)).trans_le hΛ
    have h₅ (Y : Phase) : (complexFrame (P i).target.acs ((P i).map ζ)).inverse Y =
        (complexFrame T.acs (u z)).inverse (scaleFibre (c i) Y) := by
      have h₆ : (P i).map ζ = scaleFibre (c i)⁻¹ (u (x i + lam i * ζ)) := h₂.self_of_nhds
      rw [← scaleFibre_scaleFibre_inv hc.ne' (u z), inverse_complexFrame_scaleFibre hc.ne', ← hzζ,
        ← h₆]
      simp only [complexFrame, h₄]
    have h₆ : scaleFibre (c i) ((lam i • (Compactness.fibreScaling (c i)⁻¹).comp
        (fderivWithin ℝ u upperHalf z)) Complex.I) =
          lam i • fderivWithin ℝ u upperHalf z Complex.I := by
      rw [← Compactness.fibreScaling_apply, smul_apply, map_smul, ContinuousLinearMap.comp_apply,
        Compactness.fibreScaling_apply, Compactness.fibreScaling_apply,
        scaleFibre_scaleFibre_inv hc.ne']
    rw [h₅, h₂.fderivWithin_eq_of_nhds, h₃, hzζ, h₆, map_smul, smul_comm _ (lam i), smul_smul,
      inv_mul_cancel_right₀ hl.ne', ← smul_assoc]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
    ring

end KnotContact.Gluing

end
