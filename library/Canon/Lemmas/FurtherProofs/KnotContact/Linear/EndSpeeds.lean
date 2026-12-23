/-
The discs of links and of cobordisms move along cylinders near their ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.SymmetrySolutions

/-!
# Discs near their ends

Near its ends a disc tends to cylinders.  So the velocities of the dilations about an end are there,
up to exponentially small ones, multiples of those of the scalings of covectors.

## Main results

* `KnotContact.IsDisc.hasEndSpeeds`: discs along which the frames are invariant near the ends.
* `KnotContact.LinkDisc.hasEndSpeeds`, `KnotContact.Cobordism.Disc.hasEndSpeeds`
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

/-- **Discs move along cylinders near their ends.** -/
theorem IsDisc.hasEndSpeeds {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ}
    {u top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ}
    (hu : IsDisc L T.acs x u top ends) (hT : T.IsComplex)
    (h : T.HasInvariantEnds x u top ends r κ) : T.HasEndSpeeds x u r κ := by
  have h0 (σ : ℝ) : IsExpDecaying σ fun _ : ℂ => (0 : ℂ) := isExpDecaying_zero σ
  have hvel (i : Fin k) (b c : ℝ) : ∃ F : Phase → Vec →L[ℝ] Phase, IsInvariantFrame F ∧
      IsExpDecaying (-1) fun w => T.field x u (fun z =>
        fderivWithin ℝ u upperHalf z (b * (z - x i)) + c • ((0 : Space), (u z).2))
          (x i + Complex.exp w) - (b * κ (some i) + c) •
            (F (ends i (w.im * Complex.I))).inverse (0, (ends i (w.im * Complex.I)).2) := by
    obtain ⟨F, Q, hF, hFQ⟩ := h.exists_frame i
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp (x i) (σ := -1) (by simp)
    refine ⟨F, hF, (hF.isExpDecaying_velocity (h.isCylinderMap i) (.inr rfl) hus (hu.asymptotic i)
      b c (h0 _) contDiffOn_const).congr (R := max R Q) fun w hw hw' => ?_⟩
    rw [FramedTarget.field, if_pos (hR w hw ((le_max_left _ _).trans hw'.le)),
      hFQ w hw ((le_max_right _ _).trans hw'.le), add_sub_cancel_left, add_zero, mul_comm]
  refine ⟨h.ne_zero, fun i => ?_, fun i => ?_, ?_, h.deriv_mem, h.radial_mem⟩
  · obtain ⟨F, -, hF⟩ := hvel i 1 (-κ (some i))
    refine hF.congr (R := 0) fun w _ _ => ?_
    rw [one_mul, add_neg_cancel, zero_smul, sub_zero, FramedTarget.radialField, ← Pi.smul_apply,
      ← Pi.sub_apply, FramedTarget.field_sub_smul]
    simp only [FramedTarget.field, Complex.ofReal_one, one_mul, neg_smul, sub_eq_add_neg]
  · obtain ⟨F, hF, hF'⟩ := hvel i 0 1
    have hG : ContDiffOn ℝ ∞ (fun y : Phase => (F y).inverse ((0 : Space), y.2)) {y | y.2 ≠ 0} :=
      fun y hy => ContDiffWithinAt.clm_apply (ContDiffAt.comp_contDiffWithinAt
        (g := ContinuousLinearMap.inverse) y (isInvertible_of_bijective
          (hF.bijective y hy)).contDiffAt_map_inverse (hF.contDiffOn y hy))
            (contDiffWithinAt_const.prodMk contDiffWithinAt_snd)
    have hU : ContDiff ℝ ∞ fun θ : ℝ => ends i (θ * Complex.I) :=
      (h.isCylinderMap i).1.comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
    obtain ⟨R, hR⟩ := exists_contDiffOn_end (hu.contDiffOn_radialField hT) i
    refine IsExpDecaying.isEndBounded_of_sub (.inr rfl) (T := fun θ : ℝ =>
      (F (ends i (θ * Complex.I))).inverse (0, (ends i (θ * Complex.I)).2)) ?_
        (hG.comp hU.contDiffOn fun _ _ => (h.isCylinderMap i).2.1 _)
          (hR.mono fun w hw => ⟨hw.1, (show R < -1 * w.re from hw.2).le⟩)
    simpa only [Complex.ofReal_zero, zero_mul, _root_.map_zero, one_smul, zero_add,
      FramedTarget.radialField] using hF'
  · obtain ⟨F, Q, hF, hFQ, hr⟩ := h.exists_frame_top
    obtain ⟨R, hR, hus⟩ := hu.exists_contDiffOn_exp 0 (σ := 1) (by simp)
    refine (hF.isExpDecaying_velocity h.isCylinderMap_top (.inl rfl) hus hu.asymptotic_top
      1 0 (h0 _) contDiffOn_const).congr (R := max R Q) fun w hw hw' => ?_
    have h1 := hR w hw ((le_max_left _ _).trans hw'.le)
    rw [Complex.ofReal_zero, zero_add] at h1 ⊢
    rw [hr _ hw, FramedTarget.scalingField, FramedTarget.field, if_pos h1,
      hFQ w hw ((le_max_right _ _).trans (by simpa using hw'.le))]
    simp

/-- The discs of a link. -/
theorem LinkDisc.hasEndSpeeds {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    (D : LinkDisc K p J) (hp : ∀ s, K 0 s ≠ p) :
    (linkTarget K p J).HasEndSpeeds D.puncture D.toFun (D.top.radial J) fun e =>
      e.elim (D.top.growth false) fun i => (D.chord i).growth (D.isPositive i) :=
  IsDisc.hasEndSpeeds (T := linkTarget K p J) D.isDisc (isComplex_linkTarget D.cylindrical)
    (D.hasInvariantEnds hp)

/-- The discs of a cobordism. -/
theorem Cobordism.Disc.hasEndSpeeds {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} (D : C.Disc)
    (hC : C.IsShort) (hJ₀ : IsCylindrical J₀) (hJ₁ : IsCylindrical J₁) (hp : ∀ s, K₀ 0 s ≠ p₀) :
    C.target.HasEndSpeeds D.puncture D.toFun (D.top.radial J₁) fun e =>
      e.elim (D.top.growth false) fun i =>
        (D.chord i).elim (LinkChord.growth · false) (LinkChord.growth · true) :=
  IsDisc.hasEndSpeeds (T := C.target) D.isDisc (C.isComplex_target hC)
    (D.hasInvariantEnds hC hJ₀ hJ₁ hp)

end KnotContact

end
