/-
Cylinders over chords are framed by dilations near infinity.
-/
import Canon.Lemmas.KnotContact.LinkStripDisc
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ChordCylinders
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndSpeeds
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MarkedPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.PieceTerms
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RadialSections
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.RegularCylinders
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.BorderedMultiplier

/-!
# Framed cylinders

The linearised equation of the cylinder over a nondegenerate chord is bijective on sections that may
grow at infinity.  Dilations of the half plane move the cylinder along itself.  So a dilation near
infinity, which is the identity near the origin, is the one unknown that the equation needs on
sections that decay at both ends.

## Main results

* `KnotContact.Gluing.isMotion_dilation`: dilations near infinity.
* `KnotContact.Gluing.exists_isInvertible_cylinder`: the equation with this motion added.
-/

open Set Metric Topology
open scoped ContDiff
open ScaledHalfPlane (BorderedOperator IsMarking IsWeight scale)

noncomputable section

namespace KnotContact.Gluing

/-- Dilations near infinity, which are the identity near the origin, are motions of the half plane
without the origin. -/
theorem isMotion_dilation : (discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1).IsMotion {0} := by
  have h := isMotion_discMotion (x := (Fin.elim0 : Fin 0 → ℝ)) one_pos (fun i => i.elim0) one_pos
    fun i => i.elim0
  have h0 {z : ℂ} (hz : ‖z‖ ≤ 1) (j : Fin 0 × Fin 2 ⊕ Unit) :
      Sum.elim (endField Fin.elim0 1) (fun _ z => (1 - bump 0 1 z) • z) j z = 0 := by
    rcases j with ⟨i, -⟩ | j
    · exact i.elim0
    · simp [bump_eq_one one_pos (show ‖z - (0 : ℝ)‖ ≤ 1 by simpa using hz)]
  obtain ⟨K, hK, -, hK0⟩ := h.support
  refine { h with
    support := ⟨K \ ball 0 1, hK.diff isOpen_ball, by simp, fun z hz => ?_⟩
    affine := fun a ha => ⟨1, one_pos, fun q _ => ⟨0, 1, one_pos, fun z _ hz => ?_⟩⟩ }
  · by_cases hzK : z ∈ K
    · have hz1 : z ∈ ball (0 : ℂ) 1 := not_not.1 fun h1 => hz ⟨hzK, h1⟩
      simp only [discMotion, Motion.ofFields]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h1 : Sum.elim (endField Fin.elim0 1) (fun _ z => (1 - bump 0 1 z) • z) j =ᶠ[𝓝 z] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hz1] with w hw using
          h0 (mem_ball_zero_iff.1 hw).le j
      rw [h1.fderiv_eq]
      ext <;> simp
    · exact hK0 z hzK
  · rw [Finset.mem_singleton.1 ha] at hz ⊢
    simp only [discMotion, Motion.ofFields]
    rw [Finset.sum_eq_zero fun j _ => by rw [h0 (by simpa using hz), smul_zero]]
    simp

section Bordered

variable {d : ℕ} {U : Type*} {X : Finset ℂ} {C C' M : ℝ} {w : ℂ → ℝ}
  {F F' : ℝ → Submodule ℝ (Fin d → ℂ)} {B B' : ℂ → (Fin d → ℂ) →L[ℝ] Fin d → ℂ}
  {ψ ψ' : U → ℂ → Fin d → ℂ}

/-- A bijective operator is invertible without a border. -/
private theorem exists_isInvertible [Fintype U] [IsEmpty U] (hX : IsMarking X) (hw : IsWeight X C w)
    (h : Function.Bijective (ScaledHalfPlane.operator X w F B)) :
    ∃ M, (⟨X, w, F, B, ψ, Fin.elim0⟩ : BorderedOperator d U (Fin 0)).IsInvertible M := by
  obtain ⟨Ψ, E, -, -, h1⟩ := BorderedOperator.exists_border
    (⟨X, w, F, B, ψ, Fin.elim0⟩ : BorderedOperator d U (Fin 0)) hX hw isEmptyElim
    fun i => i.elim0
  refine h1.2 ?_
  convert h.prodMap (g := fun _ : U → ℝ => (0 : Fin 0 → ℝ))
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩ using 1
  funext x
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  rw [Subsingleton.elim x.2 0, map_zero, add_zero]
  rfl

/-- The change of sign multiplies sections. -/
private theorem isMultiplier_neg (hw : IsWeight X C w) (h : ∀ s : ℝ, (s : ℂ) ∉ X → F s = F' s) :
    ScaledHalfPlane.IsMultiplier X w F X w F' 1 fun _ => -.id ℝ (Fin d → ℂ) where
  one_le := le_rfl
  contDiffOn := contDiffOn_const
  boundary s hs x hx := neg_mem (h s hs ▸ hx)
  norm_le z hz := by
    rw [Finset.union_self] at hz
    rw [norm_neg, one_mul]
    exact mul_le_of_le_one_right (hw.pos z hz).le ContinuousLinearMap.norm_id_le
  norm_fderiv_le z hz := by
    rw [Finset.union_self] at hz
    rw [fderivWithin_const_apply, ContinuousLinearMap.opNorm_zero, mul_zero, mul_zero, one_mul]
    exact (hw.pos z hz).le
  comparable z _ := by simp

/-- An operator that agrees with an invertible one off the marked points, up to the sign of the
added right-hand sides, is invertible. -/
private theorem exists_isInvertible_neg [Fintype U]
    (h : (⟨X, w, F, B, ψ, Fin.elim0⟩ : BorderedOperator d U (Fin 0)).IsInvertible M)
    (hX : IsMarking X) (hw : IsWeight X C w) (hF : ∀ s : ℝ, (s : ℂ) ∉ X → F s = F' s)
    (hB : ContinuousOn B (upperHalf \ X)) (hC : ∀ z ∈ upperHalf \ X, scale X z * ‖B z‖ ≤ C')
    (hB' : EqOn B' B (upperHalf \ X)) (hψ : ∀ j, ∀ z ∈ upperHalf \ X, -ψ j z = ψ' j z) :
    ∃ M, (⟨X, w, F', B', ψ', Fin.elim0⟩ : BorderedOperator d U (Fin 0)).IsInvertible M :=
  h.of_multiplier hX hw (isMultiplier_neg hw hF) (isMultiplier_neg hw fun s hs => (hF s hs).symm)
    (fun z _ => by constructor <;> ext1 v <;> simp) (ScaledHalfPlane.isBoundedField_symbol hX hB hC)
    (ScaledHalfPlane.isBoundedField_symbol hX (hB.congr hB') fun z hz => hB' hz ▸ hC z hz)
    (fun z hz v => by simp [hB' hz]) (.refl U) (fun j z hz => (hψ j z hz).symm) fun i => i.elim0

end Bordered

/-- **Cylinders are framed by dilations near infinity.**  The linearised equation at the cylinder
over a nondegenerate chord, for sections that decay at both ends, is invertible with this one motion
added. -/
theorem exists_isInvertible_cylinder {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}
    {N : Phase → Phase} (hJ : IsCylindrical J) (hp : ∀ s, K 0 s ≠ p)
    (hN : IsRetraction (conormalCone K ∪ fibreCone p) N) {c : LinkChord K p}
    (hc : c.IsNondegenerate) : ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (k : ℕ) (C M : ℝ),
      let P := linearised N J {0} (endWeight {0} δ δ) (fun z => c.cylinder false (halfLog z))
        (discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1) (Fin.elim0 : Fin 0 → _)
      P.IsAdmissible k C ∧ P.IsInvertible M := by
  obtain ⟨V⟩ := nonempty_linkField hp
  set u : ℂ → Phase := fun z => c.cylinder false (halfLog z) with hu0
  let D := LinkDiscSanity.trivialStrip hJ c one_pos
  have hD : D.toFun = u := by
    funext z
    simp [D, LinkDiscSanity.trivialStrip, flowStrip, flowLine, hu0, LinkChord.cylinder,
      flowCylinder]
  have hu : IsDisc (conormalCone K ∪ fibreCone p) J (fun _ : Fin 1 => (0 : ℝ)) u
      (c.cylinder false) fun _ => c.cylinder false := hD ▸ D.isDisc
  have hκ := D.hasEndSpeeds hp
  rw [hD] at hκ
  have hT : (linkTarget K p J).IsComplex := isComplex_linkTarget hJ
  let P := (linkTarget K p J).problem (fun _ : Fin 1 => (0 : ℝ)) u (c.radial J)
  have hX : P.IsMarkedBy {0} :=
    ⟨ScaledHalfPlane.isMarking_singleton (by simp), fun a => by simp [P, FramedTarget.problem]⟩
  obtain ⟨Φ, hΦ, hΦT⟩ := hu.exists_isGaugedBy_linkField (T := linkTarget K p J) (r := c.radial J)
    (top := c) (c := fun _ => c) (b := fun _ => false) rfl hJ subset_rfl (fun _ _ => rfl) V
  have hn := V.isSlowEnd hJ hp hc false
  -- the velocity of the dilation
  obtain ⟨h1, h2⟩ := hκ.top_mem hu hT one_pos (by simp [D, LinkDiscSanity.trivialStrip])
  have hr : c.growth false • c.radial J ≠ 0 := smul_ne_zero (c.growth_ne_zero false) fun h => by
    have h0 : c.start.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [c.norm_start])
    have h3 := (hT.isInvertible h0).inverse_apply_eq.1 h
    rw [map_zero] at h3
    exact h0 (congrArg Prod.snd h3)
  have hχ (j : Fin 0 × Fin 2 ⊕ Unit) : ContDiff ℝ ∞
      (Sum.elim (endField (Fin.elim0 : Fin 0 → ℝ) 1) (fun _ z => (1 - bump 0 1 z) • z) j) := by
    obtain ⟨i, -⟩ | j := j
    exacts [i.elim0, (contDiff_const.sub (contDiff_bump one_pos)).smul contDiff_id]
  have hm : ({0} : Finset ℝ) = Finset.univ.image fun _ : Fin 1 => (0 : ℝ) := by simp
  obtain ⟨δ₁, hδ₁, hinv⟩ := hΦ.exists_isInvertible_iff (U := Fin 0 × Fin 2) (Q := Fin 0)
    (n := fun _ => c.degree + 2) hX (fun e => by cases e <;> exact hn) h1 hr h2
    (hu.dbarOperator_ofFields_mem (T := linkTarget K p J) hT (hm ▸ isMotion_dilation) hχ (.inr ()))
    (v := fun j => j.1.elim0) (fun j => j.1.elim0) (f := Fin.elim0) (fun i => i.elim0)
    fun i => i.elim0
  obtain ⟨δ₂, hδ₂, hbij⟩ := hΦ.bijective_operator (x := 0) (by simpa using hX) hn rfl fun z hz => by
    obtain ⟨w, hw, rfl, -⟩ := exists_exp_eq hz.1 hz.2
    have h3 := FramedTarget.potential_of_eq_cylinder
      (V.isComplex_target hJ.contDiffOn fun _ => hJ.isTamed) (V.isInvariant_target hJ)
      (c.isCylinderMap false) (c.fderiv_cylinder hJ false) one_pos (x := 0) (u := u)
      (fun w hw => by simp [hu0, halfLog_exp hw.1 hw.2, scaleFibre]) hw
    rw [add_sub_cancel_left, ScaledHalfPlane.endTerm, ← Complex.log_im,
      Complex.log_exp (by linarith [hw.1, Real.pi_pos]) hw.2, ← h3,
      inv_smul_smul₀ ((map_ne_zero _).2 (Complex.exp_ne_zero w))]
    exact hΦT _ ⟨hz.1, fun _ => hz.2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => ?_⟩
  have hδ1 : δ ∈ Ioo 0 δ₁ := ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩
  have h3 := hinv δ hδ1 δ hδ1 δ hδ1
  rw [add_self_div_two, sub_self, zero_div] at h3
  obtain ⟨C, hw⟩ := isWeight_endWeight hX.1 δ 0
  obtain ⟨M₀, h4⟩ := h3.2 (exists_isInvertible hX.1 hw (by
    simpa using hbij δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩))
  obtain ⟨C, hw⟩ := isWeight_endWeight hX.1 δ δ
  obtain ⟨C₀, hb⟩ := c.exists_isBoundedMap hJ hp
  obtain ⟨C₁, hC₁⟩ := hΦ.exists_norm_potential_le hX
  have h0 {z : ℂ} (hz : z ∈ upperHalf \ ({0} : Finset ℂ)) := hT.isInvertible (hb.fibre_ne_zero z hz)
  obtain ⟨M, h5⟩ := exists_isInvertible_neg (F' := fun s => boundarySpace N J (u s))
    (B' := linearTerm N J u) (ψ' := (linearised N J {0} (endWeight {0} δ δ) u (discMotion
      (Fin.elim0 : Fin 0 → ℝ) 1 1) (Fin.elim0 : Fin 0 → _)).vector) h4 hX.1 hw
    (fun s hs => (hN.boundarySpace_eq hp (h0 ⟨by simp [upperHalf], hs⟩) (hb.boundary s hs)).symm)
    (hX.sdiff_eq ▸ hΦ.contDiffOn_potential.continuousOn) hC₁ (fun z hz =>
      linearTerm_eq_linearPotential hN.contDiffOn hJ.contDiffOn (fun _ _ => rfl) hz.1
        ((hb.contDiffOn.differentiableOn (by simp) z hz).mono_of_mem_nhdsWithin
          (ScaledHalfPlane.nhdsWithin_sdiff hz.2 ▸ self_mem_nhdsWithin))
        (hb.fibre_ne_zero z hz) (h0 hz) (hu.holomorphic z (hX.sdiff_eq ▸ hz))) fun j z hz => by
      obtain ⟨i, -⟩ | j := j
      · exact i.elim0
      · exact neg_eq_iff_eq_neg.2 (hu.dbarOperator_ofFields hT isMotion_dilation
          (fun j => (hχ j).differentiable (by simp)) (.inr ()) (hX.sdiff_eq ▸ hz))
  obtain ⟨k, C, h6⟩ := isFramed_of_isInvertible (P := ⟨⟨J, fun x => ‖x.2‖⁻¹⟩, {0}, u,
    discMotion (Fin.elim0 : Fin 0 → ℝ) 1 1, (Fin.elim0 : Fin 0 → _)⟩) hN
    (Compactness.isFamily_cylindricalTargets hJ) (𝒯 := univ) (S := ⟨J, fun x => ‖x.2‖⁻¹⟩)
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩ trivial (fun _ _ => rfl) hX.1 hb (by
      convert isMotion_dilation
      ext a
      simp [Piece.mem_punctures]) (fun i => i.elim0) δ δ h5
  exact ⟨k, C, M, h6.isAdmissible, h5⟩

end KnotContact.Gluing

end
