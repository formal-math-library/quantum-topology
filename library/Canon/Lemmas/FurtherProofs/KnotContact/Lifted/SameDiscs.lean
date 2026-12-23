/-
A structure lifted from the cotangent bundle of the sphere has the discs of an admissible one.
-/
import Canon.Lemmas.KnotContact.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.DiscLevel
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.Joined
import Canon.Lemmas.FurtherProofs.KnotContact.Lifted.LineEnergy

/-!
# Discs for lifted structures

The discs for a structure that is lifted from the cotangent bundle of the sphere, and is standard
there at long covectors, lie over a fixed ball, and so do those for the structures that join it to
the standard one farther away.  So these have the same discs.

## Main result

* `KnotContact.IsLineStructure.exists_haveSameDiscs`: the statement.
-/

open Set Filter Topology HolomorphicCurve
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

open StructureModels (standard_apply)

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {Z R : ℝ}

/-- A disc lies over a ball. -/
theorem LinkDisc.exists_norm_fst_le (D : LinkDisc K p J) :
    ∃ ρ, ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ ≤ ρ := by
  obtain ⟨R, hR⟩ := K.exists_norm_le
  have hK (s : ℝ) : ‖K 0 s‖ ≤ max R ‖p‖ := (hR s).trans (le_max_left _ _)
  have hp : ‖p‖ ≤ max R ‖p‖ := le_max_right _ _
  by_contra! h
  obtain ⟨z₁, hz₁, h1⟩ := h (max R ‖p‖)
  obtain ⟨z₀, -, -, h2⟩ := D.isDisc.exists_max (ρ := max R ‖p‖) (by
    rintro y (⟨-, s, hs, -⟩ | ⟨h, -⟩)
    exacts [hs ▸ hK s, h ▸ hp])
    (fun w hw => D.top.norm_fst_cylinder_le hK hp _ hw)
    (fun i w hw => (D.chord i).norm_fst_cylinder_le hK hp _ hw) hz₁ h1
  obtain ⟨z, hz, h3⟩ := h ‖(D.toFun z₀).1‖
  exact h3.not_ge (h2 z hz)

/-- Discs for the joined structure lie over the ball of radius `3 Z`. -/
theorem LinkDisc.norm_fst_le_of_joinedStructure (D : LinkDisc K p (joinedStructure Z J))
    (hJ : IsCylindrical J) (hJR : ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖foot x‖ → J x = flowStructure x)
    (hZ : 0 < Z) (hR : R ≤ Z) (hK : ∀ s, ‖K 0 s‖ ≤ R) (hp : ‖p‖ ≤ R) :
    ∀ z ∈ puncturedHalf D.puncture, ‖(D.toFun z).1‖ ≤ 3 * Z := by
  have h0 : 0 ≤ R := (norm_nonneg p).trans hp
  refine D.norm_fst_le_of_isConvexAt (fun s => (hK s).trans (by linarith)) (hp.trans (by linarith))
    fun y hy hyZ => (isConvexAt_roundStructure (k := ballCutoff 11 Z) contDiff_ballCutoff
      (fun _ => Real.smoothTransition.le_one _) hy).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds hy,
    (isOpen_lt continuous_const continuous_fst.norm).mem_nhds hyZ] with x hx hxZ
  exact joinedStructure_eq_outerStructure hJ hZ (by nlinarith) hJR hx hxZ.le

/-- They also lie over short covectors of the sphere. -/
theorem LinkDisc.norm_foot_le_of_joinedStructure (D : LinkDisc K p (joinedStructure Z J))
    (hJ : IsCylindrical J) (hJR : ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖foot x‖ → J x = flowStructure x)
    (hZ : 0 < Z) (hR : R ≤ Z) (hK : ∀ s, ‖K 0 s‖ ≤ R) (hp : ‖p‖ ≤ R) :
    ∀ z ∈ puncturedHalf D.puncture, ‖foot (D.toFun z)‖ ≤ R := by
  refine D.norm_foot_le hK hp fun z hz h => ?_
  have h0 := D.fibre_ne_zero z hz
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (D.norm_fst_le_of_joinedStructure hJ hJR hZ hR hK hp z hz) 2
  filter_upwards [(isOpen_ne.preimage continuous_snd).mem_nhds h0,
    (contDiffAt_of_snd_ne_zero contDiffOn_foot h0).continuousAt.norm.eventually_const_lt h,
    (continuous_fst.norm.pow 2).continuousAt.eventually_lt_const
      (show ‖(D.toFun z).1‖ ^ 2 < 10 * Z ^ 2 by nlinarith)] with x hx hxR hxZ
  exact joinedStructure_eq_flowStructure hJ hZ hx hxZ.le (hJR x hx hxR.le)

/-- **A structure lifted from the cotangent bundle of the sphere**, and standard there at long
covectors, has the discs of an admissible one. -/
theorem IsLineStructure.exists_haveSameDiscs (hJ : IsLineStructure J) (K : SpaceKnot)
    (hs : ∃ R : ℝ, ∀ x : Phase, ⟪x.1, x.2⟫ = 0 → x.2 ≠ 0 → R ≤ ‖x.1‖ →
      ∀ v : Phase, J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))) :
    ∃ J', IsAdmissible J' ∧ HaveSameDiscs K J J' := by
  obtain ⟨R₁, hR₁⟩ := hs
  obtain ⟨R₂, hR₂⟩ := K.exists_norm_le
  set R := max R₁ R₂
  have hK (s : ℝ) : ‖K 0 s‖ ≤ R := (hR₂ s).trans (le_max_right _ _)
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hK 0)
  have hJR (x : Phase) (hx : x.2 ≠ 0) (h : R ≤ ‖foot x‖) : J x = flowStructure x := by
    refine hJ.eq_flowStructure hx (hR₁ (lowest x) ?_ hx ((le_max_left _ _).trans h))
    rw [lowest, real_inner_comm, ← norm_smul_direction hx, real_inner_smul_left,
      inner_direction_foot hx, mul_zero]
  obtain ⟨E, hE⟩ := exists_forall_integral_lineDensity_le K
  obtain ⟨B, hB⟩ := exists_abs_level_le_of_integral_le hE
    (fun τ => (hJ.levelStructure τ).cylindrical)
    (fun k τ x hx v hv => (hJ.levelStructure k).apply_reebFlow τ hx hv)
    (contDiffOn_levelStructure hJ.cylindrical) contDiff_id R
  have hdisc {Z : ℝ} (hZ : 1 ≤ Z) (hRZ : R ≤ Z) (D : ConeDisc K (joinedStructure Z J)) (z : ℂ)
      (hz : z ∈ puncturedHalf D.puncture) : ‖(D.toFun z).1‖ < R + |B| + 1 := by
    have hZ0 := one_pos.trans_le hZ
    have h0 : ‖(0 : Space)‖ ≤ R := by rwa [norm_zero]
    have h1 := (D.toLinkDisc 0).norm_foot_le_of_joinedStructure hJ.cylindrical hJR hZ0 hRZ hK h0
    have h2 := (D.toLinkDisc 0).norm_fst_le_of_joinedStructure hJ.cylindrical hJR hZ0 hRZ hK h0
    have h3 := (hB Z hZ _ D (fun z hz => by
      have h3 := D.fibre_ne_zero z hz
      have h4 := (abs_level_le _).trans (h2 z hz)
      exact ⟨h1 z hz, h4, joinedStructure_eq_levelStructure hZ0 h3 ((h1 z hz).trans hRZ) h4⟩)
        z hz).trans (le_abs_self B)
    have h4 := norm_sq_foot_add (D.fibre_ne_zero z hz)
    have h5 : ‖(D.toFun z).1‖ ^ 2 ≤ (R + |B|) ^ 2 := by
      have h6 := pow_le_pow_left₀ (norm_nonneg _) (h1 z hz) 2
      have h7 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      rw [sq_abs] at h7
      change ‖foot (D.toFun z)‖ ^ 2 ≤ R ^ 2 at h6
      nlinarith [mul_nonneg hR0 (abs_nonneg B)]
    linarith [(pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h5]
  set Z₀ := R + |B| + 1 with hZ₀
  have h1 : 1 ≤ Z₀ := by linarith [abs_nonneg B]
  have hRZ : R ≤ Z₀ := by linarith [abs_nonneg B]
  have heq {Z : ℝ} (hZ : 0 < Z) {x : Phase} (hx : x.2 ≠ 0) (h : ‖x.1‖ ≤ Z) :
      joinedStructure Z J x = J x :=
    joinedStructure_eq_self hJ.cylindrical hZ hx (by linarith) ((abs_level_le x).trans h)
  refine ⟨joinedStructure Z₀ J, ⟨isCylindrical_joinedStructure hJ.cylindrical Z₀, 4 * Z₀,
    fun x hx h v => ?_⟩, Z₀, fun s => (hK s).trans_lt (by linarith [abs_nonneg B]),
    fun x hx h => (heq (one_pos.trans_le h1) hx h.le).symm, fun D => ?_, hdisc h1 hRZ⟩
  · rw [joinedStructure_eq_standard hJ.cylindrical (one_pos.trans_le h1) hx (by nlinarith),
      standard_apply]
  · obtain ⟨ρ, hρ⟩ := (D.toLinkDisc 0).exists_norm_fst_le
    have h2 : 1 ≤ max Z₀ ρ := h1.trans (le_max_left _ _)
    exact hdisc h2 (hRZ.trans (le_max_left _ _)) { D with
      holomorphic := fun z hz => (heq (one_pos.trans_le h2) (D.fibre_ne_zero z hz)
        ((hρ z hz).trans (le_max_right _ _))).symm ▸ D.holomorphic z hz
      cylindrical := isCylindrical_joinedStructure hJ.cylindrical _ }

end KnotContact

end
