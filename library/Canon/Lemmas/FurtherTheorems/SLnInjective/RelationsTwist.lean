/-
Framed strands that show the pictures of the twist relation.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RelationsCrossing
import Canon.Lemmas.Tangle.GraphBraid.Family
import Canon.Lemmas.Tangle.Ribbon.TwistClass

/-!
# Strands that show the pictures of the twist relation

A straight strand whose framing makes one positive turn is a member of the twist of an upward
point.

## Main results

* `FurtherTheorems.SLnInjective.exists_twist_pictures`: the strands of the twist relation.
-/

open scoped ContDiff
open Set Skein TangleB CategoryTheory MonoidalCategory Real

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A straight strand with a framing which is upwards outside a piece is a family of strands. -/
theorem isStrandFamily_one {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (h : ∀ t, t ≤ -1 ∨ 1 ≤ t → sin (θ t) = 0 ∧ cos (θ t) = 1) :
    IsStrandFamily (fun (_ : Fin 1) _ => 0) (fun _ _ => 0) fun _ => θ where
  contDiff _ := ⟨contDiff_const, contDiff_const, hθ⟩
  bound _ _ := by simp
  low _ t ht := ⟨rfl, rfl, h t (Or.inl ht)⟩
  high _ t ht := ⟨rfl, rfl, h t (Or.inr ht)⟩
  inj k l _ _ _ := Subsingleton.elim k l

/-- The angle of the framing of the twist. -/
def twistAngle (t : ℝ) : ℝ :=
  2 * π * smoothTransition ((t + 1) / 2)

theorem contDiff_twistAngle : ContDiff ℝ ∞ twistAngle :=
  contDiff_const.mul
    (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2))

theorem twistAngle_of_le {t : ℝ} (ht : t ≤ -1) : twistAngle t = 0 := by
  rw [twistAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem twistAngle_of_ge {t : ℝ} (ht : 1 ≤ t) : twistAngle t = 2 * π := by
  rw [twistAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The strand of the twist. -/
theorem isStrandFamily_twist : IsStrandFamily (fun (_ : Fin 1) _ => 0) (fun _ _ => 0)
    fun _ => twistAngle :=
  isStrandFamily_one contDiff_twistAngle fun t ht => by
    obtain ht | ht := ht
    · rw [twistAngle_of_le ht]
      exact ⟨sin_zero, cos_zero⟩
    · rw [twistAngle_of_ge ht]
      exact ⟨sin_two_pi, cos_two_pi⟩

/-- The strand whose framing makes one turn is a member of the twist. -/
theorem isMember_twist_braid :
    FT.IsMember (FT.twist.hom.app (FT.of [false])) isStrandFamily_twist.braid := by
  obtain ⟨Y, hY, hF⟩ := FramedTangleB.exists_turningFrame false (-1)
  have hm : FT.IsMember (FT.twist.hom.app (FT.of [false])) Y := by
    rw [FT.twist_hom_app, FT.twistHom_singleton, ← FT.classFunctor_map_twistPt]
    exact FramedHom.stacking.isClassOf_real_curlR true false hY hF
  have H := isStrandFamily_twist.isGraphBraid
  let θ (u : ℝ) (_ : Fin 1) (z : ℝ) : ℝ :=
    (1 - u) * (2 * π * Curve.smoothStep z) + u * twistAngle (8 * z - 4)
  have hθ (u : ℝ) : IsGraphFraming 1 (θ u) := by
    have h0 (k : Fin 1) : θ u k 0 = 0 := by
      show (1 - u) * (2 * π * Curve.smoothStep 0) + u * twistAngle (8 * 0 - 4) = 0
      rw [Curve.smoothStep_of_le (by norm_num), twistAngle_of_le (by norm_num)]
      ring
    have h1 (k : Fin 1) : θ u k 1 = 2 * π := by
      show (1 - u) * (2 * π * Curve.smoothStep 1) + u * twistAngle (8 * 1 - 4) = 2 * π
      rw [Curve.smoothStep_of_ge (by norm_num), twistAngle_of_ge (by norm_num)]
      ring
    refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_⟩
    · exact (contDiff_const.mul (contDiff_const.mul Curve.smoothStep_contDiff)).add
        (contDiff_const.mul (contDiff_twistAngle.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const)))
    · exact (congrArg sin (h0 k)).trans sin_zero
    · exact (congrArg cos (h0 k)).trans cos_zero
    · exact (congrArg sin (h1 k)).trans sin_two_pi
    · exact (congrArg cos (h1 k)).trans cos_two_pi
  have h01 : (FramedTangleB.graphBraid H (hθ 0) fun _ => false).FreeEndIsotopic
      (FramedTangleB.graphBraid H (hθ 1) fun _ => false) := by
    refine FramedTangleB.freeEndIsotopic_graphBraid (fun _ => _) θ (fun k => ?_) (fun k => ?_)
      (fun _ _ => H) (fun u _ => hθ u) _ H (hθ 0) H (hθ 1)
    · exact (H.contDiff k).comp contDiff_snd
    · exact ((contDiff_const.sub contDiff_fst).mul (contDiff_const.mul
        (Curve.smoothStep_contDiff.comp contDiff_snd))).add (contDiff_fst.mul
          (contDiff_twistAngle.comp ((contDiff_const.mul contDiff_snd).sub contDiff_const)))
  have h0 : Y.IsReparam (FramedTangleB.graphBraid H (hθ 0) fun _ => false) := by
    refine FramedTangleB.isReparam_of_eqOn ((congrArg TangleB.width hY).trans ?_)
      ((congrArg TangleB.height hY).trans rfl) (fun k t _ => ?_) (fun j => j.elim0)
      (fun k t ht => ?_) fun j => j.elim0
    · simp [TangleB.strands]
    · refine Eq.trans ?_ (congrFun₂ (congrArg TangleB.arc hY) k t).symm
      obtain rfl := Subsingleton.elim k 0
      refine (H.arc_apply false 0 t).trans ?_
      simp [strandCurve, TangleB.strands, Curve.strand]
    · obtain rfl := Subsingleton.elim k 0
      rw [hF t ht, FramedTangleB.graphBraid_arcFrame, Curve.turningFrame]
      simp [θ]
  have h1 : (FramedTangleB.graphBraid H (hθ 1) fun _ => false).IsReparam
      isStrandFamily_twist.braid := by
    refine FramedTangleB.isReparam_of_eqOn rfl rfl (fun _ _ _ => rfl) (fun j => j.elim0)
      (fun k t _ => ?_) fun j => j.elim0
    rw [FramedTangleB.graphBraid_arcFrame]
    refine (FramedTangleB.graphBraid_arcFrame _ _ _ k t).trans ?_
    simp [θ]
  exact FramedHom.IsClassOf.of_freeEndIsotopic hm
    (h0.fixedEndIsotopic.isotopic.freeEndIsotopic.trans
      (h01.trans h1.fixedEndIsotopic.isotopic.freeEndIsotopic))

/-- **Framed strands that show the pictures of the twist relation.**  They are members of the twist
of an upward point and of its identity. -/
theorem exists_twist_pictures : ∃ T : Fin 2 → FramedTangleB 1 0,
    ShowsPictures middleBall T ![WebPicture.twist, WebPicture.straight] ∧
    (∀ i, (T i).width = 1 ∧ (T i).height = 1 ∧ IsPlain (T i)) ∧
    ∀ i, FT.IsMember ((![FT.twist.hom.app (FT.of [false]), 𝟙 (FT.of [false])] :
      Fin 2 → (FT.of [false] ⟶ FT.of [false])) i) (T i) := by
  have H₀ : IsStrandFamily (fun (_ : Fin 1) _ => 0) (fun _ _ => 0) fun _ _ => 0 :=
    isStrandFamily_one contDiff_const fun _ _ => ⟨sin_zero, cos_zero⟩
  have H (i : Fin 2) : IsStrandFamily (fun (_ : Fin 1) _ => 0) (fun _ _ => 0)
      fun _ => (![twistAngle, fun _ => 0] : Fin 2 → ℝ → ℝ) i := by
    fin_cases i
    · exact isStrandFamily_twist
    · exact H₀
  refine ⟨fun i => (H i).braid, ?_, fun i => ⟨rfl, rfl, (H i).isPlain⟩, fun i => ?_⟩
  · have h' := showsPictures_strands H (fun _ _ => Subset.rfl) fun _ _ => Subset.rfl
    convert h' using 1
    funext i
    rw [iUnion_const]
    fin_cases i
    · rfl
    · refine (strand_eq 0 0 0).trans ?_
      simp
  · fin_cases i
    · exact isMember_twist_braid
    · exact isClassOf_strands_of_lt H₀ fun k l _ hkl => absurd hkl (by simp [Subsingleton.elim k l])

end FurtherTheorems.SLnInjective
