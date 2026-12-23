/-
The values of barrels with one dot.
-/
import Canon.Models.StatementNotions.DotSlide.UnknotClasses
import Canon.Lemmas.Lasagna.Twist.Neck.Barrel
import Canon.Lemmas.Lasagna.TwoHandle.KhR.CapImage
import Canon.Lemmas.Lasagna.TwoHandle.Neck.CapDegree
import Canon.Lemmas.Lasagna.UnlinkValues
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.RadialGraph

/-!
# Barrels are round spheres

A radial diffeomorphism of the unit ball carries a small barrel about the origin to the round
two-sphere of radius `1/2`, so a barrel with one ball that meets it in the flat disc has the values
of a cap: the dot gives the empty diagram and the labels below it give zero.

## Main results

* `Lasagna.Theory.exists_cap_of_dotted_barrel`: such a barrel has the values of a cap.
* `Lasagna.Theory.evaluate_dotted_barrel`, `Lasagna.Theory.evaluate_low_barrel`: its values.
-/

open scoped Manifold ContDiff Topology DirectSum
open Set Metric Module Filter Function

noncomputable section

namespace Lasagna

namespace TubeNeck

/-- A radial diffeomorphism of the closed unit ball carries the barrel of half length `l`,
shrunk into the open ball, to the sphere of radius `1/2` in `x₃ = 0`. -/
theorem exists_round_barrel {l : ℝ} (hl : 0 ≤ l) {s : ℝ} (hs : 0 < s)
    (hsmall : s ^ 2 * ((l + 1 / 2) ^ 2 + 9 / 25) < 1) :
    ∃ F : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space, F '' closedBall 0 1 = closedBall 0 1 ∧
      (Manifold.Orientation.euclidean 4).Preserves (Manifold.Orientation.euclidean 4) F ∧
      (∀ p ∈ sphere (0 : Space) 1, F p = p) ∧
      F '' ((fun x => s • x) '' barrel l) = {x | ‖x‖ = 1 / 2 ∧ x 3 = 0} := by
  obtain ⟨τ, hτs, hτh, hτm, hτn⟩ := exists_barrelRadius hl
  have hne : (hyperBarrel l).Nonempty := by
    obtain ⟨t, ⟨-, ht⟩, -⟩ := existsUnique_smul_mem hl (y := EuclideanSpace.single 0 1) (by simp)
    exact ⟨_, ht⟩
  obtain ⟨z, hz, hmin⟩ :=
    (isCompact_hyperBarrel hl).exists_isMinOn hne continuous_norm.continuousOn
  have hm : 0 < ‖z‖ := norm_pos_iff.2 fun e => zero_notMem_hyperBarrel hl (e ▸ hz)
  obtain ⟨ρ, hρ, hρs, hρ2⟩ : ∃ ρ, 0 < ρ ∧ ρ < s * ‖z‖ ∧ ρ < 1 / 2 :=
    ⟨min (s * ‖z‖) (1 / 2) / 2, half_pos (lt_min (mul_pos hs hm) (by norm_num)),
      (half_lt_self (lt_min (mul_pos hs hm) (by norm_num))).trans_le (min_le_left _ _),
      (half_lt_self (lt_min (mul_pos hs hm) (by norm_num))).trans_le (min_le_right _ _)⟩
  have hrange : ∀ y : Space, y ≠ 0 → s * τ y ∈ Ioo ρ 1 := fun y hy => by
    obtain ⟨hpos, hmem⟩ := hτm y hy
    have e : ‖(τ y / ‖y‖) • y‖ = τ y := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]
    have h1 := norm_sq_le_of_mem_hyperBarrel hl hmem
    have h2 : ‖z‖ ≤ ‖(τ y / ‖y‖) • y‖ := hmin hmem
    rw [e] at h1 h2
    exact ⟨hρs.trans_le (mul_le_mul_of_nonneg_left h2 hs.le),
      (pow_lt_one_iff_of_nonneg (mul_nonneg hs.le hpos.le) two_ne_zero).1 (by
        rw [mul_pow]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 (sq_nonneg s)) hsmall)⟩
  obtain ⟨Θ, hΘ, hΘray, hΘρ, -⟩ := Manifold.exists_supportedFamily_radialGraph hρ
    (show ρ < 1 by linarith) (τ := fun y : Space => s * τ y)
    (fun y hy => contDiffAt_const.mul (hτs y hy)) (fun y c hc => by rw [hτh y c hc]) hrange
  obtain ⟨Ξ, hΞ, hΞray, hΞρ, -⟩ := Manifold.exists_supportedFamily_radialGraph hρ
    (show ρ < 1 by linarith) (τ := fun _ : Space => (1 / 2 : ℝ)) (fun y _ => contDiffAt_const)
    (fun _ _ _ => rfl) fun y _ => ⟨hρ2, by norm_num⟩
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hG := hΞ.comp hΘ'
  obtain ⟨G', hG', hGinv⟩ := hG.exists_inverse
  let F : Space ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Space :=
    { toFun := fun x => Ξ 1 (Θ' 1 x)
      invFun := G' 1
      left_inv := fun x => (hGinv 1 x).1
      right_inv := fun x => (hGinv 1 x).2
      contMDiff_toFun := (hG.contDiff 1).contMDiff
      contMDiff_invFun := (hG'.contDiff 1).contMDiff }
  have hFball : ∀ x, F x ∈ ball (0 : Space) 1 ↔ x ∈ ball (0 : Space) 1 := hG.mem_iff 1
  have hFfix : ∀ x ∉ ball (0 : Space) 1, F x = x := fun x hx => hG.eq_of_notMem 1 hx
  have hon : ∀ x ∈ barrel l, F (s • x) = (1 / (2 * ‖x‖)) • x := fun x hx => by
    rw [barrel_eq] at hx
    have hx0 : x ≠ 0 := fun e => zero_notMem_hyperBarrel hl (e ▸ hx.1)
    have hn := norm_pos_iff.2 hx0
    set u := (ρ / ‖x‖) • x with hu
    have hun : ‖u‖ = ρ := by
      rw [hu, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn.ne']
    have h1 : Θ 1 u = s • x := by
      rw [hΘρ u hun, hu, hτh x _ (by positivity), hτn x hx.1, smul_smul]
      congr 1
      field_simp
    show Ξ 1 (Θ' 1 (s • x)) = _
    rw [← h1, (hinv 1 u).1, hΞρ u hun, hu, smul_smul]
    congr 1
    field_simp
  refine ⟨F, ?_, fun x => Manifold.Orientation.preservesAt_ofModel_of_det_pos _
    (hG.det_fderiv_pos 1 x), fun p hp => hFfix p fun h => by
      rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hp] at h
      exact lt_irrefl _ h, ?_⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      by_cases h : x ∈ ball (0 : Space) 1
      · exact ball_subset_closedBall ((hFball x).2 h)
      · rwa [hFfix x h]
    · obtain ⟨x, rfl⟩ := F.surjective y
      refine mem_image_of_mem F ?_
      by_cases h : x ∈ ball (0 : Space) 1
      · exact ball_subset_closedBall h
      · exact mem_of_eq_of_mem (hFfix x h).symm hy
  · ext y
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx0 : x ≠ 0 := fun e => zero_notMem_hyperBarrel hl (by
        rw [barrel_eq] at hx; exact e ▸ hx.1)
      rw [hon x hx]
      refine ⟨?_, by simp [hx.1]⟩
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      field_simp [norm_ne_zero_iff.2 hx0]
    · rintro ⟨hy, hy3⟩
      have hy0 : y ≠ 0 := fun e => by simp [e] at hy
      obtain ⟨hpos, hmem⟩ := hτm y hy0
      set x := (τ y / ‖y‖) • y with hxdef
      have hx : x ∈ barrel l := by
        rw [barrel_eq]
        exact ⟨hmem, by simp [hxdef, hy3]⟩
      refine ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      rw [hon x hx, hxdef, norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le (norm_nonneg _)),
        smul_smul, hy]
      convert one_smul ℝ y using 2
      field_simp

end TubeNeck

open TubeNeck

namespace Theory

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- **A dotted barrel has the values of a cap.** -/
theorem exists_cap_of_dotted_barrel (hA : A.HasUnlinkValues) {l : ℝ} (hl : 0 ≤ l) {s : ℝ}
    (hs : 0 < s) (hsmall : s ^ 2 * ((l + 1 / 2) ^ 2 + 9 / 25) < 1)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}
    (hinter : (E.ball ()).toFun '' closedBall 0 1 ∩ (fun x => s • x) '' barrel l =
      (E.ball ()).toFun '' flatDisc)
    (hc : E.surface.carrier =
      (fun x => s • x) '' barrel l \ (E.ball ()).toFun '' Metric.ball 0 1) :
    ∃ E' : Diagram (fun _ : Unit => roundUnknot) emptySphereLink, E'.IsCap ∧
      ∀ (d : Unit → ℤ × ℤ) (v : ∀ i, A.space roundUnknot (d i)),
        DirectSum.of (fun q => A.space emptySphereLink q) (E'.surface.degree 2 d)
            (A.evaluate E' d v) =
          DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree 2 d)
            (A.evaluate E d v) := by
  obtain ⟨F, hFb, hFo, hFfix, hFS⟩ := exists_round_barrel hl hs hsmall
  obtain ⟨E', hE'b, hE'c, hE'f, hE'n⟩ := E.exists_image_emptyOutput F hFb hFo
  refine ⟨E', ⟨?_, ?_⟩, fun d v => A.of_evaluate_image hA.unitSpans.span
    Diagram.noBalls Diagram.noBalls_carrier E E' hFb hFo (LinearIsometryEquiv.refl ℝ _)
    (by simp) (fun p hp => hFfix p hp) (fun i p _ => congrFun (hE'b i) p) hE'c.symm hE'f hE'n d v⟩
  · rw [hE'b, image_comp, ← hFS, ← image_inter (f := ⇑F) F.injective, hinter, ← image_comp]
  · rw [hE'c, hc, image_sdiff (f := ⇑F) F.injective, hFS, hE'b, image_comp]

/-- A barrel dotted with the dot has the value of the empty diagram. -/
theorem evaluate_dotted_barrel (hA : A.HasUnlinkValues) {l : ℝ} (hl : 0 ≤ l) {s : ℝ} (hs : 0 < s)
    (hsmall : s ^ 2 * ((l + 1 / 2) ^ 2 + 9 / 25) < 1)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}
    (hinter : (E.ball ()).toFun '' closedBall 0 1 ∩ (fun x => s • x) '' barrel l =
      (E.ball ()).toFun '' flatDisc)
    (hc : E.surface.carrier =
      (fun x => s • x) '' barrel l \ (E.ball ()).toFun '' Metric.ball 0 1)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) :
    DirectSum.of (fun q => A.space emptySphereLink q)
        (E.surface.degree 2 fun _ => (0, ((2 : ℕ) : ℤ) - 1))
        (A.evaluate E (fun _ => (0, ((2 : ℕ) : ℤ) - 1)) fun _ => x) = A.unitClass := by
  obtain ⟨E', hE', hv⟩ := exists_cap_of_dotted_barrel hA hl hs hsmall hinter hc
  exact (hv _ _).symm.trans (evaluate_cap_of_isDot hx hE')

/-- A barrel dotted with a label below the dot has the value zero. -/
theorem evaluate_low_barrel (hA : A.HasUnlinkValues) {l : ℝ} (hl : 0 ≤ l) {s : ℝ} (hs : 0 < s)
    (hsmall : s ^ 2 * ((l + 1 / 2) ^ 2 + 9 / 25) < 1)
    {E : Diagram (fun _ : Unit => roundUnknot) emptySphereLink}
    (hinter : (E.ball ()).toFun '' closedBall 0 1 ∩ (fun x => s • x) '' barrel l =
      (E.ball ()).toFun '' flatDisc)
    (hc : E.surface.carrier =
      (fun x => s • x) '' barrel l \ (E.ball ()).toFun '' Metric.ball 0 1)
    {p : ℤ × ℤ} (hp : p.2 < ((2 : ℕ) : ℤ) - 1) (y : A.space roundUnknot p) :
    DirectSum.of (fun q => A.space emptySphereLink q) (E.surface.degree 2 fun _ => p)
        (A.evaluate E (fun _ => p) fun _ => y) = 0 := by
  obtain ⟨E', hE', hv⟩ := exists_cap_of_dotted_barrel hA hl hs hsmall hinter hc
  rw [← hv, hA.isNeckCutting.evaluate_cap_eq_zero hE' hp, map_zero]

end Theory

end Lasagna

end
