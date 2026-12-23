/-
Diagrams in the shell with both ends moved by isotopies of space.
-/
import Canon.Lemmas.Knot.Stereographic
import Canon.Lemmas.Lasagna.Twist.Shells.Motion
import Canon.Lemmas.Lasagna.Twist.ShellTransport
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Steps

/-!
# Moving the ends of a diagram in the shell

Two compactly supported isotopies of space, one run near the inner sphere and one near the outer
sphere, give a norm preserving diffeomorphism of `ℝ⁴` which is radial in collars, fixes the
middle of the shell and keeps off the ray over the pole what is off it.  It carries a diagram to
one between the moved links.

## Main results

* `Lasagna.exists_endsMotion`: the diffeomorphism.
* `Lasagna.Diagram.exists_pushed`: the moved diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

open TwistModel in
/-- The weight of the isotopy at the inner end. -/
def innerWeight (t : ℝ) : ℝ := rise (-3 / 4) (1 / 8) t * fall (1 / 4) (1 / 8) t

open TwistModel in
/-- The weight of the isotopy at the outer end. -/
def outerWeight (t : ℝ) : ℝ := rise (3 / 4) (1 / 8) t * fall 3 1 t

theorem innerWeight_eq_one {t : ℝ} (h : -5 / 8 ≤ t) (h' : t ≤ 1 / 8) : innerWeight t = 1 := by
  rw [innerWeight, TwistModel.rise_eq_one (by norm_num) (by linarith),
    TwistModel.fall_eq_one (by norm_num) (by linarith), one_mul]

theorem innerWeight_eq_zero {t : ℝ} (h : t ≤ -3 / 4 ∨ 1 / 4 ≤ t) : innerWeight t = 0 := by
  rcases h with h | h
  · rw [innerWeight, TwistModel.rise_eq_zero (by norm_num) h, zero_mul]
  · rw [innerWeight, TwistModel.fall_eq_zero (by norm_num) h, mul_zero]

theorem outerWeight_eq_one {t : ℝ} (h : 7 / 8 ≤ t) (h' : t ≤ 2) : outerWeight t = 1 := by
  rw [outerWeight, TwistModel.rise_eq_one (by norm_num) (by linarith),
    TwistModel.fall_eq_one (by norm_num) (by linarith), one_mul]

theorem outerWeight_eq_zero {t : ℝ} (h : t ≤ 3 / 4 ∨ 3 ≤ t) : outerWeight t = 0 := by
  rcases h with h | h
  · rw [outerWeight, TwistModel.rise_eq_zero (by norm_num) h, zero_mul]
  · rw [outerWeight, TwistModel.fall_eq_zero (by norm_num) h, mul_zero]

/-- A point of the sphere other than the pole comes from space. -/
theorem exists_stereoInv_eq {p : S3} (hp : p ≠ Knot.spherePole) :
    ∃ x, Knot.stereoInv x = p :=
  ⟨Knot.stereoProj p, Subtype.ext (Knot.stereoInv_stereoProj (norm_eq_of_mem_sphere p)
    (Knot.apply_three_ne_one_of_ne_spherePole hp))⟩

/-- A diffeomorphism of the sphere that extends one of space fixes the pole. -/
theorem apply_spherePole_eq {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} {h : E3 → E3} (hh : Surjective h)
    (hΞ : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (h x)) :
    Ξ Knot.spherePole = Knot.spherePole := by
  by_contra hne
  obtain ⟨x, hx⟩ := exists_stereoInv_eq hne
  obtain ⟨y, rfl⟩ := hh x
  rw [← hΞ] at hx
  exact Knot.stereoInv_ne_spherePole y (Ξ.injective hx)

/-- The points of the ray over the pole. -/
theorem apply_three_radialPoint_ne {q : E31} (hq : -1 < q.2) :
    radialPoint q 3 ≠ ‖radialPoint q‖ := by
  rw [norm_radialPoint hq.le, radialPoint, PiLp.smul_apply, smul_eq_mul]
  intro h
  exact Knot.stereoInv_apply_three_ne_one _
    (mul_left_cancel₀ (b := (Knot.stereoInv q.1 : E4) 3) (c := 1)
      (by linarith : (1 + q.2) / 2 ≠ 0) (h.trans (mul_one _).symm))

variable {Θ Θ' : ℝ → E3 → E3} {Ξ Ξ' : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}

/-- **The motion of the ends.**  It is `Ξ` on the spheres of radius up to `9/16` in the shell,
`Ξ'` on those of radius at least `15/16`, and the identity on those between `5/8` and `7/8`. -/
theorem exists_endsMotion (hΘ : Manifold.IsSupportedFamily univ Θ)
    (hΘ' : Manifold.IsSupportedFamily univ Θ')
    (hΞ : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (Θ 1 x))
    (hΞ' : ∀ x, Ξ' (Knot.stereoInv x) = Knot.stereoInv (Θ' 1 x)) :
    ∃ Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4, (∀ y, ‖Φ y‖ = ‖y‖) ∧
      (∀ (p : S3), ∀ ρ ∈ Icc (1 / 2 : ℝ) (9 / 16), Φ (ρ • (p : E4)) = ρ • (Ξ p : E4)) ∧
      (∀ (p : S3), ∀ ρ ∈ Icc (15 / 16 : ℝ) 1, Φ (ρ • (p : E4)) = ρ • (Ξ' p : E4)) ∧
      (∀ y, ‖y‖ ∈ Icc (5 / 8 : ℝ) (7 / 8) → Φ y = y) ∧
      ∀ y : E4, y 3 ≠ ‖y‖ → Φ y 3 ≠ ‖Φ y‖ := by
  obtain ⟨hsm, h0, ⟨Θi, hΘi, hinv⟩, C, hC, -, hfix⟩ := id hΘ
  obtain ⟨hsm', h0', ⟨Θi', hΘi', hinv'⟩, C', hC', -, hfix'⟩ := id hΘ'
  let e : E4 ≃L[ℝ] E31 := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let M : ℝ → E31 → E31 := fun u q =>
    (Θ (u * innerWeight q.2) (Θ' (u * outerWeight q.2) q.1), q.2)
  let Mi : ℝ → E31 → E31 := fun u q =>
    (Θi' (u * outerWeight q.2) (Θi (u * innerWeight q.2) q.1), q.2)
  have hw : ∀ {w : ℝ → ℝ}, ContDiff ℝ ∞ w → ContDiff ℝ ∞ fun p : ℝ × E31 => p.1 * w p.2.2 :=
    fun hw => contDiff_fst.mul (hw.comp (contDiff_snd.comp contDiff_snd))
  have hwi : ContDiff ℝ ∞ innerWeight := TwistModel.contDiff_rise.mul TwistModel.contDiff_fall
  have hwo : ContDiff ℝ ∞ outerWeight := TwistModel.contDiff_rise.mul TwistModel.contDiff_fall
  have hM : ContDiff ℝ ∞ fun p : ℝ × E31 => M p.1 p.2 :=
    (hsm.comp ((hw hwi).prodMk (hsm'.comp ((hw hwo).prodMk
      (contDiff_fst.comp contDiff_snd))))).prodMk (contDiff_snd.comp contDiff_snd)
  have hMi : ContDiff ℝ ∞ fun p : ℝ × E31 => Mi p.1 p.2 :=
    (hΘi'.comp ((hw hwo).prodMk (hΘi.comp ((hw hwi).prodMk
      (contDiff_fst.comp contDiff_snd))))).prodMk (contDiff_snd.comp contDiff_snd)
  have hout : ∀ u q, q ∉ (C ∪ C') ×ˢ Icc (-3 / 4 : ℝ) 3 → M u q = q := by
    rintro u ⟨x, t⟩ hq
    rw [mem_prod, not_and_or] at hq
    rcases hq with hx | ht
    · simp only [mem_union, not_or] at hx
      simp only [M, hfix' _ x hx.2, hfix _ x hx.1]
    · have ht' : t ≤ -3 / 4 ∨ 3 ≤ t := by
        rcases lt_or_ge t (-3 / 4) with h | h
        · exact Or.inl h.le
        · exact Or.inr (le_of_lt (not_le.1 fun h' => ht ⟨h, h'⟩))
      simp only [M, innerWeight_eq_zero (ht'.imp_right fun h => by linarith),
        outerWeight_eq_zero (ht'.imp_left fun h => by linarith), mul_zero, h0, h0']
  let G : Set E4 := e ⁻¹' {q | -1 < q.2}
  let Θ₄ : ℝ → E4 → E4 := fun u x => e.symm (M u (e x))
  have hsup : Manifold.IsSupportedFamily G Θ₄ := by
    refine ⟨e.symm.contDiff.comp (hM.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
      fun x => by simp [Θ₄, M, h0, h0'], ⟨fun u x => e.symm (Mi u (e x)),
        e.symm.contDiff.comp (hMi.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
        fun u x => by simp [Θ₄, M, Mi, (hinv _ _).1, (hinv _ _).2, (hinv' _ _).1, (hinv' _ _).2]⟩,
      e.symm '' ((C ∪ C') ×ˢ Icc (-3 / 4 : ℝ) 3),
      ((hC.union hC').prod isCompact_Icc).image e.symm.continuous, ?_, fun u x hx => ?_⟩
    · rintro _ ⟨⟨y, t⟩, hy, rfl⟩
      have := hy.2.1
      show -1 < (e (e.symm (y, t))).2
      rw [e.apply_symm_apply]
      linarith
    · show e.symm (M u (e x)) = x
      rw [hout u _ fun hm => hx ⟨e x, hm, e.symm_apply_apply x⟩, e.symm_apply_apply]
  obtain ⟨R, hR, hReq⟩ := hsup.exists_conj (φ := fun x => radialPoint (e x))
    ((isOpen_lt continuous_const continuous_snd).preimage e.continuous)
    (contDiff_radialPoint.comp e.contDiff).contDiffOn
    (fun x hx y hy h => e.injective (injOn_radialPoint hx hy h)) fun x hx => by
      have hd : fderiv ℝ (fun x => radialPoint (e x)) x =
          (fderiv ℝ radialPoint (e x)).comp (e : E4 →L[ℝ] E31) := by
        rw [show (fun x => radialPoint (e x)) = radialPoint ∘ e from rfl,
          fderiv_comp x (contDiff_radialPoint.differentiable (by simp) _) e.differentiableAt,
          e.fderiv]
      rw [hd]
      have hi : Injective ((fderiv ℝ radialPoint (e x)).comp (e : E4 →L[ℝ] E31)) :=
        (injective_fderiv_radialPoint hx).comp e.injective
      exact ⟨hi, (LinearMap.injective_iff_surjective
        (f := ((fderiv ℝ radialPoint (e x)).comp (e : E4 →L[ℝ] E31)).toLinearMap)).1 hi⟩
  obtain ⟨R', hR', hinvR⟩ := hR.exists_inverse
  let Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4 :=
    ⟨⟨R 1, R' 1, fun x => (hinvR 1 x).1, fun x => (hinvR 1 x).2⟩,
      (hR.contDiff 1).contMDiff, (hR'.contDiff 1).contMDiff⟩
  have happ : ∀ q : E31, -1 < q.2 → Φ (radialPoint q) = radialPoint
      (Θ (innerWeight q.2) (Θ' (outerWeight q.2) q.1), q.2) := fun q hq => by
    show R 1 (radialPoint q) = _
    simpa [Θ₄, M] using hReq 1 (e.symm q) (by show -1 < (e (e.symm q)).2; simpa using hq)
  have hcases : ∀ y : E4, (∃ q : E31, -1 < q.2 ∧ radialPoint q = y) ∨ Φ y = y := fun y => by
    by_cases hm : y ∈ (fun x => radialPoint (e x)) '' G
    · obtain ⟨x, hx, rfl⟩ := hm
      exact Or.inl ⟨e x, hx, rfl⟩
    · exact Or.inr (hR.eq_of_notMem 1 hm)
  have hsmul : ∀ (p : S3) (ρ : ℝ), 0 < ρ → (p = Knot.spherePole ∧ Φ (ρ • (p : E4)) = ρ • (p : E4))
      ∨ ∃ x, Knot.stereoInv x = p ∧ Φ (ρ • (p : E4)) =
        ρ • (Knot.stereoInv (Θ (innerWeight (2 * ρ - 1)) (Θ' (outerWeight (2 * ρ - 1)) x)) : E4) :=
    fun p ρ hρ => by
      by_cases hp : p = Knot.spherePole
      · subst hp
        refine Or.inl ⟨rfl, (hcases _).resolve_left ?_⟩
        rintro ⟨q, hq, e⟩
        refine apply_three_radialPoint_ne hq ?_
        rw [e, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le,
          PiLp.smul_apply, smul_eq_mul, show (Knot.spherePole : E4) 3 = 1 by simp [Knot.spherePole],
          mul_one]
      · obtain ⟨x, rfl⟩ := exists_stereoInv_eq hp
        refine Or.inr ⟨x, rfl, ?_⟩
        have h := happ (x, 2 * ρ - 1) (by linarith)
        simpa only [radialPoint, show (1 + (2 * ρ - 1)) / 2 = ρ by ring] using h
  have hsurj : ∀ {F : ℝ → E3 → E3}, Manifold.IsSupportedFamily univ F → Surjective (F 1) :=
    fun hF => (hF.bijective 1).2
  refine ⟨Φ, fun y => ?_, fun p ρ hρ => ?_, fun p ρ hρ => ?_, fun y hy => ?_, fun y hy hΦy => ?_⟩
  · rcases hcases y with ⟨q, hq, rfl⟩ | h
    · rw [happ q hq, norm_radialPoint (by exact hq.le), norm_radialPoint hq.le]
    · rw [h]
  · rcases hsmul p ρ (by linarith [hρ.1]) with ⟨rfl, h⟩ | ⟨x, rfl, h⟩
    · rw [h, apply_spherePole_eq (hsurj hΘ) hΞ]
    · rw [h, hΞ, innerWeight_eq_one (by linarith [hρ.1]) (by linarith [hρ.2]),
        outerWeight_eq_zero (Or.inl (by linarith [hρ.2])), h0']
  · rcases hsmul p ρ (by linarith [hρ.1]) with ⟨rfl, h⟩ | ⟨x, rfl, h⟩
    · rw [h, apply_spherePole_eq (hsurj hΘ') hΞ']
    · rw [h, hΞ', outerWeight_eq_one (by linarith [hρ.1]) (by linarith [hρ.2]),
        innerWeight_eq_zero (Or.inr (by linarith [hρ.1])), h0]
  · rcases hcases y with ⟨q, hq, rfl⟩ | h
    · rw [norm_radialPoint hq.le] at hy
      rw [happ q hq, innerWeight_eq_zero (Or.inr (by linarith [hy.1])),
        outerWeight_eq_zero (Or.inl (by linarith [hy.2])), h0', h0]
    · exact h
  · rcases hcases (Φ y) with ⟨q, hq, e⟩ | h
    · exact apply_three_radialPoint_ne hq (e ▸ hΦy)
    · exact hy (Φ.injective h ▸ hΦy)

/-- **The moved diagram.** -/
theorem Diagram.exists_pushed {K K' K₁ K₁' : SphereLink} (D : Diagram (fun _ : Unit => K) K')
    {r : ℝ} (hr : 0 < r) (hb : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r • p)
    (Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4) (hn : ∀ y, ‖Φ y‖ = ‖y‖)
    (hΦr : ∀ p : S3, Φ (r • (p : E4)) = r • (Ξ p : E4)) (hΦ1 : ∀ p : S3, Φ p = Ξ' p)
    (hK : K.IsMappedTo Ξ K₁) (hK' : K'.IsMappedTo Ξ' K₁') :
    ∃ E : Diagram (fun _ : Unit => K₁) K₁',
      E.ball = D.ball ∧ E.surface = D.surface.push Φ := by
  have hn' : ∀ y, ‖Φ.symm y‖ = ‖y‖ := fun y => by rw [← hn (Φ.symm y), Φ.apply_symm_apply]
  have hΦr' : ∀ p : S3, Φ.symm (r • (p : E4)) = r • (Ξ.symm p : E4) := fun p => by
    conv_lhs => rw [← Ξ.apply_symm_apply p, ← hΦr]
    rw [Φ.symm_apply_apply]
  have hΦ1' : ∀ p : S3, Φ.symm ((1 : ℝ) • (p : E4)) = (1 : ℝ) • (Ξ'.symm p : E4) := fun p => by
    conv_lhs => rw [one_smul, ← Ξ'.apply_symm_apply p, ← hΦ1]
    rw [Φ.symm_apply_apply, one_smul]
  have hbs : (D.ball ()).sphereMap = fun q : S3 => r • (q : E4) :=
    funext fun q => hb q (sphere_subset_closedBall q.2)
  have himg : (D.ball ()).image = closedBall 0 r := by
    rw [Ball.image, image_congr hb, image_smul, smul_closedBall r (0 : E4) zero_le_one]
    simp [abs_of_pos hr]
  have hball : Φ '' closedBall (0 : E4) r = closedBall 0 r := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ?_) fun x hx =>
      ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
    · simpa [mem_closedBall_zero_iff, hn] using hx
    · simpa [mem_closedBall_zero_iff, hn'] using hx
  have hU : ∀ Q : Set S3, (⋃ u, (D.ball u).sphereMap '' Q) = (D.ball ()).sphereMap '' Q :=
    fun Q => by
      show (⋃ _ : Unit, (D.ball ()).sphereMap '' Q) = _
      exact iUnion_const _
  refine ⟨{
    ball := D.ball
    surface := D.surface.push Φ
    disjoint' := fun i j h => absurd (Subsingleton.elim i j) h
    inter_image' := fun _ => by
      change Φ '' D.surface.carrier ∩ (D.ball ()).image = _
      rw [himg, ← hball, ← image_inter (f := ⇑Φ) Φ.injective, ← himg, D.inter_image' (), hbs,
        OrientedFramedLink.carrier_eq_image hK, image_image, image_image]
      exact image_congr fun q _ => hΦr q
    crosses' := fun _ => (D.crosses' ()).symm_push_sphere (Φ := Φ.symm) hr hΦr' hn' hb hK.symm
    image_subset' := D.image_subset'
    carrier_subset' := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [mem_closedBall_zero_iff, hn] using D.carrier_subset' hx
    crosses_standard' := D.crosses_standard'.symm_push_sphere (Φ := Φ.symm) one_pos hΦ1' hn'
      (fun p _ => (one_smul ℝ p).symm) hK'.symm
    boundary_eq' := by
      change Φ '' D.surface.boundary = _
      rw [D.boundary_eq', hU, hU, image_union, hbs, OrientedFramedLink.carrier_eq_image hK,
        OrientedFramedLink.carrier_eq_image hK', image_image, image_image, image_image,
        image_image]
      exact congrArg₂ (· ∪ ·) (image_congr fun q _ => hΦ1 q) (image_congr fun q _ => hΦr q) },
    rfl, rfl⟩

end Lasagna

end
