/-
Curves twisted along the lane of a braid as images under a Dehn twist.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Twist
import Canon.Lemmas.Links2.Proofs.DehnTwist.AnnularBand
import Canon.Lemmas.Manifold.EmbeddedFactor

/-!
# Twists along the lane of a braid

On the surface of genus two in the three-sphere, a closed curve that crosses a lane once is twisted
`j` times by running `j` times around the lane while it crosses a thin strip
(`FloerLinks.Greene.Sporadic.twistCurve`). It is the image of the curve under `j` Dehn twists
along an annular band in the lane.

## Main results

* `Published2.Links.LaneTwist.exists_twist`: the twisted curve is the image under a Dehn twist.
-/

open Set Function Topology Manifold3.TunnelOne FloerLinks.Greene.Sporadic
open Knot.SphereTunnel (S3)
open Published2.DehnTwist (AnnularBand Profile)
open Published2.Links.DehnTwist
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.LaneTwist

/-! ### The heights in the strip -/

/-- An increasing smooth function on the line with values between `-1` and `1`. -/
def height (s : ℝ) : ℝ := 2 / π * Real.arctan s

/-- The heights lie between `-1` and `1`. -/
theorem abs_height_lt (s : ℝ) : |height s| < 1 := by
  have h1 := Real.neg_pi_div_two_lt_arctan s
  have h2 := Real.arctan_lt_pi_div_two s
  rw [height, abs_mul, abs_of_pos (by positivity)]
  calc 2 / π * |Real.arctan s| < 2 / π * (π / 2) :=
        mul_lt_mul_of_pos_left (abs_lt.2 ⟨h1, h2⟩) (by positivity)
    _ = 1 := by field_simp

/-- The heights increase. -/
theorem strictMono_height : StrictMono height := fun _ _ h =>
  mul_lt_mul_of_pos_left (Real.arctan_strictMono h) (by positivity)

theorem height_one : height 1 = 1 / 2 := by
  rw [height, Real.arctan_one]
  field_simp
  norm_num

theorem height_neg_one : height (-1) = -(1 / 2) := by
  rw [height, Real.arctan_neg, mul_neg, ← height, height_one]

theorem contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_const.mul Real.contDiff_arctan

theorem hasDerivAt_height (s : ℝ) : HasDerivAt height (2 / π * (1 / (1 + s ^ 2))) s :=
  (Real.hasDerivAt_arctan s).const_mul _

/-- The angle function of the twist. -/
def profile : Profile where
  toFun t := twistStep (height (-2 + t * (2 - -2)))
  contDiff := Real.smoothTransition.contDiff.comp ((contDiff_height.comp
    (contDiff_const.add (contDiff_id.mul contDiff_const))).add contDiff_const)
  monotone s t h := Real.smoothTransition.monotone
    (add_le_add_left (strictMono_height.monotone (by linarith)) _)
  eq_zero := by
    refine ⟨1 / 4, by norm_num, fun t ht => Real.smoothTransition.zero_of_nonpos ?_⟩
    have h := strictMono_height.monotone (show -2 + t * (2 - -2) ≤ -1 by linarith)
    rw [height_neg_one] at h
    linarith
  eq_one := by
    refine ⟨3 / 4, by norm_num, fun t ht => Real.smoothTransition.one_of_one_le ?_⟩
    have h := strictMono_height.monotone (show 1 ≤ -2 + t * (2 - -2) by linarith)
    rw [height_one] at h
    linarith

/-! ### The band -/

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {ι : S → S3} {w : ℕ} {a : ℤ} {n : ℕ} {c : ℝ → S3} {t₀ T₀ κ σ η : ℝ}

/-- The place in the lane of a point of the band. -/
def place (w : ℕ) (σ η : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (w * q.1, σ * (η * height q.2))

/-- The band lies in the thin strip. -/
theorem abs_place_lt (h : IsThin w a n c t₀ T₀ κ σ η) (q : ℝ × ℝ) :
    |(place w σ η q).2| < |σ| * η := by
  refine h.width_mul ?_
  rw [abs_mul, abs_of_pos h.pos]
  exact mul_lt_of_lt_one_right h.pos (abs_height_lt _)

/-- The derivative of the place in the lane. -/
theorem hasFDerivAt_place (q : ℝ × ℝ) : HasFDerivAt (place w σ η)
    (((w : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((σ * (η * (2 / π * (1 / (1 + q.2 ^ 2))))) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
  refine (hasFDerivAt_fst.const_mul (w : ℝ)).prodMk ?_
  exact (((hasDerivAt_height q.2).const_mul η).const_mul σ).comp_hasFDerivAt q
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q))

/-- A map of the plane to a surface in the three-sphere that runs over a thin lane is an annular
band. -/
theorem isAnnularBand [IsManifold (𝓡 2) ∞ S] [T2Space S] (h : IsThin w a n c t₀ T₀ κ σ η)
    (hsm : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (himm : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) ι x)) {e : ℝ × ℝ → S}
    (he : ∀ q, ι (e q) = lanePoint w a n (place w σ η q)) : Canon.IsAnnularBand (𝓡 2) e := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsm' : ContMDiff (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ fun x => (ι x).1 :=
    (contMDiff_coe_sphere (n := 3) (E := EuclideanSpace ℝ (Fin 4))).comp hsm
  have himm' : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (fun x => (ι x).1) x) := fun x => by
    have h1 := mfderiv_comp x (contMDiff_coe_sphere (n := 3) (m := ∞)
      (E := EuclideanSpace ℝ (Fin 4)) |>.mdifferentiableAt (x := ι x) (by simp))
      (hsm.mdifferentiableAt (x := x) (by simp))
    intro u v huv
    refine himm x (injective_mvfderiv_subtypeVal_sphere (n := 3) (ι x) ?_)
    exact (congrArg (fun L => L u) h1).symm.trans (huv.trans (congrArg (fun L => L v) h1))
  have hcd : ContDiff ℝ ∞ fun q => (lanePoint w a n (place w σ η q)).1 :=
    contDiff_iff_contDiffAt.2 fun q => (h.chart _ (abs_place_lt h q)).1.comp q
      ((contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul (contDiff_const.mul
        (contDiff_height.comp contDiff_snd)))).contDiffAt
  have hes : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ e :=
    Manifold.contMDiff_of_comp_embedding hsm' (IsEmbedding.subtypeVal.comp hemb) himm' (by
      simpa only [he] using hcd.contMDiff)
  refine ⟨hes, fun x s => hemb.injective ?_, fun p q hpq => ?_, fun q => ?_⟩
  · rw [he, he]
    refine Eq.trans ?_ (lanePoint_shift h.width_pos _ _ 1)
    simp [place, mul_add]
  · have h1 := (he p).symm.trans ((congrArg ι hpq).trans (he q))
    obtain ⟨h2, m, hm⟩ := h.injOn _ _ (abs_place_lt h p) (abs_place_lt h q) h1
    refine ⟨strictMono_height.injective (mul_left_cancel₀ h.pos.ne'
      (mul_left_cancel₀ h.crossing.slope_ne h2)), -m, ?_⟩
    have hw : (w : ℝ) ≠ 0 := by exact_mod_cast h.width_pos.ne'
    refine mul_left_cancel₀ hw ?_
    push_cast
    simp only [place] at hm
    linarith
  · have hP : (fun q => (lanePoint w a n (place w σ η q)).1) = (fun x => (ι x).1) ∘ e :=
      funext fun q => congrArg Subtype.val (he q).symm
    have h1 := mfderiv_comp q (hsm'.mdifferentiableAt (x := e q) (by simp))
      (hes.mdifferentiableAt (x := q) (by simp))
    rw [← hP, mfderiv_eq_fderiv] at h1
    obtain ⟨hs, hi, -⟩ := h.chart _ (abs_place_lt h q)
    have h2 := ((hs.differentiableAt (by simp)).hasFDerivAt.comp q (hasFDerivAt_place q)).fderiv
    have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q) := fun u v huv => by
      have h3 : fderiv ℝ (fun q => (lanePoint w a n (place w σ η q)).1) q u =
          fderiv ℝ (fun q => (lanePoint w a n (place w σ η q)).1) q v := by
        rw [h1]
        exact congrArg (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (fun x => (ι x).1) (e q)) huv
      have h4 := hi ((congrArg (fun L => L u) h2).symm.trans
        (h3.trans (congrArg (fun L => L v) h2)))
      have hw : (w : ℝ) ≠ 0 := by exact_mod_cast h.width_pos.ne'
      have hd : σ * (η * (2 / π * (1 / (1 + q.2 ^ 2)))) ≠ 0 :=
        mul_ne_zero h.crossing.slope_ne (mul_ne_zero h.pos.ne' (by positivity))
      exact Prod.ext (mul_left_cancel₀ hw (congrArg Prod.fst h4))
        (mul_left_cancel₀ hd (congrArg Prod.snd h4))
    let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e q
    have hdim : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (D : _ →ₗ[ℝ] _))
      hdim).1 hinj⟩

/-- **Twisted curves.** Let a surface be smoothly embedded in the three-sphere as the standard
surface of genus two. Then there is an annular band in the surface, whose core is the lane, such
that for every `j` the curve twisted `j` times along the lane is the image of the curve under `j`
Dehn twists along this band. -/
theorem exists_twist [IsManifold (𝓡 2) ∞ S] [T2Space S] (h : IsThin w a n c t₀ T₀ κ σ η)
    (hsm : ContMDiff (𝓡 2) (𝓡 3) ∞ ι) (hemb : IsEmbedding ι)
    (himm : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 3) ι x)) (hι : range ι = frontier sideOne) :
    ∃ (b : AnnularBand (𝓡 2) S) (f : Profile),
      (∀ y : ℝ, ι (b.core (Circle.exp (2 * π * y))) = lanePoint w a n (w * y, 0)) ∧
        ∀ (j : ℤ) x t, ι x = c t → ι (b.twist f j x) = twistCurve w a n c t₀ T₀ κ σ j η t := by
  have hmem : ∀ q, ∃ x, ι x = lanePoint w a n (place w σ η q) := fun q => by
    rw [← mem_range, hι]
    exact (h.chart _ (abs_place_lt h q)).2.2
  choose e he using hmem
  have hab : (-2 : ℝ) < 2 := by norm_num
  have hb := isAnnularBand h hsm hemb himm he
  refine ⟨closedBand hb hab, profile, fun y => ?_, fun j x t hx => ?_⟩
  · refine (congrArg ι (closedBand_apply hb hab y ⟨1 / 2, by norm_num, by norm_num⟩)).trans
      ((he _).trans (congrArg (lanePoint w a n) (Prod.ext rfl ?_)))
    norm_num [place, height]
  obtain ⟨m, hm⟩ := exists_phase t₀ t
  have hct : c t = c (t₀ + phase t₀ t) := by
    conv_lhs => rw [hm]
    exact h.crossing.periodic.int_mul m _
  by_cases hr : x ∈ range (closedBand hb hab)
  · obtain ⟨⟨z, u⟩, rfl⟩ := hr
    obtain ⟨y, rfl⟩ : ∃ y, Circle.exp (2 * π * y) = z := by
      refine ⟨Complex.arg z / (2 * π), ?_⟩
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
    have hz : profile.annulusTwist j (Circle.exp (2 * π * y), u) =
        (Circle.exp (2 * π * (y + j * profile u)), u) := Prod.ext (by
      change Circle.exp (2 * π * y) * Circle.exp (2 * π * profile u) ^ j = _
      rw [← Circle.exp_intCast_mul, ← Circle.exp_add]
      congr 1
      ring) rfl
    rw [closedBand_apply, he] at hx
    rw [AnnularBand.twist_apply, hz, closedBand_apply, he]
    obtain ⟨k, hk⟩ := h.meet t _ _ (abs_place_lt h _) hx.symm
    have hp : |phase t₀ t| < η := by rwa [phase_eq (hk.trans h.small)]
    rw [hct, h.straight _ hp] at hx
    obtain ⟨h1, l, hl⟩ := h.injOn _ _ (abs_place_lt h _) (h.width_mul hp) hx
    have h2 := mul_left_cancel₀ h.crossing.slope_ne h1
    refine Eq.trans ?_ ((lanePoint_shift h.width_pos _ _ l).trans (if_pos hp).symm)
    have hf : profile u = twistStep (phase t₀ t / η) := by
      rw [← h2, mul_div_cancel_left₀ _ h.pos.ne']
      rfl
    refine congrArg (lanePoint w a n) (Prod.ext ?_ (congrArg (σ * ·) h2))
    simp only [place] at hl
    simp only [place, hf]
    linarith
  · rw [AnnularBand.twist_apply_of_notMem _ _ _ hr, hx, h.twistCurve_eq]
    by_contra hlt
    rw [not_le, lt_div_iff₀ two_pos] at hlt
    have hp : |phase t₀ t| < η := by linarith [abs_nonneg (phase t₀ t)]
    obtain ⟨s, hs, hsp⟩ : phase t₀ t / η ∈ height '' Icc (-2) 2 := by
      refine intermediate_value_Icc hab.le contDiff_height.continuous.continuousOn ?_
      have h1 := strictMono_height (show (-2 : ℝ) < -1 by norm_num)
      have h2 := strictMono_height (show (1 : ℝ) < 2 by norm_num)
      rw [height_neg_one] at h1
      rw [height_one] at h2
      have h3 := abs_lt.1 (show |phase t₀ t / η| < 1 / 2 by
        rw [abs_div, abs_of_pos h.pos, div_lt_iff₀ h.pos]
        linarith)
      exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
    have hw : (w : ℝ) ≠ 0 := by exact_mod_cast h.width_pos.ne'
    refine hr ⟨(Circle.exp (2 * π * ((T₀ + κ * phase t₀ t) / w)), ⟨(s + 2) / 4,
      by linarith [hs.1], by linarith [hs.2]⟩), hemb.injective ?_⟩
    rw [closedBand_apply, he, hx, hct, h.straight _ hp]
    refine congrArg (lanePoint w a n) (Prod.ext (mul_div_cancel₀ _ hw) (congrArg (σ * ·) ?_))
    rw [show -2 + (s + 2) / 4 * (2 - -2) = s by ring, hsp, mul_div_cancel₀ _ h.pos.ne']

end Published2.Links.LaneTwist
