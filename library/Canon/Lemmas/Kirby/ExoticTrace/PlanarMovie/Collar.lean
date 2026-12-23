/-
Collars of the boundary circles of a planar surface below a level, and the links just below it.
-/
import Canon.Lemmas.Analysis.ImplicitSmooth
import Canon.Lemmas.Kirby.ExoticTrace.PlanarMovie.Domain
import Canon.Lemmas.Knot.OrientedImage

/-!
# The levels just below the boundary of a planar surface

The height of a planar surface below the level `1 / 2` decreases strictly with the depth, the
distance to a boundary circle, as long as the depth is small.  So a level close enough to `1 / 2`
meets the holed disc in one closed curve in each collar, a graph over the angle, and the link it
gives in `ℝ³` is carried to the boundary link by an isotopy through the levels in between.

## Main definitions

* `Kirby.ExoticTrace.collarPoint`: depth and angle as coordinates next to a boundary circle.
* `Kirby.ExoticTrace.IsCollarWidth`: a width of disjoint collars where the height decreases.

## Main results

* `Kirby.ExoticTrace.IsPlanarEmbedding.exists_collar`: the levels just below `1 / 2`.
* `Kirby.ExoticTrace.IsPlanarEmbedding.exists_forall_isotopic`: their links are isotopic to the
  boundary link.
-/

open Set Metric Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Kirby.ExoticTrace

variable {m : ℕ} {c : Fin m → ℂ} {r : Fin m → ℝ}

/-- The point at depth `p.1` and angle `p.2` next to the boundary circle `l` of a holed disc:
depth counts towards the inside, and depth zero is `holeCircle`. -/
def collarPoint (c : Fin m → ℂ) (r : Fin m → ℝ) : Fin (m + 1) → ℝ × ℝ → ℂ :=
  Fin.cons (fun p => ((1 - p.1 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I))
    fun j p => c j + ((r j + p.1 : ℝ) : ℂ) * Complex.exp (-(p.2 * Complex.I))

/-- The direction of increasing depth at the angle `θ` of the boundary circle `l`. -/
def collarNormal (l : Fin (m + 1)) (θ : ℝ) : ℂ :=
  Fin.cases (-Complex.exp (θ * Complex.I)) (fun _ => Complex.exp (-(θ * Complex.I))) l

/-- The radius of the circle of depth `u` next to the boundary circle `l`. -/
def collarRadius (r : Fin m → ℝ) (l : Fin (m + 1)) (u : ℝ) : ℝ :=
  Fin.cases (1 - u) (fun j => r j + u) l

theorem collarPoint_zero (p : ℝ × ℝ) :
    collarPoint c r 0 p = ((1 - p.1 : ℝ) : ℂ) * Complex.exp (p.2 * Complex.I) := rfl

theorem collarPoint_succ (j : Fin m) (p : ℝ × ℝ) :
    collarPoint c r j.succ p = c j + ((r j + p.1 : ℝ) : ℂ) * Complex.exp (-(p.2 * Complex.I)) :=
  congrFun (Fin.cons_succ (α := fun _ => ℝ × ℝ → ℂ) _ _ _) p

theorem collarPoint_depth_zero (l : Fin (m + 1)) (θ : ℝ) :
    collarPoint c r l (0, θ) = holeCircle c r l θ := by
  induction l using Fin.cases <;> simp [collarPoint, holeCircle]

theorem contDiff_collarPoint (l : Fin (m + 1)) : ContDiff ℝ ∞ (collarPoint c r l) := by
  have he : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((p.2 : ℂ)) * Complex.I :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const
  induction l using Fin.cases with
  | zero =>
    exact (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul he.cexp
  | succ j =>
    rw [show collarPoint c r j.succ = _ from funext (collarPoint_succ j)]
    exact contDiff_const.add
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst)).mul he.neg.cexp)

theorem collarPoint_add_two_pi (l : Fin (m + 1)) (u θ : ℝ) :
    collarPoint c r l (u, θ + 2 * Real.pi) = collarPoint c r l (u, θ) := by
  have h : Complex.exp ((θ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  induction l using Fin.cases with
  | zero => simp only [collarPoint_zero, h]
  | succ j => simp only [collarPoint_succ, Complex.exp_neg, h]

theorem collarNormal_add_two_pi (l : Fin (m + 1)) (θ : ℝ) :
    collarNormal l (θ + 2 * Real.pi) = collarNormal l θ := by
  have h : Complex.exp ((θ + 2 * Real.pi : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  induction l using Fin.cases <;> simp only [collarNormal, Fin.cases_zero, Fin.cases_succ,
    Complex.exp_neg, h]

theorem continuous_collarNormal (l : Fin (m + 1)) : Continuous (collarNormal (m := m) l) := by
  unfold collarNormal
  induction l using Fin.cases <;> simp only [Fin.cases_zero, Fin.cases_succ] <;> fun_prop

theorem hasDerivAt_collarPoint_fst (l : Fin (m + 1)) (u θ : ℝ) :
    HasDerivAt (fun u => collarPoint c r l (u, θ)) (collarNormal l θ) u := by
  induction l using Fin.cases with
  | zero =>
    have h := ((hasDerivAt_id u).const_sub 1).ofReal_comp.mul_const (Complex.exp (θ * Complex.I))
    simpa [collarPoint_zero, collarNormal] using h
  | succ j =>
    have h := (((hasDerivAt_id u).const_add (r j)).ofReal_comp.mul_const
      (Complex.exp (-(θ * Complex.I)))).const_add (c j)
    simpa [collarPoint_succ, collarNormal] using h

theorem hasDerivAt_collarPoint_snd (l : Fin (m + 1)) (u θ : ℝ) :
    HasDerivAt (fun θ => collarPoint c r l (u, θ))
      (-((collarRadius r l u : ℂ) * (Complex.I * collarNormal l θ))) θ := by
  have he : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
  induction l using Fin.cases with
  | zero =>
    have h := he.cexp.const_mul ((1 - u : ℝ) : ℂ)
    simp only [collarPoint_zero, collarNormal, collarRadius, Fin.cases_zero]
    exact h.congr_deriv (by ring)
  | succ j =>
    have h := (he.neg.cexp.const_mul ((r j + u : ℝ) : ℂ)).const_add (c j)
    simp only [collarPoint_succ, collarNormal, collarRadius, Fin.cases_succ]
    exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)

/-- `η` is a width of collars of the boundary circles: up to this depth the collars are disjoint
and the height `h` decreases with the depth, also slightly outside the holed disc. -/
structure IsCollarWidth (c : Fin m → ℂ) (r : Fin m → ℝ) (h : ℂ → ℝ) (η : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < η
  /-- The circles of depth up to `η` on either side are circles. -/
  radius_pos : ∀ l, ∀ u ∈ Icc (-η) η, 0 < collarRadius r l u
  /-- The collars of the holes keep away from the collar of the unit circle. -/
  norm_add_lt : ∀ j, ‖c j‖ + r j + η < 1 - η
  /-- The collars of two holes keep away from each other. -/
  add_lt_dist : Pairwise fun i j => r i + η + (r j + η) < dist (c i) (c j)
  /-- The height decreases with the depth. -/
  deriv_neg : ∀ l, ∀ u ∈ Icc (-η) η, ∀ θ,
    fderiv ℝ h (collarPoint c r l (u, θ)) (collarNormal l θ) < 0

theorem IsRoundHoledDisc.norm_add_lt (hd : IsRoundHoledDisc c r) (j : Fin m) :
    ‖c j‖ + r j < 1 := by
  have hr := hd.pos j
  rcases eq_or_ne (c j) 0 with h0 | h0
  · have := hd.subset j (show ((r j : ℝ) : ℂ) ∈ closedBall (c j) (r j) by
      simp [h0, abs_of_pos hr])
    simpa [h0, abs_of_pos hr] using this
  · have hn : 0 < ‖c j‖ := norm_pos_iff.2 h0
    have := hd.subset j (show c j + ((r j / ‖c j‖ : ℝ) : ℂ) * c j ∈ closedBall (c j) (r j) by
      rw [mem_closedBall, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne'])
    rw [mem_ball_zero_iff, show c j + ((r j / ‖c j‖ : ℝ) : ℂ) * c j =
      ((1 + r j / ‖c j‖ : ℝ) : ℂ) * c j by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hn.ne'] at this
    exact this

variable {f : ℂ → EuclideanSpace ℝ (Fin 3)} {h : ℂ → ℝ} {η : ℝ}

namespace IsPlanarEmbedding

/-- A planar surface below the level `1 / 2` has a width of collars. -/
theorem exists_collarWidth (hP : IsPlanarEmbedding c r f h) :
    ∃ η, IsCollarWidth c r h η := by
  have hcont : ∀ l : Fin (m + 1), Continuous fun p : ℝ × ℝ =>
      fderiv ℝ h (collarPoint c r l p) (collarNormal l p.2) := fun l =>
    ((hP.contDiff_height.continuous_fderiv (by simp)).comp
      (contDiff_collarPoint l).continuous).clm_apply
      ((continuous_collarNormal l).comp continuous_snd)
  have hneg : ∀ l : Fin (m + 1), ∀ θ : ℝ,
      fderiv ℝ h (collarPoint c r l (0, θ)) (collarNormal l θ) < 0 := by
    intro l θ
    induction l using Fin.cases with
    | zero =>
      have h1 := hP.outward_zero _ (show collarPoint c r 0 (0, θ) ∈ sphere (0 : ℂ) 1 by
        simp [collarPoint_zero, Complex.norm_exp_ofReal_mul_I])
      have e : collarNormal (m := m) 0 θ = -collarPoint c r 0 (0, θ) := by
        simp [collarPoint_zero, collarNormal]
      rw [e, map_neg]
      linarith
    | succ j =>
      have hr := hP.holed.pos j
      have h1 := hP.outward_succ j _ (show collarPoint c r j.succ (0, θ) ∈ sphere (c j) (r j) by
        simp [collarPoint_succ, abs_of_pos hr, Complex.norm_exp])
      have e : collarPoint c r j.succ (0, θ) - c j = r j • collarNormal j.succ θ := by
        simp [collarPoint_succ, collarNormal, Complex.real_smul]
      rw [e, map_smul, smul_eq_mul] at h1
      nlinarith
  have h1 : ∀ l : Fin (m + 1), ∀ᶠ u in 𝓝 (0 : ℝ), ∀ θ ∈ Icc 0 (2 * Real.pi),
      fderiv ℝ h (collarPoint c r l (u, θ)) (collarNormal l θ) < 0 := fun l =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      (hcont l).continuousAt.eventually (gt_mem_nhds (hneg l θ))
  have h2 : ∀ l : Fin (m + 1), ∀ᶠ u in 𝓝 (0 : ℝ), 0 < collarRadius r l u := by
    intro l
    induction l using Fin.cases with
    | zero =>
      exact ((continuous_const.sub continuous_id).tendsto' 0 1 (by simp)).eventually
        (lt_mem_nhds one_pos)
    | succ j =>
      exact ((continuous_const.add continuous_id).tendsto' 0 (r j) (by simp)).eventually
        (lt_mem_nhds (hP.holed.pos j))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 ((eventually_all.2 h1).and (eventually_all.2 h2))
  have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), η < ε ∧ (∀ j, ‖c j‖ + r j + η < 1 - η) ∧
      ∀ i j, i ≠ j → r i + η + (r j + η) < dist (c i) (c j) := by
    refine (gt_mem_nhds hε).and ((eventually_all.2 fun j => ?_).and
      (eventually_all.2 fun i => eventually_all.2 fun j => ?_))
    · exact ((by fun_prop : Continuous fun η : ℝ => ‖c j‖ + r j + η).tendsto 0).eventually_lt
        ((by fun_prop : Continuous fun η : ℝ => 1 - η).tendsto 0)
        (by simpa using hP.holed.norm_add_lt j)
    · rcases eq_or_ne i j with hij | hij
      · exact .of_forall fun _ hne => absurd hij hne
      · refine (((by fun_prop : Continuous fun η : ℝ => r i + η + (r j + η)).tendsto
          0).eventually (gt_mem_nhds ?_)).mono fun _ h _ => h
        simpa using (disjoint_closedBall_closedBall_iff (hP.holed.pos i).le
          (hP.holed.pos j).le).1 (hP.holed.disjoint hij)
  obtain ⟨η, ⟨hηε, hn, hdist⟩, hη0⟩ :=
    ((h3.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin :
      ∀ᶠ η in 𝓝[>] (0 : ℝ), _ ∧ η ∈ Ioi 0).exists
  have hlt : ∀ u ∈ Icc (-η) η, dist u 0 < ε := fun u hu => by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.2 hu).trans_lt hηε
  refine ⟨η, hη0, fun l u hu => (hε' (hlt u hu)).2 l, hn, fun i j hij => hdist i j hij,
    fun l u hu θ => ?_⟩
  obtain ⟨θ', hθ', he⟩ := (show Function.Periodic (fun θ =>
      fderiv ℝ h (collarPoint c r l (u, θ)) (collarNormal l θ)) (2 * Real.pi) from fun t => by
    simp only [collarPoint_add_two_pi, collarNormal_add_two_pi]).exists_mem_Ico₀ Real.two_pi_pos θ
  exact he.trans_lt ((hε' (hlt u hu)).1 l θ' (Ico_subset_Icc_self hθ'))

end IsPlanarEmbedding

namespace IsCollarWidth

/-- The height increases outwards in the collar of the unit circle. -/
theorem outward_zero (hw : IsCollarWidth c r h η) {z : ℂ} (hz : |‖z‖ - 1| ≤ η) :
    0 < fderiv ℝ h z z := by
  obtain ⟨h1, h2⟩ := abs_le.1 hz
  have hu : (1 - ‖z‖) ∈ Icc (-η) η := ⟨by linarith, by linarith⟩
  have hR : 0 < ‖z‖ := by simpa [collarRadius] using hw.radius_pos 0 _ hu
  have e : collarPoint c r 0 (1 - ‖z‖, z.arg) = z := by
    simp [collarPoint_zero, Complex.norm_mul_exp_arg_mul_I]
  have hd := hw.deriv_neg 0 _ hu z.arg
  rw [e] at hd
  have e' : z = (-‖z‖) • collarNormal (m := m) 0 z.arg := by
    simp [collarNormal, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  conv_rhs => enter [2]; rw [e']
  rw [map_smul, smul_eq_mul]
  nlinarith

/-- The height increases into every hole in its collar. -/
theorem outward_succ (hw : IsCollarWidth c r h η) (j : Fin m) {z : ℂ}
    (hz : |‖z - c j‖ - r j| ≤ η) : fderiv ℝ h z (z - c j) < 0 := by
  have hu : ‖z - c j‖ - r j ∈ Icc (-η) η := abs_le.1 hz
  have hR : 0 < ‖z - c j‖ := by simpa [collarRadius] using hw.radius_pos j.succ _ hu
  have e : collarPoint c r j.succ (‖z - c j‖ - r j, -(z - c j).arg) = z := by
    simp [collarPoint_succ, Complex.norm_mul_exp_arg_mul_I]
  have hd := hw.deriv_neg j.succ _ hu (-(z - c j).arg)
  rw [e] at hd
  have e' : z - c j = ‖z - c j‖ • collarNormal j.succ (-(z - c j).arg) := by
    simp [collarNormal, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]
  conv_lhs => enter [2]; rw [e']
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg hR hd

theorem norm_collarPoint_zero (hw : IsCollarWidth c r h η) {u : ℝ} (hu : u ∈ Icc 0 η) (θ : ℝ) :
    ‖collarPoint c r 0 (u, θ)‖ = 1 - u := by
  have hR := hw.radius_pos 0 u ⟨by linarith [hu.1, hw.pos], hu.2⟩
  simp only [collarRadius, Fin.cases_zero] at hR
  simp [collarPoint_zero, Complex.norm_exp_ofReal_mul_I, abs_of_pos hR, -Complex.ofReal_sub]

theorem dist_collarPoint_succ (hw : IsCollarWidth c r h η) {u : ℝ} (hu : u ∈ Icc 0 η) (j : Fin m)
    (θ : ℝ) : dist (collarPoint c r j.succ (u, θ)) (c j) = r j + u := by
  have hR := hw.radius_pos j.succ u ⟨by linarith [hu.1, hw.pos], hu.2⟩
  simp only [collarRadius, Fin.cases_succ] at hR
  simp [collarPoint_succ, Complex.norm_exp, abs_of_pos hR, -Complex.ofReal_add]

/-- The collar of a hole lies inside the circle of depth `η` of the unit circle. -/
theorem norm_lt (hw : IsCollarWidth c r h η) {j : Fin m} {z : ℂ} (hz : dist z (c j) ≤ r j + η) :
    ‖z‖ < 1 - η := by
  have := hw.norm_add_lt j
  calc ‖z‖ = dist z 0 := (dist_zero_right z).symm
    _ ≤ dist z (c j) + dist (c j) 0 := dist_triangle _ _ _
    _ < 1 - η := by rw [dist_zero_right]; linarith

/-- The collars lie in the holed disc. -/
theorem collarPoint_mem (hw : IsCollarWidth c r h η) (l : Fin (m + 1)) {u : ℝ} (hu : u ∈ Icc 0 η)
    (θ : ℝ) : collarPoint c r l (u, θ) ∈ roundHoledDisc c r := by
  refine ⟨?_, fun hmem => ?_⟩
  · rw [mem_closedBall, dist_zero_right]
    induction l using Fin.cases with
    | zero => rw [hw.norm_collarPoint_zero hu]; linarith [hu.1]
    | succ j =>
      have := hw.norm_lt (j := j) (z := collarPoint c r j.succ (u, θ))
        (by rw [hw.dist_collarPoint_succ hu]; linarith [hu.2])
      linarith [hw.pos]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    rw [mem_ball] at hi
    have hi' : dist (collarPoint c r l (u, θ)) (c i) ≤ r i + η := by linarith [hw.pos]
    induction l using Fin.cases with
    | zero =>
      have := hw.norm_lt hi'
      rw [hw.norm_collarPoint_zero hu] at this
      linarith [hu.2]
    | succ j =>
      rcases eq_or_ne i j with rfl | hij
      · rw [hw.dist_collarPoint_succ hu] at hi
        linarith [hu.1]
      · have h1 := hw.add_lt_dist hij
        have h2 := dist_triangle_left (c i) (c j) (collarPoint c r j.succ (u, θ))
        rw [hw.dist_collarPoint_succ hu] at h2
        linarith [hu.2]

/-- Depth and angle up to whole turns are coordinates on the disjoint collars. -/
theorem collarPoint_inj (hw : IsCollarWidth c r h η) {l l' : Fin (m + 1)} {u u' θ θ' : ℝ}
    (hu : u ∈ Icc 0 η) (hu' : u' ∈ Icc 0 η)
    (he : collarPoint c r l (u, θ) = collarPoint c r l' (u', θ')) :
    l = l' ∧ u = u' ∧ ∃ k : ℤ, θ - θ' = k * (2 * Real.pi) := by
  have cross : ∀ (j : Fin m) (a b : ℝ), a ∈ Icc 0 η → b ∈ Icc 0 η → ∀ s t : ℝ,
      collarPoint c r 0 (a, s) ≠ collarPoint c r j.succ (b, t) := by
    intro j a b ha hb s t he
    have h1 := hw.norm_lt (j := j) (z := collarPoint c r j.succ (b, t))
      (by rw [hw.dist_collarPoint_succ hb]; linarith [hb.2])
    rw [← he, hw.norm_collarPoint_zero ha] at h1
    linarith [ha.2]
  have hperiod : ∀ s t : ℝ, Complex.exp (s * Complex.I) = Complex.exp (t * Complex.I) →
      ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    intro s t hst
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hst
    exact ⟨k, by have := congrArg Complex.im hk; simp at this; linarith⟩
  induction l using Fin.cases with
  | zero =>
    induction l' using Fin.cases with
    | succ j => exact absurd he (cross j u u' hu hu' θ θ')
    | zero =>
      have hR := hw.radius_pos 0 u' ⟨by linarith [hu'.1, hw.pos], hu'.2⟩
      have h1 := congrArg norm he
      rw [hw.norm_collarPoint_zero hu, hw.norm_collarPoint_zero hu'] at h1
      have h2 : u = u' := by linarith
      subst h2
      exact ⟨rfl, rfl, hperiod θ θ'
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by simpa [collarRadius] using hR.ne')) he)⟩
  | succ i =>
    induction l' using Fin.cases with
    | zero => exact absurd he.symm (cross i u' u hu' hu θ' θ)
    | succ j =>
      have hij : i = j := by
        by_contra hne
        have h1 := hw.add_lt_dist hne
        have h2 := dist_triangle_left (c i) (c j) (collarPoint c r i.succ (u, θ))
        have h3 : dist (collarPoint c r i.succ (u, θ)) (c j) = r j + u' := by
          rw [he, hw.dist_collarPoint_succ hu']
        rw [hw.dist_collarPoint_succ hu, h3] at h2
        linarith [hu.2, hu'.2]
      subst hij
      have hR := hw.radius_pos i.succ u' ⟨by linarith [hu'.1, hw.pos], hu'.2⟩
      have h1 := congrArg (dist · (c i)) he
      simp only [hw.dist_collarPoint_succ hu, hw.dist_collarPoint_succ hu'] at h1
      have h2 : u = u' := by linarith
      subst h2
      rw [collarPoint_succ, collarPoint_succ, add_right_inj] at he
      have he' := mul_left_cancel₀
        (Complex.ofReal_ne_zero.2 (by simpa [collarRadius] using hR.ne')) he
      obtain ⟨k, hk⟩ := hperiod (-θ) (-θ') (by simpa [neg_mul] using he')
      exact ⟨rfl, rfl, -k, by push_cast; linarith⟩

/-- The height is a strictly decreasing function of the depth. -/
theorem strictAntiOn (hw : IsCollarWidth c r h η) (hh : ContDiff ℝ ∞ h) (l : Fin (m + 1))
    (θ : ℝ) : StrictAntiOn (fun u => h (collarPoint c r l (u, θ))) (Icc (-η) η) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (hh.continuous.comp
    ((contDiff_collarPoint l).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn fun u hu => ?_
  rw [interior_Icc] at hu
  have hd : HasDerivAt (fun u => h (collarPoint c r l (u, θ)))
      (fderiv ℝ h (collarPoint c r l (u, θ)) (collarNormal l θ)) u :=
    (hh.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u
      (hasDerivAt_collarPoint_fst l u θ)
  rw [hd.deriv]
  exact hw.deriv_neg l u (Ioo_subset_Icc_self hu) θ

end IsCollarWidth

/-- A point of the holed disc outside the circles of depth `η` lies in a collar. -/
theorem exists_collarPoint {z : ℂ} (hz : z ∈ roundHoledDisc c r)
    (hne : z ∉ closedBall (0 : ℂ) (1 - η) \ ⋃ j, ball (c j) (r j + η)) :
    ∃ l θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ) := by
  obtain ⟨hz1, hz2⟩ := hz
  rw [mem_closedBall, dist_zero_right] at hz1
  by_cases hout : ‖z‖ ≤ 1 - η
  · obtain ⟨j, hj⟩ : ∃ j, z ∈ ball (c j) (r j + η) := by
      by_contra hc
      exact hne ⟨by simpa using hout, by simpa using hc⟩
    refine ⟨j.succ, -(z - c j).arg, ‖z - c j‖ - r j, ⟨?_, ?_⟩, ?_⟩
    · have : ¬ dist z (c j) < r j := fun h => hz2 (mem_iUnion.2 ⟨j, h⟩)
      rw [Complex.dist_eq] at this
      linarith
    · rw [mem_ball, Complex.dist_eq] at hj
      linarith
    · simp [collarPoint_succ, Complex.norm_mul_exp_arg_mul_I]
  · exact ⟨0, z.arg, 1 - ‖z‖, ⟨by linarith, by linarith⟩,
      by simp [collarPoint_zero, Complex.norm_mul_exp_arg_mul_I]⟩

namespace IsPlanarEmbedding

/-- The levels within `δ` of `1 / 2` are crossed between the depths `-η` and `η`, and no point
below the circles of depth `η` reaches them. -/
theorem exists_levelMargin (hP : IsPlanarEmbedding c r f h) (hw : IsCollarWidth c r h η) :
    ∃ δ > 0, (∀ l θ, h (collarPoint c r l (η, θ)) + δ ≤ 1 / 2) ∧
      (∀ l θ, 1 / 2 + δ ≤ h (collarPoint c r l (-η, θ))) ∧
      ∀ z ∈ closedBall (0 : ℂ) (1 - η) \ ⋃ j, ball (c j) (r j + η), h z + δ ≤ 1 / 2 := by
  have hη := hw.pos
  have key : ∀ φ : ℂ → ℝ, Continuous φ → ∀ (l : Fin (m + 1)) (u : ℝ),
      (∀ θ, 1 / 2 < φ (collarPoint c r l (u, θ))) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ θ, 1 / 2 + δ ≤ φ (collarPoint c r l (u, θ)) := by
    intro φ hφ l u hlt
    have hc : Continuous fun θ => φ (collarPoint c r l (u, θ)) :=
      hφ.comp ((contDiff_collarPoint l).continuous.comp (continuous_const.prodMk continuous_id))
    obtain ⟨a, ha, hle⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_forall_le'
      hc.continuousOn fun θ _ => hlt θ
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 ha))] with δ hδ θ
    obtain ⟨θ', hθ', he⟩ := (show Function.Periodic (fun θ => φ (collarPoint c r l (u, θ)))
        (2 * Real.pi) from fun t => by
      simp only [collarPoint_add_two_pi]).exists_mem_Ico₀ Real.two_pi_pos θ
    linarith [hle θ' (Ico_subset_Icc_self hθ'), he.le, he.ge]
  have h0 : ∀ l θ, h (collarPoint c r l (0, θ)) = 1 / 2 := fun l θ => by
    rw [collarPoint_depth_zero, hP.apply_holeCircle]
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l θ, 1 / 2 + δ ≤ 1 - h (collarPoint c r l (η, θ)) :=
    eventually_all.2 fun l => key (fun z => 1 - h z) (continuous_const.sub
      hP.contDiff_height.continuous) l η fun θ => by
        have := hw.strictAntiOn hP.contDiff_height l θ ⟨by linarith, hη.le⟩
          ⟨by linarith, le_rfl⟩ hη
        simp only [h0] at this
        linarith
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l θ, 1 / 2 + δ ≤ h (collarPoint c r l (-η, θ)) :=
    eventually_all.2 fun l => key h hP.contDiff_height.continuous l (-η) fun θ => by
      have := hw.strictAntiOn hP.contDiff_height l θ ⟨le_rfl, by linarith⟩
        ⟨by linarith, hη.le⟩ (neg_lt_zero.2 hη)
      simp only [h0] at this
      exact this
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ∀ z ∈ closedBall (0 : ℂ) (1 - η) \ ⋃ j, ball (c j) (r j + η), h z + δ ≤ 1 / 2 := by
    have hK : IsCompact (closedBall (0 : ℂ) (1 - η) \ ⋃ j, ball (c j) (r j + η)) :=
      (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
    obtain ⟨a, ha, hle⟩ := hK.exists_forall_le' (f := fun z => -h z) (a := -(1 / 2))
      hP.contDiff_height.neg.continuous.continuousOn fun z hz => by
        refine neg_lt_neg (hP.lt_half z ⟨closedBall_subset_ball (by linarith) hz.1, fun hmem => ?_⟩)
        obtain ⟨j, hj⟩ := mem_iUnion.1 hmem
        exact hz.2 (mem_iUnion.2 ⟨j, closedBall_subset_ball (by linarith) hj⟩)
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.2 ha))] with δ hδ z hz
    linarith [hle z hz]
  obtain ⟨δ, ⟨⟨hδ1, hδ2⟩, hδ3⟩, hδ⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
  exact ⟨δ, hδ, fun l θ => by linarith [hδ1 l θ], hδ2, hδ3⟩

/-- The depths of the levels near `1 / 2` depend smoothly on the level and the angle. -/
theorem exists_levelDepth (hP : IsPlanarEmbedding c r f h) (hw : IsCollarWidth c r h η) :
    ∃ δ > 0, ∃ D : Fin (m + 1) → ℝ × ℝ → ℝ,
      (∀ l, ContDiffOn ℝ ∞ (D l) (Ioo (1 / 2 - δ) (1 / 2 + δ) ×ˢ univ)) ∧
      (∀ T ∈ Ioo (1 / 2 - δ) (1 / 2 + δ), ∀ l θ, D l (T, θ) ∈ Ioo (-η) η ∧
        h (collarPoint c r l (D l (T, θ), θ)) = T ∧
        (∀ u ∈ Icc (-η) η, h (collarPoint c r l (u, θ)) = T → u = D l (T, θ)) ∧
        (T ≤ 1 / 2 → 0 ≤ D l (T, θ))) ∧
      ∀ T ∈ Ioo (1 / 2 - δ) (1 / 2), ∀ z ∈ roundHoledDisc c r, h z = T →
        ∃ l θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ) := by
  have hη := hw.pos
  obtain ⟨δ, hδ, hin, hout, hK⟩ := hP.exists_levelMargin hw
  have hanti := fun l θ => hw.strictAntiOn hP.contDiff_height l θ
  have hex : ∀ l (p : ℝ × ℝ), ∃ u, p.1 ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) →
      u ∈ Ioo (-η) η ∧ h (collarPoint c r l (u, p.2)) = p.1 := by
    intro l p
    by_cases hp : p.1 ∈ Ioo (1 / 2 - δ) (1 / 2 + δ)
    · obtain ⟨u, hu, he⟩ := intermediate_value_Ioo' (f := fun u => h (collarPoint c r l (u, p.2)))
        (by linarith : -η ≤ η) (hP.contDiff_height.continuous.comp
          ((contDiff_collarPoint l).continuous.comp
            (continuous_id.prodMk continuous_const))).continuousOn
        (show p.1 ∈ Ioo _ _ from ⟨by linarith [hin l p.2, hp.1], by linarith [hout l p.2, hp.2]⟩)
      exact ⟨u, fun _ => ⟨hu, he⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose D hD using hex
  have huniq : ∀ l (p : ℝ × ℝ), p.1 ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) → ∀ u ∈ Icc (-η) η,
      h (collarPoint c r l (u, p.2)) = p.1 → u = D l p := fun l p hp u hu he =>
    (hanti l p.2).injOn hu (Ioo_subset_Icc_self (hD l p hp).1) (he.trans (hD l p hp).2.symm)
  refine ⟨δ, hδ, D, fun l => ?_, fun T hT l θ => ?_, fun T hT z hz he => ?_⟩
  · rintro ⟨T₀, θ₀⟩ ⟨hT₀, -⟩
    obtain ⟨hu₀, he₀⟩ := hD l (T₀, θ₀) hT₀
    set Φ : (ℝ × ℝ) × ℝ → ℝ := fun q => h (collarPoint c r l (q.2, q.1.2)) - q.1.1 with hΦ
    have hΦc : ContDiff ℝ ∞ Φ := (hP.contDiff_height.comp ((contDiff_collarPoint l).comp
      (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)))).sub (contDiff_fst.comp contDiff_fst)
    have hd : deriv (fun u => Φ ((T₀, θ₀), u)) (D l (T₀, θ₀)) ≠ 0 := by
      have hd : HasDerivAt (fun u => Φ ((T₀, θ₀), u))
          (fderiv ℝ h (collarPoint c r l (D l (T₀, θ₀), θ₀)) (collarNormal l θ₀))
          (D l (T₀, θ₀)) :=
        ((hP.contDiff_height.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
          (hasDerivAt_collarPoint_fst l _ θ₀)).sub_const T₀
      rw [hd.deriv]
      exact (hw.deriv_neg l _ (Ioo_subset_Icc_self hu₀) θ₀).ne
    obtain ⟨ψ, ε, δ', hε, -, -, hψ, hψ0, hψs⟩ := ParametricMorse.exists_contDiff_implicit hΦc
      (sub_eq_zero.2 he₀) hd one_pos
    refine (hψ.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hev : ∀ᶠ p in 𝓝 (T₀, θ₀), ψ p ∈ Ioo (-η) η :=
      hψ.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds (hψ0 ▸ hu₀))
    filter_upwards [hev, ball_mem_nhds _ hε,
      (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hT₀, trivial⟩] with p hp hpε hpT
    exact (huniq l p hpT.1 _ (Ioo_subset_Icc_self hp) (sub_eq_zero.1 (hψs p hpε).2.1)).symm
  · obtain ⟨hu, he⟩ := hD l (T, θ) hT
    refine ⟨hu, he, huniq l (T, θ) hT, fun hT' => ?_⟩
    by_contra hneg
    have := hanti l θ (Ioo_subset_Icc_self hu) ⟨by linarith, hη.le⟩ (not_le.1 hneg)
    simp only [he, collarPoint_depth_zero, hP.apply_holeCircle] at this
    linarith
  · exact exists_collarPoint hz fun hmem => by linarith [hK z hmem, hT.1]

/-- **The levels just below the boundary.**  A level close enough to `1 / 2` lies in the collars
and meets every ray of every collar once; its part in each collar is preconnected. -/
theorem exists_collar (hP : IsPlanarEmbedding c r f h) :
    ∃ η δ : ℝ, IsCollarWidth c r h η ∧ 0 < δ ∧ ∀ T ∈ Ioo (1 / 2 - δ) (1 / 2),
      (∀ z ∈ roundHoledDisc c r, h z = T → ∃ l θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ)) ∧
      ∀ l, (∀ θ, ∃! u, u ∈ Icc 0 η ∧ h (collarPoint c r l (u, θ)) = T) ∧
        IsPreconnected {z | h z = T ∧ ∃ θ, ∃ u ∈ Icc 0 η, z = collarPoint c r l (u, θ)} := by
  obtain ⟨η, hw⟩ := hP.exists_collarWidth
  obtain ⟨δ, hδ, D, hsm, hD, hsurj⟩ := hP.exists_levelDepth hw
  have hη := hw.pos
  refine ⟨η, δ, hw, hδ, fun T hT => ⟨hsurj T hT, fun l => ?_⟩⟩
  have hT' : T ∈ Ioo (1 / 2 - δ) (1 / 2 + δ) := ⟨hT.1, by linarith [hT.2]⟩
  have hmem : ∀ θ, D l (T, θ) ∈ Icc 0 η := fun θ =>
    ⟨(hD T hT' l θ).2.2.2 hT.2.le, (hD T hT' l θ).1.2.le⟩
  have hmono : Icc 0 η ⊆ Icc (-η) η := Icc_subset_Icc (by linarith) le_rfl
  refine ⟨fun θ => ⟨D l (T, θ), ⟨hmem θ, (hD T hT' l θ).2.1⟩,
    fun u hu => (hD T hT' l θ).2.2.1 u (hmono hu.1) hu.2⟩, ?_⟩
  convert isPreconnected_range (f := fun θ => collarPoint c r l (D l (T, θ), θ))
    ((contDiff_collarPoint l).continuous.comp (((hsm l).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) fun θ => ⟨hT', trivial⟩).prodMk continuous_id))
  ext z
  constructor
  · rintro ⟨he, θ, u, hu, rfl⟩
    exact ⟨θ, by rw [(hD T hT' l θ).2.2.1 u (hmono hu) he]⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨(hD T hT' l θ).2.1, θ, _, hmem θ, rfl⟩

end IsPlanarEmbedding

end Kirby.ExoticTrace
