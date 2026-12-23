/-
The ball less the Hopf link and its segment is covered by three simply connected open sets.
-/
import Canon.InstantonFloer.Webs.SharpWeb
import Canon.Lemmas.FundamentalGroup.Sphere

/-!
# The complement of the Hopf link and its segment

The Hopf link and the segment joining its two circles are taken out of the ball about them. What is
left is the union of three simply connected open sets, any two of which meet in finitely many
connected sets. Let `D₁` and `D₂` be the two flat discs bounded by the circles. The first set is the
ball less both discs, which is contracted to a sphere. The second set is the ball slit along its two
planes outside of the discs, and so is the third, which crosses the plane of `D₁` not in this disc
but beyond it. These two are star-shaped.

## Main results

* `FurtherProofs.simplyConnectedSpace_ball_diff`: a ball less a smaller set which is star-shaped
  about the centre is simply connected if the sphere is.
* `FurtherProofs.exists_hopfCover`: the cover by three simply connected open sets.
-/

open Set Metric InstantonWeb

noncomputable section

namespace FurtherProofs

section Radial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {R : ℝ}

/-- A set which is contracted radially to a sphere in it is simply connected if the sphere is. -/
theorem simplyConnectedSpace_of_radial [SimplyConnectedSpace (sphere (0 : E) 1)] (hR : 0 < R)
    (h0 : 0 ∉ U) (hS : sphere 0 R ⊆ U) (hU : ∀ x ∈ U, segment ℝ (R • ‖x‖⁻¹ • x) x ⊆ U) :
    SimplyConnectedSpace U := by
  have hn (x : U) : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 fun h => h0 (h ▸ x.2)
  have hc : Continuous fun x : U => ‖x.1‖⁻¹ := continuous_subtype_val.norm.inv₀ hn
  have hf (x : U) : ‖x.1‖⁻¹ • x.1 ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hn x)]
  have hg (u : sphere (0 : E) 1) : R • u.1 ∈ sphere (0 : E) R := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg hR.le]
  let f : C(U, sphere (0 : E) 1) := ⟨fun x => ⟨_, hf x⟩, by fun_prop⟩
  let g : C(sphere (0 : E) 1, U) := ⟨fun u => ⟨_, hS (hg u)⟩, by fun_prop⟩
  refine (ContinuousMap.HomotopyEquiv.mk f g ⟨{
    toFun := fun q => ⟨(1 - q.1.1) • (g (f q.2)).1 + q.1.1 • q.2.1, hU _ q.2.2
      ⟨_, _, sub_nonneg.2 q.1.2.2, q.1.2.1, sub_add_cancel _ _, rfl⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext ?_
    map_one_left := fun x => Subtype.ext ?_ }⟩ ?_).simplyConnectedSpace
  · simp
  · simp
  · have h : f.comp g = .id _ := ContinuousMap.ext fun u => Subtype.ext (by
      show ‖R • u.1‖⁻¹ • R • u.1 = u.1
      rw [mem_sphere_zero_iff_norm.1 (hg u), inv_smul_smul₀ hR.ne'])
    exact h ▸ .refl _

/-- A ball less a smaller star-shaped set about its centre is simply connected if the sphere is. -/
theorem simplyConnectedSpace_ball_diff [SimplyConnectedSpace (sphere (0 : E) 1)] {D : Set E} {r : ℝ}
    (h0 : 0 ∈ D) (hD : StarConvex ℝ 0 D) (hDR : D ⊆ ball 0 R) (hRr : R < r) :
    SimplyConnectedSpace (ball 0 r \ D : Set E) := by
  have hR : 0 < R := pos_of_mem_ball (hDR h0)
  refine simplyConnectedSpace_of_radial hR (fun h => h.2 h0) (fun x hx => ⟨?_, fun h => ?_⟩)
    fun x hx => ?_
  · rwa [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hx]
  · exact (mem_ball_zero_iff.1 (hDR h)).ne (mem_sphere_zero_iff_norm.1 hx)
  · have hx0 : 0 < ‖x‖ := norm_pos_iff.2 fun h => hx.2 (h ▸ h0)
    have hy : ‖R • ‖x‖⁻¹ • x‖ = R := by
      rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx0.ne', mul_one,
        Real.norm_of_nonneg hR.le]
    refine fun y hyx => ⟨(convex_ball 0 r).segment_subset (by rwa [mem_ball_zero_iff, hy]) hx.1 hyx,
      fun h => hx.2 ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hyx
    have hs : a • R • ‖x‖⁻¹ • x + b • x = (a * R * ‖x‖⁻¹ + b) • x := by
      rw [add_smul, mul_smul, mul_smul]
    have hs0 : 0 ≤ a * R * ‖x‖⁻¹ + b := by positivity
    rw [hs] at h
    have h1 : 1 ≤ a * R * ‖x‖⁻¹ + b := by
      have h2 := mem_ball_zero_iff.1 (hDR h)
      rw [norm_smul, Real.norm_of_nonneg hs0, add_mul, inv_mul_cancel_right₀ hx0.ne'] at h2
      have h3 : ‖x‖ ≤ R := by
        by_contra! h3
        nlinarith
      have h4 : 1 ≤ R * ‖x‖⁻¹ := by rwa [← div_eq_mul_inv, one_le_div hx0]
      nlinarith
    have h5 := hD.smul_mem h (inv_nonneg.2 hs0) (inv_le_one_of_one_le₀ h1)
    rwa [inv_smul_smul₀ (one_pos.trans_le h1).ne'] at h5

end Radial

section Slit

variable {C A : Set Space} {p : Space} {i : Fin 3}

/-- A star-shaped set is slit along a plane through its centre. -/
theorem starConvex_slit (hC : StarConvex ℝ p C) (hA : StarConvex ℝ p A) (hp : p i = 0)
    (hpA : p ∈ A) : StarConvex ℝ p {x ∈ C | x i = 0 → x ∈ A} := by
  intro y hy a b ha hb hab
  refine ⟨hC hy.1 ha hb hab, fun h => ?_⟩
  have h : b * y i = 0 := by simpa [hp] using h
  obtain rfl | h := mul_eq_zero.1 h
  · rw [add_zero] at hab
    rwa [hab, one_smul, zero_smul, add_zero]
  · exact hA (hy.2 h) ha hb hab

/-- An open set is slit along a closed part of a plane. -/
theorem isOpen_slit (hC : IsOpen C) (hA : IsOpen A) : IsOpen {x ∈ C | x i = 0 → x ∈ A} := by
  have h : {x ∈ C | x i = 0 → x ∈ A} = C ∩ ({x | x i ≠ 0} ∪ A) := by
    ext x
    simp [or_iff_not_imp_left]
  rw [h]
  exact hC.inter ((isOpen_ne_fun (by fun_prop) continuous_const).union hA)

/-- A convex set which is slit along two planes is simply connected. -/
theorem isOpen_and_simplyConnectedSpace_slit {B : Set Space} {j : Fin 3} (hC : IsOpen C)
    (hC' : Convex ℝ C) (hA : IsOpen A) (hA' : Convex ℝ A) (hB : IsOpen B) (hB' : Convex ℝ B)
    (hi : p i = 0) (hj : p j = 0) (hpC : p ∈ C) (hpA : p ∈ A) (hpB : p ∈ B) :
    IsOpen {x ∈ {x ∈ C | x i = 0 → x ∈ A} | x j = 0 → x ∈ B} ∧
      SimplyConnectedSpace {x ∈ {x ∈ C | x i = 0 → x ∈ A} | x j = 0 → x ∈ B} := by
  have := (starConvex_slit (starConvex_slit (hC'.starConvex hpC) (hA'.starConvex hpA) hi hpA)
    (hB'.starConvex hpB) hj hpB).contractibleSpace ⟨p, ⟨hpC, fun _ => hpA⟩, fun _ => hpB⟩
  exact ⟨isOpen_slit (isOpen_slit hC hA) hB, inferInstance⟩

end Slit

/-- Discs are convex. -/
theorem convexOn_disc (c : ℝ) (i j : Fin 3) :
    ConvexOn ℝ univ fun x : Space => (x i + c) ^ 2 + x j ^ 2 := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h (u v : ℝ) : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    obtain rfl := eq_sub_of_add_eq hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]
  have h1 := h (x i + c) (y i + c)
  have h2 := h (x j) (y j)
  have h3 : a * (x i + c) + b * (y i + c) = a * x i + b * y i + c := by linear_combination c * hab
  rw [h3] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- A ball about the origin of space, in coordinates. -/
theorem mem_ball_zero_iff_sq {r : ℝ} (hr : 0 < r) (x : Space) :
    x ∈ ball (0 : Space) r ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < r ^ 2 := by
  rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg x) hr.le, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Points off the Hopf link and its segment, in coordinates. -/
theorem hopfCover_iff {r : ℝ} (hr : 0 < r) (u v w : ℝ) :
    ¬ ((w = 0 ∧ (u + r / 8) ^ 2 + v ^ 2 = (r / 4) ^ 2 ∨
        v = 0 ∧ (u - r / 8) ^ 2 + w ^ 2 = (r / 4) ^ 2) ∨
          v = 0 ∧ w = 0 ∧ -(3 * r / 8) ≤ u ∧ u ≤ -(r / 8)) ↔
      ¬ (w = 0 ∧ (u + r / 8) ^ 2 + v ^ 2 ≤ (r / 4) ^ 2 ∨
          v = 0 ∧ (u + -(r / 8)) ^ 2 + w ^ 2 ≤ (r / 4) ^ 2) ∨
        ((w = 0 → (u + r / 8) ^ 2 + v ^ 2 < (r / 4) ^ 2) ∧
          (v = 0 → (u + -(r / 8)) ^ 2 + w ^ 2 < (r / 4) ^ 2)) ∨
            (w = 0 → r / 8 < u) ∧ (v = 0 → (u + -(r / 8)) ^ 2 + w ^ 2 < (r / 4) ^ 2) := by
  have h1 : (u + r / 8) ^ 2 < (r / 4) ^ 2 ↔ -(3 * r / 8) < u ∧ u < r / 8 := by
    rw [sq_lt_sq, abs_of_pos (by positivity : 0 < r / 4), abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h2 : (u + -(r / 8)) ^ 2 < (r / 4) ^ 2 ↔ -(r / 8) < u ∧ u < 3 * r / 8 := by
    rw [sq_lt_sq, abs_of_pos (by positivity : 0 < r / 4), abs_lt]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  have h3 : r / 8 < u → (r / 4) ^ 2 < (u + r / 8) ^ 2 + v ^ 2 := fun h => by
    nlinarith [sq_nonneg v]
  rw [sub_eq_add_neg]
  by_cases hv : v = 0 <;> by_cases hw : w = 0 <;>
    simp only [hv, hw, true_and, false_and, or_false, false_or, true_imp_iff, false_imp_iff,
      and_true, not_false_eq_true, true_or, not_le, not_or, zero_pow two_ne_zero, add_zero]
  · rw [hv, zero_pow two_ne_zero, add_zero] at h3
    constructor
    · rintro ⟨⟨h4, h5⟩, h6⟩
      obtain h4 | h4 := lt_or_gt_of_ne h4
      · have h7 := h1.1 h4
        exact .inr (.inl ⟨h4, h2.2 ⟨not_le.1 fun h => h6 ⟨h7.1.le, h⟩, by linarith⟩⟩)
      · obtain h5 | h5 := lt_or_gt_of_ne h5
        · have h8 := h2.1 h5
          refine .inr (.inr ⟨not_le.1 fun h => ?_, h5⟩)
          nlinarith
        · exact .inl ⟨h4, h5⟩
    · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩ | ⟨h4, h5⟩)
      · refine ⟨⟨h4.ne', h5.ne'⟩, fun h => ?_⟩
        nlinarith
      · exact ⟨⟨h4.ne, h5.ne⟩, fun h => h.2.not_gt (h2.1 h5).1⟩
      · exact ⟨⟨(h3 h4).ne', h5.ne⟩, fun h => h.2.not_gt (h2.1 h5).1⟩
  · rw [or_self, or_comm]
    exact ne_iff_lt_or_gt
  · refine ⟨fun h => ?_, ?_⟩
    · obtain h | h := lt_or_gt_of_ne h
      exacts [.inr (.inl h), .inl h]
    · rintro (h | h | h)
      exacts [h.ne', h.ne, (h3 h).ne']

/-- The complement of the Hopf link and its segment in the ball is the union of three simply
connected open sets, any two of which meet in finitely many connected sets. -/
theorem exists_hopfCover {r : ℝ} (hr : 0 < r) : ∃ O : Fin 3 → Set Space,
    (∀ j, IsOpen (O j) ∧ SimplyConnectedSpace (O j)) ∧
      ball 0 r \ (hopfLink r ∪ hopfSegment r) = ⋃ j, O j ∧
        ∀ i j, i ≠ j → ∃ C : Fin 4 → Set Space, (∀ k, IsPreconnected (C k)) ∧
          O i ∩ O j = ⋃ k, C k := by
  let f (x : Space) : ℝ := (x 0 + r / 8) ^ 2 + x 1 ^ 2
  let g (x : Space) : ℝ := (x 0 + -(r / 8)) ^ 2 + x 2 ^ 2
  have hf : Continuous f := by fun_prop
  have hg : Continuous g := by fun_prop
  have hfc := convexOn_disc (r / 8) 0 1
  have hgc := convexOn_disc (-(r / 8)) 0 2
  let D : Set Space := {x | x 2 = 0 ∧ f x ≤ (r / 4) ^ 2} ∪ {x | x 1 = 0 ∧ g x ≤ (r / 4) ^ 2}
  let A : Set Space := {x | f x < (r / 4) ^ 2}
  let B : Set Space := {x | g x < (r / 4) ^ 2}
  let H : Set Space := {x | r / 8 < x 0}
  have hAo : IsOpen A := isOpen_lt hf continuous_const
  have hBo : IsOpen B := isOpen_lt hg continuous_const
  have hHo : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  have hA : Convex ℝ A := by simpa using hfc.convex_lt ((r / 4) ^ 2)
  have hB : Convex ℝ B := by simpa using hgc.convex_lt ((r / 4) ^ 2)
  have hH : Convex ℝ H := convex_halfSpace_gt (f := fun x : Space => x 0) ⟨by simp, by simp⟩ _
  have hD (i : Fin 3) {h : Space → ℝ} (hh : ConvexOn ℝ univ h) (h0 : h 0 ≤ (r / 4) ^ 2) :
      StarConvex ℝ 0 {x : Space | x i = 0 ∧ h x ≤ (r / 4) ^ 2} := by
    have h1 : Convex ℝ {x | h x ≤ (r / 4) ^ 2} := by simpa using hh.convex_le ((r / 4) ^ 2)
    exact ((convex_hyperplane (f := fun x : Space => x i) ⟨by simp, by simp⟩ 0).inter h1).starConvex
      ⟨rfl, h0⟩
  have hf0 : f 0 < (r / 4) ^ 2 := by
    simp [f]
    nlinarith
  have hg0 : g 0 < (r / 4) ^ 2 := by
    simp [g]
    nlinarith
  let O : Fin 3 → Set Space := ![ball 0 r \ D,
    {x ∈ {x ∈ ball 0 r | x 2 = 0 → x ∈ A} | x 1 = 0 → x ∈ B},
    {x ∈ {x ∈ ball 0 r | x 2 = 0 → x ∈ H} | x 1 = 0 → x ∈ B}]
  refine ⟨O, fun j => ?_, ?_, ?_⟩
  · fin_cases j
    · have : SimplyConnectedSpace (sphere (0 : Space) 1) :=
        EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
      refine ⟨isOpen_ball.sdiff (.union (.inter (isClosed_eq (by fun_prop) continuous_const)
        (isClosed_le hf continuous_const)) (.inter (isClosed_eq (by fun_prop) continuous_const)
          (isClosed_le hg continuous_const))), simplyConnectedSpace_ball_diff (R := r / 2)
            (.inl ⟨rfl, hf0.le⟩) (.union (hD 2 hfc hf0.le) (hD 1 hgc hg0.le))
              (fun x hx => (mem_ball_zero_iff_sq (half_pos hr) x).2 ?_) (by linarith)⟩
      obtain ⟨h1, h2⟩ | ⟨h1, h2⟩ := hx <;> rw [h1]
      · have h2 : (x 0 + r / 8) ^ 2 + x 1 ^ 2 ≤ (r / 4) ^ 2 := h2
        nlinarith [sq_nonneg (2 * (r / 8) + (x 0 + r / 8)), sq_nonneg (x 1)]
      · have h2 : (x 0 + -(r / 8)) ^ 2 + x 2 ^ 2 ≤ (r / 4) ^ 2 := h2
        nlinarith [sq_nonneg (2 * -(r / 8) + (x 0 + -(r / 8))), sq_nonneg (x 2)]
    · exact isOpen_and_simplyConnectedSpace_slit isOpen_ball (convex_ball 0 r) hAo hA hBo hB rfl rfl
        (mem_ball_self hr) hf0 hg0
    · refine isOpen_and_simplyConnectedSpace_slit (p := !₂[r / 4, 0, 0]) isOpen_ball
        (convex_ball 0 r) hHo hH hBo hB rfl rfl ?_ ?_ ?_
      · simp [mem_ball_zero_iff_sq hr]
        nlinarith
      · simp [H]
        linarith
      · simp [B, g]
        nlinarith
  · ext x
    have h := hopfCover_iff hr (x 0) (x 1) (x 2)
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain h | h | h := h.1 hx.2
      exacts [mem_iUnion.2 ⟨0, hx.1, h⟩, mem_iUnion.2 ⟨1, ⟨hx.1, h.1⟩, h.2⟩,
        mem_iUnion.2 ⟨2, ⟨hx.1, h.1⟩, h.2⟩]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      fin_cases j
      exacts [⟨hj.1, h.2 (.inl hj.2)⟩, ⟨hj.1.1, h.2 (.inr (.inl ⟨hj.1.2, hj.2⟩))⟩,
        ⟨hj.1.1, h.2 (.inr (.inr ⟨hj.1.2, hj.2⟩))⟩]
  · let s : Fin 4 → ℝ := ![1, -1, 1, -1]
    let t : Fin 4 → ℝ := ![1, 1, -1, -1]
    have hs (k) : s k = 1 ∨ s k = -1 := by fin_cases k <;> simp [s]
    have hst (u v : ℝ) : u ≠ 0 ∧ v ≠ 0 ↔ ∃ k, 0 < s k * u ∧ 0 < t k * v := by
      rw [ne_iff_lt_or_gt, ne_iff_lt_or_gt]
      simp [s, t, Fin.exists_fin_succ, -lt_or_lt_iff_ne]
      tauto
    have hs' (u : ℝ) : u ≠ 0 ↔ ∃ k, 0 < s k * u := by
      rw [ne_iff_lt_or_gt]
      simp [s, Fin.exists_fin_succ, -lt_or_lt_iff_ne]
      tauto
    have hc (c : ℝ) (i : Fin 3) : Convex ℝ (ball (0 : Space) r ∩ {x | 0 < c * x i}) :=
      (convex_ball 0 r).inter (convex_halfSpace_gt (f := fun x : Space => c * x i)
        ⟨fun x y => by simp [mul_add], fun a x => by simp [mul_left_comm]⟩ 0)
    have h01 : ∃ C : Fin 4 → Set Space, (∀ k, IsPreconnected (C k)) ∧ O 0 ∩ O 1 = ⋃ k, C k := by
      refine ⟨fun k => ball 0 r ∩ {x | 0 < s k * x 1} ∩ (ball 0 r ∩ {x | 0 < t k * x 2}),
        fun k => ((hc _ _).inter (hc _ _)).isPreconnected, ?_⟩
      ext x
      rw [mem_iUnion]
      refine ⟨fun ⟨⟨hx, h⟩, ⟨_, h2⟩, h1⟩ => ?_, fun ⟨k, ⟨hx, h1⟩, _, h2⟩ => ?_⟩
      · obtain ⟨k, h1, h2⟩ := (hst (x 1) (x 2)).1
          ⟨fun h3 => h (.inr ⟨h3, (h1 h3).le⟩), fun h3 => h (.inl ⟨h3, (h2 h3).le⟩)⟩
        exact ⟨k, ⟨hx, h1⟩, hx, h2⟩
      · obtain ⟨h1, h2⟩ := (hst (x 1) (x 2)).2 ⟨k, h1, h2⟩
        exact ⟨⟨hx, fun h => h.elim (fun h => h2 h.1) fun h => h1 h.1⟩,
          ⟨hx, fun h => (h2 h).elim⟩, fun h => (h1 h).elim⟩
    have hHf (x) (hx : x ∈ H) : (r / 4) ^ 2 < f x := by
      have hx : r / 8 < x 0 := hx
      show (r / 4) ^ 2 < (x 0 + r / 8) ^ 2 + x 1 ^ 2
      nlinarith [sq_nonneg (x 1)]
    have h02 : ∃ C : Fin 4 → Set Space, (∀ k, IsPreconnected (C k)) ∧ O 0 ∩ O 2 = ⋃ k, C k := by
      refine ⟨fun k => {x ∈ ball 0 r ∩ {x | 0 < s k * x 1} | x 2 = 0 → x ∈ H}, fun k => ?_, ?_⟩
      · have hC : !₂[r / 4, s k * (r / 8), 0] ∈ ball (0 : Space) r ∩ {x | 0 < s k * x 1} := by
          obtain h | h := hs k <;> simp [mem_ball_zero_iff_sq hr, h, hr] <;> nlinarith
        have hpH : !₂[r / 4, s k * (r / 8), 0] ∈ H := by
          simp [H]
          linarith
        exact ((starConvex_slit (i := 2) ((hc (s k) 1).starConvex hC) (hH.starConvex hpH) rfl
          hpH).isPathConnected ⟨hC, fun _ => hpH⟩).isConnected.isPreconnected
      · ext x
        rw [mem_iUnion]
        refine ⟨fun ⟨⟨hx, h⟩, ⟨_, h2⟩, h1⟩ => ?_, fun ⟨k, ⟨hx, h1⟩, h2⟩ => ?_⟩
        · obtain ⟨k, h1⟩ := (hs' (x 1)).1 fun h3 => h (.inr ⟨h3, (h1 h3).le⟩)
          exact ⟨k, ⟨hx, h1⟩, h2⟩
        · have h1 := (hs' (x 1)).2 ⟨k, h1⟩
          exact ⟨⟨hx, fun h => h.elim (fun h => h.2.not_gt (hHf x (h2 h.1))) fun h => h1 h.1⟩,
            ⟨hx, h2⟩, fun h => (h1 h).elim⟩
    have h12 : ∃ C : Fin 4 → Set Space, (∀ k, IsPreconnected (C k)) ∧ O 1 ∩ O 2 = ⋃ k, C k := by
      refine ⟨fun k => {x ∈ ball 0 r ∩ {x | 0 < s k * x 2} | x 1 = 0 → x ∈ B}, fun k => ?_, ?_⟩
      · have hC : !₂[r / 8, 0, s k * (r / 8)] ∈ ball (0 : Space) r ∩ {x | 0 < s k * x 2} := by
          obtain h | h := hs k <;> simp [mem_ball_zero_iff_sq hr, h, hr] <;> nlinarith
        have hpB : !₂[r / 8, 0, s k * (r / 8)] ∈ B := by
          obtain h | h := hs k <;> simp [B, g, h] <;> nlinarith
        exact ((starConvex_slit (i := 1) ((hc (s k) 2).starConvex hC) (hB.starConvex hpB) rfl
          hpB).isPathConnected ⟨hC, fun _ => hpB⟩).isConnected.isPreconnected
      · ext x
        rw [mem_iUnion]
        refine ⟨fun ⟨⟨⟨hx, h2⟩, h1⟩, ⟨_, h3⟩, _⟩ => ?_, fun ⟨k, ⟨hx, h2⟩, h1⟩ => ?_⟩
        · obtain ⟨k, h2⟩ := (hs' (x 2)).1 fun h => (h2 h).not_gt (hHf x (h3 h))
          exact ⟨k, ⟨hx, h2⟩, h1⟩
        · have h2 := (hs' (x 2)).2 ⟨k, h2⟩
          exact ⟨⟨⟨hx, fun h => (h2 h).elim⟩, h1⟩, ⟨hx, fun h => (h2 h).elim⟩, h1⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h01, h02, inter_comm (O 0) _ ▸ h01, absurd rfl hij, h12,
      inter_comm (O 0) _ ▸ h02, inter_comm (O 1) _ ▸ h12, absurd rfl hij]

end FurtherProofs
