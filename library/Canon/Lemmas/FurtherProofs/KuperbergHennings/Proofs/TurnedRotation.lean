/-
The rotation of a turned framing along the circles of the open book with trivial monodromy.
-/
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.TurnedFrame

/-!
# Rotations of the turned framing

The circles of the diagram of the open book with trivial monodromy pass the slab about the page `0`
on vertical lines.  There the rotation of the framing along them is constant.  If the framing is
turned by the differentials of a monodromy, the rotation changes by the angle of the image of the
line.

## Main definitions

* `FurtherProofs.KuperbergHennings.IsPassage`: the passage of a circle through the slab.

## Main results

* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.exists_rotation_eq`: the rotation in the
  slab.
* `FurtherProofs.KuperbergHennings.TrivialBookDiagram.IsTurn.isCircleRotation`: the rotation of
  the turned framing.
-/

open Set Filter Topology Kuperberg
open scoped Manifold ContDiff Real
open Complex (I)
open FarFloer.Contact (spaceCoord)
open Manifold.SpunDomain (Space)

noncomputable section

namespace FurtherProofs.KuperbergHennings

/-- Angles of plane vectors, in polar coordinates. -/
theorem isAngle_iff {z : ℂ} {a : ℝ} :
    IsAngle z.re z.im a ↔ ∃ r : ℝ, 0 < r ∧ z = r * Complex.exp ((2 * π * a : ℝ) * I) := by
  have h1 := Real.sin_sq_add_cos_sq (2 * π * a)
  constructor
  · rintro ⟨h, h0⟩
    refine ⟨_, h0, Complex.ext ?_ ?_⟩
    · rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      linear_combination -z.re * h1 + Real.sin (2 * π * a) * h
    · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      linear_combination -z.im * h1 - Real.cos (2 * π * a) * h
  · rintro ⟨r, hr, rfl⟩
    rw [IsAngle, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    refine ⟨by ring, lt_of_lt_of_eq hr ?_⟩
    linear_combination -r * h1

/-- A positive multiple of a vector has the same angles. -/
theorem isAngle_mul_iff {x y a r : ℝ} (hr : 0 < r) : IsAngle (x * r) (y * r) a ↔ IsAngle x y a := by
  rw [IsAngle, IsAngle, mul_right_comm, mul_right_comm y, mul_left_inj' hr.ne', mul_right_comm x,
    mul_right_comm y, ← add_mul, mul_pos_iff_of_pos_right hr]

/-- Full turns do not change the vector. -/
theorem isAngle_add_int {x y a : ℝ} (m : ℤ) (h : IsAngle x y a) : IsAngle x y (a + m) := by
  rw [IsAngle, show 2 * π * (a + m) = 2 * π * a + m * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]
  exact h

/-- Two angles of a vector differ by full turns. -/
theorem exists_int_of_isAngle {x y a b : ℝ} (ha : IsAngle x y a) (hb : IsAngle x y b) :
    ∃ m : ℤ, a = b + m := by
  obtain ⟨r, hr, h⟩ := (isAngle_iff (z := ⟨x, y⟩)).1 ha
  obtain ⟨r', hr', h'⟩ := (isAngle_iff (z := ⟨x, y⟩)).1 hb
  have h1 := congrArg norm (h.symm.trans h')
  rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_of_nonneg hr.le, Complex.norm_of_nonneg hr'.le, mul_one, mul_one] at h1
  rw [h, h1] at h'
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr'.ne') h')
  refine ⟨m, ?_⟩
  have h2 := congrArg Complex.im hm
  rw [show ((2 * π * b : ℝ) * I + m * (2 * π * I) : ℂ) = ((2 * π * b + m * (2 * π) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at h2
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)

/-- A continuous function with integral values on a connected set is constant. -/
theorem exists_int_forall_eq {S : Set ℝ} (hS : IsPreconnected S) {f : ℝ → ℝ} (hf : ContinuousOn f S)
    (h : ∀ t ∈ S, ∃ m : ℤ, f t = m) : ∃ m : ℤ, ∀ t ∈ S, f t = m := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨0, fun t ht => ht.elim⟩
  · obtain ⟨m, hm⟩ := h t₀ ht₀
    have hd : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      ⟨Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology⟩
    exact ⟨m, fun t ht => (hS.constant_of_mapsTo hd hf (fun s hs => by
      obtain ⟨m, hm⟩ := h s hs
      exact ⟨m, hm.symm⟩) ht ht₀).trans hm⟩

/-- The closed curve `c` passes the part `K` of the slab in the chart `κ` between the times `t₀` and
`t₁`, downwards on the vertical line `re p = x`, where it has the height `y`. -/
structure IsPassage {X : Type*} (κ : Space → X) (Q K : Set ℂ) (δ : ℝ) (c : Circle → X) (x t₀ t₁ : ℝ)
    (y : ℝ → ℝ) : Prop where
  /-- The passage starts after the base point. -/
  pos : 0 < t₀
  /-- The passage takes some time. -/
  lt : t₀ < t₁
  /-- The passage ends before the base point. -/
  lt_two_pi : t₁ < 2 * π
  /-- The height is smooth. -/
  contDiff : ContDiff ℝ ∞ y
  /-- The curve runs downwards. -/
  deriv_neg : ∀ t ∈ Icc t₀ t₁, deriv y t < 0
  /-- The curve runs in the region of the chart. -/
  mem : ∀ t ∈ Icc t₀ t₁, (x + y t * I : ℂ) ∈ Q
  /-- The curve in the chart. -/
  apply_eq : ∀ t ∈ Icc t₀ t₁, c (Circle.exp t) = κ (spaceCoord.symm (x + y t * I, 0))
  /-- The rest of the curve is outside the slab. -/
  notMem : ∀ t ∈ Icc 0 (2 * π) \ Icc t₀ t₁, c (Circle.exp t) ∉ κ '' slabBox K δ

namespace IsPassage

variable {X : Type*} {κ : Space → X} {Q K : Set ℂ} {δ : ℝ} {c : Circle → X} {x t₀ t₁ : ℝ}
  {y : ℝ → ℝ}

theorem strictAntiOn (h : IsPassage κ Q K δ c x t₀ t₁ y) : StrictAntiOn y (Icc t₀ t₁) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) h.contDiff.continuous.continuousOn fun t ht =>
    h.deriv_neg t (interior_subset ht)

/-- The curve reaches every height between its ends. -/
theorem exists_eq (h : IsPassage κ Q K δ c x t₀ t₁ y) {s : ℝ} (h0 : s ≤ y t₀) (h1 : y t₁ ≤ s) :
    ∃ t ∈ Icc t₀ t₁, y t = s :=
  intermediate_value_Icc' h.lt.le h.contDiff.continuous.continuousOn ⟨h1, h0⟩

end IsPassage

/-- The points on the vertical lines through the slots between the height `1 / 15` and the height
`1`. -/
theorem add_mul_I_mem_movedPart {n : ℕ} (j : Fin n) {s : ℝ} (h : 1 / 15 ≤ |s|) (h' : |s| ≤ 1) :
    (j.val + s * I : ℂ) ∈ movedPart n := by
  have h1 : (j.val + s * I : ℂ).re = j.val := by simp
  have h2 : (j.val + s * I : ℂ).im = s := by simp
  have h3 : (j.val : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  refine ⟨by rw [h1]; linarith [(Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val)], by rw [h1]; linarith,
    by rwa [h2], fun k => ?_⟩
  rw [show (j.val + s * I - k.val : ℂ) = ((j.val - k.val : ℝ) : ℂ) + s * I by push_cast; ring]
  refine h.trans ((Complex.abs_im_le_norm _).trans' (le_of_eq ?_))
  simp

/-- These are the only points on the lines. -/
theorem abs_of_add_mul_I_mem_movedPart {n : ℕ} {j : Fin n} {s : ℝ}
    (h : (j.val + s * I : ℂ) ∈ movedPart n) : 1 / 15 ≤ |s| ∧ |s| ≤ 1 := by
  have h2 : (j.val + s * I : ℂ).im = s := by simp
  have h3 := h.2.2.2 j
  rw [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real] at h3
  exact ⟨h3, h2 ▸ h.2.2.1⟩

namespace TrivialBookDiagram

variable {n : ℕ} (D : TrivialBookDiagram n)

/-- The passages of the circles of the diagram of the trivial open book through the slab end near
the slots. -/
theorem exists_isPassage (i : Fin n) :
    (∃ t₀ t₁ y, IsPassage D.slabChart D.region (movedPart n) D.height (D.lower i) i.val t₀ t₁ y ∧
      1 < y t₀ ∧ |y t₁| < 1 / 15) ∧
    ∃ t₀ t₁ y, IsPassage D.slabChart D.region (movedPart n) D.height (D.upper i) i.val t₀ t₁ y ∧
      |y t₀| < 1 / 15 ∧ y t₁ < -1 := by
  obtain ⟨s₀, s₁, a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := D.lower_passesDown i
  obtain ⟨t₀, t₁, b, k1, k2, k3, k4, k5, k6, k7, k8⟩ := D.upper_passesDown i
  have ha : IsPassage D.slabChart D.region (movedPart n) D.height (D.lower i) i.val s₀ s₁ a :=
    ⟨h1, h2, h3, h4, fun t ht => (h7 t ht).1, fun t ht => by exact_mod_cast (h7 t ht).2.1,
      fun t ht => by exact_mod_cast (h7 t ht).2.2, h8⟩
  have hb : IsPassage D.slabChart D.region (movedPart n) D.height (D.upper i) i.val t₀ t₁ b :=
    ⟨k1, k2, k3, k4, fun t ht => (k7 t ht).1, fun t ht => by exact_mod_cast (k7 t ht).2.1,
      fun t ht => by exact_mod_cast (k7 t ht).2.2, k8⟩
  have hdisj : ∀ r : ℝ, r ≤ a s₀ → a s₁ ≤ r → r ≤ b t₀ → ¬ b t₁ ≤ r := by
    intro r r1 r2 r3 r4
    obtain ⟨s, hs, hsr⟩ := ha.exists_eq r1 r2
    obtain ⟨t, ht, htr⟩ := hb.exists_eq r3 r4
    refine D.disjoint i i (Circle.exp s) (Circle.exp t) ?_
    rw [ha.apply_eq s hs, hb.apply_eq t ht, hsr, htr]
  refine ⟨⟨s₀, s₁, a, ha, h5, abs_lt.2 ⟨not_le.1 fun hc => ?_, h6⟩⟩,
    t₀, t₁, b, hb, abs_lt.2 ⟨k5, not_le.1 fun hc => ?_⟩, k6⟩
  · exact hdisj (-(1 / 15)) (by linarith) hc k5.le (by linarith)
  · exact hdisj (1 / 15) (by linarith) h6.le hc (by linarith)

/-- The differential of the function of the surface in the framing over the slab. -/
theorem mfderiv_level_frame {x : Space} (hx : x ∈ slabBox (movedPart n) D.height) (v : Space) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) D.level (D.slabChart x) (D.frame (D.slabChart x) v) =
      D.length (x 2) * v 2 := by
  have hxQ : x ∈ slabBox D.region D.height := ⟨D.movedPart_subset hx.1, hx.2⟩
  have h1 : D.level ∘ D.slabChart =ᶠ[𝓝 x] fun z => z 2 := by
    filter_upwards [(isOpen_slabBox D.isSlabChart.isOpen _).mem_nhds hxQ] with z hz
    exact D.isSlabChart.apply_eq z hz
  have h2 := mfderiv_comp x (D.contMDiff_level.mdifferentiableAt (x := D.slabChart x) (by simp))
    ((D.isSlabChart.isLocalDiffeomorphAt x hxQ).mdifferentiableAt (by simp))
  have h3 : HasFDerivAt (fun z : Space => z 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
  set u : Space :=
    spaceCoord.symm (D.direction (x 2) * (spaceCoord v).1, D.length (x 2) * v 2) with hu
  have h4 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (D.level ∘ D.slabChart) x u = u 2 := by
    rw [h1.mfderiv_eq, mfderiv_eq_fderiv, h3.fderiv]
    rfl
  rw [D.frame_slabChart x hx v]
  exact (DFunLike.congr_fun h2 u).symm.trans h4

/-- The velocity of a circle on its passage through the slab. -/
theorem frameVelocity_of_isPassage {c : Circle → D.space.carrier} {x t₀ t₁ : ℝ} {y : ℝ → ℝ}
    (h : IsPassage D.slabChart D.region (movedPart n) D.height c x t₀ t₁ y) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (hK : (x + y t * I : ℂ) ∈ movedPart n) :
    frameVelocity D.frame c t =
      spaceCoord.symm ((D.direction 0)⁻¹ * (deriv y t * I), 0) := by
  set g : ℝ → Space := fun s => spaceCoord.symm (x + y s * I, 0) with hg
  have hgK : g t ∈ slabBox (movedPart n) D.height := ⟨hK, lt_of_eq_of_lt abs_zero D.height_pos⟩
  have hgQ : g t ∈ slabBox D.region D.height := ⟨D.movedPart_subset hgK.1, hgK.2⟩
  have hy : HasDerivAt y (deriv y t) t := ((h.contDiff.differentiable (by simp)) t).hasDerivAt
  have h0 : HasDerivAt g (spaceCoord.symm (deriv y t * I, 0)) t :=
    spaceCoord.symm.hasFDerivAt.comp_hasDerivAt t
      (((hy.ofReal_comp.mul_const I).const_add (x : ℂ)).prodMk (hasDerivAt_const t (0 : ℝ)))
  have h1 : (fun s : ℝ => c (Circle.exp s)) =ᶠ[𝓝 t] D.slabChart ∘ g := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact h.apply_eq s (Ioo_subset_Icc_self hs)
  have h2 := mfderiv_comp t ((D.isSlabChart.isLocalDiffeomorphAt _ hgQ).mdifferentiableAt (by simp))
    h0.differentiableAt.mdifferentiableAt
  have h3 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ) : Space) = spaceCoord.symm (deriv y t * I, 0) := by
    have h3' : fderiv ℝ g t (1 : ℝ) = spaceCoord.symm (deriv y t * I, 0) :=
      fderiv_apply_one_eq_deriv.trans h0.deriv
    rw [mfderiv_eq_fderiv]
    exact h3'
  have h4 : ∀ p w, p = D.slabChart (g t) →
      ((D.frame p).symm (w : Space) : Space) = (D.frame (D.slabChart (g t))).symm (w : Space) := by
    rintro _ w rfl
    rfl
  have h5 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) : Space) =
      mfderiv (𝓡 3) (𝓡 3) D.slabChart (g t)
        (spaceCoord.symm (D.direction (g t 2) * ((D.direction 0)⁻¹ * (deriv y t * I)), 0)) := by
    rw [h1.mfderiv_eq]
    refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
    refine congrArg (mfderiv (𝓡 3) (𝓡 3) D.slabChart (g t) : Space →L[ℝ] Space) (h3.trans ?_)
    change _ = spaceCoord.symm (D.direction 0 * ((D.direction 0)⁻¹ * (deriv y t * I)), 0)
    rw [mul_inv_cancel_left₀ (D.direction_ne_zero 0)]
  refine (h4 _ _ h1.self_of_nhds).trans ((congrArg _ h5).trans ?_)
  exact D.frame_symm_slabChart hgK _

/-- The angles of the velocities and of the gradient on a passage. -/
theorem isAngle_of_isPassage {c : Circle → D.space.carrier} {x t₀ t₁ : ℝ} {y : ℝ → ℝ}
    (h : IsPassage D.slabChart D.region (movedPart n) D.height c x t₀ t₁ y) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (hK : (x + y t * I : ℂ) ∈ movedPart n) {V : Space} {w : ℂ}
    (hV : V = spaceCoord.symm (w, 0)) (a b : ℝ) :
    IsAngle (V 0 * √(∑ i, frameGradient D.frame D.level (c (Circle.exp t)) i ^ 2))
        (V 1 * frameGradient D.frame D.level (c (Circle.exp t)) 2 -
          V 2 * frameGradient D.frame D.level (c (Circle.exp t)) 1) a ∧
      IsAngle (frameGradient D.frame D.level (c (Circle.exp t)) 1)
        (frameGradient D.frame D.level (c (Circle.exp t)) 2) b ↔
    IsAngle w.re w.im a ∧ IsAngle 0 1 b := by
  have hg : spaceCoord.symm (x + y t * I, (0 : ℝ)) ∈ slabBox (movedPart n) D.height :=
    ⟨hK, lt_of_eq_of_lt abs_zero D.height_pos⟩
  have hlen := D.length_pos 0 (lt_of_eq_of_lt abs_zero D.height_pos)
  have hN : ∀ i, frameGradient D.frame D.level (c (Circle.exp t)) i =
      (EuclideanSpace.single i 1 : Space) 2 * D.length 0 := fun i => by
    rw [h.apply_eq t (Ioo_subset_Icc_self ht)]
    exact (D.mfderiv_level_frame hg _).trans (mul_comm (D.length 0) _)
  have hV0 : V 0 = w.re := by rw [hV]; rfl
  have hV1 : V 1 = w.im := by rw [hV]; rfl
  rw [Fin.sum_univ_three, hN, hN, hN, hV0, hV1, ← isAngle_mul_iff (x := w.re) hlen,
    ← isAngle_mul_iff (x := 0) hlen]
  simp [Real.sqrt_sq hlen.le]

/-- **The rotation and the twist in the slab** are constant. -/
theorem exists_rotation_eq {c : Circle → D.space.carrier} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (hc : IsCircleRotation D.frame D.level c σ ϑ ψ θ ψ₀) {x t₀ t₁ : ℝ} {y : ℝ → ℝ}
    (h : IsPassage D.slabChart D.region (movedPart n) D.height c x t₀ t₁ y) {a b : ℝ}
    (hab : ∀ s ∈ Icc a b, (x + s * I : ℂ) ∈ movedPart n) :
    ∃ m m' : ℤ, ∀ t ∈ Ioo t₀ t₁, y t ∈ Icc a b →
      ϑ t = -(1 / 4) - Complex.arg (D.direction 0) / (2 * π) + m ∧ ψ t = 1 / 4 + m' := by
  have hsub : Ioo t₀ t₁ ⊆ Ioo 0 (2 * π) := Ioo_subset_Ioo h.pos.le h.lt_two_pi.le
  obtain ⟨-, hϑ, hψ, hang, -⟩ := hc
  have hS : IsPreconnected {t | t ∈ Ioo t₀ t₁ ∧ y t ∈ Icc a b} := by
    refine Set.OrdConnected.isPreconnected ⟨fun s hs t ht u hu => ?_⟩
    have hu' : u ∈ Ioo t₀ t₁ := ⟨hs.1.1.trans_le hu.1, hu.2.trans_lt ht.1.2⟩
    have hanti := h.strictAntiOn.antitoneOn
    exact ⟨hu', ht.2.1.trans (hanti (Ioo_subset_Icc_self hu') (Ioo_subset_Icc_self ht.1) hu.2),
      (hanti (Ioo_subset_Icc_self hs.1) (Ioo_subset_Icc_self hu') hu.1).trans hs.2.2⟩
  have key : ∀ t ∈ {t | t ∈ Ioo t₀ t₁ ∧ y t ∈ Icc a b},
      IsAngle ((D.direction 0)⁻¹ * (deriv y t * I)).re ((D.direction 0)⁻¹ * (deriv y t * I)).im
        (ϑ t) ∧ IsAngle 0 1 (ψ t) := fun t ht =>
    (D.isAngle_of_isPassage h ht.1 (hab _ ht.2) (D.frameVelocity_of_isPassage h ht.1 (hab _ ht.2))
      _ _).1 (hang t (hsub ht.1))
  have hα : ∀ t ∈ {t | t ∈ Ioo t₀ t₁ ∧ y t ∈ Icc a b},
      IsAngle ((D.direction 0)⁻¹ * (deriv y t * I)).re ((D.direction 0)⁻¹ * (deriv y t * I)).im
        (-(1 / 4) - Complex.arg (D.direction 0) / (2 * π)) := by
    intro t ht
    have hy := h.deriv_neg t (Ioo_subset_Icc_self ht.1)
    have hdir := norm_pos_iff.2 (D.direction_ne_zero 0)
    refine isAngle_iff.2 ⟨-deriv y t / ‖D.direction 0‖, by
      have := neg_pos.2 hy
      positivity, ?_⟩
    have h1 : (D.direction 0)⁻¹ = (‖D.direction 0‖ : ℂ)⁻¹ *
        Complex.exp (-(Complex.arg (D.direction 0) * I)) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (D.direction 0)]
      rw [mul_inv, Complex.exp_neg]
    have h2 : Complex.exp ((2 * π * (-(1 / 4) - Complex.arg (D.direction 0) / (2 * π)) : ℝ) * I) =
        -I * Complex.exp (-(Complex.arg (D.direction 0) * I)) := by
      rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 1
      have := Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [h1, h2]
    push_cast
    ring
  have hc1 : ContinuousOn (fun t => ϑ t - (-(1 / 4) - Complex.arg (D.direction 0) / (2 * π)))
      {t | t ∈ Ioo t₀ t₁ ∧ y t ∈ Icc a b} :=
    (hϑ.mono fun t ht => hsub ht.1).sub continuousOn_const
  have hc2 : ContinuousOn (fun t => ψ t - 1 / 4) {t | t ∈ Ioo t₀ t₁ ∧ y t ∈ Icc a b} :=
    (hψ.mono fun t ht => hsub ht.1).sub continuousOn_const
  obtain ⟨m, hm⟩ := exists_int_forall_eq hS hc1 fun t ht => by
    obtain ⟨m, hm⟩ := exists_int_of_isAngle (key t ht).1 (hα t ht)
    exact ⟨m, by rw [hm]; ring⟩
  obtain ⟨m', hm'⟩ := exists_int_forall_eq hS hc2 fun t ht => by
    have h1 : IsAngle 0 1 (1 / 4) := by
      rw [IsAngle, show 2 * π * (1 / 4) = π / 2 by ring]
      simp
    obtain ⟨m, hm⟩ := exists_int_of_isAngle (key t ht).2 h1
    exact ⟨m, by rw [hm]; ring⟩
  exact ⟨m, m', fun t ht hy => ⟨by linarith [hm t ⟨ht, hy⟩], by linarith [hm' t ⟨ht, hy⟩]⟩⟩

variable {D} {Ψ : PageIsotopy n} {ε : ℝ} {G : D.space.carrier → Space ≃ₗ[ℝ] Space}

/-- The turned framing has the same normals to the surface. -/
theorem IsTurn.frameGradient_trans (hG : D.IsTurn Ψ ε G) (hε : ε < D.height) (p : D.space.carrier)
    (i : Fin 3) : frameGradient (fun y => (G y).trans (D.frame y)) D.level p i =
      frameGradient D.frame D.level p i := by
  by_cases hp : p ∈ D.slabChart '' {x | (spaceCoord x).1 ∈ movedPart n ∧ |x 2| ≤ ε}
  · obtain ⟨x, hx, rfl⟩ := hp
    have hx' : x ∈ slabBox (movedPart n) D.height := ⟨hx.1, hx.2.trans_lt hε⟩
    obtain ⟨c, A, h⟩ := hG.exists_planeTurn (D.slabChart x)
    have h1 : G (D.slabChart x) (EuclideanSpace.single i 1) 2 =
        (EuclideanSpace.single i 1 : Space) 2 := by
      rw [h]
      rfl
    exact (D.mfderiv_level_frame hx' _).trans ((congrArg (D.length (x 2) * ·) h1).trans
      (D.mfderiv_level_frame hx' _).symm)
  · rw [frameGradient, hG.eq_refl p hp]
    rfl

/-- The velocity of a circle on its passage through the slab in the turned framing. -/
theorem IsTurn.frameVelocity_of_isPassage (hG : D.IsTurn Ψ ε G) (hε : 0 < ε)
    {c : Circle → D.space.carrier} {x t₀ t₁ : ℝ} {y : ℝ → ℝ}
    (h : IsPassage D.slabChart D.region (movedPart n) D.height c x t₀ t₁ y) {t : ℝ}
    (ht : t ∈ Ioo t₀ t₁) (hK : (x + y t * I : ℂ) ∈ movedPart n) :
    frameVelocity (fun y => (G y).trans (D.frame y)) c t = spaceCoord.symm ((D.direction 0)⁻¹ *
      (deriv y t * deriv (fun s : ℝ => Ψ.toFun 1 (x + s * I)) (y t)), 0) := by
  set g : Space := spaceCoord.symm (x + y t * I, 0) with hg
  have hgQ : g ∈ slabBox D.region D.height :=
    ⟨D.movedPart_subset hK, lt_of_eq_of_lt abs_zero D.height_pos⟩
  have h1 : G (c (Circle.exp t)) = (planeTurn (D.unitDirection 0) (Ψ.turn 1 (x + y t * I))).symm :=
    (congrArg G (h.apply_eq t (Ioo_subset_Icc_self ht))).trans
      (hG.apply_slabChart g hgQ (abs_zero.trans_le (half_pos hε).le))
  have h4 : frameVelocity (fun y => (G y).trans (D.frame y)) c t =
      (G (c (Circle.exp t))).symm (frameVelocity D.frame c t) := rfl
  rw [h4, h1, D.frameVelocity_of_isPassage h ht hK, LinearEquiv.symm_symm, planeTurn_apply,
    ContinuousLinearEquiv.apply_symm_apply, D.coe_unitDirection,
    mul_inv_cancel_left₀ (D.direction_ne_zero 0), (Ψ.hasDerivAt_line x (y t)).deriv]
  have h5 : (deriv y t * I : ℂ) = deriv y t • I := by rw [Complex.real_smul]
  rw [h5, map_smul, Complex.real_smul]
  rfl

/-- **The rotation of the turned framing** along a circle: in the slab it changes by the angle of
the image of the vertical line on which the circle runs. -/
theorem IsTurn.isCircleRotation (hG : D.IsTurn Ψ ε G) (hε : 0 < ε) (hε' : ε < D.height)
    {c : Circle → D.space.carrier} {σ : ℝ} {ϑ ψ : ℝ → ℝ} {θ ψ₀ : ℝ}
    (hc : IsCircleRotation D.frame D.level c σ ϑ ψ θ ψ₀) {x t₀ t₁ : ℝ} {y : ℝ → ℝ}
    (h : IsPassage D.slabChart D.region (movedPart n) D.height c x t₀ t₁ y)
    (h₀ : (x + y t₀ * I : ℂ) ∉ movedPart n) (h₁ : (x + y t₁ * I : ℂ) ∉ movedPart n) {b : ℝ → ℝ}
    (hb : Continuous b) (hb' : ∀ s : ℝ, deriv (fun s : ℝ => Ψ.toFun 1 (x + s * I)) s =
      ‖deriv (fun s : ℝ => Ψ.toFun 1 (x + s * I)) s‖ * Complex.exp (b s * I))
    (hb₀ : b (y t₀) = π / 2) (hb₁ : b (y t₁) = π / 2) :
    IsCircleRotation (fun y => (G y).trans (D.frame y)) D.level c σ
      (fun t => ϑ t + (b (y (projIcc t₀ t₁ h.lt.le t)) - π / 2) / (2 * π)) ψ θ ψ₀ := by
  obtain ⟨hsm, hϑ, hψ, hang, hϑ0, hϑ1, hψ0, hψ1, hψ₀, hb1, hb2, hb3⟩ := hc
  have hN := hG.frameGradient_trans hε'
  have hlow : ∀ t ≤ t₀, (b (y (projIcc t₀ t₁ h.lt.le t)) - π / 2) / (2 * π) = 0 := fun t ht => by
    rw [projIcc_of_le_left _ ht, hb₀, sub_self, zero_div]
  have hupp : ∀ t ≥ t₁, (b (y (projIcc t₀ t₁ h.lt.le t)) - π / 2) / (2 * π) = 0 := fun t ht => by
    rw [projIcc_of_right_le _ ht, hb₁, sub_self, zero_div]
  refine ⟨hsm, hϑ.add (Continuous.continuousOn ?_), hψ, fun τ hτ => ?_, ?_, ?_, hψ0, hψ1, hψ₀, ?_,
    ?_, ?_⟩
  · exact ((hb.comp (h.contDiff.continuous.comp (continuous_subtype_val.comp
      continuous_projIcc))).sub continuous_const).div_const _
  · simp only [hN]
    by_cases hK : c (Circle.exp τ) ∈ D.slabChart '' slabBox (movedPart n) D.height
    · have hτ' : τ ∈ Icc t₀ t₁ := by
        by_contra hc
        exact h.notMem τ ⟨Ioo_subset_Icc_self hτ, hc⟩ hK
      have hK' : (x + y τ * I : ℂ) ∈ movedPart n := by
        obtain ⟨z, hz, hzτ⟩ := hK
        rw [h.apply_eq τ hτ'] at hzτ
        have hgQ : spaceCoord.symm (x + y τ * I, (0 : ℝ)) ∈ slabBox D.region D.height :=
          ⟨h.mem τ hτ', lt_of_eq_of_lt abs_zero D.height_pos⟩
        have h1 := D.isSlabChart.injOn ⟨D.movedPart_subset hz.1, hz.2⟩ hgQ hzτ
        rw [h1] at hz
        exact hz.1
      have hτ'' : τ ∈ Ioo t₀ t₁ :=
        ⟨lt_of_le_of_ne hτ'.1 (by rintro rfl; exact h₀ hK'),
          lt_of_le_of_ne hτ'.2 (by rintro rfl; exact h₁ hK')⟩
      obtain ⟨h1, h2⟩ := (D.isAngle_of_isPassage h hτ'' hK'
        (D.frameVelocity_of_isPassage h hτ'' hK') _ _).1 (hang τ hτ)
      refine (D.isAngle_of_isPassage h hτ'' hK' (hG.frameVelocity_of_isPassage hε h hτ'' hK')
        _ _).2 ⟨?_, h2⟩
      obtain ⟨r, hr, h3⟩ := isAngle_iff.1 h1
      rw [isAngle_iff]
      have h4 : 0 < ‖deriv (fun s : ℝ => Ψ.toFun 1 (x + s * I)) (y τ)‖ :=
        norm_pos_iff.2 (Ψ.deriv_line_ne_zero x (y τ))
      refine ⟨r * ‖deriv (fun s : ℝ => Ψ.toFun 1 (x + s * I)) (y τ)‖, by positivity, ?_⟩
      have h5 : Complex.exp (b (y τ) * I) = I * Complex.exp ((b (y τ) - π / 2 : ℝ) * I) := by
        rw [show (b (y τ) * I : ℂ) = π / 2 * I + (b (y τ) - π / 2 : ℝ) * I by push_cast; ring,
          Complex.exp_add, Complex.exp_pi_div_two_mul_I]
      have h6 : (2 * π * (ϑ τ + (b (y τ) - π / 2) / (2 * π)) : ℝ) =
          2 * π * ϑ τ + (b (y τ) - π / 2) := by
        have := Real.pi_ne_zero
        field_simp
      rw [projIcc_of_mem _ hτ', h6, Complex.ofReal_add, add_mul, Complex.exp_add]
      conv_lhs => rw [hb', h5]
      push_cast at h3 ⊢
      linear_combination (‖deriv (fun s : ℝ => Ψ.toFun 1 (x + s * I)) (y τ)‖ : ℂ) *
        Complex.exp ((b (y τ) - π / 2) * I) * h3
    · have h1 : G (c (Circle.exp τ)) = .refl ℝ Space :=
        hG.eq_refl _ fun ⟨z, hz, hzτ⟩ => hK ⟨z, ⟨hz.1, hz.2.trans_lt hε'⟩, hzτ⟩
      have h2 : frameVelocity (fun y => (G y).trans (D.frame y)) c τ =
          frameVelocity D.frame c τ := by
        rw [frameVelocity, h1]
        rfl
      rw [h2]
      suffices hm : ∃ m : ℤ, (b (y (projIcc t₀ t₁ h.lt.le τ)) - π / 2) / (2 * π) = m by
        obtain ⟨m, hm⟩ := hm
        rw [hm]
        exact ⟨isAngle_add_int m (hang τ hτ).1, (hang τ hτ).2⟩
      by_cases hτ' : τ ∈ Icc t₀ t₁
      · have h3 : (x + y τ * I : ℂ) ∉ movedPart n := fun h4 => hK (by
          have h5 : spaceCoord.symm (x + y τ * I, (0 : ℝ)) ∈ slabBox (movedPart n) D.height :=
            ⟨h4, lt_of_eq_of_lt abs_zero D.height_pos⟩
          rw [h.apply_eq τ hτ']
          exact ⟨_, h5, rfl⟩)
        rw [projIcc_of_mem _ hτ']
        have h4 := hb' (y τ)
        rw [(Ψ.hasDerivAt_line x (y τ)).deriv, Ψ.turn_of_notMem 1 h3, LinearEquiv.refl_apply,
          Complex.norm_I, Complex.ofReal_one, one_mul] at h4
        have hpi := Real.pi_ne_zero
        have h5 : IsAngle I.re I.im (b (y τ) / (2 * π)) := isAngle_iff.2 ⟨1, one_pos, by
          rw [mul_div_cancel₀ _ (by positivity), Complex.ofReal_one, one_mul, ← h4]⟩
        have h6 : IsAngle I.re I.im (1 / 4) := by
          rw [IsAngle, show 2 * π * (1 / 4) = π / 2 by ring]
          simp
        obtain ⟨m, hm⟩ := exists_int_of_isAngle h5 h6
        refine ⟨m, ?_⟩
        rw [sub_div, hm]
        field_simp
        ring
      · rw [mem_Icc, not_and_or, not_le, not_le] at hτ'
        rcases hτ' with h3 | h3
        · exact ⟨0, by rw [hlow τ h3.le, Int.cast_zero]⟩
        · exact ⟨0, by rw [hupp τ h3.le, Int.cast_zero]⟩
  · refine hϑ0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT h.pos] with t ht
    rw [hlow t ht.2.le, add_zero]
  · refine hϑ1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT h.lt_two_pi] with t ht
    rw [hupp t ht.1.le, add_zero]
  · rwa [hN]
  · rwa [hN]
  · rwa [hN]

end TrivialBookDiagram

end FurtherProofs.KuperbergHennings
