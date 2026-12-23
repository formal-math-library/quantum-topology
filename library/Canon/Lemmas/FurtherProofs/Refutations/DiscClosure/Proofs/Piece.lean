/-
A sutured piece of the flip manifold with one suture.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Model
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Flip
import Canon.Lemmas.Surface.TypeCompact

/-!
# A sutured piece of the flip manifold

The part `sin s ≤ b` of the flip manifold is a sutured piece, with `sin t` as the function that
divides its edge.  It has one suture.  Each half of the edge is the surface with a hole.

## Main definitions

* `FurtherProofs.DiscClosure.Hole.piece`: the piece.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure.Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [IsManifold (𝓡 2) ∞ A] {h : Hole g A}

variable (h) in
/-- The height on the flip manifold. -/
def height (p : h.flip) : ℝ := cut p.1.2

variable (h) in
/-- The function that divides the edge. -/
def sign (p : h.flip) : ℝ := 2 * (p.1.2.2 : ℂ).im

/-- The height is smooth. -/
theorem contMDiff_height : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h.height :=
  (contMDiff_cut.comp contMDiff_snd).comp contMDiff_val

/-- The function that divides the edge is smooth. -/
theorem contMDiff_sign : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h.sign :=
  (contMDiff_const.mul ((contMDiff_im.comp contMDiff_snd).comp contMDiff_snd)).comp contMDiff_val

/-- The coordinates are smooth where the function is positive. -/
theorem eventually_coe_spotAt {p : ℝ × ℝ} (z : Circle) (hp : 0 < bowl (torusPoint p)) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => h.spotAt (z, torusPoint p)) p ∧
      ∀ᶠ q in 𝓝 p, (h.spotAt (z, torusPoint q) : A × Circle × Circle).2 = torusPoint q := by
  have h1 : IsOpen {q : Circle × Circle × Circle | 0 < bowl q.2} :=
    isOpen_lt continuous_const (contMDiff_bowl.continuous.comp continuous_snd)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) ∞
      fun p => (z, torusPoint p) := contMDiff_const.prodMk contMDiff_torusPoint
  refine ⟨((h.contMDiffOn_spotAt.contMDiffAt (h1.mem_nhds hp)).comp p (h2 p)).mdifferentiableAt
    (by simp), ?_⟩
  filter_upwards [h2.continuous.continuousAt.preimage_mem_nhds (h1.mem_nhds hp)] with q hq
  exact congrArg Prod.snd (coe_spotAt hq)

/-- A function of the torus is regular where the first function is positive if it is so on the
torus. -/
theorem mfderiv_ne_zero_of_pos {k : Circle × Circle → ℝ}
    (hk : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℝ) ∞ k) {p : h.flip} (hp : 0 < bowl p.1.2)
    (h3 : ∀ q, torusPoint q = p.1.2 → fderiv ℝ (fun q => k (torusPoint q)) q ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun p : h.flip => k p.1.2) p ≠ 0 := by
  obtain ⟨q, hq⟩ := exists_torusPoint p.1.2
  have e := spotAt_angle hp
  rw [← hq] at hp e
  obtain ⟨h1, h2⟩ := eventually_coe_spotAt (h := h) (h.angle p.1.1) hp
  obtain ⟨v, hv⟩ := InstantonKnot.Handle.Ball.exists_mfderiv_eq (f := fun p : h.flip => k p.1.2)
    (g := fun p => h.spotAt (_, torusPoint p)) (h := fun q => k (torusPoint q))
    (((hk.comp contMDiff_snd).comp contMDiff_val _).mdifferentiableAt (by simp)) h1
    (h2.mono fun q hq => congrArg k hq) (h3 q hq) 1
  rw [e] at hv
  rintro h3
  rw [h3] at hv
  exact zero_ne_one (α := ℝ) hv

/-- The edge is regular where the function is positive. -/
theorem mfderiv_height_ne_zero_of_pos {p : h.flip} (h0 : h.height p = 0) (hp : 0 < bowl p.1.2) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h.height p ≠ 0 := by
  refine mfderiv_ne_zero_of_pos contMDiff_cut hp fun q hq h3 => ?_
  rw [height, ← hq, cut_torusPoint] at h0
  rw [(hasFDerivAt_cut q).fderiv] at h3
  have h4 : 2 * Real.sin q.1 - Real.cos q.1 = 0 := by simpa using DFunLike.congr_fun h3 (1, 0)
  have h5 : Real.sin q.2 = 0 := by simpa using DFunLike.congr_fun h3 (0, 1)
  have h6 := Real.sin_sq_add_cos_sq q.1
  rcases Real.sin_eq_zero_iff_cos_eq.1 h5 with h5 | h5 <;> nlinarith

/-- The edge and the dividing function are transverse where the function is positive. -/
theorem surjective_mfderiv {p : h.flip} (h0 : h.height p = 0) (hp : |h.sign p| ≤ 1)
    (hb : 0 < bowl p.1.2) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (h.height p, h.sign p)) p) := by
  obtain ⟨q, hq⟩ := exists_torusPoint p.1.2
  have e := spotAt_angle hb
  rw [← hq] at hb e
  obtain ⟨h1, h2⟩ := eventually_coe_spotAt (h := h) (h.angle p.1.1) hb
  have h3 : HasFDerivAt (fun q => (cut (torusPoint q), 2 * Real.sin q.2))
      (((2 * Real.sin q.1 - Real.cos q.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * Real.sin q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          ((2 * Real.cos q.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
    refine (hasFDerivAt_cut q).prodMk ?_
    refine ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).sin.const_mul 2).congr_fderiv ?_
    ext <;> simp
  have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun p => (h.height p, h.sign p))
      (h.spotAt (h.angle p.1.1, torusPoint q)) :=
    ((contMDiff_height.prodMk_space contMDiff_sign) _).mdifferentiableAt (by simp)
  have h5 := mfderiv_comp q h4 h1
  have h6 : (fun p => (h.height p, h.sign p)) ∘ (fun q => h.spotAt (h.angle p.1.1, torusPoint q))
      =ᶠ[𝓝 q] fun q => (cut (torusPoint q), 2 * Real.sin q.2) := h2.mono fun r hr => by
    refine Prod.ext (congrArg cut hr)
      ((congrArg (fun y : Circle × Circle => 2 * (y.2 : ℂ).im) hr).trans ?_)
    rw [torusPoint, im_circleExp]
  rw [mfderiv_eq_fderiv, h6.fderiv_eq, h3.fderiv, e] at h5
  rw [height, ← hq, cut_torusPoint] at h0
  rw [sign, ← hq, torusPoint, im_circleExp, abs_le] at hp
  have h7 := Real.sin_sq_add_cos_sq q.1
  have h8 := Real.sin_sq_add_cos_sq q.2
  have h9 : Real.cos q.2 ≠ 0 := fun h9 => by nlinarith
  have h10 : 2 * Real.sin q.1 - Real.cos q.1 ≠ 0 := fun h10 => by
    have h11 : Real.cos q.1 = 2 * Real.sin q.1 := by linarith
    have h12 := Real.cos_le_one q.2
    rw [h11] at h0 h7
    have h13 : 5 * Real.sin q.1 ≤ 11 / 6 := by nlinarith
    nlinarith
  rintro ⟨a, b⟩
  let t := b / (2 * Real.cos q.2)
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun q => h.spotAt (h.angle p.1.1, torusPoint q)) q
    ((a - 2 * Real.sin q.2 * t) / (2 * Real.sin q.1 - Real.cos q.1), t), ?_⟩
  refine (DFunLike.congr_fun h5.symm (_ : ℝ × ℝ)).trans (Prod.ext ?_ ?_)
  · change (2 * Real.sin q.1 - Real.cos q.1) * (_ / (2 * Real.sin q.1 - Real.cos q.1)) +
      2 * Real.sin q.2 * t = a
    rw [mul_div_cancel₀ _ h10, sub_add_cancel]
  · exact mul_div_cancel₀ b (mul_ne_zero two_ne_zero h9)

/-- The edge is regular where the function is zero. -/
theorem mfderiv_height_ne_zero_of_eq {p : h.flip} (h0 : h.height p = 0) (hp : bowl p.1.2 = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h.height p ≠ 0 := by
  have hm (φ : ℝ) : bowl (oval (0, Circle.exp φ)) = 0 := bowl_oval (by norm_num) _
  let c : ℝ → h.flip := fun φ => ⟨(p.1.1, oval (0, Circle.exp φ)), mem_flip_iff.2 (by
    rw [hm, mem_flip_iff.1 p.2, hp])⟩
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c := contMDiffOn_univ.1
    (h.isRegularZeroSet.contMDiffOn_of_comp_val
      (contMDiff_const.prodMk (contMDiff_oval (by norm_num))).contMDiffOn)
  let φ := (ovalAngle p.1.2 : ℂ).arg
  have h2 : c φ = p := Subtype.ext (Prod.ext rfl (by
    have := oval_ovalAngle p.1.2
    rwa [hp, ← Circle.exp_arg (ovalAngle p.1.2)] at this))
  have h3 (φ : ℝ) : h.height (c φ) = -Real.sin (2 * Real.arcsin (2⁻¹ * Real.cos φ)) := by
    change cut (oval (0, Circle.exp φ)) = _
    rw [cut, hm, oval, halfPoint, im_circleExp, re_circleExp, add_zero, Real.sqrt_one, zero_sub,
      one_div]
  have h4 : Real.cos φ = 0 := by
    have h5 := h3 φ
    have h6 := Real.neg_one_le_cos φ
    have h7 := Real.cos_le_one φ
    rw [h2, h0, eq_comm, neg_eq_zero, Real.sin_two_mul, Real.cos_arcsin,
      Real.sin_arcsin (by linarith) (by linarith), mul_eq_zero] at h5
    refine h5.elim (fun h5 => by linarith) fun h5 => absurd h5 (Real.sqrt_pos.2 ?_).ne'
    nlinarith
  have h5 : HasDerivAt (fun φ => h.height (c φ)) (Real.sin φ) φ := by
    have h6 := ((Real.hasDerivAt_cos φ).const_mul 2⁻¹)
    have h7 : HasDerivAt Real.arcsin 1 (2⁻¹ * Real.cos φ) := by
      rw [h4, mul_zero]
      convert Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num) using 1
      norm_num
    have h8 := ((h7.comp φ h6).const_mul 2).sin.neg
    refine (h8.congr_deriv ?_).congr_of_eventuallyEq (.of_forall h3)
    simp [h4]
  have h6 : fderiv ℝ (fun φ => h.height (c φ)) φ ≠ 0 := fun h6 => by
    have h7 := Real.sin_sq_add_cos_sq φ
    have h8 : Real.sin φ = 0 := by
      rw [← h5.deriv, ← fderiv_apply_one_eq_deriv, h6]
      rfl
    rw [h4, h8] at h7
    norm_num at h7
  obtain ⟨v, hv⟩ := InstantonKnot.Handle.Ball.exists_mfderiv_eq (f := h.height) (g := c)
    ((contMDiff_height _).mdifferentiableAt (by simp)) ((h1 φ).mdifferentiableAt (by simp))
    (.of_forall fun _ => rfl) h6 1
  rw [h2] at hv
  intro h7
  rw [h7] at hv
  exact zero_ne_one (α := ℝ) hv

/-- The oval at the level `0`. -/
theorem bowl_oval_zero (w : Circle) : bowl (oval (0, w)) = 0 := bowl_oval (by norm_num) w

/-- On the oval at the level `0` the side is the left half. -/
theorem cut_oval_nonneg_iff {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 3) (w : Circle) :
    u ≤ cut (oval (u, w)) ↔ (w : ℂ).re ≤ 0 := by
  have h1 := sq_sqrt_div (by linarith [hu.1]) w
  have h2 : 0 < √(1 + u) / 2 := half_pos (Real.sqrt_pos.2 (by linarith [hu.1]))
  have h3 : 0 < √(1 - (√(1 + u) / 2 * (w : ℂ).re) ^ 2) := Real.sqrt_pos.2 (by nlinarith [hu.2])
  have h4 := mul_pos h2 h3
  rw [cut, bowl_oval ⟨by linarith [hu.1], hu.2.le⟩, oval, im_halfPoint (mem_Icc_of_sq hu.2.le h1),
    le_sub_self_iff]
  constructor <;> intro h5
  · by_contra! h6
    nlinarith [mul_pos h4 h6]
  · nlinarith [mul_nonneg h4.le (neg_nonneg.2 h5)]

/-- A part of the torus over which the flip manifold is connected. -/
structure IsFull (Q : Set (Circle × Circle)) : Prop where
  mem_of_re_le : ∀ y ∈ Q, ∀ w : Circle, (w : ℂ).re ≤ (y.2 : ℂ).re → (y.1, w) ∈ Q
  isPreconnected : IsPreconnected {w : Circle | (w, Circle.exp Real.pi) ∈ Q}
  oval_mem : ∀ u ∈ Icc (0 : ℝ) 1, oval (u, Circle.exp Real.pi) ∈ Q
  oval_mem_of_re_le : ∀ w, oval (0, w) ∈ Q → ∀ w' : Circle, (w' : ℂ).re ≤ (w : ℂ).re →
    oval (0, w') ∈ Q

variable {Q : Set (Circle × Circle)}

/-- A place of such a part. -/
def IsFull.place : Circle × Circle := ((oval (1, Circle.exp Real.pi)).1, Circle.exp Real.pi)

/-- The point `-1` has the least real part. -/
theorem re_exp_pi_le (w : Circle) : (Circle.exp Real.pi : ℂ).re ≤ (w : ℂ).re := by
  rw [re_circleExp, Real.cos_pi]
  exact (abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe w))).1

/-- The function of the torus is positive on the circle `t = π`. -/
theorem bowl_exp_pi_pos (w : Circle) : 0 < bowl (w, Circle.exp Real.pi) := by
  have h1 := (Complex.re_le_norm w).trans_eq (Circle.norm_coe w)
  simp only [bowl, re_circleExp, Real.cos_pi]
  linarith

/-- Where the function is positive, the manifold is connected over such a part. -/
theorem IsFull.exists_isPreconnected (hQ : IsFull Q) {z : Circle} {y : Circle × Circle}
    (hy : 0 < bowl y) (hyQ : y ∈ Q) : ∃ t : Set h.flip, t ⊆ {p | p.1.2 ∈ Q} ∧
      h.spotAt (1, place) ∈ t ∧ h.spotAt (z, y) ∈ t ∧ IsPreconnected t := by
  have hs {T : Set (Circle × Circle × Circle)} (h1 : ∀ q ∈ T, 0 < bowl q.2 ∧ q.2 ∈ Q)
      (h2 : IsPreconnected T) : h.spotAt '' T ⊆ {p | p.1.2 ∈ Q} ∧
        IsPreconnected (h.spotAt '' T) := by
    refine ⟨?_, h2.image _ (h.contMDiffOn_spotAt.continuousOn.mono fun q hq => (h1 q hq).1)⟩
    rintro _ ⟨q, hq, rfl⟩
    change (h.spotAt q : A × Circle × Circle).2 ∈ Q
    rw [coe_spotAt (h1 q hq).1]
    exact (h1 q hq).2
  have h1 := hs (T := univ ×ˢ {w : Circle | (w, Circle.exp Real.pi) ∈ Q} ×ˢ {Circle.exp Real.pi})
    (fun q hq => by
      obtain ⟨a, b, c⟩ := q
      obtain rfl : c = _ := hq.2.2
      exact ⟨bowl_exp_pi_pos b, hq.2.1⟩)
    (isPreconnected_univ.prod (hQ.isPreconnected.prod isPreconnected_singleton))
  have h2 := hs (T := ({z} ×ˢ {y.1} ×ˢ {w : Circle | (w : ℂ).re ≤ (y.2 : ℂ).re} :
      Set (Circle × Circle × Circle)))
    (fun q hq => by
      obtain ⟨a, b, c⟩ := q
      obtain ⟨-, rfl, h4⟩ := hq
      refine ⟨?_, hQ.mem_of_re_le y hyQ c h4⟩
      have h5 : (c : ℂ).re ≤ (y.2 : ℂ).re := h4
      rw [bowl] at hy ⊢
      linarith)
    (isPreconnected_singleton.prod (isPreconnected_singleton.prod (isPreconnected_re_le _)))
  have hyπ := re_exp_pi_le y.2
  exact ⟨_, union_subset h1.1 h2.1,
    .inl ⟨(1, place), ⟨mem_univ _, hQ.mem_of_re_le _ (hQ.oval_mem 1 (by norm_num)) _
      (re_exp_pi_le _), mem_singleton _⟩, rfl⟩,
    .inr ⟨(z, y), ⟨mem_singleton _, mem_singleton _, le_refl (y.2 : ℂ).re⟩, rfl⟩,
    h1.2.union (h.spotAt (z, y.1, Circle.exp Real.pi))
      ⟨(z, y.1, Circle.exp Real.pi), ⟨mem_univ _, hQ.mem_of_re_le y hyQ _ hyπ, mem_singleton _⟩,
        rfl⟩
      ⟨(z, y.1, Circle.exp Real.pi), ⟨mem_singleton _, mem_singleton _, hyπ⟩, rfl⟩ h2.2⟩

/-- The flip manifold is connected over such a part. -/
theorem IsFull.isConnected (hQ : IsFull Q) : IsConnected {p : h.flip | p.1.2 ∈ Q} := by
  have hpos {p : h.flip} (hp : p.1.2 ∈ Q) (hb : 0 < bowl p.1.2) :=
    hQ.exists_isPreconnected (h := h) (z := h.angle p.1.1) hb hp
  have h0 : (h.spotAt (1, IsFull.place)).1.2 ∈ Q := by
    rw [coe_spotAt (bowl_exp_pi_pos _)]
    exact hQ.mem_of_re_le _ (hQ.oval_mem 1 (by norm_num)) _ (re_exp_pi_le _)
  refine ⟨⟨_, h0⟩, isPreconnected_of_forall (h.spotAt (1, IsFull.place)) fun p hp => ?_⟩
  rcases (h.depth_nonneg p.1.1).eq_or_lt with h1 | h1
  · have h2 : bowl p.1.2 = 0 := (mem_flip_iff.1 p.2).symm.trans h1.symm
    let c (w : Circle) : h.flip := ⟨(p.1.1, oval (0, w)), mem_flip_iff.2 (by
      rw [bowl_oval_zero, ← h1])⟩
    let d (x : {x | h.depth x ≤ 1}) : h.flip := ⟨(x, oval (h.depth x, Circle.exp Real.pi)),
      mem_flip_iff.2 (bowl_oval ⟨by linarith [h.depth_nonneg x], x.2.trans (by norm_num)⟩ _).symm⟩
    have hc : Continuous c := Continuous.subtype_mk (continuous_const.prodMk
      (continuous_oval.comp (continuous_const.prodMk continuous_id))) _
    have hd : Continuous d := Continuous.subtype_mk (continuous_subtype_val.prodMk
      (continuous_oval.comp ((h.contMDiff_depth.continuous.comp continuous_subtype_val).prodMk
        continuous_const))) _
    have h3 := (h.isOfType 1 (by norm_num)).connectedSpace
    have h4 (x) : (d x).1.2 ∈ Q := hQ.oval_mem _ ⟨h.depth_nonneg x, x.2⟩
    have h6 : h.depth (h.point (1, 1)) = 1 := h.depth_point _ _ (by norm_num)
    let x : {x | h.depth x ≤ 1} := ⟨h.point (1, 1), h6.le⟩
    have hx : 0 < bowl (d x).1.2 := by
      rw [← mem_flip_iff.1 (d x).2]
      exact h6.ge.trans_lt' one_pos
    obtain ⟨t, ht, ht0, ht1, htc⟩ := hpos (h4 x) hx
    rw [spotAt_angle hx] at ht1
    have h7 : c (Circle.exp Real.pi) = d ⟨p.1.1, h1.ge.trans zero_le_one⟩ := by
      refine Subtype.ext (Prod.ext rfl ?_)
      change oval (0, _) = oval (h.depth p.1.1, _)
      rw [← h1]
    have h8 : c (ovalAngle p.1.2) = p := Subtype.ext (Prod.ext rfl (by
      conv_rhs => rw [← oval_ovalAngle p.1.2, h2]))
    refine ⟨t ∪ range d ∪ c '' {w | (w : ℂ).re ≤ (ovalAngle p.1.2 : ℂ).re},
      union_subset (union_subset ht ?_) ?_, .inl (.inl ht0), .inr ⟨_, le_refl (_ : ℝ), h8⟩,
      (htc.union (d x) ht1 (mem_range_self x) (isPreconnected_range hd)).union
        (c (Circle.exp Real.pi)) (.inr ⟨_, h7.symm⟩) (mem_image_of_mem c (re_exp_pi_le _))
          ((isPreconnected_re_le _).image _ hc.continuousOn)⟩
    · rintro _ ⟨x, rfl⟩
      exact h4 x
    · rintro _ ⟨w, hw, rfl⟩
      exact hQ.oval_mem_of_re_le (ovalAngle p.1.2) (by rwa [← h8] at hp) w hw
  · rw [mem_flip_iff.1 p.2] at h1
    have h2 := hpos hp h1
    rwa [spotAt_angle h1] at h2

/-- The piece lies over a part as in `IsFull`. -/
theorem isFull_side : IsFull {y | 0 ≤ cut y} where
  mem_of_re_le y hy w hw := by
    simp only [cut, bowl, mem_ofPred_eq] at hy ⊢
    linarith
  isPreconnected := by
    rw [eq_univ_of_forall (s := {w : Circle | _}) fun w => ?_]
    · exact isPreconnected_univ
    have h1 := (Complex.re_le_norm w).trans_eq (Circle.norm_coe w)
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm w).trans_eq (Circle.norm_coe w))).2
    simp only [cut, bowl, re_circleExp, Real.cos_pi, mem_ofPred_eq]
    linarith
  oval_mem u hu := hu.1.trans ((cut_oval_nonneg_iff ⟨hu.1, hu.2.trans_lt (by norm_num)⟩ _).2 (by
    rw [re_circleExp, Real.cos_pi]
    norm_num))
  oval_mem_of_re_le w hw w' hw' := by
    rw [mem_ofPred_eq, cut_oval (by norm_num)] at hw ⊢
    linarith [im_oval_le (u := 0) (by norm_num) hw']

/-- The piece is connected. -/
theorem isConnected_side : IsConnected {p | 0 ≤ h.height p} := isFull_side.isConnected

omit [IsManifold (𝓡 2) ∞ A] in
/-- Near the suture the function is positive. -/
theorem bowl_pos_of_abs_sign_le {p : h.flip} (h0 : h.height p = 0) (h1 : |h.sign p| ≤ 1) :
    0 < bowl p.1.2 := by
  refine ((h.depth_nonneg p.1.1).trans_eq (mem_flip_iff.1 p.2)).lt_of_ne fun h2 => ?_
  have h4 := re_sq_add_im_sq p.1.2.1
  have h5 := re_sq_add_im_sq p.1.2.2
  rw [height, cut, ← h2, zero_sub, neg_eq_zero] at h0
  rw [sign, abs_le] at h1
  rw [bowl] at h2
  rw [h0] at h4
  have h6 : (p.1.2.2 : ℂ).re = 3 / 2 - (p.1.2.1 : ℂ).re := by linarith
  rw [h6] at h5
  nlinarith

variable (h) in
/-- The part `sin s ≤ b` of the flip manifold, with `2 sin t` on its edge. -/
def piece [CompactSpace A] : Canon.Sutured.Piece h.flip where
  height := h.height
  sign := h.sign
  filled := ∅
  isCompactSide := ⟨contMDiff_height, fun p h0 => by
    rcases (h.depth_nonneg p.1.1).eq_or_lt with h1 | h1
    · exact mfderiv_height_ne_zero_of_eq h0 ((mem_flip_iff.1 p.2).symm.trans h1.symm)
    · exact mfderiv_height_ne_zero_of_pos h0 (h1.trans_eq (mem_flip_iff.1 p.2)),
    (isClosed_le continuous_const contMDiff_height.continuous).isCompact⟩
  contMDiff_sign := contMDiff_sign
  transverse p h0 h1 := surjective_mfderiv h0 h1 (bowl_pos_of_abs_sign_le h0 h1)
  isConnected := isConnected_side
  filled_subset := empty_subset _
  filled_components _ hx := absurd hx (notMem_empty _)

end FurtherProofs.DiscClosure.Hole

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
