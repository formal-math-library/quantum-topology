/-
A ring of planar pieces is a cylinder with two holes which is closed up by a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PolarNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RayPlane
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RingStack

/-!
# Rings as closed cylinders

A twisted space may contain two parts of products of the plane and a surface which are together a
ring.  The outer part is a cylinder with two holes over the product of the surface and a circle.
The middle circle of the inner part is a neck, in which the two ends of this cylinder are joined.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsRing.exists_neck`: the neck around the middle circle.
* `FurtherProofs.PropertyP.SurfaceNeck.IsRing.exists_isStack`: the cylinder and the neck.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

namespace SurfaceNeck

variable {K : SurfaceNeck} {X : TwistedSpace} {O O' : Opens ℂ} {q ρ : ℝ}
  {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O}
  {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O'}
  {σ : K.planePiece h → X.toPiece} {τ : K.planePiece h' → X.toPiece}

/-- The annulus of a neck. -/
def annulus : Opens ℂ where
  carrier := {w | Real.exp (-1) < ‖w‖ ∧ ‖w‖ < Real.exp 1}
  is_open' := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem isPlaneLabelling_annulus : IsPlaneLabelling ![fun _ => 1, fun w => w] annulus where
  contDiffOn := Fin.forall_fin_two.2 ⟨contDiffOn_const, contDiffOn_id⟩
  ne_zero := Fin.forall_fin_two.2 ⟨fun _ _ => one_ne_zero, fun _ hw =>
    norm_pos_iff.1 ((Real.exp_pos (-1)).trans hw.1)⟩

/-- **The neck around the middle circle** of a ring.  Its coordinate is changed along the rays, and
the labels are exchanged. -/
theorem IsRing.exists_neck (H : K.IsRing X σ τ ρ) {e : ℝ} (he : 0 < e) (he' : e ≤ -Real.log √q) :
    ∃ k : K.piece → (X.relabel swapSigns).toPiece, K.IsIn (X.relabel swapSigns) k ∧ ∀ x, ∃ y,
      σ y = k x ∧ K.planeBase h y = (rayPlane e (Real.log √q) (K.plane x), (K.base x).2) := by
  have hq0 := H.pos
  have hq : Real.log √q = Real.log q / 2 := Real.log_sqrt hq0.le
  set φ := rayPlane e (Real.log √q) with hφ
  have h0 : ∀ w ∈ annulus, w ≠ 0 := fun w hw => isPlaneLabelling_annulus.ne_zero 1 w hw
  have h1 : ∀ w ∈ annulus, q < ‖φ w‖ ∧ ‖φ w‖ < 1 := fun w hw => by
    have h2 := norm_pos_iff.2 (h0 w hw)
    have h3 := (Real.lt_log_iff_exp_lt h2).2 hw.1
    have h4 := (Real.log_lt_iff_lt_exp h2).2 hw.2
    have h5 : Real.log ‖φ w‖ = e * Real.log ‖w‖ + Real.log √q := log_norm_rayPlane (h0 w hw)
    have h6 : 0 < ‖φ w‖ := norm_pos_iff.2 (rayPlane_ne_zero (h0 w hw))
    constructor
    · rw [← Real.log_lt_log_iff hq0 h6, h5]
      nlinarith
    · rw [← Real.log_neg_iff h6, h5]
      nlinarith
  have hφs : ContDiffOn ℝ ∞ φ annulus := fun w hw =>
    (contDiffAt_rayPlane (h0 w hw)).contDiffWithinAt
  have hc := hφs.continuousOn
  have hφ1 : ∀ w ∈ annulus, (1 : ℂ → ℂ) w ≠ 0 ∧ 0 < (planeDeriv φ w).det ∧
      0 ≤ (planeDeriv φ w * complexMatrix (conj ((1 : ℂ → ℂ) w * (1 : ℂ → ℂ) w))).trace :=
    fun w hw => ⟨one_ne_zero, by
      simpa [complexMatrix_one] using planeDeriv_rayPlane (b := Real.log √q) he (h0 w hw)⟩
  have hφ2 : ∀ i, IsSquareTimes annulus ((![fun _ => 1, fun w => w] : Fin 2 → ℂ → ℂ) i)
      fun w => (![fun w => (1 - w) * (1 - q / w), fun w => w] : Fin 2 → ℂ → ℂ) i (φ w) := by
    have h2 : ∀ u : ℂ → ℂ, ContinuousOn u annulus → (∀ w ∈ annulus, ‖u w‖ < 1) →
        IsSquareTimes annulus (fun _ => 1) fun w => 1 - u w := fun u hu h3 =>
      .of_slitPlane continuousOn_const (continuousOn_const.sub hu) fun w hw => by
        simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one (z := -u w)
          (by simpa using h3 w hw)
    refine Fin.forall_fin_two.2 ⟨?_, .of_slitPlane continuousOn_id hc fun w hw => ?_⟩
    · have h3 := (h2 φ hc fun w hw => (h1 w hw).2).mul (h2 (fun w => q / φ w)
        (continuousOn_const.div hc fun w hw => rayPlane_ne_zero (h0 w hw)) fun w hw => ?_)
      · simpa using h3
      · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hq0.le]
        exact (div_lt_one (hq0.trans (h1 w hw).1)).2 (h1 w hw).1
    · show φ w / w ∈ Complex.slitPlane
      rw [hφ, rayPlane, mul_div_cancel_right₀ _ (h0 w hw)]
      exact Complex.ofReal_mem_slitPlane.2 (Real.exp_pos _)
  have hφ3 : MapsTo φ annulus O := fun w hw => by
    obtain ⟨h2, h3⟩ := h1 w hw
    refine (H.mem_iff _).2 ⟨?_, h3.trans ((one_lt_inv₀ H.radius_pos).2 H.radius_lt_one), ?_, ?_⟩
    · exact (mul_lt_of_lt_one_right hq0 H.radius_lt_one).trans h2
    · exact fun h4 => by simp [h4] at h3
    · exact fun h4 => by simp [h4, abs_of_pos hq0] at h2
  obtain ⟨n, hn, hnf, hnb⟩ := K.exists_planeMap isPlaneLabelling_annulus h hφ3
    ((injOn_rayPlane he.ne').mono fun w hw => h0 w hw) hφs contDiffOn_const hφ1 hφ2
  have hK : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) (K.planeLabel ![fun _ => 1, fun w => w]) K.region :=
    K.isLabelling_plane isPlaneLabelling_annulus
  obtain ⟨m, hm, -, hmb⟩ := K.isLabelling.exists_swap hK finrank_neck K.isLocalFrameOn
    (Fin.forall_fin_two.2 ⟨funext fun p => mul_one _, rfl⟩)
  have h2 := H.isPart.comp hn
  have h3 := H.carriesField.comp hnf H.isPart hn
  refine ⟨fun x => σ (n (m x)), ⟨(h2.relabel swapSigns).comp hm.isPart,
    (h3.relabel swapSigns).comp (hm.carriesField fun x => ?_) (h2.relabel swapSigns) hm.isPart⟩,
    fun x => ⟨n (m x), rfl, (hnb _).trans (congrArg (fun p : ℂ × K => (φ p.1, p.2)) (hmb x))⟩⟩
  exact congrArg (fun p : ℂ × K => normalField K.normal p.2) (hmb x)

end SurfaceNeck

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {K : SurfaceNeck} {J : K × ℝ → N}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {a b : N → ℂ}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ}

/-- Polar coordinates after a map along the rays. -/
theorem annulusMap_rayPlane {N S : Type} (J : S × ℝ → N) {t t' ε ε' e b r : ℝ} (hr : 0 < r)
    (ht : t + ε * (Real.log r + b) = t') (hε : ε * e = ε') {p : ℂ × S} (hp : p.1 ≠ 0) :
    annulusMap J t ε (r * rayPlane e b p.1, p.2) = annulusMap J t' ε' p := by
  refine Prod.ext ?_ (congrArg (fun θ => J (p.2, θ)) ?_)
  · show t + ε * Real.log ‖r * rayPlane e b p.1‖ = t' + ε' * Real.log ‖p.1‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.log_mul hr.ne'
      (norm_ne_zero_iff.2 (rayPlane_ne_zero hp)), log_norm_rayPlane hp, ← ht, ← hε]
    ring
  · show Complex.arg (r * (_ * p.1)) = Complex.arg p.1
    rw [Complex.arg_real_mul _ hr, Complex.arg_real_mul _ (Real.exp_pos _)]

/-- **A ring is a cylinder with two holes which is closed up by a neck.** -/
theorem SurfaceNeck.IsRing.exists_isStack {X : TwistedSpace} {O O' : Opens ℂ} {q ρ : ℝ}
    {h : IsPlaneLabelling ![fun w => (1 - w) * (1 - q / w), fun w => w] O}
    {h' : IsPlaneLabelling ![fun w => (1 - w) * (1 - q * w), fun w => w] O'}
    {σ : K.planePiece h → X.toPiece} {τ : K.planePiece h' → X.toPiece} (H : K.IsRing X σ τ ρ)
    (hJ : IsCircleProduct J) (hF : K.IsTurnedFrame J f v) {p : N → K} (hp : ∀ q, p (J q) = q.1)
    {z : N → ℂ} (hz : ∀ q, z (J q) = Complex.exp (q.2 * Complex.I)) (hzc : IsCircleMap z)
    (hac : IsCircleMap a) (hbc : IsCircleMap b) (ha : IsSquareTimes univ (fun y => K.right (p y)) a)
    (hb : IsSquareTimes univ (fun y => K.left (p y) * z y) b) :
    ∃ (t t' c : ℝ) (H₀ : IsStack a b [(t, z), (t', z)]) (j : (H₀.cylinder hf).piece → X.toPiece)
      (k : K.piece → (X.relabel swapSigns).toPiece) (e₁ e₀ : ℝ), t < t' ∧ t' ≤ 1 - c ∧
      c ∈ Ioc 0 1 ∧ (H₀.cylinder hf).IsIn v X j ∧ range j = range τ ∧
      K.IsIn (X.relabel swapSigns) k ∧ K.IsPolar J (H₀.cylinder hf).base j k (Iio 1) 1 c ∧
      K.IsPolar J (H₀.cylinder hf).base j k (Ioi 1) (-1) c ∧ 0 < e₁ ∧ e₀ = Real.log (√q) ∧
      ∀ x, ∃ y, σ y = k x ∧ K.planeBase h y = (rayPlane e₁ e₀ (K.plane x), (K.base x).2) := by
  obtain ⟨H₀, j, hj, hjτ, hjb⟩ := H.exists_outerStack hf hJ hF hp hz hzc hac hbc ha hb
  have hq0 := H.pos
  have hq : Real.log √q = Real.log q / 2 := Real.log_sqrt hq0.le
  have hq1 : Real.log q < 0 := Real.log_neg hq0 (H.lt_sq.trans (pow_lt_one₀ H.radius_pos.le
    H.radius_lt_one two_ne_zero))
  obtain ⟨e, he⟩ : ∃ e, e = -Real.log q / 4 := ⟨_, rfl⟩
  have he0 : 0 < e := by linarith
  have hκ : (-2 * Real.log q)⁻¹ * e = 1 / 8 := by
    rw [he]
    field_simp [hq1.ne]
    norm_num
  obtain ⟨k, hk, hkσ⟩ := H.exists_neck he0 (by linarith)
  have hpos (x) : 0 < ‖K.plane x‖ := norm_pos_iff.2 (plane_ne_zero x)
  have hlog : ∀ x y, K.planeBase h y = (rayPlane e (Real.log √q) (K.plane x), (K.base x).2) →
      0 < ‖(K.planeBase h y).1‖ ∧
        Real.log ‖(K.planeBase h y).1‖ = e * Real.log ‖K.plane x‖ + Real.log √q := fun x y hy => by
    rw [hy]
    exact ⟨norm_pos_iff.2 (rayPlane_ne_zero (plane_ne_zero x)), log_norm_rayPlane (plane_ne_zero x)⟩
  refine ⟨_, _, 1 / 8, H₀, j, k, e, _, by norm_num, by norm_num, by norm_num, hj, hjτ, hk,
    fun x hx => ?_, fun x hx => ?_, he0, rfl, hkσ⟩
  · obtain ⟨y, hy, hyb⟩ := hkσ x
    obtain ⟨h1, h2⟩ := hlog x y hyb
    have h3 := Real.log_neg (hpos x) hx
    have h4 : -1 < Real.log ‖K.plane x‖ := (Real.lt_log_iff_exp_lt (hpos x)).2 (base_mem x).1
    obtain ⟨y', hy', hyb'⟩ := H.exists_inner y ((Real.log_lt_log_iff h1 (Real.sqrt_pos.2 hq0)).1
      (by nlinarith))
    obtain ⟨x', hx', hxb, -⟩ := hjb y'
    have h5 : K.planeBase h' y' =
        (((q ^ 2)⁻¹ : ℝ) * rayPlane e (Real.log √q) (K.base x).1, (K.base x).2) := by
      rw [hyb', hyb, Complex.ofReal_inv, Complex.ofReal_pow, ← div_eq_inv_mul]
      rfl
    refine ⟨x', hx'.trans (hy'.trans hy), (hxb ?_).trans ((congrArg _ h5).trans
      (annulusMap_rayPlane J (by positivity) ?_ hκ (plane_ne_zero x)))⟩
    · rw [hyb', norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le, one_le_div
        (by positivity), ← Real.log_le_log_iff (by positivity) h1, Real.log_pow, h2]
      push_cast
      nlinarith
    · rw [Real.log_inv, Real.log_pow, hq]
      push_cast
      field_simp [hq1.ne]
      norm_num
  · obtain ⟨y, hy, hyb⟩ := hkσ x
    obtain ⟨h1, h2⟩ := hlog x y hyb
    have h3 := Real.log_pos hx
    have h4 : Real.log ‖K.plane x‖ < 1 := (Real.log_lt_iff_lt_exp (hpos x)).2 (base_mem x).2
    obtain ⟨y', hy', hyb'⟩ := H.exists_outer y ((Real.log_lt_log_iff (Real.sqrt_pos.2 hq0) h1).1
      (by nlinarith))
    obtain ⟨x', hx', -, hxb⟩ := hjb y'
    have h5 : K.planeBase h' y' =
        ((1 : ℝ) * rayPlane e (Real.log √q) (K.base x).1, (K.base x).2) := by
      rw [hyb', hyb, Complex.ofReal_one, one_mul]
      rfl
    refine ⟨x', hx'.trans (hy'.trans hy), (hxb ?_).trans ((congrArg _ h5).trans
      (annulusMap_rayPlane J one_pos ?_ hκ (plane_ne_zero x)))⟩
    · rw [hyb', h2]
      nlinarith
    · rw [Real.log_one, hq]
      field_simp [hq1.ne]
      ring

end FurtherProofs.PropertyP
