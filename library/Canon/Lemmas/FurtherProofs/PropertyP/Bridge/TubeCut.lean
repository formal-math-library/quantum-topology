/-
The tube without its middle in the cylinder over the cut three-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CutNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.NeckLift
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TubeSides
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CollarMaps

/-!
# The tube in the cut cylinder

A tube joins the first and the last hole of the cylinder over the cut three-manifold.  The neck in
its middle is cut; one half is a part of the neck around the first hole, and the other half one of
the neck around the last hole.

## Main results

* `FurtherProofs.PropertyP.mem_outside_iff`: the middle of the tube is a fibre.
* `FurtherProofs.PropertyP.exists_cutMap`: the tube without its middle in the cut cylinder.
* `FurtherProofs.PropertyP.exists_crossing`: together with the necks around the two holes.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {a b E : N → ℂ} {r δ : ℝ}
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]}
  (H : IsStack a b [(0, E)])
  {e : Fin 4 → (p : Circle × N) → TangentSpace ((𝓡 1).prod (𝓡 3)) p}
  (he : IsLocalFrameOn ((𝓡 1).prod (𝓡 3)) (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))
    ∞ e univ)
  {K : SurfaceNeck} {J : K × ℝ → N} (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
  (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r)
  {c : K.piece → (isLabelling_tube H δ).piece finrank_tube he} (hc : Piece.IsPart c)
  (hcb : ∀ x, (isLabelling_tube H δ).base finrank_tube he (c x) =
    (Circle.exp (Complex.arg (-K.plane x)),
      J ((K.base x).2, -(2 * δ + δ / 4 * Real.log ‖K.plane x‖))))

include hJ hr hδ hδr hcb in
/-- The middle of the tube is a fibre. -/
theorem mem_outside_iff (x : (isLabelling_tube H δ).piece finrank_tube he) :
    x ∈ K.outside hc ↔ shiftAngle E δ ((isLabelling_tube H δ).base finrank_tube he x).2 ≠ 1 := by
  have h0 : -(2 * δ) ∈ Ioo (-r) r := ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
  have h1 : Complex.exp ((-(2 * δ) : ℝ) * Complex.I) * Complex.exp (2 * δ * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    push_cast
    rw [neg_mul, neg_add_cancel, Complex.exp_zero]
  refine not_congr ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    have h2 : ‖K.plane y‖ = 1 := hy
    rw [hcb, h2, Real.log_one, mul_zero, add_zero, shiftAngle, hJ.apply_eq _ _ h0, h1]
  · obtain ⟨⟨z, y⟩, hp⟩ : ∃ p, (isLabelling_tube H δ).base finrank_tube he x = p := ⟨_, rfl⟩
    rw [hp] at hx
    have h2 : E y = Complex.exp ((-(2 * δ) : ℝ) * Complex.I) := by
      refine mul_right_cancel₀ (Complex.exp_ne_zero (2 * δ * Complex.I)) ?_
      rw [h1]
      exact hx
    have h3 : Complex.arg (E y) = -(2 * δ) := by
      rw [h2, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
      exact ⟨by linarith [h0.1], by linarith [h0.2, Real.pi_pos]⟩
    obtain ⟨s, hs⟩ := hJ.exists_eq y (by rw [h3]; exact abs_lt.2 h0)
    rw [h3] at hs
    have h4 : ((-(z : ℂ), s) : ℂ × K) ∈ K.region := by
      have h5 : ‖-(z : ℂ)‖ = 1 := by rw [norm_neg, Circle.norm_coe]
      exact ⟨by simp [h5], by simp [h5]⟩
    obtain ⟨x', hx'⟩ := SurfaceNeck.range_base.symm.subset h4
    have h5 : K.plane x' = -(z : ℂ) := congrArg Prod.fst hx'
    have h6 : (isLabelling_tube H δ).base finrank_tube he (c x') =
        (isLabelling_tube H δ).base finrank_tube he x := by
      rw [hcb, h5, hx', hp, norm_neg, Circle.norm_coe, Real.log_one, mul_zero, add_zero, hs,
        neg_neg, Circle.exp_arg]
    obtain ⟨g, rfl⟩ := IsLabelling.base_eq_iff.1 h6
    refine ⟨g • x', ?_, hc.map_smul g x'⟩
    show ‖K.plane (g • x')‖ = 1
    rw [SurfaceNeck.plane, SurfaceNeck.base_smul]
    show ‖K.plane x'‖ = 1
    rw [h5, norm_neg, Circle.norm_coe]

/-- The exponential map in polar coordinates. -/
theorem exp_log_sub {z : ℂ} (hz : z ≠ 0) :
    Complex.exp (Real.log ‖z‖ + Complex.arg (-z) * Complex.I) = -z := by
  have h := Complex.exp_log (neg_ne_zero.2 hz)
  rwa [Complex.log, norm_neg] at h

theorem IsTubePlane.apply_neck {γ : ℂ → ℂ} (hγ : IsTubePlane (δ / 4) γ) (hδ : 0 < δ) {w z : ℂ}
    (hz : Real.log ‖z‖ ∈ Ioo (-1) 1) (hz0 : z ≠ 0) (hw : w.re = Complex.arg (-z))
    (hw' : w.im = -(δ / 4 * Real.log ‖z‖)) :
    (‖z‖ < 1 → γ w = -(δ / 32 * Complex.I / z)) ∧ (1 < ‖z‖ → γ w = δ / 32 * Complex.I * z) := by
  have h1 := exp_log_sub hz0
  have h2 := norm_pos_iff.2 hz0
  have hd : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hδ.ne'
  have h3 : (w.im : ℂ) / ((δ / 4 : ℝ) : ℂ) = -Real.log ‖z‖ := by
    rw [hw']
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h4 := Real.log_neg h2 h
    rw [hγ.upper ⟨by nlinarith, by nlinarith [hz.1]⟩, h3, hw]
    rw [show (-(Real.log ‖z‖ : ℂ) - Complex.arg (-z) * Complex.I) =
      -(Real.log ‖z‖ + Complex.arg (-z) * Complex.I) by ring, Complex.exp_neg, h1]
    push_cast
    field_simp
    ring
  · have h4 := Real.log_pos h
    rw [hγ.lower ⟨by nlinarith [hz.2], by nlinarith⟩, h3, hw, neg_neg, h1]
    push_cast
    ring

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
include hJ hr hδ hδr in
/-- The neck in the coordinates of the tube. -/
theorem tubeAngle_neck (hE : IsCircleMap E) {z : ℂ} (hz : Real.log ‖z‖ ∈ Ioo (-1) 1) (s : K) :
    tubeAngle E δ (Circle.exp (Complex.arg (-z)), J (s, -(2 * δ + δ / 4 * Real.log ‖z‖))) =
      Complex.arg (-z) - δ / 4 * Real.log ‖z‖ * Complex.I := by
  have h1 : -(2 * δ + δ / 4 * Real.log ‖z‖) = -(δ / 4 * Real.log ‖z‖) - 2 * δ := by ring
  have h2 := (hJ.shift hE hr hδ.1 (by linarith [hδ.1])).arg_apply (by linarith [hδ.1]) s
    (t := -(δ / 4 * Real.log ‖z‖)) ⟨by nlinarith [hz.2, hδ.1], by nlinarith [hz.1, hδ.1]⟩
  refine Complex.ext ?_ ?_
  · rw [tubeAngle_re, Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos |>.2]
    · simp
    · have := Complex.arg_mem_Ioc (-z)
      exact ⟨this.1, by linarith [this.2]⟩
  · rw [tubeAngle_im, h1]
    refine h2.trans ?_
    simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The coordinates in the plane of a point of the cut cylinder which comes from the tube. -/
theorem cutPlane_eq (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    [IsManifold (𝓡 2) ∞ S] {J : S × ℝ → N} (hJ : IsCollar E J r) (hr : r ≤ Real.pi)
    {n : Fin 3 → S → ℝ} {u : Fin 3 → (s : S) → TangentSpace (𝓡 2) s}
    (h : IsProductCollar J r n u f v a b) (hδ : δ ∈ Ioo 0 1) (hδr : 3 * δ < r) {q : N → S}
    (hq : (∀ s, ∀ t ∈ Ioo (-(r - 2 * δ)) (r - 2 * δ), q (shiftCollar J δ (s, t)) = s) ∧
      ∀ x, |Complex.arg (shiftAngle E δ x)| < r - 2 * δ →
        shiftCollar J δ (q x, Complex.arg (shiftAngle E δ x)) = x ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ q x)
    {γ : ℂ → ℂ} (hγ : IsTubePlane (δ / 4) γ) {p : Circle × N} (hp : p ∈ tubeSides H.isCircleMap δ)
    {y : (H.cutCylinder hf δ).piece}
    (hy : (H.cutCylinder hf δ).base y = sideLift H.isCircleMap J δ r q γ p) :
    H.cutPlane hf δ y = Complex.I * conj (γ (tubeAngle E δ p)) - 2 * δ +
      (if 0 < (tubeAngle E δ p).im then 0 else 2 * Real.pi : ℝ) := by
  rw [IsStack.cutPlane, hy, height_sideLift H.isCircleMap hJ hr h hδ hδr hq hγ hp]
  have h1 : (sideLift H.isCircleMap J δ r q γ p).1 = (γ (tubeAngle E δ p)).re := rfl
  rw [h1]
  refine Complex.ext ?_ ?_
  · simp
  · simp

variable (h : IsProductCollar J r K.normal K.tangent f v a b)
  (ha : ∀ s, a (J (s, 0)) = K.left s) (hb : ∀ s, b (J (s, 0)) = K.right s)
  (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
  (hvs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv : ∀ y, v y * v y = -1)
  (hev : ∀ p : ℝ × N, IsPlaneAt (cylinderFrame f) e (v p.2) (complexMatrix (Circle.exp p.1))
    (fun p => (Circle.exp p.1, p.2)) p)

include hJ hr h hδ hδr hvs hv hev hcb in
/-- **The tube off its middle** is contained in the cut cylinder. -/
theorem exists_cutMap {q : N → K}
    (hq : (∀ s, ∀ t ∈ Ioo (-(r - 2 * δ)) (r - 2 * δ), q (shiftCollar J δ (s, t)) = s) ∧
      ∀ x, |Complex.arg (shiftAngle E δ x)| < r - 2 * δ →
        shiftCollar J δ (q x, Complex.arg (shiftAngle E δ x)) = x ∧ ContMDiffAt (𝓡 3) (𝓡 2) ∞ q x)
    {γ : ℂ → ℂ} (hγ : IsTubePlane (δ / 4) γ) :
    ∃ m : K.cut hc → (H.cutCylinder hf δ).piece,
      (∀ x : K.outside hc, (H.cutCylinder hf δ).base (m x) = sideLift H.isCircleMap J δ r q γ
        ((isLabelling_tube H δ).base finrank_tube he x)) ∧ Piece.IsPart m ∧
      Piece.CarriesField (X := K.cut hc) m
        (fun x : K.outside hc => v ((isLabelling_tube H δ).base finrank_tube he x).2)
        fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := by
  obtain ⟨m, hmb, hm, hmv⟩ := exists_sides hJ hr h hδ hδr hv hq hγ hev H hf hvs he
  obtain ⟨i, hib, hi, hiv⟩ := (isLabelling_tube H δ).exists_inclusion (isLabelling_sides H δ)
    inf_le_left finrank_tube he fun p => v p.2
  obtain ⟨k, hk, hkp, hkv⟩ := hi.exists_inverse hiv (K.outside hc) (K.smul_mem_outside hc)
    fun x hx => by
      have h1 := (mem_outside_iff H he hJ hr hδ hδr hc hcb x).1 hx
      have h2 : (isLabelling_tube H δ).base finrank_tube he x ∈ tubeSides H.isCircleMap δ :=
        ⟨IsLabelling.base_mem x, h1⟩
      obtain ⟨y, hy⟩ := (IsLabelling.range_base (hA := isLabelling_sides H δ) (hE := finrank_tube)
        (he := he)).symm.subset h2
      obtain ⟨g, hg⟩ := IsLabelling.base_eq_iff.1 ((hib y).trans hy)
      exact ⟨g • y, (hi.map_smul g y).trans hg⟩
  refine ⟨m ∘ k, fun x => ?_, hm.comp hkp, hmv.comp hkv hm hkp⟩
  rw [← hk x, hib]
  exact hmb _

/-- The points of the cut cylinder are given by the coordinates in the plane and the image in the
three-manifold. -/
theorem base_eq_of_cutPlane_eq (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {y y' : (H.cutCylinder hf δ).piece} (h : H.cutPlane hf δ y = H.cutPlane hf δ y')
    (h' : CyclicCover.proj ((H.cutCylinder hf δ).base y).2 =
      CyclicCover.proj ((H.cutCylinder hf δ).base y').2) :
    (H.cutCylinder hf δ).base y = (H.cutCylinder hf δ).base y' := by
  refine Prod.ext ?_ (CyclicCover.ext h' ?_)
  · rw [← H.cutPlane_im hf, h, H.cutPlane_im]
  · rw [← H.cutPlane_re hf, h, H.cutPlane_re]

include hJ hr in
/-- Necks in the cut cylinder are saturated. -/
theorem mem_range_of_cutPlane_eq (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {k : K.piece → (H.cutCylinder hf δ).piece} (hk : Piece.IsPart k) {κ : ℂ → ℂ} {τ : ℝ}
    (hτ : Complex.exp (τ * Complex.I) = 1)
    (h : ∀ x, H.cutPlane hf δ (k x) = κ (K.plane x) ∧
      CyclicCover.proj ((H.cutCylinder hf δ).base (k x)).2 =
        J ((K.base x).2, (H.cutPlane hf δ (k x)).re - τ)) {x : K.piece}
    {y : (H.cutCylinder hf δ).piece} (hx : |(H.cutPlane hf δ (k x)).re - τ| < r)
    (hxy : H.cutPlane hf δ y = H.cutPlane hf δ (k x)) : y ∈ range k := by
  have h1 : E (CyclicCover.proj ((H.cutCylinder hf δ).base y).2) =
      Complex.exp (((H.cutPlane hf δ (k x)).re - τ : ℝ) * Complex.I) := by
    have h2 := CyclicCover.exp_height ((H.cutCylinder hf δ).base y).2
    rw [← H.cutPlane_re hf, hxy] at h2
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, hτ, div_one]
    exact h2.symm
  have h2 : Complex.arg (E (CyclicCover.proj ((H.cutCylinder hf δ).base y).2)) =
      (H.cutPlane hf δ (k x)).re - τ := by
    have h3 := abs_lt.1 hx
    rw [h1, Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨s, hs⟩ := hJ.exists_eq _ (h2.symm ▸ hx)
  obtain ⟨x', hx'⟩ := SurfaceNeck.range_base.symm.subset
    (show ((K.plane x, s) : ℂ × K) ∈ K.region from SurfaceNeck.base_mem x)
  have h3 : K.plane x' = K.plane x := by rw [SurfaceNeck.plane, hx']
  have h4 : H.cutPlane hf δ (k x') = H.cutPlane hf δ (k x) := by rw [(h x').1, (h x).1, h3]
  obtain ⟨g, hg⟩ := HoledCylinder.base_eq_iff.1 (base_eq_of_cutPlane_eq H hf (h4.trans hxy.symm) (by
    rw [(h x').2, h4, hx', ← h2, hs]))
  exact ⟨g • x', (hk.map_smul g x').trans hg⟩

include hJ hr h ha hb hδ hδr hvs hv hev hcb in
/-- **The tube in the cut cylinder.** -/
theorem exists_crossing (hcv : Piece.CarriesField c (fun x => normalField K.normal (K.base x).2)
      fun x => v ((isLabelling_tube H δ).base finrank_tube he x).2) :
    ∃ (k k' : K.piece → (H.cutCylinder hf δ).piece) (m : K.cut hc → (H.cutCylinder hf δ).piece),
      (Piece.IsPart k ∧ Piece.CarriesField k (fun x => normalField K.normal (K.base x).2)
        fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2)) ∧
      (Piece.IsPart k' ∧ Piece.CarriesField k' (fun x => normalField K.normal (K.base x).2)
        fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2)) ∧
      (Piece.IsPart m ∧ Piece.CarriesField (X := K.cut hc) m
        (fun x : K.outside hc => v ((isLabelling_tube H δ).base finrank_tube he x).2)
        fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2)) ∧
      (∀ x, H.cutPlane hf δ (k x) = -(2 * δ) - (δ / 32 : ℝ) / conj (K.plane x)) ∧
      (∀ x, H.cutPlane hf δ (k' x) =
        2 * Real.pi - 2 * δ + (δ / 32 : ℝ) * conj (K.plane x)) ∧
      (∀ x y, H.cutPlane hf δ y = H.cutPlane hf δ (k x) → y ∈ range k) ∧
      (∀ x y, H.cutPlane hf δ y = H.cutPlane hf δ (k' x) → y ∈ range k') ∧
      (∀ x (h : c x ∈ K.outside hc), (‖K.plane x‖ < 1 → m ⟨c x, h⟩ = k x) ∧
        (1 < ‖K.plane x‖ → m ⟨c x, h⟩ = k' x)) ∧
      ∀ x, (1 ≤ ‖K.plane x‖ → k x ∉ range m) ∧ (‖K.plane x‖ ≤ 1 → k' x ∉ range m) := by
  have hE := H.isCircleMap
  obtain ⟨q, hq⟩ := (hJ.shift hE hr hδ.1 (by linarith [hδ.1])).exists_projection
    (by linarith [hδ.1])
  obtain ⟨γ, hγ⟩ := exists_isTubePlane (d := δ / 4) ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  obtain ⟨m, hmb, hm, hmv⟩ := exists_cutMap H he hJ hr hδ hδr hc hcb h hf hvs hv hev hq hγ
  obtain ⟨k, hk, hkp, hkv⟩ := exists_firstNeck H hJ h ha hb hδ hδr hf
  obtain ⟨k', hk', hkp', hkv'⟩ := exists_lastNeck H hJ h ha hb hδ hδr hf
  have hlog := SurfaceNeck.log_norm_plane_mem (K := K)
  -- the points of the tube next to the middle
  have hout : ∀ x, ‖K.plane x‖ ≠ 1 → c x ∈ K.outside hc := by
    rintro x hx ⟨y, hy, hxy⟩
    obtain rfl := hc.injective hxy
    exact hx hy
  have hsides : ∀ x : K.outside hc,
      (isLabelling_tube H δ).base finrank_tube he x ∈ tubeSides hE δ := fun x =>
    ⟨IsLabelling.base_mem _, (mem_outside_iff H he hJ hr hδ hδr hc hcb x).1 x.2⟩
  have hang : ∀ x, tubeAngle E δ ((isLabelling_tube H δ).base finrank_tube he (c x)) =
      Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I := fun x => by
    rw [hcb]
    exact tubeAngle_neck hJ hr hδ hδr hE (hlog x) _
  have hproj : ∀ x, CyclicCover.proj (sideLift hE J δ r q γ
      ((isLabelling_tube H δ).base finrank_tube he (c x))).2 = J ((K.base x).2,
        (γ (tubeAngle E δ ((isLabelling_tube H δ).base finrank_tube he (c x)))).im - 2 * δ) :=
    fun x => by
      have h1 : |Complex.arg (shiftAngle E δ
          ((isLabelling_tube H δ).base finrank_tube he (c x)).2)| < r - 2 * δ := by
        have h2 := congrArg Complex.im (hang x)
        rw [tubeAngle_im] at h2
        rw [h2]
        have h3 := hlog x
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg]
        have h4 : (δ / 4 * Real.log ‖K.plane x‖ * Complex.I : ℂ).im =
            δ / 4 * Real.log ‖K.plane x‖ := by simp
        rw [h4]
        exact abs_lt.2 ⟨by nlinarith [h3.1, hδ.1], by nlinarith [h3.2, hδ.1]⟩
      refine (if_pos h1).trans (congrArg (fun s => J (s, _)) ?_)
      have h2 := hq.1 (K.base x).2 (-(δ / 4 * Real.log ‖K.plane x‖))
        ⟨by nlinarith [(hlog x).2, hδ.1], by nlinarith [(hlog x).1, hδ.1]⟩
      rw [hcb]
      refine Eq.trans (congrArg q ?_) h2
      exact congrArg (fun t => J (_, t)) (by ring)
  have hplane : ∀ x : K.outside hc, H.cutPlane hf δ (m x) = _ := fun x =>
    cutPlane_eq H hf hJ hr h hδ hδr hq hγ (hsides x) (hmb x)
  have hre : ∀ {w : ℂ} {τ : ℝ}, (Complex.I * conj w - 2 * δ + τ).re - τ = w.im - 2 * δ :=
    fun {w τ} => by simp
  have hbase : ∀ x (hx : ‖K.plane x‖ < 1), (H.cutCylinder hf δ).base (m ⟨c x, hout x hx.ne⟩) =
      (H.cutCylinder hf δ).base (k x) := fun x hx => by
    have h1 := hang x
    have h2 := (hγ.apply_neck hδ.1 (hlog x) (SurfaceNeck.plane_ne_zero x)
      (w := Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I)
      (by simp) (by simp)).1 hx
    have h3 : 0 < (Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I).im := by
      have := Real.log_neg (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x)) hx
      have h4 : (Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I).im =
        -(δ / 4 * Real.log ‖K.plane x‖) := by simp
      rw [h4]
      nlinarith [hδ.1]
    have h4 := hplane ⟨c x, hout x hx.ne⟩
    rw [h1, if_pos h3] at h4
    have h5 : H.cutPlane hf δ (m ⟨c x, hout x hx.ne⟩) = H.cutPlane hf δ (k x) := by
      rw [h4, h2, (hk x).1]
      simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      linear_combination (δ / 32 / conj (K.plane x) : ℂ) * Complex.I_sq
    refine base_eq_of_cutPlane_eq H hf h5 ?_
    refine (congrArg (fun p => CyclicCover.proj p.2) (hmb ⟨c x, hout x hx.ne⟩)).trans ?_
    rw [(hk x).2, ← h5, h4, hproj, h1]
    exact congrArg (fun t => J (_, t)) (by simp)
  have hbase' : ∀ x (hx : 1 < ‖K.plane x‖), (H.cutCylinder hf δ).base (m ⟨c x, hout x hx.ne'⟩) =
      (H.cutCylinder hf δ).base (k' x) := fun x hx => by
    have h1 := hang x
    have h2 := (hγ.apply_neck hδ.1 (hlog x) (SurfaceNeck.plane_ne_zero x)
      (w := Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I)
      (by simp) (by simp)).2 hx
    have h3 : ¬0 < (Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I).im := by
      have := Real.log_pos hx
      have h4 : (Complex.arg (-K.plane x) - δ / 4 * Real.log ‖K.plane x‖ * Complex.I).im =
        -(δ / 4 * Real.log ‖K.plane x‖) := by simp
      rw [h4]
      nlinarith [hδ.1]
    have h4 := hplane ⟨c x, hout x hx.ne'⟩
    rw [h1, if_neg h3] at h4
    have h5 : H.cutPlane hf δ (m ⟨c x, hout x hx.ne'⟩) = H.cutPlane hf δ (k' x) := by
      rw [h4, h2, (hk' x).1]
      simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
      push_cast
      linear_combination (-(δ / 32 * conj (K.plane x)) : ℂ) * Complex.I_sq
    refine base_eq_of_cutPlane_eq H hf h5 ?_
    refine (congrArg (fun p => CyclicCover.proj p.2) (hmb ⟨c x, hout x hx.ne'⟩)).trans ?_
    rw [(hk' x).2, ← h5, h4, hproj, h1]
    exact congrArg (fun t => J (_, t)) hre.symm
  obtain ⟨g, hg⟩ := SurfaceNeck.exists_smul_eq hc hcv hm hkp le_rfl zero_le_one
    (fun x hx => hout x (hx.2.trans_eq Real.exp_zero).ne) fun x hx =>
      hbase x (hx.2.trans_eq Real.exp_zero)
  obtain ⟨g', hg'⟩ := SurfaceNeck.exists_smul_eq hc hcv hm hkp' (neg_one_lt_zero.le) le_rfl
    (fun x hx => hout x (Real.exp_zero.symm.trans_lt hx.1).ne') fun x hx =>
      hbase' x (Real.exp_zero.symm.trans_lt hx.1)
  have hsm := fun g => (H.cutCylinder hf δ).piece.isEmbedding_smul g
  have hsv : ∀ g : Fin 2 → ℤˣ, Piece.CarriesField (fun x : (H.cutCylinder hf δ).piece => g • x)
      (fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2))
      fun x => v (CyclicCover.proj ((H.cutCylinder hf δ).base x).2) := fun g =>
    (hsm g).carriesField fun x => by rw [HoledCylinder.base_smul]
  have hcp : ∀ (g : Fin 2 → ℤˣ) y, H.cutPlane hf δ (g • y) = H.cutPlane hf δ y := fun g y => by
    rw [IsStack.cutPlane, IsStack.cutPlane, HoledCylinder.base_smul]
  have hA : ∀ x, ‖((δ / 32 : ℝ) : ℂ) / conj (K.plane x)‖ = δ / 32 / ‖K.plane x‖ := fun x => by
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ.1])]
  have hB : ∀ x, ‖((δ / 32 : ℝ) : ℂ) * conj (K.plane x)‖ = δ / 32 * ‖K.plane x‖ := fun x => by
    rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by linarith [hδ.1])]
  refine ⟨fun x => g • k x, fun x => g' • k' x, m, ⟨(hsm g).isPart.comp hkp,
    (hsv g).comp hkv (hsm g).isPart hkp⟩, ⟨(hsm g').isPart.comp hkp',
    (hsv g').comp hkv' (hsm g').isPart hkp'⟩, ⟨hm, hmv⟩, fun x => (hcp _ _).trans (hk x).1,
    fun x => (hcp _ _).trans (hk' x).1, fun x y hxy => ?_, fun x y hxy => ?_, fun x hx => ⟨fun h1 =>
      hg x ⟨(SurfaceNeck.base_mem x).1, h1.trans_eq Real.exp_zero.symm⟩, fun h1 =>
      hg' x ⟨Real.exp_zero.trans_lt h1, (SurfaceNeck.base_mem x).2⟩⟩, fun x => ⟨fun hx => ?_,
      fun hx => ?_⟩⟩
  · refine mem_range_of_cutPlane_eq H hJ hr hf ((hsm g).isPart.comp hkp) (τ := 0) (by simp)
      (κ := fun z => -(2 * δ) - (δ / 32 : ℝ) / conj z) (fun x => ?_) ?_ hxy
    · rw [Function.comp_apply, hcp, HoledCylinder.base_smul, sub_zero]
      exact hk x
    · rw [Function.comp_apply, hcp, sub_zero, (hk x).1]
      have h1 := (Complex.abs_re_le_norm _).trans_eq (hA x)
      have h2 : δ / 32 / ‖K.plane x‖ < δ := by
        rw [div_lt_iff₀ (norm_pos_iff.2 (SurfaceNeck.plane_ne_zero x))]
        nlinarith [hδ.1, (SurfaceNeck.norm_plane_mem x).1]
      have h3 := abs_le.1 h1
      rw [Complex.sub_re, show (-(2 * δ) : ℂ).re = -(2 * δ) by simp]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · refine mem_range_of_cutPlane_eq H hJ hr hf ((hsm g').isPart.comp hkp') (τ := 2 * Real.pi)
      (by simp) (κ := fun z => 2 * Real.pi - 2 * δ + (δ / 32 : ℝ) * conj z) (fun x => ?_) ?_ hxy
    · rw [Function.comp_apply, hcp, HoledCylinder.base_smul]
      exact hk' x
    · rw [Function.comp_apply, hcp, (hk' x).1]
      have h1 := (Complex.abs_re_le_norm _).trans_eq (hB x)
      have h2 : δ / 32 * ‖K.plane x‖ < δ := by
        nlinarith [hδ.1, (SurfaceNeck.norm_plane_mem x).2]
      have h3 := abs_le.1 h1
      rw [Complex.add_re, show (2 * Real.pi - 2 * δ : ℂ).re = 2 * Real.pi - 2 * δ by simp]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  · rintro ⟨y, hy⟩
    have h1 := (hplane y).symm.trans ((congrArg (H.cutPlane hf δ) hy).trans
      ((hcp g (k x)).trans (hk x).1))
    have h2 : δ / 32 / ‖K.plane x‖ ≤ δ / 32 := div_le_self (by linarith [hδ.1]) hx
    have h3 := (hA x).trans_le h2
    have h4 := hγ.lt_norm (tubeAngle_mem hE hδ (hsides y))
    split_ifs at h1 with h5
    · have h6 : Complex.I * conj (γ (tubeAngle E δ ((isLabelling_tube H δ).base finrank_tube he
          y.1))) = -(((δ / 32 : ℝ) : ℂ) / conj (K.plane x)) := by
        push_cast at h1 ⊢
        linear_combination h1
      have h7 := congrArg norm h6
      rw [norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj, norm_neg] at h7
      linarith
    · have h6 := (hre.symm.trans (congrArg (fun z : ℂ => z.re - 2 * Real.pi) h1))
      have h7 := im_tubePlane_mem hE hδ hγ (hsides y)
      have h8 := abs_le.1 ((Complex.abs_re_le_norm _).trans h3)
      rw [Complex.sub_re (-(2 * δ) : ℂ), show (-(2 * δ) : ℂ).re = -(2 * δ) by simp] at h6
      linarith [h7.1, hδ.2, Real.two_le_pi]
  · rintro ⟨y, hy⟩
    have h1 := (hplane y).symm.trans ((congrArg (H.cutPlane hf δ) hy).trans
      ((hcp g' (k' x)).trans (hk' x).1))
    have h2 : δ / 32 * ‖K.plane x‖ ≤ δ / 32 := mul_le_of_le_one_right (by linarith [hδ.1]) hx
    have h3 := (hB x).trans_le h2
    have h4 := hγ.lt_norm (tubeAngle_mem hE hδ (hsides y))
    split_ifs at h1 with h5
    · have h6 := (hre.symm.trans (congrArg (fun z : ℂ => z.re - (0 : ℝ)) h1))
      have h7 := im_tubePlane_mem hE hδ hγ (hsides y)
      have h8 := abs_le.1 ((Complex.abs_re_le_norm _).trans h3)
      rw [Complex.add_re, show (2 * Real.pi - 2 * δ : ℂ).re = 2 * Real.pi - 2 * δ by simp] at h6
      linarith [h7.2, hδ.2, Real.two_le_pi]
    · have h6 : Complex.I * conj (γ (tubeAngle E δ ((isLabelling_tube H δ).base finrank_tube he
          y.1))) = ((δ / 32 : ℝ) : ℂ) * conj (K.plane x) := by
        push_cast at h1 ⊢
        linear_combination h1
      have h7 := congrArg norm h6
      rw [norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj] at h7
      linarith

end FurtherProofs.PropertyP
