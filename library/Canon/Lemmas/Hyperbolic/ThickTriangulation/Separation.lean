/-
Tubes and horoballs are far apart, and their vectors and projections.
-/
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Classes

/-!
# Separation of tubes and horoballs

With the constants of the collar lemma, points within one of each other are in tubes about one
axis or in one horoball, and never one in a tube and the other in a horoball. The horoball has a
null vector whose value is `2 cosh δ` on its border; the axis has an orthogonal projection.

## Main results

* `Hyperbolic.ThickTriangulation.Scale`, `nonempty_scale`: the constants.
* `Scale.isAxial_of_near`, `Scale.not_near_horoball`, `Scale.cuspVector_eq_of_near`: separation.
* `Scale.exists_inHoroball_near`, `exists_inTube_near`: the borders.
-/

noncomputable section

open Complex ComplexConjugate Matrix MatrixGroups Set

namespace Hyperbolic.ThickTriangulation

open Jorgensen SiteCells

variable (H : Subgroup SL(2, ℂ))

/-- The radius of a tube as a distance from the axis. -/
def tubeDepth (E : ℝ) (P : SL(2, ℂ)) : ℝ := Real.arsinh (tubeRadius H E P)

/-- The band of a tube: the points that are between two and four steps inside it. -/
def InBand (E δ : ℝ) (P : SL(2, ℂ)) (p : UpperHalfSpace) : Prop :=
  IsTube H E P ∧ axisDist (P • p) ∈ Icc (tubeDepth H E P - 4 * δ) (tubeDepth H E P - 2 * δ)

/-- The point is outside all wide tubes. -/
def OutsideTubes (E : ℝ) (p : UpperHalfSpace) : Prop := ∀ P, IsTube H E P → ¬ InTube H E P p

/-- The domain of the net: the points outside the tubes and horoballs, and the bands. -/
def netDomain (E δ : ℝ) : Set UpperHalfSpace :=
  {p | (OutsideTubes H E p ∧ ∀ P, ¬ InHoroball H E P p) ∨ ∃ P, InBand H E δ P p}

variable {H}

/-- The inside of a tube in distances. -/
theorem inTube_iff {E : ℝ} {P : SL(2, ℂ)} {p : UpperHalfSpace} :
    InTube H E P p ↔ axisDist (P • p) < tubeDepth H E P :=
  Real.arsinh_lt_arsinh.symm

/-- A wide tube is deeper than four. -/
theorem IsTube.four_le {E : ℝ} {P : SL(2, ℂ)} (h : IsTube H E P) : 4 ≤ tubeDepth H E P := by
  rw [tubeDepth, ← Real.arsinh_sinh 4]
  exact Real.arsinh_le_arsinh.2 h

/-- The band is inside its tube. -/
theorem InBand.inTube {E δ : ℝ} (hδ : 0 < δ) {P : SL(2, ℂ)} {p : UpperHalfSpace}
    (h : InBand H E δ P p) : InTube H E P p :=
  inTube_iff.2 (by linarith [h.2.2])

/-- The constants: the collar, the separation of the net, and the displacement in its domain. -/
structure Scale where
  /-- The displacement defining the thin part, as a hyperbolic cosine less one. -/
  E : ℝ
  /-- The separation of the net. -/
  δ : ℝ
  E_pos : 0 < E
  δ_pos : 0 < δ
  δ_le : δ ≤ 1 / 40
  commute : ∀ (H : Subgroup SL(2, ℂ)), IsLift H → ∀ g ∈ H, ∀ h ∈ H, ∀ p q : UpperHalfSpace,
    Real.cosh (dist p (g • p)) ≤ 1 + E → Real.cosh (dist q (h • q)) ≤ 1 + E →
    dist p q ≤ 1 → Commute g h
  le_dist : ∀ (H : Subgroup SL(2, ℂ)), IsLift H → ∀ p ∈ netDomain H E δ, ∀ B ∈ H,
    B ≠ 1 → B ≠ -1 → δ ≤ dist p (B • p)

/-- Slightly inside a wide tube the radius is at least half of the tube radius. -/
theorem IsTube.half_tubeRadius_le {E : ℝ} {P : SL(2, ℂ)} (hP : IsTube H E P) {p : UpperHalfSpace}
    (hp : tubeDepth H E P - 1 / 10 ≤ axisDist (P • p)) :
    1 / 2 * tubeRadius H E P ≤ radius (P • p) := by
  rw [← sinh_axisDist, show tubeRadius H E P = Real.sinh (tubeDepth H E P) from
    (Real.sinh_arsinh _).symm]
  have h4 := hP.four_le
  set d := tubeDepth H E P
  have h1 : Real.sinh d * Real.exp (-(1 / 10)) - Real.sinh (d - 1 / 10) ≤ 1 / 5 := by
    rw [Real.sinh_eq, Real.sinh_eq, neg_sub, show (Real.exp (d - 1 / 10) -
      Real.exp (1 / 10 - d)) = Real.exp d * Real.exp (-(1 / 10)) -
      Real.exp (-d) * Real.exp (1 / 10) by rw [← Real.exp_add, ← Real.exp_add]; ring_nf]
    have ha := Real.exp_le_exp.2 (show (1 / 10 : ℝ) ≤ 1 by norm_num)
    have hb : Real.exp (-d) ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith)
    have hc : Real.exp (-4) * Real.exp 1 ≤ 2 / 5 := by
      have h3 : Real.exp 1 * (Real.exp (-4) * Real.exp 1) ≤ 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_one_iff.2 (by norm_num)
      nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos (-4), Real.exp_pos 1,
        Real.exp_one_gt_d9]
    nlinarith [mul_le_mul hb ha (Real.exp_pos (1 / 10)).le (Real.exp_pos (-4)).le,
      Real.exp_pos (-d), Real.exp_pos (-(1 / 10))]
  have h2 : 9 / 10 ≤ Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_le_exp (-(1 / 10) : ℝ)]
  have hs : 4 ≤ Real.sinh d := h4.trans (Real.self_le_sinh_iff.2 (by linarith))
  nlinarith [Real.sinh_le_sinh.2 hp, mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.sinh d by linarith)]

/-- **The constants exist.** -/
theorem nonempty_scale : Nonempty Scale := by
  obtain ⟨E, hE, hcol⟩ := exists_collar_constant
  obtain ⟨a, ha, hthick⟩ := exists_thick hE
  set m := min a (E / 4) with hm
  have hm0 : 0 < m := lt_min ha (by linarith)
  obtain ⟨ρ, hρ, hρm⟩ := Metric.mem_nhds_iff.1 ((Real.continuous_cosh.continuousAt (x := 0)
    ).preimage_mem_nhds (Iio_mem_nhds (show Real.cosh 0 < 1 + m by simpa using hm0)))
  set δ := min (1 / 40) (ρ / 2) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (half_pos hρ)
  have hδm : Real.cosh δ < 1 + m := hρm (by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos hδ]
    linarith [min_le_right (1 / 40 : ℝ) (ρ / 2)])
  refine ⟨⟨E, δ, hE, hδ, min_le_left _ _, hcol, fun H hH p hp B hB h1 h2 => ?_⟩⟩
  suffices 1 + m ≤ Real.cosh (dist p (B • p)) by
    have := (hδm.trans_le this).le
    rwa [Real.cosh_le_cosh, abs_of_pos hδ, abs_of_nonneg dist_nonneg] at this
  rcases hp with ⟨hout, hball⟩ | ⟨P, hP⟩
  · exact le_trans (by linarith [min_le_left a (E / 4)]) (hthick H hH p hout hball B hB h1 h2)
  · refine le_trans (by linarith [min_le_right a (E / 4)])
      (hH.le_cosh_dist_of_inTube hE (hcol H hH) (hP.inTube hδ) (c := 1 / 2)
        ⟨by norm_num, by norm_num⟩ (hP.1.half_tubeRadius_le ?_) hB h1 h2)
    linarith [hP.2.1, min_le_left (1 / 40 : ℝ) (ρ / 2)]

namespace Scale

variable (K : Scale) (hH : IsLift H)

include hH

/-- **Near points of tubes have one axis.** -/
theorem isAxial_of_near {P Q : SL(2, ℂ)} {p q : UpperHalfSpace} (hp : InTube H K.E P p)
    (hq : InTube H K.E Q q) (hd : dist p q ≤ 1) : IsAxial (Q * P⁻¹) := by
  obtain ⟨u, hu, hup⟩ := hH.exists_of_inTube K.E_pos hp
  obtain ⟨v, hv, hvq⟩ := hH.exists_of_inTube K.E_pos hq
  exact isAxial_of_commute hv.2 hu.2
    (K.commute H hH _ hv.1 _ hu.1 q p hvq.le hup.le (by rwa [dist_comm]))

/-- Near points of tubes see the same tube. -/
theorem tube_eq_of_near {P Q : SL(2, ℂ)} {p q : UpperHalfSpace} (hp : InTube H K.E P p)
    (hq : InTube H K.E Q q) (hd : dist p q ≤ 1) :
    tubeRadius H K.E Q = tubeRadius H K.E P ∧
      ∀ x : UpperHalfSpace, radius (Q • x) = radius (P • x) := by
  have hM := K.isAxial_of_near hH hp hq hd
  constructor
  · rw [← tubeRadius_isAxial_mul hM K.E P, inv_mul_cancel_right]
  · intro x
    rw [← radius_smul_of_isAxial hM (P • x), ← mul_smul, inv_mul_cancel_right]

/-- The point near a tube and inside a second one is inside the first. -/
theorem inTube_of_near {P Q : SL(2, ℂ)} {p q : UpperHalfSpace} (hp : InTube H K.E P p)
    (hq : InTube H K.E Q q) (hd : dist p q ≤ 1) : InTube H K.E P q := by
  obtain ⟨h1, h2⟩ := K.tube_eq_of_near hH hp hq hd
  rw [InTube, ← h1, ← h2]
  exact hq

/-- A band point near a tube is in the band of that tube. -/
theorem inBand_of_near {P Q : SL(2, ℂ)} {p q : UpperHalfSpace} (hP : IsTube H K.E P)
    (hp : InTube H K.E P p) (hq : InBand H K.E K.δ Q q) (hd : dist p q ≤ 1) :
    InBand H K.E K.δ P q := by
  obtain ⟨h1, h2⟩ := K.tube_eq_of_near hH hp (hq.inTube K.δ_pos) hd
  refine ⟨hP, ?_⟩
  have h3 := hq.2
  rwa [tubeDepth, axisDist, h1, h2] at h3

/-- **No tube is near a horoball.** -/
theorem not_near_horoball {P Q : SL(2, ℂ)} {p q : UpperHalfSpace} (hp : InTube H K.E P p)
    (hq : InHoroball H K.E Q q) : 1 < dist p q := by
  by_contra! hd
  obtain ⟨u, hu, hup⟩ := hH.exists_of_inTube K.E_pos hp
  obtain ⟨w, hw, hwq⟩ := hq.exists_lt K.E_pos
  exact not_commute_axial_trans hu.2 hw.2 (K.commute H hH _ hu.1 _ hw.1 p q hup.le hwq.le hd)

omit hH in
/-- The null vector of a horoball, of value `2 cosh δ` on its border. -/
def cuspVector (H : Subgroup SL(2, ℂ)) (P : SL(2, ℂ)) : Space :=
  (2 * Real.cosh K.δ / √(2 * K.E)) • (cuspWidth H P • congruence P⁻¹ infVector)

/-- **Near points of horoballs have one horoball.** -/
theorem cuspVector_eq_of_near {P Q : SL(2, ℂ)} {p q : UpperHalfSpace}
    (hp : InHoroball H K.E P p) (hq : InHoroball H K.E Q q) (hd : dist p q ≤ 1) :
    K.cuspVector H Q = K.cuspVector H P := by
  obtain ⟨w, hw, hwp⟩ := hp.exists_lt K.E_pos
  obtain ⟨w', hw', hwq⟩ := hq.exists_lt K.E_pos
  have hM := apply_one_zero_of_commute hw'.2 hw.2
    (K.commute H hH _ hw'.1 _ hw.1 q p hwq.le hwp.le (by rwa [dist_comm]))
  have h := cuspWidth_smul_congruence (H := H) hM P
  rw [inv_mul_cancel_right] at h
  rw [cuspVector, cuspVector, h]

omit hH

/-- The value of the vector of a horoball. -/
theorem polar_cuspVector (P : SL(2, ℂ)) (p : UpperHalfSpace) :
    polar (K.cuspVector H P) (ofPoint p) =
      2 * Real.cosh K.δ * (cuspWidth H P / (√(2 * K.E) * (P • p).t)) := by
  have h : polar (congruence P⁻¹ infVector) (ofPoint p) = 1 / (P • p).t := by
    conv_lhs => rw [← inv_smul_smul P p]
    exact polar_congruence_infty_ofPoint _ _
  rw [cuspVector, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h]
  simp only [smul_eq_mul]
  field_simp

/-- The horoball is where its vector is below `2 cosh δ`. -/
theorem inHoroball_iff {P : SL(2, ℂ)} (hP : (transPart H P).Nonempty) {p : UpperHalfSpace} :
    InHoroball H K.E P p ↔ polar (K.cuspVector H P) (ofPoint p) < 2 * Real.cosh K.δ := by
  have := K.E_pos
  have ht := (P • p).t_pos
  have hs : 0 < √(2 * K.E) := Real.sqrt_pos.2 (by linarith)
  rw [polar_cuspVector, mul_lt_iff_lt_one_right (by positivity), div_lt_one (by positivity)]
  exact and_iff_right hP

/-- **Near a horoball**: a value at most `2 cosh δ exp s` puts the horoball within `s`. -/
theorem exists_inHoroball_near {P : SL(2, ℂ)} (hP : (transPart H P).Nonempty) {p : UpperHalfSpace}
    {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η)
    (h : polar (K.cuspVector H P) (ofPoint p) ≤ 2 * Real.cosh K.δ * Real.exp s) :
    ∃ q, InHoroball H K.E P q ∧ dist p q ≤ s + η := by
  have := K.E_pos
  have ht := (P • p).t_pos
  have hr : 0 < √(2 * K.E) := Real.sqrt_pos.2 (by linarith)
  rw [polar_cuspVector, mul_le_mul_iff_of_pos_left (by positivity)] at h
  set t' := (P • p).t * Real.exp (s + η) with ht'
  have ht0 : 0 < t' := by positivity
  refine ⟨P⁻¹ • UpperHalfSpace.mk (P • p).z t' ht0, ⟨hP, ?_⟩, ?_⟩
  · rw [smul_inv_smul, UpperHalfSpace.mk_t, ht', ← mul_assoc]
    rw [div_le_iff₀ (by positivity)] at h
    calc cuspWidth H P ≤ Real.exp s * (√(2 * K.E) * (P • p).t) := h
      _ < Real.exp (s + η) * (√(2 * K.E) * (P • p).t) :=
          mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) (by positivity)
      _ = _ := by ring
  · rw [← dist_smul P, smul_inv_smul]
    refine le_of_eq ?_
    show dist (UpperHalfSpace.mk (P • p).z (P • p).t (P • p).t_pos)
      (UpperHalfSpace.mk (P • p).z t' ht0) = _
    rw [dist_mk_mk_of_z_eq, ht', mul_div_cancel_left₀ _ ht.ne', Real.log_exp,
      abs_of_nonneg (by linarith)]

end Scale

/-- **Near a tube**: a distance from the axis of at most the depth and `s` puts the tube within
`s`. -/
theorem exists_inTube_near {E : ℝ} {P : SL(2, ℂ)} (hP : IsTube H E P) {p : UpperHalfSpace}
    {s η : ℝ} (hs : 0 ≤ s) (hη : 0 < η) (h : axisDist (P • p) ≤ tubeDepth H E P + s) :
    ∃ q, InTube H E P q ∧ dist p q ≤ s + η := by
  have h4 := hP.four_le
  have h0 := axisDist_nonneg (P • p)
  obtain ⟨r, hr0, hr, hrd⟩ : ∃ r, 0 ≤ r ∧ r < tubeDepth H E P ∧
      |axisDist (P • p) - r| ≤ s + η := by
    refine ⟨min (axisDist (P • p)) (max 0 (tubeDepth H E P - η)), le_min h0 (le_max_left _ _),
      lt_of_le_of_lt (min_le_right _ _) (max_lt (by linarith) (by linarith)), ?_⟩
    rcases le_total (axisDist (P • p)) (max 0 (tubeDepth H E P - η)) with hle | hle
    · rw [min_eq_left hle, sub_self, abs_zero]
      linarith
    · rw [min_eq_right hle, abs_of_nonneg (by linarith)]
      linarith [le_max_right 0 (tubeDepth H E P - η)]
  obtain ⟨q, hq, hd, -⟩ := exists_axisDist_eq (P • p) hr0
  refine ⟨P⁻¹ • q, inTube_iff.2 (by rw [smul_inv_smul, hq]; exact hr), ?_⟩
  rw [← dist_smul P, smul_inv_smul, hd]
  exact hrd

/-! ### Equivariance -/

/-- The inside of a tube moves with the frame. -/
theorem inTube_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) {E : ℝ} {P : SL(2, ℂ)} {p : UpperHalfSpace} :
    InTube H E (P * C) p ↔ InTube H E P (C • p) := by
  rw [InTube, InTube, tubeRadius_mul_mem hC, mul_smul]

/-- The inside of a horoball moves with the frame. -/
theorem inHoroball_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) {E : ℝ} {P : SL(2, ℂ)}
    {p : UpperHalfSpace} : InHoroball H E (P * C) p ↔ InHoroball H E P (C • p) := by
  rw [InHoroball, InHoroball, transPart_mul_mem hC, cuspWidth_mul_mem hC, mul_smul]

/-- A band moves with the frame. -/
theorem inBand_mul_mem {C : SL(2, ℂ)} (hC : C ∈ H) {E δ : ℝ} {P : SL(2, ℂ)} {p : UpperHalfSpace} :
    InBand H E δ (P * C) p ↔ InBand H E δ P (C • p) := by
  rw [InBand, InBand, IsTube, IsTube, tubeDepth, tubeDepth, tubeRadius_mul_mem hC, mul_smul]

/-- The outside of the tubes is invariant. -/
theorem outsideTubes_smul {C : SL(2, ℂ)} (hC : C ∈ H) {E : ℝ} {p : UpperHalfSpace}
    (hp : OutsideTubes H E p) : OutsideTubes H E (C • p) := fun P hP hin =>
  hp (P * C) (by rw [IsTube, tubeRadius_mul_mem hC]; exact hP) ((inTube_mul_mem hC).2 hin)

/-- The domain of the net is invariant. -/
theorem smul_mem_netDomain {C : SL(2, ℂ)} (hC : C ∈ H) {E δ : ℝ} {p : UpperHalfSpace}
    (hp : p ∈ netDomain H E δ) : C • p ∈ netDomain H E δ := by
  rcases hp with ⟨hout, hball⟩ | ⟨P, hP⟩
  · exact .inl ⟨outsideTubes_smul hC hout,
      fun P hin => hball (P * C) ((inHoroball_mul_mem hC).2 hin)⟩
  · refine .inr ⟨P * C⁻¹, (inBand_mul_mem (H.inv_mem hC)).2 ?_⟩
    rwa [inv_smul_smul]

/-- The vector of a horoball moves with the frame. -/
theorem Scale.congruence_cuspVector (K : Scale) {C : SL(2, ℂ)} (hC : C ∈ H) (P : SL(2, ℂ)) :
    congruence C (K.cuspVector H P) = K.cuspVector H (P * C⁻¹) := by
  rw [cuspVector, cuspVector, cuspWidth_mul_mem (H.inv_mem hC), map_smul, map_smul,
    _root_.mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

/-! ### Projection to an axis -/

/-- The projection of the vectors to the plane of the vertical axis. -/
def planeProj : Space →ₗ[ℝ] Space where
  toFun x := (x.1, x.2.1, 0)
  map_add' x y := by simp
  map_smul' c x := by simp

/-- The orthogonal projection to the plane of the axis of a frame. -/
def axisProj (P : SL(2, ℂ)) : Space →ₗ[ℝ] Space :=
  congruence P⁻¹ ∘ₗ planeProj ∘ₗ congruence P

/-- A matrix preserving the axis commutes with the projection to its plane. -/
theorem planeProj_congruence {M : SL(2, ℂ)} (hM : IsAxial M) (x : Space) :
    planeProj (congruence M x) = congruence M (planeProj x) := by
  have key : ∀ y : Space, congruence M y =
      (((M.1 * !![(y.1 : ℂ), y.2.2; conj y.2.2, (y.2.1 : ℂ)] * M.1ᴴ) 0 0).re,
        ((M.1 * !![(y.1 : ℂ), y.2.2; conj y.2.2, (y.2.1 : ℂ)] * M.1ᴴ) 1 1).re,
        (M.1 * !![(y.1 : ℂ), y.2.2; conj y.2.2, (y.2.1 : ℂ)] * M.1ᴴ) 0 1) := fun _ => rfl
  have hp : ∀ y : Space, planeProj y = (y.1, y.2.1, 0) := fun _ => rfl
  rw [key, key, hp, hp]
  rcases hM with ⟨h01, h10⟩ | ⟨h00, h11⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, *]

/-- **The projection depends on the axis alone.** -/
theorem axisProj_isAxial_mul {M : SL(2, ℂ)} (hM : IsAxial M) (P : SL(2, ℂ)) :
    axisProj (M * P) = axisProj P := by
  refine LinearMap.ext fun x => ?_
  simp only [axisProj, LinearMap.comp_apply, map_mul, Module.End.mul_apply,
    planeProj_congruence hM, _root_.mul_inv_rev]
  rw [← Module.End.mul_apply (congruence M⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

/-- The projection moves with the frame. -/
theorem axisProj_mul (P C : SL(2, ℂ)) (x : Space) :
    axisProj (P * C⁻¹) (congruence C x) = congruence C (axisProj P x) := by
  simp only [axisProj, LinearMap.comp_apply, map_mul, Module.End.mul_apply, _root_.mul_inv_rev,
    inv_inv]
  rw [← Module.End.mul_apply (congruence C⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

end Hyperbolic.ThickTriangulation
