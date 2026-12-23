/-
The drilling of the sites of a thick net along the axes of the wide tubes.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Drilling.Basic
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Region
import Canon.Lemmas.Hyperbolic.ThickTriangulation.Sites
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The drilling of a thick net

The outer sites are the horoballs and the points of the net outside the wide tubes. A point with
another nearest site lies in a tube. On the normal of the axis the points of the band lose against
the outer sites, and half a step inside the border of the tube an outer site is nearest.

## Main results

* `Hyperbolic.ThickTriangulation.ThickNet.drilling`: the drilling.
-/

noncomputable section

open Complex ComplexConjugate Matrix MatrixGroups Set

namespace Hyperbolic.ThickTriangulation

open SiteCells

/-- The hyperbolic cosine of three steps exceeds one by less than three gaps of two steps. -/
theorem cosh_three_steps_lt (K : Scale) : Real.cosh (3 * K.δ) - 1 < 3 * (2 * K.δ) := by
  have h0 := K.δ_pos
  have h1 := K.δ_le
  have hy : (3 * K.δ) ^ 2 / 2 ≤ 1 := by nlinarith
  have h2 := Real.abs_exp_sub_one_le (x := (3 * K.δ) ^ 2 / 2)
    (by rwa [abs_of_nonneg (by positivity)])
  rw [abs_of_nonneg (show (0 : ℝ) ≤ (3 * K.δ) ^ 2 / 2 by positivity)] at h2
  nlinarith [Real.cosh_le_exp_half_sq (3 * K.δ), le_abs_self (Real.exp ((3 * K.δ) ^ 2 / 2) - 1)]

namespace ThickNet

variable {X : Type*} [TopologicalSpace X] {K : Scale} {S : CompleteStructure X}
  (Nt : ThickNet K S) (hΓ : S.Γ ≤ orientationPreserving)

/-- The horoballs and the points of the net outside the tubes. -/
def outerSites : Set (Nt.Site hΓ) :=
  {a | quad a.vec = 0 ∨ ∃ q ∈ Nt.carrier, a.vec = ofPoint q ∧ OutsideTubes S.matrixGroup K.E q}

/-- A translate of an outer site is outer. -/
theorem smul_mem_outerSites (g : S.Γ) {a : Nt.Site hΓ} (ha : a ∈ Nt.outerSites hΓ) :
    g • a ∈ Nt.outerSites hΓ := by
  rcases ha with h | ⟨q, hq, hv, hout⟩
  · obtain ⟨A, -, -, he⟩ := CompleteStructure.exists_linearAction_eq hΓ g
    left
    rw [Orbit.vec_smul, he, quad_congruence, h]
  · refine .inr ⟨_, Nt.invariant g g.2 q hq, ?_, ?_⟩
    · rw [Orbit.vec_smul, hv, S.linearAction_ofPoint hΓ]
    · obtain ⟨A, hA, he⟩ := S.exists_matrix hΓ g.2
      rw [← he]
      exact outsideTubes_smul hA hout

/-- An outer point site is outside the tubes. -/
theorem outsideTubes_of_mem_outerSites {a : Nt.Site hΓ} (ha : a ∈ Nt.outerSites hΓ)
    {q : UpperHalfSpace} (hv : a.vec = ofPoint q) : OutsideTubes S.matrixGroup K.E q := by
  rcases ha with h | ⟨r, -, hr, hout⟩
  · rw [hv, quad_ofPoint] at h
    exact absurd h one_ne_zero
  · rwa [ofPoint_injective (hv.symm.trans hr)]

/-- A site that is not outer is a point of the net in a tube. -/
theorem exists_point_of_notMem_outerSites {a : Nt.Site hΓ} (ha : a ∉ Nt.outerSites hΓ) :
    ∃ q ∈ Nt.carrier, a.vec = ofPoint q ∧ ¬ OutsideTubes S.matrixGroup K.E q := by
  rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨P, hP, hv⟩
  · exact ⟨q, hq, hv.symm, fun h => ha (.inr ⟨q, hq, hv.symm, h⟩)⟩
  · refine absurd (.inl ?_) ha
    rw [hv]
    exact (cuspVector_mem (CompleteStructure.isLift_matrixGroup hΓ) hP).2.2

/-- **Just inside the border of a tube** the net is within the distance to the border and one
step. -/
theorem exists_near_border (hH : IsLift S.matrixGroup) {P : SL(2, ℂ)} (hP : IsTube S.matrixGroup K.E P)
    {p : UpperHalfSpace} (hp : InTube S.matrixGroup K.E P p)
    (hlow : tubeDepth S.matrixGroup K.E P - 1 / 2 ≤ axisDist (P • p)) :
    ∃ q ∈ Nt.carrier, dist p q < tubeDepth S.matrixGroup K.E P - axisDist (P • p) + K.δ := by
  obtain ⟨x, hx, hxd, -⟩ := exists_axisDist_eq (P • p) (s := tubeDepth S.matrixGroup K.E P)
    (by linarith [hP.four_le])
  have hlt := inTube_iff.1 hp
  have hd : dist p (P⁻¹ • x) = tubeDepth S.matrixGroup K.E P - axisDist (P • p) := by
    rw [← dist_smul P p (P⁻¹ • x), smul_inv_smul, hxd, abs_of_nonpos (by linarith)]
    ring
  have hdom : P⁻¹ • x ∈ netDomain S.matrixGroup K.E K.δ := by
    refine .inl ⟨fun Q _ hQ => ?_, fun Q hQ => ?_⟩
    · have := inTube_iff.1 (K.inTube_of_near hH hp hQ (by linarith))
      rw [smul_inv_smul, hx] at this
      exact lt_irrefl _ this
    · linarith [K.not_near_horoball hH hp hQ]
  obtain ⟨q, hq, hqd⟩ := Nt.exists_dist_lt _ hdom
  exact ⟨q, hq, (dist_triangle p (P⁻¹ • x) q).trans_lt (by linarith)⟩

variable (hS : S.volume < ⊤)

/-- A point with a nearest site that is not outer lies in the region of the tubes. -/
theorem mem_tubeRegion_of_isMin {x : Space} (hx : x ∈ future) {w : Nt.Site hΓ}
    (hw : w ∉ Nt.outerSites hΓ) (hmin : (Nt.sites hΓ hS).IsMin x w) :
    x ∈ tubeRegion S.matrixGroup K := by
  obtain ⟨q, hq, hv, hin⟩ := Nt.exists_point_of_notMem_outerSites hΓ hw
  obtain ⟨P, hP, hp⟩ :=
    Nt.exists_inTube_of_isLeast hΓ (Nt.isLeast_of_isMin hΓ hS hx hmin) hv hin hq
  exact ⟨hx, P, hP, hp⟩

/-- A nearest site that is not outer is in the band of the tube of the point. -/
theorem inBand_of_isMin_of_notMem {x : Space} (hx : x ∈ future) {P : SL(2, ℂ)}
    (hP : IsTube S.matrixGroup K.E P) (hp : InTube S.matrixGroup K.E P (rayPoint x hx)) {w : Nt.Site hΓ}
    (hw : w ∉ Nt.outerSites hΓ) (hmin : (Nt.sites hΓ hS).IsMin x w) :
    ∃ q ∈ Nt.carrier, w.vec = ofPoint q ∧ InBand S.matrixGroup K.E K.δ P q := by
  have ha := Nt.isLeast_of_isMin hΓ hS hx hmin
  rcases le_or_gt (axisDist (P • rayPoint x hx)) (tubeDepth S.matrixGroup K.E P - 4 * K.δ) with h | h
  · exact Nt.inBand_of_isLeast_of_deep hΓ hP hp h ha
  · obtain ⟨q, hq, hv, hin⟩ := Nt.exists_point_of_notMem_outerSites hΓ hw
    have hd := ((Nt.dist_lt_of_isLeast hΓ ha hv).2 P hP hp h).1
    exact ⟨q, hq, hv, (Nt.inBand_or_outside hΓ hP hq hp (by linarith [K.δ_le])).resolve_right hin⟩

/-- A nearest outer site in a tube is a point within three steps, and the point is not deep. -/
theorem outer_of_isMin_inTube {x : Space} (hx : x ∈ future) {P : SL(2, ℂ)}
    (hP : IsTube S.matrixGroup K.E P) (hp : InTube S.matrixGroup K.E P (rayPoint x hx)) {a : Nt.Site hΓ}
    (ha : a ∈ Nt.outerSites hΓ) (hmin : (Nt.sites hΓ hS).IsMin x a) :
    ∃ q ∈ Nt.carrier, a.vec = ofPoint q ∧
      tubeDepth S.matrixGroup K.E P ≤ axisDist (P • q) ∧ dist (rayPoint x hx) q < 3 * K.δ ∧
      tubeDepth S.matrixGroup K.E P - 4 * K.δ < axisDist (P • rayPoint x hx) := by
  have hl := Nt.isLeast_of_isMin hΓ hS hx hmin
  rcases Nt.vec_mem_siteVectors hΓ a with ⟨q, hq, hv⟩ | ⟨Q, hQ, hv⟩
  · have hout := Nt.outsideTubes_of_mem_outerSites hΓ ha hv.symm
    have hhigh : tubeDepth S.matrixGroup K.E P - 4 * K.δ < axisDist (P • rayPoint x hx) := by
      by_contra! h
      obtain ⟨r, -, hr, hband⟩ := Nt.inBand_of_isLeast_of_deep hΓ hP hp h hl
      rw [← hv] at hr
      exact hout P hP ((ofPoint_injective hr) ▸ hband.inTube K.δ_pos)
    exact ⟨q, hq, hv.symm, not_lt.1 fun h => hout P hP (inTube_iff.2 h),
      ((Nt.dist_lt_of_isLeast hΓ hl hv.symm).2 P hP hp hhigh).1, hhigh⟩
  · exact absurd hp ((Nt.inHoroball_of_isLeast hΓ hl hQ hv).2 P hP)

/-- **Along a ray the outer nearest site falls faster.** -/
theorem value_lt_of_ray {x : Space} (hx : x ∈ tubeRegion S.matrixGroup K) {a : Nt.Site hΓ}
    (ha : a ∈ Nt.outerSites hΓ) (hmin : (Nt.sites hΓ hS).IsMin x a) {y : Space}
    (hy : y ∈ tubeRegion S.matrixGroup K) (hb : tubeBase S.matrixGroup K y = tubeBase S.matrixGroup K x)
    {w : Nt.Site hΓ} (hw : w ∉ Nt.outerSites hΓ) (hwmin : (Nt.sites hΓ hS).IsMin y w) :
    polar a.vec (x - tubeBase S.matrixGroup K x) < polar w.vec (x - tubeBase S.matrixGroup K x) := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  obtain ⟨hxf, P, hP, hp⟩ := hx
  obtain ⟨hyf, P', hP', hp'⟩ := hy
  obtain ⟨r, -, hr, hσr, hd, hhigh⟩ := Nt.outer_of_isMin_inTube hΓ hS hxf hP hp ha hmin
  rw [tubeBase_eq hH hxf hP hp, tubeBase_eq hH hyf hP' hp'] at hb
  obtain ⟨hbf, hbp, -⟩ := ray_mem_tube hxf hp (c := 0) ⟨le_rfl, zero_le_one⟩
  obtain ⟨hbf', hbp', -⟩ := ray_mem_tube hyf hp' (c := 0) ⟨le_rfl, zero_le_one⟩
  simp only [zero_smul, add_zero, hb] at hbp hbp'
  obtain ⟨e1, e2⟩ := K.tube_eq_of_near hH hbp hbp' (by simp)
  have hyP : InTube S.matrixGroup K.E P (rayPoint y hyf) := by
    rw [InTube, ← e1, ← e2]
    exact hp'
  obtain ⟨s, -, hs, hband⟩ := Nt.inBand_of_isMin_of_notMem hΓ hS hyf hP hyP hw hwmin
  rw [tubeBase_eq hH hxf hP hp]
  set p := rayPoint x hxf
  have hk := Real.sqrt_pos.2 hxf.2
  have ex : x - axisProj P x = √(quad x) • (ofPoint p - axisProj P (ofPoint p)) := by
    rw [smul_sub, ← map_smul, smul_ofPoint_rayPoint]
  rw [ex, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hr, hs, polar_sub_axisProj,
    polar_sub_axisProj]
  refine mul_lt_mul_of_pos_left ?_ hk
  have hgap := radial_gap (P • p) (P • r)
  rw [dist_smul] at hgap
  have hle : ((ofPoint (P • s)).2.2 * conj (ofPoint (P • p)).2.2).re ≤
      radius (P • s) * radius (P • p) := by
    rw [← norm_ofPoint, ← norm_ofPoint]
    exact re_mul_conj_le _ _
  have hc : Real.cosh (dist p r) ≤ Real.cosh (3 * K.δ) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg (by linarith [K.δ_pos])]
    exact hd.le
  have h4 := hP.four_le
  have hδ := K.δ_le
  have hδ0 := K.δ_pos
  set D := tubeDepth S.matrixGroup K.E P
  have h3 : 3 ≤ radius (P • p) := by
    rw [← sinh_axisDist]
    linarith [Real.self_le_sinh_iff.2 (axisDist_nonneg (P • p))]
  have hgrow : Real.sinh (D - 2 * K.δ) + 2 * K.δ ≤ Real.sinh D := by
    have := Real.sinh_sub_id_strictMono.monotone (show D - 2 * K.δ ≤ D by linarith)
    linarith
  have hσr' : Real.sinh D ≤ radius (P • r) := sinh_axisDist (P • r) ▸ Real.sinh_le_sinh.2 hσr
  have hσs : radius (P • s) ≤ Real.sinh (D - 2 * K.δ) :=
    sinh_axisDist (P • s) ▸ Real.sinh_le_sinh.2 hband.2.2
  have := cosh_three_steps_lt K
  nlinarith [mul_le_mul_of_nonneg_left (show 2 * K.δ ≤ radius (P • r) - radius (P • s) by linarith)
    (radius_nonneg (P • p)), mul_le_mul_of_nonneg_right h3 (show 0 ≤ 2 * K.δ by linarith)]

omit hΓ hS in
/-- A point that is not fixed by the projection is off the axis. -/
theorem radius_ne_zero_of_axisProj_ne {x : Space} (hx : x ∈ future) {P : SL(2, ℂ)}
    (h : axisProj P x ≠ x) : radius (P • rayPoint x hx) ≠ 0 := fun h0 => h <| by
  have e : axisProj P (ofPoint (rayPoint x hx)) = ofPoint (rayPoint x hx) := by
    have hz : (ofPoint (P • rayPoint x hx)).2.2 = 0 := norm_eq_zero.1 ((norm_ofPoint _).trans h0)
    have hpl : planeProj (ofPoint (P • rayPoint x hx)) = ofPoint (P • rayPoint x hx) :=
      Prod.ext rfl (Prod.ext rfl hz.symm)
    rw [axisProj, LinearMap.comp_apply, LinearMap.comp_apply, congruence_ofPoint, hpl,
      congruence_ofPoint, inv_smul_smul]
  rw [← smul_ofPoint_rayPoint hx, map_smul, e]

/-- **Half a step inside the border an outer site is nearest.** -/
theorem exists_isMin_outer_ray {x : Space} (hx : x ∈ tubeRegion S.matrixGroup K)
    (hne : tubeBase S.matrixGroup K x ≠ x) :
    ∃ c : ℝ, 0 < c ∧
      tubeBase S.matrixGroup K x + c • (x - tubeBase S.matrixGroup K x) ∈ tubeRegion S.matrixGroup K ∧
      tubeBase S.matrixGroup K (tubeBase S.matrixGroup K x + c • (x - tubeBase S.matrixGroup K x)) =
        tubeBase S.matrixGroup K x ∧
      ∃ q ∈ Nt.outerSites hΓ,
        (Nt.sites hΓ hS).IsMin (tubeBase S.matrixGroup K x + c • (x - tubeBase S.matrixGroup K x)) q := by
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  obtain ⟨hxf, P, hP, hp⟩ := hx
  rw [tubeBase_eq hH hxf hP hp] at hne ⊢
  have h4 := hP.four_le
  have hδ := K.δ_le
  have hδ0 := K.δ_pos
  have h0 := radius_ne_zero_of_axisProj_ne hxf hne
  set p := rayPoint x hxf
  set s := tubeDepth S.matrixGroup K.E P - K.δ / 2 with hs
  obtain ⟨z, hz, -, hvec⟩ := exists_axisDist_eq (P • p) (s := s) (by linarith)
  have hvec := hvec h0
  set k := Real.cosh s / Real.cosh (axisDist (P • p))
  set c := Real.sinh s * Real.cosh (axisDist (P • p)) / (radius (P • p) * Real.cosh s)
  have hk : 0 < k := div_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hc : 0 < c := by
    have : 0 < radius (P • p) := (radius_nonneg _).lt_of_ne' h0
    have : 0 < Real.sinh s := Real.sinh_pos_iff.2 (by linarith)
    have := Real.cosh_pos (axisDist (P • p))
    have := Real.cosh_pos s
    positivity
  have hq := Real.sqrt_pos.2 hxf.2
  have hy : axisProj P x + c • (x - axisProj P x) = (√(quad x) / k) • ofPoint (P⁻¹ • z) := by
    rw [← congruence_inv_congruence P (axisProj P x + c • (x - axisProj P x)), congruence_ray,
      ← congruence_ofPoint, ← map_smul, hvec, smul_smul, div_mul_cancel₀ _ hk.ne']
    congr 1
    conv_lhs => rw [← smul_ofPoint_rayPoint hxf, map_smul, congruence_ofPoint]
    simp [p, Prod.smul_mk, mul_left_comm]
  have hpos : 0 < √(quad x) / k := div_pos hq hk
  have hyf : axisProj P x + c • (x - axisProj P x) ∈ future :=
    hy ▸ smul_mem_future hpos (ofPoint_mem_future _)
  have hpt := rayPoint_smul_ofPoint hpos (P⁻¹ • z) hyf hy
  have hin : InTube S.matrixGroup K.E P (rayPoint _ hyf) := by
    rw [hpt, inTube_iff, smul_inv_smul, hz]
    linarith
  refine ⟨c, hc, ⟨hyf, P, hP, hin⟩, ?_, ?_⟩
  · rw [tubeBase_eq hH hyf hP hin, axisProj_ray]
  obtain ⟨a, ha⟩ := (Nt.sites hΓ hS).exists_isMin hyf
  refine ⟨a, by_contra fun hna => ?_, ha⟩
  obtain ⟨r, -, hr, hband⟩ := Nt.inBand_of_isMin_of_notMem hΓ hS hyf hP hin hna ha
  have hdepth : axisDist (P • rayPoint _ hyf) = s := by rw [hpt, smul_inv_smul, hz]
  obtain ⟨q, hq', hqd⟩ := Nt.exists_near_border hH hP hin (by linarith)
  have := dist_lt_of_value_lt hr (by linarith)
    (Nt.value_lt_of_dist_lt hΓ (Nt.isLeast_of_isMin hΓ hS hyf ha) hq' hqd)
  have h1 := abs_le.1 (abs_axisDist_sub_le (P • rayPoint _ hyf) (P • r))
  rw [dist_smul] at h1
  linarith [hband.2.2]

/-- No outer site is nearest on an axis. -/
theorem not_isMin_of_base {x : Space} (hx : x ∈ tubeRegion S.matrixGroup K)
    (hb : tubeBase S.matrixGroup K x = x) {a : Nt.Site hΓ} (ha : a ∈ Nt.outerSites hΓ) :
    ¬ (Nt.sites hΓ hS).IsMin x a := by
  intro hmin
  have hH := CompleteStructure.isLift_matrixGroup hΓ
  obtain ⟨hxf, P, hP, hp⟩ := hx
  rw [tubeBase_eq hH hxf hP hp] at hb
  obtain ⟨_, -, -, -, -, hhigh⟩ := Nt.outer_of_isMin_inTube hΓ hS hxf hP hp ha hmin
  obtain ⟨hbf, -, h0⟩ := ray_mem_tube hxf hp (c := 0) ⟨le_rfl, zero_le_one⟩
  have h0 := h0 rfl
  simp only [zero_smul, add_zero, hb] at h0
  rw [axisDist, h0, Real.arsinh_zero] at hhigh
  linarith [hP.four_le, K.δ_le]

/-- **The drilling of the sites along the axes of the tubes.** -/
def drilling : (Nt.action hΓ hS).Drilling where
  outer := Nt.outerSites hΓ
  smul_mem_outer g a :=
    ⟨fun h => inv_smul_smul g a ▸ Nt.smul_mem_outerSites hΓ g⁻¹ h,
      Nt.smul_mem_outerSites hΓ g⟩
  region := tubeRegion S.matrixGroup K
  isOpen_region := isOpen_tubeRegion
  region_subset _ hx := hx.1
  smul_mem_region _ hc _ hx := smul_mem_tubeRegion hc hx
  rep_mem_region g x hx := by
    obtain ⟨A, hA, -, he⟩ := CompleteStructure.exists_linearAction_eq hΓ g
    show S.linearAction hΓ g x ∈ _
    rw [he]
    exact congruence_mem_tubeRegion hA hx
  base := tubeBase S.matrixGroup K
  base_smul c hc x hx := by
    obtain ⟨hxf, P, hP, hp⟩ := hx
    rw [tubeBase_eq (CompleteStructure.isLift_matrixGroup hΓ) hxf hP hp,
      tubeBase_eq (CompleteStructure.isLift_matrixGroup hΓ) (smul_mem_future hc hxf) hP
        (by rwa [rayPoint_smul hc hxf]), map_smul]
  base_rep g x hx := by
    obtain ⟨A, hA, -, he⟩ := CompleteStructure.exists_linearAction_eq hΓ g
    show tubeBase _ _ (S.linearAction hΓ g x) = S.linearAction hΓ g _
    rw [he]
    exact tubeBase_congruence (CompleteStructure.isLift_matrixGroup hΓ) hA hx
  continuousOn_base := continuousOn_tubeBase (CompleteStructure.isLift_matrixGroup hΓ)
  segment_mem_region x hx c hc := by
    obtain ⟨hxf, P, hP, hp⟩ := hx
    rw [tubeBase_eq (CompleteStructure.isLift_matrixGroup hΓ) hxf hP hp]
    obtain ⟨hy, hin, -⟩ := ray_mem_tube hxf hp hc
    exact ⟨hy, P, hP, hin⟩
  base_segment x hx c hc := by
    obtain ⟨hxf, P, hP, hp⟩ := hx
    rw [tubeBase_eq (CompleteStructure.isLift_matrixGroup hΓ) hxf hP hp]
    obtain ⟨hy, hin, -⟩ := ray_mem_tube hxf hp hc
    rw [tubeBase_eq (CompleteStructure.isLift_matrixGroup hΓ) hy hP hin, axisProj_ray]
  mem_region_of_isMin _ hx _ hw hmin := Nt.mem_tubeRegion_of_isMin hΓ hS hx hw hmin
  value_lt _ hx _ hq hmin _ _ hy hb _ hw hwmin :=
    Nt.value_lt_of_ray hΓ hS hx hq hmin hy hb hw hwmin
  exists_isMin_outer _ hx hne := Nt.exists_isMin_outer_ray hΓ hS hx hne
  not_isMin_of_base_eq _ hx hb _ hq := Nt.not_isMin_of_base hΓ hS hx hb hq

end ThickNet

end Hyperbolic.ThickTriangulation
