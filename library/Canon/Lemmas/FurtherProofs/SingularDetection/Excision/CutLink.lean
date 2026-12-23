/-
The link and the curve under the map that cuts the exterior of a knot from the tubes.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.Excision.CutBijective
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The cut of the link and of the curve

## Main results

* `SingularDetection.cutMap_mem_link_iff`, `SingularDetection.cutMap_mem_curve_iff`: off the two
  tori the map carries the link to the link and the curve to the curve.
-/

open GaugeAnalysis.KnotClosure FarTopology.Excision Lasagna.SphereSquare
open Set Metric Real
open SingularInstanton (greatDisk)
open scoped Manifold ContDiff ComplexOrder

noncomputable section

namespace FurtherProofs.SingularDetection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {o : Manifold.Orientation (𝓡 3) (Closed T)} {hw : InstantonFloer.IsLinkLocus ∅ (closureCurve T)}
  {m δ : ℝ} {G : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}

/-- The real numbers that are not negative on the circle. -/
theorem circle_nonneg_iff {a : Circle} : 0 ≤ (a : ℂ) ↔ a = 1 := by
  refine ⟨fun h => Circle.ext ?_, fun h => by rw [h, Circle.coe_one]; exact zero_le_one⟩
  rw [Complex.eq_coe_norm_of_nonneg h, Circle.norm_coe, Complex.ofReal_one, Circle.coe_one]

/-- The half line of the numbers that are not positive. -/
theorem exists_eq_neg_iff {η : ℂ} (hη : η ≠ 0) :
    (∃ y : ℝ, 0 ≤ y ∧ η = -y) ↔ phase η = -1 := by
  have h0 : 0 < ‖η‖ := norm_pos_iff.2 hη
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine Circle.ext ?_
    rw [coe_phase hη, norm_neg, Complex.norm_real, Real.norm_of_nonneg hy]
    simp at hη
    simp [hη]
  · intro h
    refine ⟨‖η‖, h0.le, ?_⟩
    have h1 := coe_phase hη
    rw [h, eq_div_iff (Complex.ofReal_ne_zero.2 h0.ne')] at h1
    rw [← h1]
    simp

/-- The curve in the closure in coordinates. -/
theorem closurePlanePoint_mem_closureCurve_iff {p : Circle} {η : ℂ} (hη : η ∈ planeDomain m) :
    closurePlanePoint T m p η ∈ closureCurve T ↔ p = 1 ∧ phase η = -1 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [closurePlanePoint_eq T p hη, closurePoint_of_mem T (mem_piece_of_re_nonpos (by simp))] at hb
    have h1 := congrArg Subtype.val ((gluing T).inr_injective hb)
    have e0 := congrArg (torusCoord 0) h1
    have e1 := congrArg (torusCoord 1) h1
    simp only [torusPlanePoint, torusCoord_zero, torusCoord_one] at e0 e1
    exact ⟨e0.symm, e1.symm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨_, by rw [closurePlanePoint, h]⟩

/-- The curve in the closure lies in the torus part. -/
theorem outerPoint_notMem_closureCurve {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ T 0 '' (univ ×ˢ ball 0 2)) : outerPoint T y ∉ closureCurve T := by
  rintro ⟨b, hb⟩
  rw [outerPoint_eq (mem_exteriorInterior_of_notMem hy),
    closurePoint_of_mem T (mem_piece_of_re_nonpos (by simp))] at hb
  exact hy ((gluing T).inl_eq_inr_iff.1 hb.symm).1

/-- The link of the union in the 3-sphere. -/
theorem mem_link_iff_of_eq_inl {y : (hopfClosure o hw).Y}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : y = .inl x) :
    y ∈ (hopfClosure o hw).link ↔ x ∈ greatDisk.arcLink.toTwistedLink.link := by
  subst h
  exact (or_iff_left (by rintro ⟨z, hz, -⟩; exact hz)).trans Sum.inl_injective.mem_set_image

/-- There is no link in the closure. -/
theorem notMem_link_of_eq_inr {y : (hopfClosure o hw).Y} {x : Closed T} (h : y = .inr x) :
    y ∉ (hopfClosure o hw).link := by
  subst h
  rintro (⟨z, -, h⟩ | ⟨z, hz, -⟩)
  · exact Sum.inl_ne_inr h
  · exact hz

/-- The curve of the union in the 3-sphere. -/
theorem mem_curve_iff_of_eq_inl {y : (hopfClosure o hw).Y}
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : y = .inl x) :
    y ∈ (hopfClosure o hw).curve ↔ x ∈ greatDisk.arcLink.toTwistedLink.curve := by
  subst h
  exact (or_iff_left (by rintro ⟨z, -, h⟩; exact Sum.inr_ne_inl h)).trans
    Sum.inl_injective.mem_set_image

/-- The curve of the union in the closure. -/
theorem mem_curve_iff_of_eq_inr {y : (hopfClosure o hw).Y} {x : Closed T} (h : y = .inr x) :
    y ∈ (hopfClosure o hw).curve ↔ x ∈ closureCurve T := by
  subst h
  exact (or_iff_right (by rintro ⟨z, -, h⟩; exact Sum.inl_ne_inr h)).trans
    Sum.inr_injective.mem_set_image

/-- A positive factor. -/
theorem exp_mul_nonneg_iff {z : ℂ} (r : ℝ) : 0 ≤ (rexp r : ℂ) * z ↔ 0 ≤ z := by
  rw [← Complex.real_smul, smul_nonneg_iff_nonneg_of_pos_left (exp_pos r)]

/-- The half line beyond `-1`. -/
theorem exists_sub_one_eq_neg_iff {z : ℂ} (r : ℝ) :
    (∃ x : ℝ, 1 ≤ x ∧ -((rexp r : ℂ) * z) - 1 = -x) ↔ 0 ≤ z := by
  rw [← exp_mul_nonneg_iff r]
  constructor
  · rintro ⟨x, hx, h⟩
    rw [show (rexp r : ℂ) * z = (x - 1 : ℝ) by
      rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination -h]
    exact Complex.zero_le_real.2 (sub_nonneg.2 hx)
  · intro h
    refine ⟨‖(rexp r : ℂ) * z‖ + 1, le_add_of_nonneg_left (norm_nonneg ((rexp r : ℂ) * z)), ?_⟩
    rw [Complex.ofReal_add, ← Complex.eq_coe_norm_of_nonneg h]
    simp
    ring

/-- The small disc lies in the unit disc. -/
theorem norm_exp_neg_mul_lt_one (hm : 0 < m) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖(rexp (-m) : ℂ) * w‖ < 1 :=
  (norm_exp_neg_mul_lt hw).trans (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hm))

/-- The disc about `-1` does not contain the origin. -/
theorem neg_sub_one_ne_zero (hm : 0 < m) {z : ℂ} (hz : ‖z‖ < 1) :
    -((rexp (-m) : ℂ) * z) - 1 ≠ 0 := fun h => by
  have h1 := norm_exp_neg_mul_lt_one hm hz
  rw [← norm_neg, sub_eq_zero.1 h, norm_one] at h1
  exact lt_irrefl 1 h1

/-- Off the two tori the map carries the link to the link. -/
theorem cutMap_mem_link_iff (h : IsPlaneMap m δ G) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ cutTori T m) :
    cutMap T m G y ∈ (hopfClosure o hw).link ↔ y ∈ (meridianLink T).link := by
  rcases exists_cutMap_eq h hy with ⟨a, w, h1, rfl, e⟩ | ⟨p, z, h1, rfl, e⟩ | ⟨p, ξ, h1, rfl, e⟩ |
    ⟨h1, e⟩
  · refine (mem_link_iff_of_eq_inl e).trans ?_
    rw [tubePoint_mem_link_iff (norm_exp_neg_mul_lt_one h.pos h1),
      unitPoint_mem_link_iff fun h => Circle.coe_ne_zero a (congrArg Prod.fst h)]
    simp
  · refine (mem_link_iff_of_eq_inl e).trans ?_
    rw [meridianPoint_mem_link_iff (neg_sub_one_ne_zero h.pos h1),
      unitPoint_mem_link_iff fun h => Circle.coe_ne_zero p (congrArg Prod.snd h)]
    simp
  · refine iff_of_false (notMem_link_of_eq_inr e) ?_
    rw [meridianPoint_mem_link_iff (norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) h1.1))]
    rintro rfl
    have := h1.2.2
    rw [neg_add_cancel, norm_zero] at this
    exact this.not_ge (exp_pos _).le
  · exact iff_of_false (notMem_link_of_eq_inr e) (notMem_meridianLink h1).1

/-- Off the two tori the map carries the curve to the curve. -/
theorem cutMap_mem_curve_iff (h : IsPlaneMap m δ G) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∉ cutTori T m) :
    cutMap T m G y ∈ (hopfClosure o hw).curve ↔ y ∈ (meridianLink T).curve := by
  rcases exists_cutMap_eq h hy with ⟨a, w, h1, rfl, e⟩ | ⟨p, z, h1, rfl, e⟩ | ⟨p, ξ, h1, rfl, e⟩ |
    ⟨h1, e⟩
  · refine (mem_curve_iff_of_eq_inl e).trans ?_
    rw [tubePoint_mem_curve_iff (norm_exp_neg_mul_lt_one h.pos h1),
      unitPoint_mem_curve_iff fun h => Circle.coe_ne_zero a (congrArg Prod.fst h),
      circle_nonneg_iff, exp_mul_nonneg_iff, neg_inj, and_comm]
  · refine (mem_curve_iff_of_eq_inl e).trans ?_
    rw [meridianPoint_mem_curve_iff (neg_sub_one_ne_zero h.pos h1),
      unitPoint_mem_curve_iff fun h => Circle.coe_ne_zero p (congrArg Prod.snd h),
      circle_nonneg_iff, exists_sub_one_eq_neg_iff]
  · refine (mem_curve_iff_of_eq_inr e).trans ?_
    rw [meridianPoint_mem_curve_iff (norm_pos_iff.1 (lt_of_le_of_lt (by norm_num) h1.1)),
      closurePlanePoint_mem_closureCurve_iff (h.mapsTo h1), h.halfLine,
      exists_eq_neg_iff (h.mapsTo h1).1]
  · exact iff_of_false ((mem_curve_iff_of_eq_inr e).not.2 (outerPoint_notMem_closureCurve h1))
      (notMem_meridianLink h1).2

end FurtherProofs.SingularDetection
