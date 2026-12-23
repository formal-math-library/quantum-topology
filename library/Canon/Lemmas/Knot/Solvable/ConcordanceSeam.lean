/-
The seam along which the zero surgery of a concordance is cut open.
-/
import Canon.Lemmas.Knot.Solvable.ConcordanceShell
import Canon.Lemmas.Topology.CircleWinding

/-!
# The seam of the cobordism of a concordance

The cobordism of a concordance of knots consists of the shell between two far spheres without
the cylinder and of `S¹ × [0,1] × D°`, with `D°` the open disc. The part of a tube line between
the two spheres is parametrised affinely by `[0,1]`. The punctured discs are glued in with the
directions of the circle and of the disc exchanged, so that the new disc `{1} × D°` is bounded by
the parallel.

## Main definitions and results

* `Knot.CylinderTubes.tubeBetween`: the part of the tube between the two spheres.
* `Knot.CylinderTubes.seamPoint`: the seam, an open embedding into the shell.
-/

open Set Metric Topology
open scoped unitInterval

namespace Knot

/-- The direction of a positive multiple of a point of the circle is the point. -/
theorem direction_smul_coe {r : ℝ} (hr : 0 < r) (z : Circle) (h : r • (z : ℂ) ≠ 0) :
    Circle.direction (r • (z : ℂ)) h = z := by
  refine Subtype.ext ?_
  rw [Circle.coe_direction, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le,
    Complex.real_smul, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne')]

/-- A nonzero complex number is its norm times its direction. -/
theorem norm_smul_direction (w : ℂ) (h : w ≠ 0) : ‖w‖ • (Circle.direction w h : ℂ) = w := by
  rw [Circle.coe_direction, Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]

/-- The circle times the interval times the punctured open disc. -/
abbrev PuncturedTorusInterval : Type :=
  {x : Circle × I × ball (0 : ℂ) 1 // (x.2.2 : ℂ) ≠ 0}

namespace CylinderTubes

variable {p q : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 4)} {C : ConcordanceCylinders p q}
  (T : CylinderTubes C) {a b : ℝ}

/-- The parameter at which a line of the tube meets the lower sphere. -/
noncomputable def lowerHeight (a : ℝ) (x : Circle × ℂ) : ℝ :=
  a - logNorm (T.embedding 0 (x.1, 0, x.2))

/-- The parameter at which a line of the tube meets the upper sphere. -/
noncomputable def upperHeight (b : ℝ) (x : Circle × ℂ) : ℝ :=
  1 + b - logNorm (T.embedding 0 (x.1, 1, x.2))

/-- The parameter at the fraction `s` of the way between the two spheres. -/
noncomputable def tubeHeight (a b : ℝ) (x : Circle × ℂ) (s : ℝ) : ℝ :=
  (1 - s) * T.lowerHeight a x + s * T.upperHeight b x

/-- The part of the tube between the two spheres, its height read in `[0,1]`. -/
noncomputable def tubeBetween (a b : ℝ) (x : Circle × I × ℂ) :
    ↥({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) :=
  T.embedding 0 (x.1, T.tubeHeight a b (x.1, x.2.2) x.2.1, x.2.2)

/-- The height along the tube is continuous. -/
theorem continuous_tubeHeight (a b : ℝ) :
    Continuous fun x : (Circle × ℂ) × ℝ => T.tubeHeight a b x.1 x.2 := by
  have hl : ∀ c : ℝ, Continuous fun x : (Circle × ℂ) × ℝ =>
      logNorm (T.embedding 0 (x.1.1, c, x.1.2)) := fun c =>
    continuous_logNorm.comp ((T.isOpenEmbedding_embedding 0).continuous.comp (by fun_prop))
  exact ((continuous_const.sub continuous_snd).mul (continuous_const.sub (hl 0))).add
    (continuous_snd.mul (continuous_const.sub (hl 1)))

/-- The part of the tube between the spheres depends continuously on the parameters. -/
theorem continuous_tubeBetween (a b : ℝ) : Continuous (T.tubeBetween a b) := by
  have h := (T.continuous_tubeHeight a b).comp
    (show Continuous fun x : Circle × I × ℂ => ((x.1, x.2.2), (x.2.1 : ℝ)) by fun_prop)
  exact (T.isOpenEmbedding_embedding 0).continuous.comp
    (continuous_fst.prodMk (h.prodMk (by fun_prop)))

variable {T}

/-- The lower sphere is met before the cylinder starts to move. -/
theorem IsHeights.lowerHeight_neg (h : T.IsHeights a b) (z : Circle) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    T.lowerHeight a (z, w) < 0 :=
  sub_neg.2 (h.2.2 0 z 0 w ⟨le_rfl, zero_le_one⟩ hw).1

/-- The upper sphere is met after the cylinder has stopped moving. -/
theorem IsHeights.one_lt_upperHeight (h : T.IsHeights a b) (z : Circle) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    1 < T.upperHeight b (z, w) := by
  have := (h.2.2 0 z 1 w ⟨zero_le_one, le_rfl⟩ hw).2
  simp only [upperHeight]
  linarith

/-- The two spheres are met at different parameters. -/
theorem IsHeights.lowerHeight_lt_upperHeight (h : T.IsHeights a b) (z : Circle) {w : ℂ}
    (hw : ‖w‖ ≤ 1) : T.lowerHeight a (z, w) < T.upperHeight b (z, w) := by
  linarith [h.lowerHeight_neg z hw, h.one_lt_upperHeight z hw]

/-- A point of the tube lies between the spheres exactly when its parameter does, and on one of
them exactly when the parameter is the one of that sphere. -/
theorem IsHeights.logNorm_embedding_iff (h : T.IsHeights a b) (z : Circle) (u : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    ((a ≤ logNorm (T.embedding 0 (z, u, w)) ∧ logNorm (T.embedding 0 (z, u, w)) ≤ b) ↔
        (T.lowerHeight a (z, w) ≤ u ∧ u ≤ T.upperHeight b (z, w))) ∧
      (logNorm (T.embedding 0 (z, u, w)) = a ↔ u = T.lowerHeight a (z, w)) ∧
      (logNorm (T.embedding 0 (z, u, w)) = b ↔ u = T.upperHeight b (z, w)) := by
  have h0 := h.lowerHeight_neg z hw
  have h1 := h.one_lt_upperHeight z hw
  obtain ⟨l0, r0⟩ := h.2.2 0 z 0 w ⟨le_rfl, zero_le_one⟩ hw
  obtain ⟨l1, r1⟩ := h.2.2 0 z 1 w ⟨zero_le_one, le_rfl⟩ hw
  simp only [lowerHeight, upperHeight] at *
  rcases le_or_gt u 0 with hu | hu
  · rw [T.logNorm_embedding_of_nonpos 0 z w hu]
    refine ⟨⟨fun e => ⟨by linarith [e.1], by linarith⟩, fun e => ⟨by linarith [e.1], by linarith⟩⟩,
      ⟨fun e => by linarith, fun e => by linarith⟩,
      ⟨fun e => by linarith, fun e => by linarith⟩⟩
  rcases le_or_gt 1 u with hu' | hu'
  · rw [T.logNorm_embedding_of_one_le 0 z w hu']
    refine ⟨⟨fun e => ⟨by linarith, by linarith [e.2]⟩, fun e => ⟨by linarith, by linarith [e.2]⟩⟩,
      ⟨fun e => by linarith, fun e => by linarith⟩,
      ⟨fun e => by linarith, fun e => by linarith⟩⟩
  obtain ⟨l, r⟩ := h.2.2 0 z u w ⟨hu.le, hu'.le⟩ hw
  exact ⟨⟨fun _ => ⟨by linarith, by linarith⟩, fun _ => ⟨l.le, r.le⟩⟩,
    ⟨fun e => by linarith, fun e => by linarith⟩, ⟨fun e => by linarith, fun e => by linarith⟩⟩

/-- The part of the tube between the spheres lies between them, its two ends on them. -/
theorem IsHeights.logNorm_tubeBetween (h : T.IsHeights a b) (x : Circle × I × ℂ)
    (hw : ‖x.2.2‖ ≤ 1) :
    (a ≤ logNorm (T.tubeBetween a b x) ∧ logNorm (T.tubeBetween a b x) ≤ b) ∧
      (logNorm (T.tubeBetween a b x) = a ↔ x.2.1 = 0) ∧
      (logNorm (T.tubeBetween a b x) = b ↔ x.2.1 = 1) := by
  obtain ⟨z, s, w⟩ := x
  obtain ⟨e1, e2, e3⟩ := h.logNorm_embedding_iff z (T.tubeHeight a b (z, w) s) hw
  have hlt := h.lowerHeight_lt_upperHeight z hw
  have hs0 : (0 : ℝ) ≤ s := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  simp only [tubeBetween]
  refine ⟨e1.2 ⟨by simp only [tubeHeight]; nlinarith, by simp only [tubeHeight]; nlinarith⟩,
    e2.trans ?_, e3.trans ?_⟩
  · constructor
    · intro e
      simp only [tubeHeight] at e
      refine Subtype.ext ?_
      show (s : ℝ) = 0
      nlinarith
    · rintro rfl
      simp [tubeHeight]
  · constructor
    · intro e
      simp only [tubeHeight] at e
      refine Subtype.ext ?_
      show (s : ℝ) = 1
      nlinarith
    · rintro rfl
      simp [tubeHeight]

variable (T) in
/-- The parameters of the punctured tube between the two spheres. -/
def tubeTarget (a b : ℝ) : Set (Circle × ℝ × ℂ) :=
  {x | x.2.2 ≠ 0 ∧ ‖x.2.2‖ < 1 ∧
    T.lowerHeight a (x.1, x.2.2) ≤ x.2.1 ∧ x.2.1 ≤ T.upperHeight b (x.1, x.2.2)}

/-- The change of parameters along the seam. -/
noncomputable def IsHeights.seamEquiv (h : T.IsHeights a b) :
    PuncturedTorusInterval ≃ₜ T.tubeTarget a b where
  toFun x :=
    ⟨(Circle.direction (x.1.2.2 : ℂ) x.2,
        T.tubeHeight a b
          (Circle.direction (x.1.2.2 : ℂ) x.2, ‖(x.1.2.2 : ℂ)‖ • (x.1.1 : ℂ)) x.1.2.1,
        ‖(x.1.2.2 : ℂ)‖ • (x.1.1 : ℂ)), by
      have hn : ‖‖(x.1.2.2 : ℂ)‖ • (x.1.1 : ℂ)‖ = ‖(x.1.2.2 : ℂ)‖ := by
        rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
      have hlt : ‖(x.1.2.2 : ℂ)‖ < 1 := mem_ball_zero_iff.1 x.1.2.2.2
      have hh := h.lowerHeight_lt_upperHeight (Circle.direction (x.1.2.2 : ℂ) x.2)
        (hn.le.trans hlt.le)
      have hs0 : (0 : ℝ) ≤ x.1.2.1 := x.1.2.1.2.1
      have hs1 : (x.1.2.1 : ℝ) ≤ 1 := x.1.2.1.2.2
      refine ⟨smul_ne_zero (norm_ne_zero_iff.2 x.2) (Circle.coe_ne_zero _), hn.trans_lt hlt,
        ?_, ?_⟩ <;>
      · simp only [tubeHeight]
        nlinarith⟩
  invFun x :=
    ⟨(Circle.direction x.1.2.2 x.2.1,
      ⟨(x.1.2.1 - T.lowerHeight a (x.1.1, x.1.2.2)) /
          (T.upperHeight b (x.1.1, x.1.2.2) - T.lowerHeight a (x.1.1, x.1.2.2)), by
        have hh := h.lowerHeight_lt_upperHeight x.1.1 x.2.2.1.le
        exact ⟨div_nonneg (by linarith [x.2.2.2.1]) (by linarith),
          (div_le_one (by linarith)).2 (by linarith [x.2.2.2.2])⟩⟩,
      ⟨‖x.1.2.2‖ • (x.1.1 : ℂ), mem_ball_zero_iff.2 <| by
        rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
        exact x.2.2.1⟩),
      smul_ne_zero (norm_ne_zero_iff.2 x.2.1) (Circle.coe_ne_zero _)⟩
  left_inv := by
    rintro ⟨⟨z, s, w, hw⟩, hw0⟩
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hn : ‖‖w‖ • (z : ℂ)‖ = ‖w‖ := by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
    have hh := h.lowerHeight_lt_upperHeight (Circle.direction w hw0)
      (hn.le.trans (mem_ball_zero_iff.1 hw).le)
    refine Subtype.ext (Prod.ext (direction_smul_coe hpos z (smul_ne_zero hpos.ne'
      (Circle.coe_ne_zero _))) (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · simp only [tubeHeight]
      rw [div_eq_iff (by linarith)]
      ring
    · simp only [hn]
      exact norm_smul_direction w hw0
  right_inv := by
    rintro ⟨⟨z, u, w⟩, hw0, hw, h1, h2⟩
    have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hn : ‖‖w‖ • (z : ℂ)‖ = ‖w‖ := by rw [norm_smul, norm_norm, Circle.norm_coe, mul_one]
    have hd : Circle.direction (‖w‖ • (z : ℂ))
        (smul_ne_zero hpos.ne' (Circle.coe_ne_zero _)) = z := direction_smul_coe hpos z _
    have hh : T.upperHeight b (z, w) - T.lowerHeight a (z, w) ≠ 0 := by
      have := h.lowerHeight_lt_upperHeight z hw.le
      exact sub_ne_zero.2 this.ne'
    refine Subtype.ext ?_
    simp only [hn, hd, norm_smul_direction w hw0, tubeHeight]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only
    field_simp
    ring
  continuous_toFun := by
    have hd : Continuous fun x : PuncturedTorusInterval =>
        Circle.direction (x.1.2.2 : ℂ) x.2 := Circle.continuous_direction (by fun_prop) _
    have hr : Continuous fun x : PuncturedTorusInterval =>
        ‖(x.1.2.2 : ℂ)‖ • (x.1.1 : ℂ) := by fun_prop
    exact (hd.prodMk (((T.continuous_tubeHeight a b).comp
      ((hd.prodMk hr).prodMk (by fun_prop : Continuous fun x : PuncturedTorusInterval =>
        (x.1.2.1 : ℝ)))).prodMk hr)).subtype_mk _
  continuous_invFun := by
    have hd : Continuous fun x : T.tubeTarget a b => Circle.direction x.1.2.2 x.2.1 :=
      Circle.continuous_direction (by fun_prop) _
    have hl : ∀ c : ℝ, Continuous fun x : T.tubeTarget a b =>
        logNorm (T.embedding 0 (x.1.1, c, x.1.2.2)) := fun c =>
      continuous_logNorm.comp ((T.isOpenEmbedding_embedding 0).continuous.comp (by fun_prop))
    have hlo : Continuous fun x : T.tubeTarget a b => T.lowerHeight a (x.1.1, x.1.2.2) :=
      continuous_const.sub (hl 0)
    have hhi : Continuous fun x : T.tubeTarget a b => T.upperHeight b (x.1.1, x.1.2.2) :=
      continuous_const.sub (hl 1)
    exact (hd.prodMk ((((show Continuous fun x : T.tubeTarget a b => x.1.2.1 by fun_prop).sub
      hlo).div (hhi.sub hlo) fun x =>
        sub_ne_zero.2 (h.lowerHeight_lt_upperHeight x.1.1 x.2.2.1.le).ne').subtype_mk _ |>.prodMk
      ((show Continuous fun x : T.tubeTarget a b => ‖x.1.2.2‖ • (x.1.1 : ℂ) by
        fun_prop).subtype_mk _))).subtype_mk _

/-- The seam: a point of the punctured solid tori as a point of the shell. -/
noncomputable def IsHeights.seamPoint (h : T.IsHeights a b) (x : PuncturedTorusInterval) :
    T.shell a b :=
  ⟨T.embedding 0 (h.seamEquiv x).1,
    (TubeCores.apply_mem_compl_iff T.isOpenEmbedding_embedding
      T.pairwise_disjoint_embedding).2 (h.seamEquiv x).2.1,
    ((h.logNorm_embedding_iff _ _ (h.seamEquiv x).2.2.1.le).1.2 (h.seamEquiv x).2.2.2)⟩

/-- The seam runs along the tube between the spheres. -/
theorem IsHeights.coe_seamPoint (h : T.IsHeights a b) (x : PuncturedTorusInterval) :
    (h.seamPoint x).1 = T.tubeBetween a b
      (Circle.direction (x.1.2.2 : ℂ) x.2, x.1.2.1, ‖(x.1.2.2 : ℂ)‖ • (x.1.1 : ℂ)) := rfl

/-- The range of the seam is the punctured open tube in the shell. -/
theorem IsHeights.range_seamPoint (h : T.IsHeights a b) :
    range h.seamPoint =
      Subtype.val ⁻¹' (T.embedding 0 '' {x | x.2.2 ≠ 0 ∧ ‖x.2.2‖ < 1}) := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨(h.seamEquiv x).2.1, (h.seamEquiv x).2.2.1⟩, rfl⟩
  · rintro ⟨x, ⟨hx0, hx1⟩, hxv⟩
    have hmem := v.2.2
    rw [← hxv] at hmem
    obtain ⟨y, hy⟩ := h.seamEquiv.surjective
      ⟨x, hx0, hx1, (h.logNorm_embedding_iff x.1 x.2.1 hx1.le).1.1 hmem⟩
    exact ⟨y, Subtype.ext (by rw [← hxv]; simp only [seamPoint, hy])⟩

/-- **The seam is an open embedding.** -/
theorem IsHeights.isOpenEmbedding_seamPoint (h : T.IsHeights a b) :
    IsOpenEmbedding h.seamPoint := by
  have he : IsEmbedding fun x => ((h.seamPoint x).1) :=
    ((T.isOpenEmbedding_embedding 0).isEmbedding.comp IsEmbedding.subtypeVal).comp
      h.seamEquiv.isEmbedding
  refine ⟨IsEmbedding.of_comp (he.continuous.subtype_mk _) continuous_subtype_val he, ?_⟩
  rw [h.range_seamPoint]
  exact ((T.isOpenEmbedding_embedding 0).isOpenMap _
    ((isOpen_ne.preimage (show Continuous fun x : Circle × ℝ × ℂ => x.2.2 by fun_prop)).inter
      (isOpen_lt (show Continuous fun x : Circle × ℝ × ℂ => ‖x.2.2‖ by fun_prop)
        continuous_const))).preimage
      continuous_subtype_val

end CylinderTubes

end Knot
