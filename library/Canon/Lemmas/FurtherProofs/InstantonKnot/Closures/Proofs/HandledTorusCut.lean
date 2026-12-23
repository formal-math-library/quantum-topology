/-
A torus with handles without an annulus as the auxiliary surface of a closure.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.HandledTorusType
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.TorusCollars

/-!
# A torus with handles without an annulus

The surface that is left over by an annulus of a torus with handles has two boundary circles, which
are written down as a closure of the exterior of a knot needs them, and an arc between them.

## Main definitions and results

* `InstantonKnot.handleEdge hJ k`: the boundary circles.
* `InstantonKnot.handleArc hJ`: the arc.
-/

open scoped Manifold ContDiff
open Set Topology Function Real
open GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] finrank_real_complex_fact'

section Circle

theorem cos_pi_div_ten_pos : 0 < Real.cos (π / 10) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

theorem cos_pi_div_ten_lt_one : Real.cos (π / 10) < 1 :=
  Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [pi_pos]) (by positivity)

theorem re_exp_sideSign (k : Fin 2) :
    (Circle.exp (sideSign k * (π / 10)) : ℂ).re = Real.cos (π / 10) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  fin_cases k <;> simp [sideSign]

theorem exists_eq_exp_sideSign {z : Circle} (hz : (z : ℂ).re = Real.cos (π / 10)) :
    ∃ k, z = Circle.exp (sideSign k * (π / 10)) := by
  rw [← Circle.exp_arg z] at hz ⊢
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← Real.cos_abs] at hz
  have h1 := Real.injOn_cos ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩
    ⟨by positivity, by linarith [pi_pos]⟩ hz
  rcases eq_or_eq_neg_of_abs_eq h1 with h | h
  exacts [⟨0, by simp [sideSign, h]⟩, ⟨1, by simp [sideSign, h]⟩]

/-- The points of the long arc have the real part of points of the upper half of the circle. -/
private theorem exists_cos_eq (s : unitInterval) :
    ∃ x ∈ Icc (π / 10) π, Real.cos (π / 10 + 9 * π / 5 * s) = Real.cos x ∧
      (x = π / 10 → s = 0 ∨ s = 1) := by
  have h1 := mul_nonneg (by positivity : 0 ≤ 9 * π / 5) s.2.1
  have h2 := mul_le_of_le_one_right (by positivity : 0 ≤ 9 * π / 5) s.2.2
  rcases le_total (π / 10 + 9 * π / 5 * s) π with h | h
  · refine ⟨_, ⟨by linarith, h⟩, rfl, fun h3 => .inl (Subtype.ext ?_)⟩
    exact (mul_eq_zero.1 (by linarith : 9 * π / 5 * (s : ℝ) = 0)).resolve_left (by positivity)
  · refine ⟨2 * π - (π / 10 + 9 * π / 5 * s), ⟨by linarith, by linarith⟩,
      (Real.cos_two_pi_sub _).symm, fun h3 => .inr (Subtype.ext ?_)⟩
    exact mul_left_cancel₀ (by positivity : 9 * π / 5 ≠ 0) (by push_cast; linarith)

/-- The long arc of the circle. -/
theorem re_circleExp_le_iff (z : Circle) : (z : ℂ).re ≤ Real.cos (π / 10) ↔
    ∃ s : unitInterval, z = Circle.exp (π / 10 + 9 * π / 5 * s) := by
  constructor
  · intro hz
    have h1 := Complex.abs_arg_le_pi z
    have h2 : π / 10 ≤ |Complex.arg z| := by
      by_contra h2
      refine hz.not_gt ?_
      rw [← Circle.exp_arg z, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        ← Real.cos_abs (Complex.arg z)]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) (not_le.1 h2)
    obtain ⟨x, hx, e⟩ : ∃ x ∈ Icc (π / 10) (19 * π / 10), Circle.exp x = z := by
      rcases le_total 0 (Complex.arg z) with h3 | h3
      · rw [abs_of_nonneg h3] at h1 h2
        exact ⟨_, ⟨h2, by linarith [pi_pos]⟩, Circle.exp_arg z⟩
      · rw [abs_of_nonpos h3] at h1 h2
        refine ⟨Complex.arg z + 2 * π, ⟨by linarith [pi_pos], by linarith⟩, ?_⟩
        rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
    refine ⟨⟨(x - π / 10) / (9 * π / 5), div_nonneg (by linarith [hx.1]) (by positivity),
      (div_le_one (by positivity)).2 (by linarith [hx.2])⟩, ?_⟩
    rw [mul_div_cancel₀ _ (by positivity), add_sub_cancel, e]
  · rintro ⟨s, rfl⟩
    obtain ⟨x, hx, h, -⟩ := exists_cos_eq s
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) hx.2 hx.1

theorem re_eq_cos_iff (s : unitInterval) :
    (Circle.exp (π / 10 + 9 * π / 5 * s) : ℂ).re = Real.cos (π / 10) ↔ s = 0 ∨ s = 1 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  constructor
  · obtain ⟨x, hx, h, h'⟩ := exists_cos_eq s
    rw [h]
    exact fun h1 => h' (Real.injOn_cos ⟨by linarith [hx.1, pi_pos], hx.2⟩
      ⟨by positivity, by linarith [pi_pos]⟩ h1)
  · rintro (rfl | rfl)
    · simp
    · rw [Set.Icc.coe_one, mul_one, ← Real.cos_two_pi_sub]
      ring_nf

theorem injective_exp_arc :
    Injective fun s : unitInterval => Circle.exp (π / 10 + 9 * π / 5 * s) := fun s s' h => by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have h1 : 9 / 5 * ((s : ℝ) - s') = n * 2 :=
    mul_left_cancel₀ pi_ne_zero (by linear_combination hn)
  have h2 := s.2
  have h3 := s'.2
  have h4 : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith [h2.1, h3.2], by linarith [h2.2, h3.1]⟩
  have h5 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  rw [h5, Int.cast_zero, zero_mul] at h1
  exact Subtype.ext (by linarith)

end Circle

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {g : ℕ}
  {N : Set (Circle × Circle)} {J : Circle × Circle → F}

/-- **The surface without the annulus** and its boundary. -/
theorem IsHandledTorus.isOfType_compl_handleBand (hJ : IsHandledTorus g N J) :
    Surface.IsOfType ↥(handleBand J)ᶜ g 2 0 ∧
      Subtype.val '' TopManifold.boundary 2 ↥(handleBand J)ᶜ =
        J '' {x | (x.2 : ℂ).re = Real.cos (π / 10)} :=
  hJ.isOfType_compl cos_pi_div_ten_pos cos_pi_div_ten_lt_one

theorem IsHandledTorus.notMem_of_re_pos (hJ : IsHandledTorus g N J) {x : Circle × Circle}
    (hx : 0 < (x.2 : ℂ).re) : x ∉ N := fun h => (hJ.neg x h).2.1.not_gt hx

theorem IsHandledTorus.notMem_edge (hJ : IsHandledTorus g N J) (k : Fin 2) (z : Circle) :
    (z, Circle.exp (sideSign k * (π / 10))) ∉ N :=
  hJ.notMem_of_re_pos ((re_exp_sideSign k).symm ▸ cos_pi_div_ten_pos)

theorem IsHandledTorus.one_notMem (hJ : IsHandledTorus g N J) (b : Circle) : (1, b) ∉ N :=
  fun h => by
    have h1 := (hJ.neg _ h).1.1
    norm_num at h1

/-- The boundary circles of a torus with handles without an annulus. -/
def handleEdge (hJ : IsHandledTorus g N J) (k : Fin 2) : C(Circle, ↥(handleBand J)ᶜ) where
  toFun z := ⟨J (turnPoint k z, Circle.exp (sideSign k * (π / 10))), by
    rintro ⟨x, hx, h⟩
    rw [hJ.injOn (hJ.notMem_of_re_pos (cos_pi_div_ten_pos.trans hx)) (hJ.notMem_edge k _) h] at hx
    exact hx.ne' (re_exp_sideSign k)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun z => ?_) _
    refine ContinuousAt.comp (g := J)
      (hJ.isLocalDiffeomorphAt _ (hJ.notMem_edge k _)).contMDiffAt.continuousAt ?_
    exact (((contDiff_discPoint k).continuous.comp continuous_subtype_val).subtype_mk
      _).continuousAt.prodMk continuousAt_const

theorem coe_handleEdge (hJ : IsHandledTorus g N J) (k : Fin 2) (z : Circle) :
    (handleEdge hJ k z : F) = J (turnPoint k z, Circle.exp (sideSign k * (π / 10))) := rfl

theorem handleEdge_eq_iff (hJ : IsHandledTorus g N J) {k l : Fin 2} {z w : Circle} :
    handleEdge hJ k z = handleEdge hJ l w ↔ k = l ∧ z = w := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have h1 := Prod.ext_iff.1 (hJ.injOn (hJ.notMem_edge k _) (hJ.notMem_edge l _)
    (congrArg Subtype.val h))
  have h2 : k = l := by
    have h3 := congrArg (fun z : Circle => (z : ℂ).im) h1.2
    simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h3
    have h4 : 0 < Real.sin (π / 10) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [pi_pos])
    fin_cases k <;> fin_cases l <;> first | rfl | (simp [sideSign] at h3; linarith)
  subst h2
  exact ⟨rfl, (turnPoint_turnPoint k z).symm.trans
    ((congrArg (turnPoint k) h1.1).trans (turnPoint_turnPoint k w))⟩

theorem boundary_eq_iUnion_handleEdge (hJ : IsHandledTorus g N J) :
    TopManifold.boundary 2 ↥(handleBand J)ᶜ = ⋃ k, range (handleEdge hJ k) := by
  refine Subtype.val_injective.image_injective (hJ.isOfType_compl_handleBand.2.trans ?_)
  rw [image_iUnion]
  ext y
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    obtain ⟨k, rfl⟩ := exists_eq_exp_sideSign h
    exact ⟨k, _, ⟨turnPoint k a, rfl⟩, by rw [coe_handleEdge, turnPoint_turnPoint]⟩
  · rintro ⟨k, _, ⟨z, rfl⟩, rfl⟩
    exact ⟨_, re_exp_sideSign k, rfl⟩

/-- An arc between the boundary circles. -/
def handleArc (hJ : IsHandledTorus g N J) : C(unitInterval, ↥(handleBand J)ᶜ) where
  toFun s := ⟨J (1, Circle.exp (π / 10 + 9 * π / 5 * s)), by
    rintro ⟨x, hx, h⟩
    rw [hJ.injOn (hJ.notMem_of_re_pos (cos_pi_div_ten_pos.trans hx)) (hJ.one_notMem _) h] at hx
    exact hx.not_ge ((re_circleExp_le_iff _).2 ⟨s, rfl⟩)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun s => ?_) _
    refine ContinuousAt.comp (g := J)
      (hJ.isLocalDiffeomorphAt _ (hJ.one_notMem _)).contMDiffAt.continuousAt ?_
    exact Continuous.continuousAt (by fun_prop)

theorem coe_handleArc (hJ : IsHandledTorus g N J) (s : unitInterval) :
    (handleArc hJ s : F) = J (1, Circle.exp (π / 10 + 9 * π / 5 * s)) := rfl

theorem isEmbedding_handleArc (hJ : IsHandledTorus g N J) : IsEmbedding (handleArc hJ) := by
  have := hJ.isOfType.t2Space
  refine ((handleArc hJ).continuous.isClosedEmbedding fun s s' h =>
    injective_exp_arc ?_).isEmbedding
  exact congrArg Prod.snd (hJ.injOn (hJ.one_notMem _) (hJ.one_notMem _) (congrArg Subtype.val h))

theorem handleArc_mem_boundary_iff (hJ : IsHandledTorus g N J) (s : unitInterval) :
    handleArc hJ s ∈ TopManifold.boundary 2 ↥(handleBand J)ᶜ ↔ s = 0 ∨ s = 1 := by
  rw [← re_eq_cos_iff, ← Subtype.val_injective.mem_set_image, hJ.isOfType_compl_handleBand.2,
    coe_handleArc]
  constructor
  · rintro ⟨x, hx, h⟩
    exact (congrArg (fun x : Circle × Circle => (x.2 : ℂ).re) (hJ.injOn (hJ.notMem_of_re_pos
      (cos_pi_div_ten_pos.trans_eq hx.symm)) (hJ.one_notMem _) h)).symm.trans hx
  · exact fun h => ⟨_, h, rfl⟩

theorem exists_handleArc_mem_range (hJ : IsHandledTorus g N J) : ∃ j k : Fin 2, j ≠ k ∧
    handleArc hJ 0 ∈ range (handleEdge hJ j) ∧ handleArc hJ 1 ∈ range (handleEdge hJ k) := by
  refine ⟨0, 1, by decide, ⟨turnPoint 0 1, Subtype.ext ?_⟩, ⟨turnPoint 1 1, Subtype.ext ?_⟩⟩
  · rw [coe_handleEdge, coe_handleArc, turnPoint_turnPoint]
    simp [sideSign]
  · rw [coe_handleEdge, coe_handleArc, turnPoint_turnPoint]
    refine congrArg (fun b => J (1, b)) (Circle.exp_eq_exp.2 ⟨-1, ?_⟩)
    simp [sideSign]
    ring

/-- The arc is what is left over of a circle of the torus. -/
theorem mem_range_handleArc_iff (hJ : IsHandledTorus g N J) {x : Circle × Circle} (hx : x ∉ N)
    (y : ↥(handleBand J)ᶜ) (hy : J x = y) : y ∈ range (handleArc hJ) ↔ x.1 = 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact congrArg Prod.fst (hJ.injOn hx (hJ.one_notMem _) hy)
  · intro h
    obtain ⟨s, hs⟩ := (re_circleExp_le_iff x.2).1 (not_lt.1 fun h1 => y.2 ⟨x, h1, hy⟩)
    exact ⟨s, Subtype.ext ((congrArg J (Prod.ext h.symm hs.symm)).trans hy)⟩

end FurtherProofs.InstantonKnot
