/-
A disc with two positive punctures at the chords between the ellipse and a point.
-/
import Canon.KnotContact.DiscWeight
import Canon.KnotContact.LinkDisc
import Canon.Lemmas.KnotContact.MixedLine
import Canon.Lemmas.KnotContact.PlanarSeifert
import Canon.Lemmas.KnotContact.TorusCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A strip with two positive ends

The map of `Canon.Lemmas.KnotContact.MixedLine` is a disc with two positive punctures at the chords
between the point `(0, 2, 0)` and the vertex of the ellipse.

* `KnotContact.mixedStrip`: the disc.
* `KnotContact.mixedLift`: coordinates along its boundary arc on the torus, which turns by half a
  turn about the vertex.
* `KnotContact.vertexPoint`: coordinates of the points of the torus, with any number of turns along
  the knot at one of the two covectors of the vertex.
-/

noncomputable section

namespace KnotContact

open scoped RealInnerProductSpace ContDiff Topology
open Complex (I)
open Filter

/-- The disc with two positive punctures. -/
def mixedStrip : LinkDisc ellipse axisPoint StructureModels.standard where
  arity := 1
  puncture := fun _ => 0
  puncture_strictMono := Subsingleton.strictMono (α := Fin 1) _
  isPositive _ := true
  toFun := mixedMap
  top := toVertex
  chord _ := fromVertex
  shape := .inr ⟨isToKnot_toVertex, 0, rfl, rfl, isFromKnot_fromVertex,
    fun j hj => absurd (Subsingleton.elim j 0) hj⟩
  contDiffOn z hz := (contDiffAt_mixedMap hz.1 (by simpa using hz.2 0)).contDiffWithinAt
  fibre_ne_zero z _ := mixedLine_snd_ne_zero _
  holomorphic z hz := fderivWithin_mixedMap hz.1 (by simpa using hz.2 0)
  boundary s hs := by
    have hs0 : s ≠ 0 := hs 0
    rcases lt_or_gt_of_ne hs0 with h | h
    · refine Or.inl ⟨mixedLine_snd_ne_zero _, Real.pi / 2, ?_, ?_⟩
      · have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
          rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
            Real.exp_log (by linarith)]
          simp
        rw [vertex_eq, e, mixedMap, halfLog_exp (by simp [Real.pi_pos.le]) (by simp), mixedLine]
        ext i
        fin_cases i <;> norm_num [axisPoint, vertex, Real.pi_ne_zero]
      · simp [mixedMap, mixedLine, deriv_ellipse, vertex, upward, inner_add_left,
          real_inner_smul_left, inner_vec]
    · refine Or.inr ⟨?_, mixedLine_snd_ne_zero _⟩
      have e : (s : ℂ) = Complex.exp (Real.log s : ℝ) := by
        rw [← Complex.ofReal_exp, Real.exp_log h]
      rw [e, mixedMap, halfLog_exp (by simp) (by simp [Real.pi_pos.le]), mixedLine]
      simp
  asymptotic_top := ⟨1, one_pos, fun n => by
    obtain ⟨δ, hδ, C, R, hC⟩ := isExpDecaying_exp (σ := 1) (k := -1 / Real.pi) (by ring)
      (by rw [one_mul]; exact div_neg_of_neg_of_pos (by norm_num) Real.pi_pos)
      ((0, vertex) : Phase) (0, (2 : ℝ) • upward) n
    refine ⟨δ, hδ, C, R, fun w hw hr => le_of_eq_of_le ?_ (hC w hw hr)⟩
    refine congrArg _ (iteratedFDerivWithin_congr (fun v hv => ?_) hw n)
    simp only [Complex.ofReal_zero, zero_add, mixedMap, halfLog_exp hv.1 hv.2, mixedLine,
      LinkChord.cylinder, flowCylinder, toVertex, cond_false, one_smul, mul_one, smul_neg,
      norm_neg, norm_exp_smul_vertex, height]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      module
    · simp only [Prod.smul_mk, Prod.mk_add_mk, one_div]
      rw [show -(Real.pi⁻¹ * v.re) = -1 / Real.pi * v.re by ring,
        show 2 * (-1 / Real.pi) * v.re = (-1 / Real.pi + -1 / Real.pi) * v.re by ring,
        ← exp_smul_height, show -1 / Real.pi * v.re = -v.re / Real.pi by ring,
        show Real.pi⁻¹ * v.re = v.re / Real.pi by ring]
      module⟩
  cylindrical := StructureModels.isCylindrical_standard
  asymptotic i := ⟨1, one_pos, fun n => by
    obtain ⟨δ, hδ, C, R, hC⟩ := isExpDecaying_exp (σ := -1) (k := 1 / Real.pi) (by ring)
      (by have := Real.pi_pos; rw [neg_one_mul]; exact neg_lt_zero.2 (by positivity))
      ((0, -vertex) : Phase) (0, (2 : ℝ) • upward) n
    refine ⟨δ, hδ, C, R, fun w hw hr => le_of_eq_of_le ?_ (hC w hw hr)⟩
    refine congrArg _ (iteratedFDerivWithin_congr (fun v hv => ?_) hw n)
    simp only [Complex.ofReal_zero, zero_add, mixedMap, halfLog_exp hv.1 hv.2, mixedLine,
      LinkChord.cylinder, flowCylinder, fromVertex, cond_true, one_smul, mul_one,
      norm_exp_smul_vertex, height, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, zero_sub, add_zero]
    refine Prod.ext ?_ ?_
    · simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      ext i
      fin_cases i <;> simp [axisPoint, vertex]
      field_simp
      ring
    · simp only [Prod.smul_mk, Prod.mk_add_mk, one_div]
      rw [show 2 * Real.pi⁻¹ * v.re = (Real.pi⁻¹ + Real.pi⁻¹) * v.re by ring,
        show -(Real.pi⁻¹ * -v.re) = Real.pi⁻¹ * v.re by ring,
        show Real.pi⁻¹ * -v.re = -v.re / Real.pi by ring,
        show Real.exp ((Real.pi⁻¹ + Real.pi⁻¹) * v.re) • (-vertex) =
          -(Real.exp ((Real.pi⁻¹ + Real.pi⁻¹) * v.re) • vertex) from smul_neg _ _,
        show Real.pi⁻¹ * v.re = v.re / Real.pi by ring]
      have e : Real.exp (v.re / Real.pi) * Real.exp (v.re / Real.pi) =
          Real.exp ((Real.pi⁻¹ + Real.pi⁻¹) * v.re) := by
        rw [← Real.exp_add]; ring_nf
      rw [← e]
      module⟩

/-- The disc has the product shape and dimension one. -/
theorem isProductShape_mixedStrip : mixedStrip.IsProductShape ∧ mixedStrip.dimension = 1 := by
  refine ⟨⟨isToKnot_toVertex, Nat.one_pos, rfl, isFromKnot_fromVertex,
    fun i hi => absurd hi (Nat.not_lt_zero _)⟩, ?_⟩
  change (toVertex.degree : ℤ) + ∑ _i : Fin 1, (fromVertex.degree : ℤ) = 1
  simp [degree_toVertex, degree_fromVertex]

/-- The vertical normal field of the ellipse. -/
def vertexNormal : ℝ → Space := fun _ => upward

/-- The vertical field is a Seifert framing of the ellipse. -/
theorem isSeifertNormal_vertexNormal : IsSeifertNormal ellipse vertexNormal :=
  isSeifertNormal_of_horizontal fun t => by simp [ellipse_apply]

theorem cross_unitTangent_vertex :
    cross (unitTangent ellipse (Real.pi / 2)) upward = vertex := by
  have hn : ‖(!₂[-2, 0, 0] : Space)‖ = 2 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  ext i
  fin_cases i <;>
    simp [unitTangent, hn, cross, vertex, upward, deriv_ellipse, cross_apply]

open Classical in
/-- Coordinates of the points of the torus of the ellipse: over the vertex the quarter turns, at
the covector `vertex` moved by `k` turns along the knot; any coordinates elsewhere. -/
def vertexPoint (k : ℤ) (x : Phase) : ℝ × ℝ :=
  if x = (vertex, vertex) then (Real.pi / 2 + k * (2 * Real.pi), Real.pi / 2)
  else if x = (vertex, -vertex) then (Real.pi / 2, -(Real.pi / 2))
  else if h : x ∈ unitConormal ellipse then
    (exists_torusPoint isSeifertNormal_vertexNormal h).choose
  else 0

/-- They are coordinates. -/
theorem torusPoint_vertexPoint (k : ℤ) {x : Phase} (hx : x ∈ unitConormal ellipse) :
    torusPoint ellipse vertexNormal (vertexPoint k x).1 (vertexPoint k x).2 = x := by
  rw [vertexPoint]
  split_ifs with h h'
  · have hp : Function.Periodic (ellipse 0) (2 * Real.pi) := ellipse.periodic 0
    have hd : Function.Periodic (deriv (ellipse 0)) (2 * Real.pi) := fun t => by
      rw [← deriv_comp_add_const, show (fun y => ellipse 0 (y + 2 * Real.pi)) = ellipse 0 from
        funext hp]
    rw [h, torusPoint, hp.int_mul k, vertex_eq, vertexNormal, unitTangent, hd.int_mul k,
      ← unitTangent, cross_unitTangent_vertex]
    simp
  · rw [h', torusPoint, vertex_eq, vertexNormal, cross_unitTangent_vertex]
    simp
  · exact (exists_torusPoint isSeifertNormal_vertexNormal hx).choose_spec

/-- Their values at the two ends on the ellipse of the chords of the vertex. -/
theorem vertexPoint_apply (k : ℤ) :
    vertexPoint k toVertex.finish = (Real.pi / 2, -(Real.pi / 2)) ∧
      vertexPoint k fromVertex.start = (Real.pi / 2 + k * (2 * Real.pi), Real.pi / 2) := by
  have e : toVertex.finish = (vertex, -vertex) := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> norm_num [LinkChord.finish, reebFlow, toVertex, axisPoint, vertex]
  refine ⟨?_, if_pos rfl⟩
  rw [vertexPoint, if_neg fun h => ?_, if_pos e]
  rw [e] at h
  have := congrArg (fun x : Phase => x.2 1) h
  norm_num [vertex] at this

/-- Coordinates along the negative boundary ray, where the disc is on the torus. -/
def mixedLift (s : ℝ) : ℝ × ℝ :=
  (Real.pi / 2, Real.arctan (height (Real.log (-s)) / 2))

theorem mixedLift_spec {s : ℝ} (hs : s < 0) :
    torusPoint ellipse vertexNormal (mixedLift s).1 (mixedLift s).2 =
      ((mixedStrip.toFun s).1, direction (mixedStrip.toFun s)) := by
  have hu : mixedMap (s : ℂ) = (vertex, height (Real.log (-s)) • vertex + (2 : ℝ) • upward) := by
    have e : (s : ℂ) = Complex.exp ((Real.log (-s) : ℝ) + Real.pi * I) := by
      rw [Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
      simp
    rw [e, mixedMap, halfLog_exp (by simp [Real.pi_pos.le]) (by simp), mixedLine]
    refine Prod.ext ?_ (by simp)
    ext j
    fin_cases j <;> norm_num [axisPoint, vertex, Real.pi_ne_zero]
  have hnorm : ‖height (Real.log (-s)) • vertex + (2 : ℝ) • upward‖ =
      2 * Real.sqrt (1 + (height (Real.log (-s)) / 2) ^ 2) := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num),
      ← Real.sqrt_mul (by norm_num)]
    congr 1
    simp [vertex, upward, Fin.sum_univ_three]
    ring
  show torusPoint ellipse vertexNormal _ _ = ((mixedMap s).1, direction (mixedMap s))
  rw [hu, mixedLift, torusPoint, direction, vertex_eq]
  refine Prod.ext rfl ?_
  simp only [vertexNormal, cross_unitTangent_vertex, Real.sin_arctan, Real.cos_arctan, hnorm]
  module

theorem continuousOn_mixedLift : ContinuousOn mixedLift (Set.Iio 0) := by
  refine continuousOn_const.prodMk ?_
  intro s hs
  have hh : Continuous height := by
    unfold height
    fun_prop
  have hl : ContinuousAt (fun t : ℝ => Real.log (-t)) s :=
    (Real.continuousAt_log (neg_ne_zero.2 (ne_of_lt hs))).comp continuous_neg.continuousAt
  exact ((Real.continuous_arctan.comp (hh.div_const 2)).continuousAt.comp hl).continuousWithinAt

theorem tendsto_mixedLift_atBot :
    Tendsto mixedLift atBot (𝓝 (Real.pi / 2, -(Real.pi / 2))) := by
  refine tendsto_const_nhds.prodMk_nhds ?_
  have hh : Tendsto height atTop atBot := by
    unfold height
    have a := Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot).atBot_div_const Real.pi_pos)
    have b := Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const Real.pi_pos)
    exact a.add_atBot (tendsto_neg_atTop_atBot.comp b)
  exact (Real.tendsto_arctan_atBot.mono_right inf_le_left).comp ((hh.comp
    (Real.tendsto_log_atTop.comp tendsto_neg_atBot_atTop)).atBot_div_const two_pos)

theorem tendsto_mixedLift_zero :
    Tendsto mixedLift (𝓝[<] 0) (𝓝 (Real.pi / 2, Real.pi / 2)) := by
  refine tendsto_const_nhds.prodMk_nhds ?_
  have hh : Tendsto height atBot atTop := by
    unfold height
    have a := Real.tendsto_exp_atTop.comp
      ((tendsto_neg_atBot_atTop).atTop_div_const Real.pi_pos)
    have b := (Real.tendsto_exp_atBot.comp (tendsto_id.atBot_div_const Real.pi_pos)).neg
    exact a.atTop_add b
  have hl : Tendsto (fun s : ℝ => Real.log (-s)) (𝓝[<] 0) atBot := by
    have hn : Tendsto (fun s : ℝ => -s) (𝓝[<] (0 : ℝ)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun s hs =>
        neg_ne_zero.2 (ne_of_lt hs)⟩
      simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).neg.mono_left nhdsWithin_le_nhds
    exact Real.tendsto_log_nhdsNE_zero.comp hn
  exact (Real.tendsto_arctan_atTop.mono_right inf_le_left).comp
    ((hh.comp hl).atTop_div_const two_pos)

/-- Coordinates along the negative ray rise by half a turn about the vertex, whatever the lift. -/
theorem mixed_displacement {f : ℝ → ℝ × ℝ} (hf : ContinuousOn f (Set.Iio 0))
    (hl : ∀ s ∈ Set.Iio (0 : ℝ), torusPoint ellipse vertexNormal (f s).1 (f s).2 =
      ((mixedStrip.toFun s).1, direction (mixedStrip.toFun s))) {a b : ℝ × ℝ}
    (ha : Tendsto f atBot (𝓝 a)) (hb : Tendsto f (𝓝[<] 0) (𝓝 b)) : b = a + (0, Real.pi) := by
  have hd := fun s (hs : s ∈ Set.Iio (0 : ℝ)) => lift_sub_const isSeifertNormal_vertexNormal
    isPreconnected_Iio hf continuousOn_mixedLift
    (fun u hu => (hl u hu).trans (mixedLift_spec hu).symm) hs
    (show (-1 : ℝ) ∈ Set.Iio (0 : ℝ) by norm_num)
  have e1 := tendsto_nhds_unique_of_eventuallyEq (ha.sub tendsto_mixedLift_atBot)
    tendsto_const_nhds ((eventually_lt_atBot 0).mono fun s hs => hd s hs)
  have e2 := tendsto_nhds_unique_of_eventuallyEq (hb.sub tendsto_mixedLift_zero)
    tendsto_const_nhds (eventually_of_mem self_mem_nhdsWithin fun s hs => hd s hs)
  rw [sub_eq_iff_eq_add] at e1 e2
  rw [e1, e2, add_assoc]
  refine congrArg _ (Prod.ext ?_ ?_) <;> simp
  ring

end KnotContact

end
