/-
Closed curves of the punctured torus and their winding numbers.
-/
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Surface.PuncturedTorus

/-!
# Closed curves of the punctured torus

On the once-punctured torus `Surface.puncturedTorus`, the torus `Circle × Circle` without the
point `(1, 1)`, the first coordinate is a map to the circle, and the winding number of a closed
curve under it only depends on the free homotopy class of the curve.

* A closed curve in a punctured disc which is closed in the punctured torus can be pushed
  towards the puncture, out of the compact set of the points whose first coordinate has
  non-positive real part.  There the first coordinate misses `-1`, so the winding number of the
  curve vanishes.
* The closed curve `z ↦ (z, -1)` has winding number one, so its class is not trivial.
* The map `w ↦ (exp (re w), exp (im w))` embeds the closed unit disc without its centre as a
  closed subset of the punctured torus: a punctured-disc neighbourhood of the puncture.
-/

open Topology Metric unitInterval FundamentalGroup

namespace Circle

/-- The winding number of the image of a closed curve under a map to the circle can be computed
from any element of the fundamental group that represents the curve. -/
theorem fundamentalGroupEquiv_map_eq_of_representsLoop {X : Type*} [TopologicalSpace X]
    (F : C(X, Circle)) {x : X} {g : FundamentalGroup X x} {c : C(Circle, X)}
    (h : RepresentsLoop g c) :
    fundamentalGroupEquiv (F x) (map F x g) =
      fundamentalGroupEquiv (F (c 1)) (map F (c 1) (circleClass c)) := by
  obtain ⟨q, hq⟩ := h
  have h1 : circleClass c = fundamentalGroupMulEquivOfPath q g := hq.symm
  rw [h1, map_fundamentalGroupMulEquivOfPath, fundamentalGroupEquiv_mulEquivOfPath]

end Circle

namespace PuncturedDisc

/-- The factor of the scaling homotopy lies in `(0, 1]`. -/
theorem scale_aux {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (t : I) :
    0 < 1 - (t : ℝ) + t * r ∧ 1 - (t : ℝ) + t * r ≤ 1 := by
  have h0 := t.2.1
  have h1 := t.2.2
  constructor <;> nlinarith

/-- The scaling homotopy of the closed unit disc without its centre:
`(t, w) ↦ (1 - t + t r) w`, from the identity to the multiplication by `r ∈ (0, 1]`. -/
noncomputable def scale (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    C(I × ↥(closedBall (0 : ℂ) 1 \ {0}), ↥(closedBall (0 : ℂ) 1 \ {0})) where
  toFun p := ⟨((1 - (p.1 : ℝ) + p.1 * r : ℝ) : ℂ) * (p.2 : ℂ), by
    obtain ⟨h0, h1⟩ := scale_aux hr0 hr1 p.1
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0.le]
      exact mul_le_one₀ h1 (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2.1)
    · exact mul_ne_zero (Complex.ofReal_ne_zero.2 h0.ne') p.2.2.2⟩
  continuous_toFun := by
    have h1 : Continuous fun p : I × ↥(closedBall (0 : ℂ) 1 \ {0}) => (p.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have h2 : Continuous fun p : I × ↥(closedBall (0 : ℂ) 1 \ {0}) => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    exact ((Complex.continuous_ofReal.comp
      ((continuous_const.sub h2).add (h2.mul continuous_const))).mul h1).subtype_mk _

/-- A compact set of a space meets a closed punctured disc away from the puncture: the points of
the punctured disc of small norm are mapped outside of it. -/
theorem exists_forall_norm_le_notMem {S : Type*} [TopologicalSpace S]
    {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S} (hf : IsClosedEmbedding f) {K : Set S}
    (hK : IsCompact K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ w : ↥(closedBall (0 : ℂ) 1 \ {0}), ‖(w : ℂ)‖ ≤ r → f w ∉ K := by
  have h1 : IsCompact (((↑) : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ) '' (f ⁻¹' K)) :=
    (hf.isCompact_preimage hK).image continuous_subtype_val
  have h2 : (0 : ℂ) ∉ ((↑) : ↥(closedBall (0 : ℂ) 1 \ {0}) → ℂ) '' (f ⁻¹' K) := by
    rintro ⟨w, -, hw⟩
    exact w.2.2 hw
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h1.isClosed.isOpen_compl 0 h2
  refine ⟨min (ε / 2) 1, by positivity, min_le_right _ _, fun w hw hK' => ?_⟩
  have hw' : (w : ℂ) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt hw (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  exact hball hw' ⟨w, hK', rfl⟩

/-- A closed curve in a closed punctured disc of a space is freely homotopic to a closed curve in
the same punctured disc that avoids a given compact set. -/
theorem exists_homotopic_forall_notMem {S : Type*} [TopologicalSpace S]
    {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → S} (hf : IsClosedEmbedding f) {K : Set S}
    (hK : IsCompact K) {c : C(Circle, S)} (hc : ∀ z, c z ∈ Set.range f) :
    ∃ c' : C(Circle, S), c.Homotopic c' ∧ ∀ z, c' z ∉ K := by
  obtain ⟨r, hr0, hr1, hrK⟩ := exists_forall_norm_le_notMem hf hK
  choose c₀ hc₀ using hc
  have hcont : Continuous c₀ := hf.isInducing.continuous_iff.2 (by
    have h : f ∘ c₀ = c := funext hc₀
    rw [h]
    exact c.continuous)
  let c₁ : C(Circle, ↥(closedBall (0 : ℂ) 1 \ {0})) := ⟨c₀, hcont⟩
  let fc : C(↥(closedBall (0 : ℂ) 1 \ {0}), S) := ⟨f, hf.continuous⟩
  let sc : C(↥(closedBall (0 : ℂ) 1 \ {0}), ↥(closedBall (0 : ℂ) 1 \ {0})) :=
    ⟨fun w => scale r hr0 hr1 (1, w), (scale r hr0 hr1).continuous.comp (by fun_prop)⟩
  have hsc : (ContinuousMap.id ↥(closedBall (0 : ℂ) 1 \ {0})).Homotopic sc := by
    refine ⟨⟨scale r hr0 hr1, fun w => Subtype.ext ?_, fun w => rfl⟩⟩
    show ((1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * r : ℝ) : ℂ) * (w : ℂ) = w
    simp
  have hcc : c = fc.comp c₁ := ContinuousMap.ext fun z => (hc₀ z).symm
  refine ⟨fc.comp (sc.comp c₁), ?_, fun z => hrK _ ?_⟩
  · have h := ContinuousMap.Homotopic.comp (ContinuousMap.Homotopic.refl fc)
      (ContinuousMap.Homotopic.comp hsc (ContinuousMap.Homotopic.refl c₁))
    rwa [ContinuousMap.id_comp, ← hcc] at h
  · show ‖((1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * r : ℝ) : ℂ) * (c₁ z : ℂ)‖ ≤ r
    rw [Set.Icc.coe_one, sub_self, zero_add, one_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
    exact mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 (c₁ z).2.1)

end PuncturedDisc

namespace Surface.puncturedTorus

/-- The first coordinate of the punctured torus, as a map to the circle. -/
def fstMap : C(puncturedTorus, Circle) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The closed curve `z ↦ (z, -1)` of the punctured torus. -/
noncomputable def longitude : C(Circle, puncturedTorus) :=
  ⟨fun z => ⟨(z, -1), fun h => Circle.neg_ne_self 1 (congrArg Prod.snd h)⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩

/-- The points of the punctured torus whose first coordinate has non-positive real part form a
compact set. -/
theorem isCompact_setOf_re_le_zero :
    IsCompact {p : puncturedTorus | ((p : Circle × Circle).1 : ℂ).re ≤ 0} := by
  rw [Subtype.isCompact_iff]
  have h : ((↑) : puncturedTorus → Circle × Circle) ''
      {p : puncturedTorus | ((p : Circle × Circle).1 : ℂ).re ≤ 0} =
      {q : Circle × Circle | (q.1 : ℂ).re ≤ 0} := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · intro hq
      refine ⟨⟨q, fun h1 => ?_⟩, hq, rfl⟩
      have hq' : ((q.1 : Circle) : ℂ).re ≤ 0 := hq
      rw [h1, Prod.fst_one, Circle.coe_one, Complex.one_re] at hq'
      exact not_lt.2 hq' one_pos
  rw [h]
  have hcont : Continuous fun q : Circle × Circle => (q.1 : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  exact (isClosed_le hcont continuous_const).isCompact

/-- An element of the fundamental group of the punctured torus that represents a closed curve in
a closed punctured disc has winding number zero under the first coordinate. -/
theorem fundamentalGroupEquiv_map_fstMap_eq_one {x : puncturedTorus}
    {γ : FundamentalGroup puncturedTorus x} {f : ↥(closedBall (0 : ℂ) 1 \ {0}) → puncturedTorus}
    (hf : IsClosedEmbedding f) {c : C(Circle, puncturedTorus)} (hc : ∀ z, c z ∈ Set.range f)
    (hr : RepresentsLoop γ c) :
    Circle.fundamentalGroupEquiv (fstMap x) (map fstMap x γ) = 1 := by
  obtain ⟨c', hcc', hc'⟩ :=
    PuncturedDisc.exists_homotopic_forall_notMem hf isCompact_setOf_re_le_zero hc
  rw [Circle.fundamentalGroupEquiv_map_eq_of_representsLoop fstMap (hr.of_homotopic hcc')]
  refine Circle.fundamentalGroupEquiv_map_eq_one_of_forall_ne fstMap (-1) (circleLoop c')
    fun t h1 => hc' (Circle.exp (2 * Real.pi * t)) ?_
  show ((fstMap (c' (Circle.exp (2 * Real.pi * t))) : Circle) : ℂ).re ≤ 0
  have h2 : fstMap (c' (Circle.exp (2 * Real.pi * t))) = -1 := h1
  rw [h2, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re]
  norm_num

/-- The closed curve `z ↦ (z, -1)` of the punctured torus has winding number one under the first
coordinate. -/
theorem fundamentalGroupEquiv_map_fstMap_longitude :
    Circle.fundamentalGroupEquiv (fstMap (longitude 1))
      (map fstMap (longitude 1) (circleClass longitude)) = Multiplicative.ofAdd 1 :=
  Circle.fundamentalGroupEquiv_map_eq_ofAdd_one fstMap (circleLoop longitude) 0 fun t => by
    rw [zero_add]
    rfl

/-- The class of the closed curve `z ↦ (z, -1)` of the punctured torus is not trivial. -/
theorem circleClass_longitude_ne_one : circleClass longitude ≠ 1 := by
  intro h
  have h1 := fundamentalGroupEquiv_map_fstMap_longitude
  rw [h, map_one (map fstMap _), map_one (Circle.fundamentalGroupEquiv _)] at h1
  exact one_ne_zero (α := ℤ) (congrArg Multiplicative.toAdd h1).symm

/-- The map `w ↦ (exp (re w), exp (im w))` of the closed unit disc to the torus. -/
noncomputable def cuspDiscAux (w : closedBall (0 : ℂ) 1) : Circle × Circle :=
  (Circle.exp (w : ℂ).re, Circle.exp (w : ℂ).im)

/-- The map `w ↦ (exp (re w), exp (im w))` is injective on the closed unit disc. -/
theorem injective_cuspDiscAux : Function.Injective cuspDiscAux := by
  intro w w' h
  have hI : Set.InjOn Circle.exp (Set.Icc (-1 : ℝ) 1) :=
    Circle.exp_injOn_Icc (by linarith [Real.two_le_pi])
  have hre : ∀ v : closedBall (0 : ℂ) 1, (v : ℂ).re ∈ Set.Icc (-1 : ℝ) 1 := fun v =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 v.2))
  have him : ∀ v : closedBall (0 : ℂ) 1, (v : ℂ).im ∈ Set.Icc (-1 : ℝ) 1 := fun v =>
    abs_le.1 ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 v.2))
  exact Subtype.ext (Complex.ext (hI (hre w) (hre w') (congrArg Prod.fst h))
    (hI (him w) (him w') (congrArg Prod.snd h)))

/-- The map `w ↦ (exp (re w), exp (im w))` is continuous on the closed unit disc. -/
theorem continuous_cuspDiscAux : Continuous cuspDiscAux := by
  have h : Continuous fun w : closedBall (0 : ℂ) 1 => (w : ℂ) := continuous_subtype_val
  exact (Circle.exp.continuous.comp (Complex.continuous_re.comp h)).prodMk
    (Circle.exp.continuous.comp (Complex.continuous_im.comp h))

/-- The map `w ↦ (exp (re w), exp (im w))` embeds the closed unit disc in the torus, as a closed
subset. -/
theorem isClosedEmbedding_cuspDiscAux : IsClosedEmbedding cuspDiscAux :=
  continuous_cuspDiscAux.isClosedEmbedding injective_cuspDiscAux

/-- Only the centre of the disc is mapped to the point `(1, 1)` of the torus. -/
theorem cuspDiscAux_eq_one_iff (w : closedBall (0 : ℂ) 1) : cuspDiscAux w = 1 ↔ (w : ℂ) = 0 := by
  have h0 : cuspDiscAux ⟨0, mem_closedBall_self zero_le_one⟩ = 1 := by
    show (Circle.exp (0 : ℂ).re, Circle.exp (0 : ℂ).im) = 1
    rw [Complex.zero_re, Complex.zero_im, Circle.exp_zero]
    rfl
  constructor
  · intro h
    exact congrArg Subtype.val (injective_cuspDiscAux (h.trans h0.symm))
  · intro h
    have hw : w = ⟨0, mem_closedBall_self zero_le_one⟩ := Subtype.ext h
    rw [hw, h0]

/-- The punctured disc round the puncture of the punctured torus:
`w ↦ (exp (re w), exp (im w))` on the closed unit disc without its centre. -/
noncomputable def cuspDisc (w : ↥(closedBall (0 : ℂ) 1 \ {0})) : puncturedTorus :=
  ⟨cuspDiscAux ⟨w, w.2.1⟩, fun h => w.2.2 ((cuspDiscAux_eq_one_iff _).1 h)⟩

/-- The formula for the punctured disc round the puncture. -/
theorem coe_cuspDisc (w : ↥(closedBall (0 : ℂ) 1 \ {0})) :
    (cuspDisc w : Circle × Circle) = (Circle.exp (w : ℂ).re, Circle.exp (w : ℂ).im) :=
  rfl

/-- The punctured disc round the puncture is closed in the punctured torus. -/
theorem isClosedEmbedding_cuspDisc : IsClosedEmbedding cuspDisc := by
  have hcont : Continuous cuspDisc :=
    (continuous_cuspDiscAux.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  refine ⟨IsEmbedding.of_comp hcont continuous_subtype_val
    (isClosedEmbedding_cuspDiscAux.isEmbedding.comp
      (IsEmbedding.inclusion Set.sdiff_subset)), ?_⟩
  have hrange : Set.range cuspDisc =
      ((↑) : puncturedTorus → Circle × Circle) ⁻¹' Set.range cuspDiscAux := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w, w.2.1⟩, rfl⟩
    · rintro ⟨w, hw⟩
      have hw0 : (w : ℂ) ≠ 0 := fun h0 => p.2 (hw ▸ (cuspDiscAux_eq_one_iff w).2 h0)
      exact ⟨⟨w, w.2, hw0⟩, Subtype.ext hw⟩
  rw [hrange]
  exact isClosedEmbedding_cuspDiscAux.isClosed_range.preimage continuous_subtype_val

end Surface.puncturedTorus
