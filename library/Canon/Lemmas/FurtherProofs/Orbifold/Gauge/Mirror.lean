/-
Cylinders over an orbifold in the other direction of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Mirror
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Regauge
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Plane

/-!
# Mirrored slices

A part of a four-orbifold with a bundle looks like a cylinder.  If the time runs backwards, then it
is a cylinder over the slice with the opposite frames, for a metric which is turned by half a turn
in the plane of the time and of one direction in the slice.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.neg`: the opposite frames.
* `FurtherProofs.Orbifold.MetricBundle.neg`, `FurtherProofs.Orbifold.QuaternionBundle.neg`: a
  bundle over them.
* `FurtherProofs.Orbifold.timeMirror`: the time runs backwards.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_mirror`: **the mirrored slice.**
-/

open scoped Quaternion MeasureTheory
open Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace J X]

section Neg

variable {n : ℕ}

/-- The same metric with the opposite frames. -/
def MetricFrame.neg (T : MetricFrame J X n) : MetricFrame J X n where
  cover := T.cover.neg
  carry := T.carry
  mem_source_carry := T.mem_source_carry
  mfderiv_gauge {m k y} i h hk := by
    have h1 (k : T.cover.Index) (y : Cover J X) : T.cover.neg.gauge k i y = -T.cover.gauge k i y :=
      (Finset.sum_congr rfl fun j _ => smul_neg _ _).trans (Finset.sum_neg_distrib _)
    refine (congrArg (mfderiv J J (move m) y) (h1 k y)).trans ((map_neg _ _).trans ?_)
    exact (congrArg Neg.neg (T.mfderiv_gauge i h hk)).trans (h1 _ _).symm
  turn_carry := T.turn_carry

variable {T : MetricFrame J X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same bundle over the orbifold with the opposite frames. -/
def MetricBundle.neg (F : MetricBundle T V) : MetricBundle T.neg V where
  cover := F.cover.neg
  turn_carry := F.turn_carry
  form_carry i h hk := congrArg Neg.neg (F.form_carry i h hk)

/-- The same bundle of quaternion algebras over the orbifold with the opposite frames. -/
def QuaternionBundle.neg (F : QuaternionBundle T) : QuaternionBundle T.neg where
  toMetricBundle := F.toMetricBundle.neg
  turn_mul := F.turn_mul
  form_mul := F.onCover.neg.form_mul

end Neg

/-- The time runs backwards from `a` on. -/
def timeMirror (X : Type*) [TopologicalSpace X] (a : ℝ) : ℝ × X ≃ₜ ℝ × X :=
  (Homeomorph.subLeft a).prodCongr (.refl X)

/-- **Cylinders whose time runs backwards** are cylinders over the opposite frames. -/
theorem MetricBundle.isIdentification_timeMirror {T : MetricFrame J X 3} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {S : X → Matrix (Fin 3) (Fin 3) ℝ} (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun x => S x i j) (F : MetricBundle T V) (a : ℝ) :
    (F.neg.regauge hS hm (fun _ => .refl ℝ V) F.cover.measurable_turn).cylinder.IsIdentification
      (F.cylinder.regauge (InstantonKnot.mirrorTurn_mem hS) (InstantonKnot.measurable_mirrorTurn hm)
        (fun _ => .refl ℝ V) F.cylinder.cover.measurable_turn)
      (timeMirror X a).toOpenPartialHomeomorph := fun p _ => by
  have h1 := F.cover.isIdentification_mirror (S := S ∘ proj) (fun y => hS (proj y)) (fun i j => by
    borelize X (Cover J X)
    exact (hm i j).comp continuous_proj.measurable) a
  exact ⟨_, .of_cover ⟨h1.contMDiffOn, h1.contMDiffOn_symm, mem_univ _, rfl, fun _ => mem_univ _,
    fun _ => rfl, fun _ => Iff.rfl⟩ h1⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

/-- Bundles are identified after the frames of one are turned and the metric of the other one is
turned in the same way. -/
theorem MetricBundle.IsIdentification.regauge_stretch {n : ℕ} {T : MetricFrame J X n}
    {T' : MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T V} {F' : MetricBundle T' V} {j : OpenPartialHomeomorph X M} {G : T'.Stretch}
    {S : X → Matrix (Fin n) (Fin n) ℝ} (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel X] fun x => S x i j) (h : F.IsIdentification F' j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = S x) :
    (F.regauge hS hm (fun _ => .refl ℝ V) F.cover.measurable_turn).IsIdentification
      (F'.stretch G) j := fun x hx => by
  obtain ⟨e, he⟩ := h x hx
  have h1 {y : Cover J X} (hy : y ∈ e.source) : G.toFun (proj (e y)) = S (proj y) :=
    (congrArg G.toFun (he.proj_apply hy)).trans (hG _ (he.proj_mem_source hy))
  refine ⟨e, ⟨he.toIsLift, fun i y hy hy' => ?_⟩, he.isIdentification.regauge_stretch _ _
    fun y hy => h1 hy.1, he.exists_transition_index⟩
  show mfderiv J I e y (∑ l, S (proj y) i l • T.cover.frame l y) =
    ∑ l, G.toFun (proj (e y)) i l • T'.cover.frame l (e y)
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_smul, he.mfderiv_frame l hy hy', h1 hy]

section HalfTurn

variable {w : Fin 3 → ℝ}

/-- Half a turn around `w`, or the identity if `w` is zero. -/
private def halfTurn (w : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * (w ⬝ᵥ w)⁻¹) • Matrix.vecMulVec w w + (1 - 2 * ((w ⬝ᵥ w)⁻¹ * (w ⬝ᵥ w))) • 1

private theorem halfTurn_of_ne (hw : w ≠ 0) :
    halfTurn w = (2 * (w ⬝ᵥ w)⁻¹) • Matrix.vecMulVec w w - 1 := by
  rw [halfTurn, inv_mul_cancel₀ (mt dotProduct_self_eq_zero.1 hw)]
  module

private theorem halfTurn_mem (w : Fin 3 → ℝ) :
    halfTurn w ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [halfTurn]
  have h0 : w ⬝ᵥ w ≠ 0 := mt dotProduct_self_eq_zero.1 hw
  rw [halfTurn_of_ne hw]
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · have h1 : Matrix.vecMulVec w w * Matrix.vecMulVec w w = (w ⬝ᵥ w) • Matrix.vecMulVec w w := by
      rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_smul]
    have h2 : 2 * (w ⬝ᵥ w)⁻¹ * (2 * (w ⬝ᵥ w)⁻¹) * (w ⬝ᵥ w) = 2 * (2 * (w ⬝ᵥ w)⁻¹) := by
      field_simp
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
      Matrix.transpose_one, sub_mul, mul_sub, smul_mul_smul_comm, h1, smul_smul, h2, mul_one,
      one_mul]
    module
  · have h1 : (2 * (w ⬝ᵥ w)⁻¹) • Matrix.vecMulVec w w - 1 =
        -(1 + Matrix.replicateCol Unit (-(2 * (w ⬝ᵥ w)⁻¹) • w) * Matrix.replicateRow Unit w) := by
      rw [← Matrix.vecMulVec_eq, Matrix.smul_vecMulVec]
      module
    rw [h1, Matrix.det_neg, Matrix.det_one_add_replicateCol_mul_replicateRow, dotProduct_smul]
    simp [h0]
    norm_num

private theorem neg_cylinderTurn_halfTurn (hw : w ≠ 0) :
    -InstantonKnot.cylinderTurn (halfTurn w) = planeMatrix w (-1) := by
  rw [halfTurn_of_ne hw, planeMatrix_neg_one]
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.vecMulVec_apply, Matrix.one_apply, (Fin.succ_ne_zero _).symm] <;> ring

end HalfTurn

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {S : MetricFrame J X 3}
  {P : QuaternionBundle S}

/-- **The mirrored slice**: a cylinder over `P` is also one in the other direction of the time, over
a bundle with the opposite orientation. -/
theorem QuaternionBundle.exists_mirror {j : OpenPartialHomeomorph (ℝ × X) M}
    (hj : P.cylinder.toMetricBundle.IsIdentification F.toMetricBundle j) {g : X → ℝ}
    (hg : IsSmoothFunction J g) {G : T.Stretch} {O : Set (ℝ × X)} (hO : IsOpen O)
    (hgO : ∀ p ∈ O, ∃ i, S.frameDeriv i g p.2 ≠ 0)
    (hG : ∀ p ∈ O, p ∈ j.source → G.toFun (j p) = planeMatrix (fun i => S.frameDeriv i g p.2) (-1))
    (a : ℝ) : ∃ (S' : MetricFrame J X 3) (P' : QuaternionBundle S'),
      P'.cylinder.toMetricBundle.IsIdentification (F.stretch G).toMetricBundle
        ((timeMirror X a).toOpenPartialHomeomorph.trans (j.restrOpen O hO)) := by
  let R (x : X) := halfTurn fun i => S.frameDeriv i g x
  have hm (i j) : Measurable[borel X] fun x => R x i j := by
    borelize X
    have h1 := (MetricBundle.isSmooth_trivial (T := S).2 hg).stronglyMeasurable_gradient.measurable
    have h2 (i : Fin 3) : Measurable fun x => S.frameDeriv i g x := by
      simp only [← MetricBundle.deriv_trivial]
      exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp h1)
    simp only [R, halfTurn, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, dotProduct]
    fun_prop
  have h1 := P.toMetricBundle.isIdentification_timeMirror (S := R) (fun _ => halfTurn_mem _) hm a
  refine ⟨_, P.neg.regauge (S := R) (fun _ => halfTurn_mem _) hm (fun _ => .refl ℝ ℍ[ℝ])
    P.cover.measurable_turn fun _ _ _ => rfl, h1.trans ((hj.restrOpen hO).regauge_stretch _ _
      fun p hp => (hG p hp.2 hp.1).trans (neg_cylinderTurn_halfTurn fun h => ?_).symm)⟩
  obtain ⟨i, hi⟩ := hgO p hp.2
  exact hi (congrFun h i)

end FurtherProofs.Orbifold
