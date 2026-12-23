/-
Cylinders over a Riemannian manifold whose time runs backwards.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union

/-!
# Mirrored cylinders

If the time runs backwards, then a cylinder over a 3-manifold is a cylinder over the manifold with
the opposite frames.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.neg`: the opposite frames.
* `FurtherProofs.InstantonKnot.MetricBundle.neg`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.neg`: a bundle over them.
* `FurtherProofs.InstantonKnot.mirrorTurn`: the rotations between the frames of the cylinders.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isIdentification_mirror`: the cylinders.
* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.regauge_stretch`: frames which are
  turned, and a metric which is turned.
-/

open scoped Manifold ContDiff MeasureTheory
open Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]

section Neg

variable [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}

/-- The same metric with the opposite frames. -/
def MetricFrame.neg (T : MetricFrame I N n) : MetricFrame I N n where
  frame i x := -T.frame i x
  Index := T.Index
  countable_index := T.countable_index
  source := T.source
  isOpen_source := T.isOpen_source
  exists_mem_source := T.exists_mem_source
  turn := T.turn
  turn_mem := T.turn_mem
  measurable_turn := T.measurable_turn
  isLocalFrameOn k := (isLocalFrameOn_sum_smul (T.isLocalFrameOn k) (A := fun _ => -1)
    (fun _ _ => contMDiffOn_const) fun _ _ => by simp [Matrix.det_neg]).congr fun i x _ => by
      simp [Matrix.one_apply]

variable {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The same bundle over the manifold with the opposite frames. -/
def MetricBundle.neg (F : MetricBundle T V) : MetricBundle T.neg V where
  turn := F.turn
  measurable_turn := F.measurable_turn
  contMDiffOn_turn := F.contMDiffOn_turn
  form k i x := -F.form k i x
  contMDiffOn_form k i p := (F.contMDiffOn_form k i p).neg.congr fun x _ => by
    simp [MetricFrame.neg]
  inner_form k i x p q := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right, ← neg_add]
    exact neg_eq_zero.2 (F.inner_form k i x p q)
  turn_form k l i x p hk hl := by
    rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, map_neg, F.turn_form k l i x p hk hl,
      neg_add]
    exact congrArg (· + _) (map_neg (mfderiv I 𝓘(ℝ, V) _ x) _).symm

/-- The same bundle of quaternion algebras over the manifold with the opposite frames. -/
def QuaternionBundle.neg (F : QuaternionBundle T) : QuaternionBundle T.neg where
  toMetricBundle := F.toMetricBundle.neg
  turn_mul := F.turn_mul
  form_mul k i x p q := by
    refine (congrArg Neg.neg (F.form_mul k i x p q)).trans ?_
    rw [neg_add, ← neg_mul, ← mul_neg]
    rfl

end Neg

section Mirror

variable (S : N → Matrix (Fin 3) (Fin 3) ℝ)

/-- The rotations of a cylinder which reverse the time and are opposite to `S` on the slices. -/
def mirrorTurn (p : ℝ × N) : Matrix (Fin 4) (Fin 4) ℝ := -cylinderTurn (S p.2)

variable {S} (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  (hm : ∀ i j, Measurable[borel N] fun x => S x i j)

include hS in
omit [TopologicalSpace N] in
theorem mirrorTurn_mem (p : ℝ × N) : mirrorTurn S p ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  obtain ⟨h1, h2⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 (cylinderTurn_mem (hS p.2))
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · rw [mirrorTurn, Matrix.transpose_neg, neg_mul_neg]
    exact (Matrix.mem_orthogonalGroup_iff _ _).1 h1
  · rw [mirrorTurn, Matrix.det_neg, h2, mul_one]
    exact Even.neg_one_pow (by decide)

include hm in
theorem measurable_mirrorTurn (i j : Fin 4) :
    Measurable[borel (ℝ × N)] fun p => mirrorTurn S p i j := by
  borelize N (ℝ × N)
  refine Measurable.neg ?_
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · exact measurable_const
  · exact measurable_const
  · exact measurable_const
  · exact (hm i j).comp continuous_snd.measurable

omit [TopologicalSpace N] in
private theorem sum_mirrorTurn {X : Type*} [AddCommGroup X] [Module ℝ X] (p : ℝ × N)
    (v : Fin 4 → X) (i : Fin 4) : ∑ l, mirrorTurn S p i l • v l =
      (Fin.cons (-v 0) fun i => ∑ l, S p.2 i l • -v l.succ : Fin 4 → X) i := by
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.sum_univ_succ, mirrorTurn]

variable [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Cylinders whose time runs backwards** are cylinders over the opposite frames. -/
theorem MetricBundle.isIdentification_mirror (F : MetricBundle T V) (a : ℝ) :
    (F.neg.regauge hS hm (fun _ => .refl ℝ V) F.measurable_turn).cylinder.IsIdentification
      (F.cylinder.regauge (mirrorTurn_mem hS) (measurable_mirrorTurn hm) (fun _ => .refl ℝ V)
        F.cylinder.measurable_turn)
      ((Homeomorph.subLeft a).prodCongr (.refl N)).toOpenPartialHomeomorph := by
  refine isIdentification_of_gauge ⟨?_, ?_, fun i p _ => ?_⟩ id (fun _ _ _ hk => hk)
    (fun _ _ _ => rfl) fun k i p _ => ?_
  · exact ((contMDiff_const.sub contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
  · exact ((contMDiff_fst.neg.add contMDiff_const).prodMk contMDiff_snd).contMDiffOn
  · have h1 := (((hasMFDerivAt_const a p).sub (hasMFDerivAt_fst p)).prodMk
      (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) p)).mfderiv
    refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E =>
      L (cylinderFrame (T.neg.regauge S hS hm).frame i p)) h1).trans ?_
    refine Eq.trans ?_ (sum_mirrorTurn p
      (fun l => (cylinderFrame T.frame l (a - p.1, p.2) : ℝ × E)) i).symm
    refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
    · show (0 : ℝ) - 1 = -1
      exact zero_sub 1
    · show (0 : E) = -0
      exact neg_zero.symm
    · show (0 : ℝ) - 0 = (∑ l, S p.2 i l • -((0 : ℝ), (T.frame l p.2 : E))).1
      simp [Prod.fst_sum]
    · show (∑ l, S p.2 i l • -(T.frame l p.2 : E)) =
        (∑ l, S p.2 i l • -((0 : ℝ), (T.frame l p.2 : E))).2
      simp [Prod.snd_sum]
  · refine (sum_mirrorTurn p (fun l => F.cylinder.form k l (a - p.1, p.2)) i).trans ?_
    exact Fin.cases neg_zero (fun _ => rfl) i

end Mirror

section Stretch

variable [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M] {T' : MetricFrame I' M n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
  {j : OpenPartialHomeomorph N M} {G : T'.Stretch} {S : N → Matrix (Fin n) (Fin n) ℝ}
  (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  (hm : ∀ i j, Measurable[borel N] fun x => S x i j)

/-- Bundles are identified after the frames of one are turned and the metric of the other one is
turned in the same way. -/
theorem MetricBundle.IsIdentification.regauge_stretch (h : F.IsIdentification F' j)
    (hG : ∀ x ∈ j.source, G.toFun (j x) = S x) :
    (F.regauge hS hm (fun _ => .refl ℝ V) F.measurable_turn).IsIdentification
      (F'.stretch G) j where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame i x hx := by
    show mfderiv I I' j x (∑ l, S x i l • T.frame l x) =
      ∑ l, G.toFun (j x) i l • T'.frame l (j x)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [map_smul, h.mfderiv_frame l x hx, hG x hx]
  contMDiffAt_transition := h.contMDiffAt_transition
  transition_form {k l x} i p hx hk hl := by
    change F.transition F' j k l x ((∑ m, S x i m • F.form l m x) p) =
      frameDeriv (T.regauge S hS hm).frame i (F.transition F' j k l) x p +
        (∑ m, G.toFun (j x) i m • F'.form k m (j x)) (F.transition F' j k l x p)
    have h1 : frameDeriv (T.regauge S hS hm).frame i (F.transition F' j k l) x =
        ∑ m, S x i m • frameDeriv T.frame m (F.transition F' j k l) x :=
      (map_sum (mfderiv I 𝓘(ℝ, V →L[ℝ] V) (F.transition F' j k l) x)
        (fun m => S x i m • T.frame m x) Finset.univ).trans
          (Finset.sum_congr rfl fun _ _ => map_smul _ _ _)
    simp only [h1, hG x hx, LinearMap.sum_apply, LinearMap.smul_apply, sum_apply, smul_apply,
      map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add, h.transition_form _ p hx hk hl]

end Stretch

end FurtherProofs.InstantonKnot
