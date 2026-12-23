/-
Other Riemannian metrics on an orbifold with frames, with the same gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Stretch
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# Change of the metric of an orbifold

Let `G` be a smooth field of matrices of positive determinant along an orbifold with frames.  The
combinations of the frames with the rows of `G` are orthonormal for another Riemannian metric.
It has the same gauges, and over it a bundle has the same sections, so in a family of metrics all
functions stay what they are.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.Stretch`: the fields of matrices.
* `FurtherProofs.Orbifold.MetricFrame.stretch`: the orbifold with the new frames.
* `FurtherProofs.Orbifold.MetricBundle.stretch`: a bundle over it.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isSmooth_stretch`: the smooth sections are the same.
* `FurtherProofs.Orbifold.MetricBundle.deriv_stretch`: the covariant derivative along the new
  frames.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

namespace MetricFrame

/-- A field of matrices of positive determinant along an orbifold with frames which is smooth in
the gauges. -/
structure Stretch (T : MetricFrame I X n) where
  /-- The matrices, in the frames of the orbifold. -/
  toFun : X → Matrix (Fin n) (Fin n) ℝ
  det_pos (x : X) : 0 < (toFun x).det
  contMDiffOn (k : T.cover.Index) (i j : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
    (fun y => (T.cover.turn k y * toFun (proj y) * (T.cover.turn k y)ᵀ) i j) (T.cover.source k)

variable {T : MetricFrame I X n}

/-- The field of matrices along the manifold over the orbifold. -/
@[simps]
def Stretch.cover (G : T.Stretch) : T.cover.Stretch where
  toFun := G.toFun ∘ proj
  det_pos y := G.det_pos (proj y)
  contMDiffOn := G.contMDiffOn

variable (G : T.Stretch)

/-- The fields of the gauges for the new metric. -/
private theorem Stretch.gauge_stretch (k : T.cover.Index) (i : Fin n) (y : Cover I X) :
    (T.cover.stretch G.cover).gauge k i y =
      ∑ j, (T.cover.turn k y * G.toFun (proj y) * (T.cover.turn k y)ᵀ) i j •
        T.cover.gauge k j y := by
  refine Eq.trans ?_ (InstantonKnot.sum_mul_smul
    (T.cover.turn k y * G.toFun (proj y) * (T.cover.turn k y)ᵀ) (T.cover.turn k y)
    (fun j => T.cover.frame j y) i)
  rw [Matrix.mul_assoc, InstantonKnot.transpose_mul_of_mem (T.cover.turn_mem k y), mul_one,
    InstantonKnot.sum_mul_smul]
  rfl

variable [I.Boundaryless]

/-- In gauges which correspond the matrices are the same. -/
theorem Stretch.turn_carry {m : Move I X} {k : T.cover.Index} {y : Cover I X}
    (h : y ∈ (move m).source) (hk : y ∈ T.cover.source k) :
    T.cover.turn (T.carry m k) (move m y) * G.toFun (proj (move m y)) *
        (T.cover.turn (T.carry m k) (move m y))ᵀ =
      T.cover.turn k y * G.toFun (proj y) * (T.cover.turn k y)ᵀ := by
  ext i j
  have hU := (move m).open_source.inter (T.cover.isOpen_source k)
  refine EqOn.of_subset_closure (s := (move m).source ∩ T.cover.source k ∩ regular)
    (t := (move m).source ∩ T.cover.source k)
    (f := (fun y => (T.cover.turn (T.carry m k) y * G.toFun (proj y) *
      (T.cover.turn (T.carry m k) y)ᵀ) i j) ∘ move m) (fun z hz => ?_)
    ((G.contMDiffOn (T.carry m k) i j).continuousOn.comp
      ((move m).continuousOn.mono inter_subset_left) fun z hz => T.mem_source_carry hz.1 hz.2)
    ((G.contMDiffOn k i j).continuousOn.mono inter_subset_right) inter_subset_left
    (dense_regular.open_subset_closure_inter hU) ⟨h, hk⟩
  simp only [Function.comp_apply, T.turn_carry ⟨hz.1.1, .inl hz.2⟩ hz.1.2, proj_move m hz.1.1]

variable (T) in
/-- The orbifold with the metric for which the combinations of the frames with the rows of the
matrices are orthonormal. -/
def stretch : MetricFrame I X n where
  cover := T.cover.stretch G.cover
  carry := T.carry
  mem_source_carry := T.mem_source_carry
  mfderiv_gauge {m k y} i h hk := by
    refine (congrArg (mfderiv I I (move m) y) (G.gauge_stretch k i y)).trans ?_
    refine Eq.trans ?_ (G.gauge_stretch (T.carry m k) i (move m y)).symm
    rw [map_sum, G.turn_carry h hk]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans
      (congrArg (fun v : TangentSpace I (move m y) => (T.cover.turn k y * G.toFun (proj y) *
        (T.cover.turn k y)ᵀ) i j • v) (T.mfderiv_gauge j h hk))
  turn_carry := T.turn_carry

end MetricFrame

variable [I.Boundaryless] {T : MetricFrame I X n} (G : T.Stretch) {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Derivatives of functions along the new frames. -/
theorem frameDeriv_stretch (i : Fin n) (f : X → V) (x : X) :
    (T.stretch G).frameDeriv i f x = ∑ j, G.toFun x i j • T.frameDeriv j f x := by
  have h := InstantonKnot.frameDeriv_stretch G.cover i (f ∘ proj) (lift x)
  rwa [G.cover_toFun, Function.comp_apply, proj_lift] at h

namespace MetricBundle

/-- A bundle over an orbifold with another metric. -/
def stretch (F : MetricBundle T V) : MetricBundle (T.stretch G) V where
  cover := F.cover.stretch G.cover
  turn_carry := F.turn_carry
  form_carry {m k y} i h hk := by
    show ∑ j, G.toFun (proj (move m y)) i j • F.cover.form (T.carry m k) j (move m y) =
      ∑ j, G.toFun (proj y) i j • F.cover.form k j y
    simp only [proj_move m h.1, F.form_carry _ h hk]

variable (F : MetricBundle T V)

/-- The smooth sections are the same. -/
theorem isSmooth_stretch {f : X → V} : (F.stretch G).IsSmooth f ↔ F.IsSmooth f := Iff.rfl

/-- The covariant derivative along the new frames. -/
theorem deriv_stretch (i : Fin n) (f : X → V) (x : X) :
    (F.stretch G).deriv i f x = ∑ j, G.toFun x i j • F.deriv j f x := by
  have h := F.cover.deriv_stretch G.cover i (f ∘ proj) (lift x)
  rwa [G.cover_toFun, Function.comp_apply, proj_lift] at h

end MetricBundle

/-- A bundle of quaternion algebras over an orbifold with another metric. -/
def QuaternionBundle.stretch (F : QuaternionBundle T) : QuaternionBundle (T.stretch G) where
  toMetricBundle := F.toMetricBundle.stretch G
  turn_mul := F.turn_mul
  form_mul := (F.onCover.stretch G.cover).form_mul

end FurtherProofs.Orbifold
