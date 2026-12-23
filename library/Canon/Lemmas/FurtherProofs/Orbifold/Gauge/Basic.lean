/-
Riemannian orbifolds and vector bundles with metric connections over them.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Sections over orbifolds as functions

A metric and a bundle over an orbifold are given on the manifold over it, in frames which the moves
match.  So a section is a function on the orbifold itself: its value at a point is read in the frame
at the chosen point over it.  Smoothness and derivatives are those on the manifold.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame I X n`: the frames of the orbifold.
* `FurtherProofs.Orbifold.MetricFrame.frameDeriv`: derivatives of functions along the frame.
* `FurtherProofs.Orbifold.MetricBundle T V`: a vector bundle with a metric connection.
* `FurtherProofs.Orbifold.MetricBundle.IsSmooth`: the smooth sections.
* `FurtherProofs.Orbifold.MetricBundle.deriv`: the covariant derivative along the frame.
* `FurtherProofs.Orbifold.QuaternionBundle T`: a bundle of quaternion algebras.
* `FurtherProofs.Orbifold.QuaternionBundle.onCover`: the bundle on the manifold over it.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsSmooth.deriv_comp_proj`: the derivative of a smooth
  section is a function on the orbifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- An oriented Riemannian orbifold of dimension `n`: frames on the manifold over it, with gauges
which the moves carry to gauges. -/
structure MetricFrame (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [OrbifoldSpace I X] (n : ℕ) where
  /-- The frames of the manifold over the orbifold. -/
  cover : InstantonKnot.MetricFrame I (Cover I X) n
  /-- The gauge to which a move carries a gauge. -/
  carry : Move I X → cover.Index → cover.Index
  mem_source_carry {m : Move I X} {k : cover.Index} {y : Cover I X} : y ∈ (move m).source →
    y ∈ cover.source k → move m y ∈ cover.source (carry m k)
  mfderiv_gauge {m : Move I X} {k : cover.Index} {y : Cover I X} (i : Fin n) :
    y ∈ (move m).source → y ∈ cover.source k →
      mfderiv I I (move m) y (cover.gauge k i y) = cover.gauge (carry m k) i (move m y)
  turn_carry {m : Move I X} {k : cover.Index} {y : Cover I X} : IsMatched m y →
    y ∈ cover.source k → cover.turn (carry m k) (move m y) = cover.turn k y

variable {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ}

/-- At matched points a move carries the frame to the frame. -/
theorem MetricFrame.mfderiv_frame (T : MetricFrame I X n) {m : Move I X} {y : Cover I X} (i : Fin n)
    (h : IsMatched m y) :
    mfderiv I I (move m) y (T.cover.frame i y) = T.cover.frame i (move m y) := by
  have hk := T.cover.mem_source_index y
  rw [T.cover.frame_eq_sum_gauge (T.cover.index y) i y,
    T.cover.frame_eq_sum_gauge (T.carry m (T.cover.index y)) i (move m y), map_sum,
    T.turn_carry h hk]
  exact Finset.sum_congr rfl fun a _ => (map_smul _ _ _).trans
    (congrArg (fun v : TangentSpace I (move m y) => T.cover.turn (T.cover.index y) y a i • v)
      (T.mfderiv_gauge a h.1 hk))

/-- The derivative of a function along the `i`-th vector of the frame. -/
def MetricFrame.frameDeriv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : MetricFrame I X n) (i : Fin n) (f : X → V) (x : X) : V :=
  Manifold.frameDeriv T.cover.frame i (f ∘ proj) (lift x)

/-- A vector bundle with a metric connection over a Riemannian orbifold. -/
structure MetricBundle (T : MetricFrame I X n) (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] where
  /-- The bundle over the manifold. -/
  cover : InstantonKnot.MetricBundle T.cover V
  turn_carry {m : Move I X} {k : T.cover.Index} {y : Cover I X} : IsMatched m y →
    y ∈ T.cover.source k → cover.turn (T.carry m k) (move m y) = cover.turn k y
  form_carry {m : Move I X} {k : T.cover.Index} {y : Cover I X} (i : Fin n) : IsMatched m y →
    y ∈ T.cover.source k → cover.form (T.carry m k) i (move m y) = cover.form k i y

namespace MetricBundle

variable {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (F : MetricBundle T V)

/-- The function `f` is a smooth section. -/
def IsSmooth (f : X → V) : Prop := F.cover.IsSmooth (f ∘ proj)

/-- The covariant derivative of a section along the `i`-th vector of the frame. -/
def deriv (i : Fin n) (f : X → V) (x : X) : V := F.cover.deriv i (f ∘ proj) (lift x)

variable {F} {f : X → V} {m : Move I X} {y : Cover I X}

/-- In gauges which correspond a section takes the same values. -/
theorem read_carry {k : T.cover.Index} (h : IsMatched m y) (hk : y ∈ T.cover.source k)
    (f : X → V) :
    F.cover.read (T.carry m k) (f ∘ proj) (move m y) = F.cover.read k (f ∘ proj) y := by
  simp only [InstantonKnot.MetricBundle.read, F.turn_carry h hk, Function.comp_apply,
    proj_move m h.1]

variable [I.Boundaryless]

/-- The readings of a smooth section in gauges which correspond agree. -/
theorem IsSmooth.eqOn_read_carry (hf : F.IsSmooth f) (m : Move I X) (k : T.cover.Index) :
    EqOn (F.cover.read (T.carry m k) (f ∘ proj) ∘ move m) (F.cover.read k (f ∘ proj))
      ((move m).source ∩ T.cover.source k) := by
  have hU := (move m).open_source.inter (T.cover.isOpen_source k)
  refine EqOn.of_subset_closure (s := (move m).source ∩ T.cover.source k ∩ regular)
    (fun z hz => read_carry ⟨hz.1.1, .inl hz.2⟩ hz.1.2 f) ?_
    ((hf k).continuousOn.mono inter_subset_right) inter_subset_left
    (dense_regular.open_subset_closure_inter hU)
  exact (hf (T.carry m k)).continuousOn.comp ((move m).continuousOn.mono inter_subset_left)
    fun z hz => T.mem_source_carry hz.1 hz.2

variable [FiniteDimensional ℝ V]

/-- The derivatives of a smooth section at matched points agree. -/
theorem IsSmooth.deriv_move (hf : F.IsSmooth f) (h : IsMatched m y) (i : Fin n) :
    F.cover.deriv i (f ∘ proj) (move m y) = F.cover.deriv i (f ∘ proj) y := by
  set k := T.cover.index y
  have hk := T.cover.mem_source_index y
  have hk' := T.mem_source_carry h.1 hk
  have h1 : F.cover.read (T.carry m k) (f ∘ proj) ∘ move m =ᶠ[𝓝 y] F.cover.read k (f ∘ proj) := by
    filter_upwards [((move m).open_source.inter (T.cover.isOpen_source k)).mem_nhds ⟨h.1, hk⟩]
      with z hz using hf.eqOn_read_carry m k hz
  have h2 : frameDeriv T.cover.frame i (F.cover.read (T.carry m k) (f ∘ proj)) (move m y) =
      frameDeriv T.cover.frame i (F.cover.read k (f ∘ proj)) y := by
    rw [frameDeriv, frameDeriv, ← h1.mfderiv_eq, mfderiv_comp y
      ((hf.contMDiffAt hk').mdifferentiableAt (by simp)) (((contMDiffOn_move m).contMDiffAt
        ((move m).open_source.mem_nhds h.1)).mdifferentiableAt (by simp)), ← T.mfderiv_frame i h]
    rfl
  refine (F.cover.turn k y).injective ?_
  rw [← F.turn_carry h hk, InstantonKnot.MetricBundle.turn_deriv hk' (hf.isDiffAt _),
    F.turn_carry h hk, InstantonKnot.MetricBundle.turn_deriv hk (hf.isDiffAt _), h2,
    F.form_carry i h hk, read_carry h hk]

/-- **The derivative of a smooth section is a function on the orbifold.** -/
theorem IsSmooth.deriv_comp_proj (hf : F.IsSmooth f) (i : Fin n) :
    F.deriv i f ∘ proj = F.cover.deriv i (f ∘ proj) := by
  funext y
  have h := hf.deriv_move (isMatched_base y) i
  rw [move_base] at h
  exact h.symm

end MetricBundle

/-- A bundle of quaternion algebras with a connection over a Riemannian orbifold. -/
structure QuaternionBundle (T : MetricFrame I X n) extends MetricBundle T ℍ[ℝ] where
  turn_mul (k : T.cover.Index) (y : Cover I X) (p q : ℍ[ℝ]) :
    cover.turn k y (p * q) = cover.turn k y p * cover.turn k y q
  form_mul (k : T.cover.Index) (i : Fin n) (y : Cover I X) (p q : ℍ[ℝ]) :
    cover.form k i y (p * q) = cover.form k i y p * q + p * cover.form k i y q

/-- The bundle of quaternion algebras over the manifold. -/
def QuaternionBundle.onCover {T : MetricFrame I X n} (Q : QuaternionBundle T) :
    InstantonKnot.QuaternionBundle T.cover where
  toMetricBundle := Q.cover
  turn_mul := Q.turn_mul
  form_mul := Q.form_mul

end FurtherProofs.Orbifold
