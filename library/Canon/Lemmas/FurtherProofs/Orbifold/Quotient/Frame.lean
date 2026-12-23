/-
Riemannian metrics on quotients of manifolds by finite groups.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Union
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Space

/-!
# Metrics on quotients by finite groups

A Riemannian metric on a manifold which a finite group keeps is a metric on the quotient.  Its frame
at a point is carried from the chosen point of the orbit, and the gauges are carried by the group.

## Main definitions

* `FurtherProofs.Orbifold.IsFiniteQuotient.coverFrame`: the frames on the manifold.
* `FurtherProofs.Orbifold.IsFiniteQuotient.metricFrame`: the frames of the orbifold.
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory
open Set Manifold
open FurtherProofs.InstantonKnot (sum_mul_smul transpose_mul_of_mem transpose_mem
  isLocalFrameOn_push)

noncomputable section

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [Group G]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [MulAction G N]
  {X : Type*} [TopologicalSpace X] {p : N → X} {h : IsFiniteQuotient I G p}

include h in
/-- The chain rule for the group elements. -/
theorem mfderiv_mul_smul (g k : G) (y : N) (v : TangentSpace I y) :
    (mfderiv I I ((g * k) • · : N → N) y v : E) =
      mfderiv I I (g • · : N → N) (k • y) (mfderiv I I (k • · : N → N) y v) := by
  have h1 : ((g * k) • · : N → N) = (g • ·) ∘ (k • ·) := funext fun z => mul_smul g k z
  have h2 (g : G) : MDifferentiable I I (g • · : N → N) :=
    (h.contMDiff_smul g).mdifferentiable (by simp)
  rw [h1]
  exact congrArg (fun L : TangentSpace I y →L[ℝ] E => L v) (mfderiv_comp y (h2 g _) (h2 k y))

variable [IsManifold I ∞ N] {n : ℕ} {T : InstantonKnot.MetricFrame I N n}
  (hT : ∀ g, T.IsIsometry T (h.move g))

/-- The rotation from the frame to the frame which the element `g` carries. -/
def spin (g : G) : N → Matrix (Fin n) (Fin n) ℝ := (hT g).exists_regauge.choose

theorem spin_mem (g : G) (y : N) : spin hT g y ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  (hT g).exists_regauge.choose_spec.choose y

theorem measurable_spin (g : G) (i l : Fin n) : Measurable[borel N] fun y => spin hT g y i l :=
  (hT g).exists_regauge.choose_spec.choose_spec.choose i l

theorem mfderiv_smul_frame (g : G) (i : Fin n) (y : N) :
    mfderiv I I (g • · : N → N) y (T.frame i y) = ∑ l, spin hT g (g • y) i l • T.frame l (g • y) :=
  (hT g).exists_regauge.choose_spec.choose_spec.choose_spec.1.mfderiv_frame i y (mem_univ y)

theorem spin_mul (g k : G) (y : N) :
    spin hT (g * k) (g • y) = spin hT k y * spin hT g (g • y) := by
  obtain ⟨x, rfl⟩ : ∃ x, k • x = y := ⟨k⁻¹ • y, smul_inv_smul k y⟩
  refine T.eq_of_sum_smul_frame_eq (x := g • k • x) fun i => ?_
  have h1 := (mfderiv_smul_frame hT (g * k) i x).symm
  rw [mul_smul] at h1
  rw [sum_mul_smul]
  refine h1.trans ((mfderiv_mul_smul (h := h) g k x _).trans ?_)
  rw [mfderiv_smul_frame hT k i x, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg (_ • ·) (mfderiv_smul_frame hT g l (k • x)))

theorem spin_one (y : N) : spin hT 1 y = 1 := by
  have h1 := spin_mul hT 1 1 y
  rw [one_mul, one_smul] at h1
  have h2 := transpose_mul_of_mem (spin_mem hT 1 y)
  have h3 := congrArg ((spin hT 1 y)ᵀ * ·) h1
  simpa only [← Matrix.mul_assoc, h2, one_mul] using h3.symm

theorem spin_inv (g : G) (y : N) : spin hT g⁻¹ (g⁻¹ • y) = (spin hT g y)ᵀ := by
  have h1 := spin_mul hT g g⁻¹ (g⁻¹ • y)
  rw [mul_inv_cancel, smul_inv_smul, spin_one] at h1
  have h2 := mul_eq_one_comm.1 (transpose_mul_of_mem (spin_mem hT g y))
  have h3 := congrArg (· * (spin hT g y)ᵀ) h1
  simpa only [Matrix.mul_assoc, h2, one_mul, mul_one] using h3.symm

/-- A gauge which a group element carries, in the turned frame. -/
private theorem sum_turn_smul (k : T.Index) (g b : G) (i : Fin n) (x : N) :
    ∑ j, (T.turn k (g⁻¹ • g • x) * spin hT g (g • x) * (spin hT b (g • x))ᵀ) i j •
      ∑ l, spin hT b (g • x) j l • T.frame l (g • x) =
        mfderiv I I (g • · : N → N) x (T.gauge k i x) := by
  rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (spin_mem hT b _), mul_one,
    inv_smul_smul, sum_mul_smul, InstantonKnot.MetricFrame.gauge, map_sum]
  exact Finset.sum_congr rfl fun l _ => ((map_smul _ _ _).trans
    (congrArg (_ • ·) (mfderiv_smul_frame hT g l x))).symm

variable [Finite G] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

omit [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
/-- The group element from the chosen point at matched points. -/
theorem base_smul {g : G} {y : N}
    (hy : (∀ k : G, k • y = y → k = 1) ∨ y = h.lift (p y) ∧ h.base (g • y) = g) :
    h.base (g • y) = g * h.base y := by
  obtain hy | ⟨hy, hg⟩ := hy
  · have h1 := hy (g⁻¹ * h.base (g • y) * (h.base y)⁻¹) (by
      have h2 : (h.base y)⁻¹ • y = h.lift (p (g • y)) := by
        rw [← h.eq_iff.2 ⟨g, rfl⟩, inv_smul_eq_iff, h.base_smul_lift]
      rw [mul_smul, h2, mul_smul, h.base_smul_lift, inv_smul_smul])
    rwa [mul_inv_eq_one, inv_mul_eq_iff_eq_mul] at h1
  · rw [hg, hy, h.base_lift, mul_one]

omit [IsManifold I ∞ N] in
theorem measurable_comp_base {β : Type*} [MeasurableSpace β] {f : G → N → β}
    (hf : ∀ g, Measurable (f g)) : Measurable fun y => f (h.base y) y := by
  let _ : MeasurableSpace G := ⊤
  exact (measurable_from_prod_countable_right (f := fun q : G × N => f q.1 q.2) hf).comp
    ((measurable_to_countable' fun g => h.measurableSet_base g).prodMk measurable_id)

/-- The frames of an invariant metric which are carried from the chosen points of the orbits, with
the gauges which the group carries. -/
def coverFrame : InstantonKnot.MetricFrame I N n where
  frame i y := ∑ l, spin hT (h.base y) y i l • T.frame l y
  Index := T.Index × G
  countable_index := have := T.countable_index; inferInstance
  source k := (k.2⁻¹ • · : N → N) ⁻¹' T.source k.1
  isOpen_source k := (T.isOpen_source k.1).preimage (h.contMDiff_smul _).continuous
  exists_mem_source y := ⟨(T.index y, 1), by
    rw [mem_preimage, inv_one, one_smul]
    exact T.mem_source_index y⟩
  turn k y := T.turn k.1 (k.2⁻¹ • y) * spin hT k.2 y * (spin hT (h.base y) y)ᵀ
  turn_mem k y := mul_mem (mul_mem (T.turn_mem _ _) (spin_mem hT _ _))
    (transpose_mem (spin_mem hT _ _))
  measurable_turn k i j := by
    rw [← BorelSpace.measurable_eq (α := N)]
    have h1 (g : G) (i j : Fin n) : Measurable fun y => spin hT g y i j := by
      rw [BorelSpace.measurable_eq (α := N)]
      exact measurable_spin hT g i j
    have h2 (i j : Fin n) : Measurable fun y => T.turn k.1 (k.2⁻¹ • y) i j := by
      have h3 := T.measurable_turn k.1 i j
      rw [← BorelSpace.measurable_eq (α := N)] at h3
      exact h3.comp (h.contMDiff_smul k.2⁻¹).continuous.measurable
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.measurable_fun_sum _ fun l _ => (Finset.measurable_fun_sum _ fun m _ =>
      (h2 i m).mul (h1 k.2 m l)).mul (h.measurable_comp_base fun g => h1 g j l)
  isLocalFrameOn k := (isLocalFrameOn_push (J := I) (T.isLocalFrameOn k.1) (j := h.move k.2)
    (h.contMDiff_smul k.2).contMDiffOn (h.contMDiff_smul k.2⁻¹).contMDiffOn
    (e' := fun i y => ∑ j, (T.turn k.1 (k.2⁻¹ • y) * spin hT k.2 y * (spin hT (h.base y) y)ᵀ) i j •
      ∑ l, spin hT (h.base y) y j l • T.frame l y)
    fun i x _ _ => (sum_turn_smul hT k.1 k.2 _ i x).symm).mono fun y hy => ⟨mem_univ y, hy⟩

/-- The carried frames belong to the same orientation. -/
theorem isOriented_coverFrame {o : Manifold.Orientation I N} (ho : T.IsOriented o) :
    (coverFrame hT).IsOriented o := by
  obtain ⟨rfl, h1⟩ := ho
  have h2 (y : N) : 0 < (spin hT (h.base y) y).det := by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (spin_mem hT _ y)).2]
    exact one_pos
  exact ⟨rfl, fun y => InstantonKnot.frameSign_sum_smul (h1 y) (h2 y)⟩

variable {hT}

/-- The inverse of a group element carries the frame to a turned one. -/
theorem mfderiv_inv_smul_frame (g : G) (i : Fin n) (y : N) :
    mfderiv I I (g⁻¹ • · : N → N) y ((coverFrame hT).frame i y) =
      ∑ j, (spin hT (h.base y) y * (spin hT g y)ᵀ) i j • T.frame j (g⁻¹ • y) := by
  rw [sum_mul_smul, ← spin_inv, coverFrame, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg (_ • ·) (mfderiv_smul_frame hT g⁻¹ l y))

theorem gauge_coverFrame (k : T.Index) (g : G) (i : Fin n) (x : N) :
    (coverFrame hT).gauge (k, g) i (g • x) = mfderiv I I (g • · : N → N) x (T.gauge k i x) :=
  sum_turn_smul hT k g _ i x

/-- The gauge to which a group element carries a gauge. -/
def carry (m : G) (k : (coverFrame hT).Index) : (coverFrame hT).Index := (k.1, m * k.2)

variable {m : G} {k : (coverFrame hT).Index} {y : N}

theorem move_mem_source (_ : y ∈ (h.move m).source) (hy : y ∈ (coverFrame hT).source k) :
    h.move m y ∈ (coverFrame hT).source (carry m k) := by
  show (m * k.2)⁻¹ • m • y ∈ T.source k.1
  rw [mul_inv_rev, mul_smul, inv_smul_smul]
  exact hy

/-- A group element carries gauges to gauges. -/
theorem mfderiv_move_gauge (i : Fin n) (_ : y ∈ (h.move m).source)
    (_ : y ∈ (coverFrame hT).source k) : mfderiv I I (h.move m) y ((coverFrame hT).gauge k i y) =
      (coverFrame hT).gauge (carry m k) i (h.move m y) := by
  obtain ⟨x, rfl⟩ : ∃ x, k.2 • x = y := ⟨k.2⁻¹ • y, smul_inv_smul k.2 y⟩
  have h1 := gauge_coverFrame (hT := hT) k.1 (m * k.2) i x
  rw [mul_smul] at h1
  exact (congrArg (mfderiv I I (m • · : N → N) (k.2 • x)) (gauge_coverFrame k.1 k.2 i x)).trans
    ((mfderiv_mul_smul (h := h) m k.2 x _).symm.trans h1.symm)

/-- At matched points the gauges differ from the frame by the same rotation. -/
theorem turn_coverFrame
    (hy : (∀ k : G, k • y = y → k = 1) ∨ y = h.lift (p y) ∧ h.base (m • y) = m) :
    (coverFrame hT).turn (carry m k) (h.move m y) = (coverFrame hT).turn k y := by
  show T.turn k.1 ((m * k.2)⁻¹ • m • y) * spin hT (m * k.2) (m • y) *
    (spin hT (h.base (m • y)) (m • y))ᵀ =
      T.turn k.1 (k.2⁻¹ • y) * spin hT k.2 y * (spin hT (h.base y) y)ᵀ
  have h1 := mul_eq_one_comm.1 (transpose_mul_of_mem (spin_mem hT m (m • y)))
  rw [h.base_smul hy, spin_mul, spin_mul, mul_inv_rev, mul_smul, inv_smul_smul,
    Matrix.transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (spin hT m _),
    h1, mul_one]

variable (hT)

/-- **An invariant metric is a metric on the quotient.** -/
def metricFrame : letI := h.orbifoldSpace; MetricFrame I X n :=
  letI := h.orbifoldSpace
  { cover := (coverFrame hT : InstantonKnot.MetricFrame I N n)
    carry := carry (hT := hT)
    mem_source_carry := move_mem_source (hT := hT)
    mfderiv_gauge := mfderiv_move_gauge (hT := hT)
    turn_carry := fun hm _ => turn_coverFrame (hT := hT) hm.2 }

end FurtherProofs.Orbifold.IsFiniteQuotient
