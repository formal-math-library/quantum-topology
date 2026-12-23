/-
Vector bundles with connections over quotients of manifolds by finite groups.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Extend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Frame

/-!
# Bundles over quotients by finite groups

A finite group acts on a manifold with a metric and on a bundle with a connection over it.  Then the
bundle is one over the quotient: its fibre at a point is that over the chosen point of the orbit.

## Main definitions

* `FurtherProofs.Orbifold.IsFiniteQuotient.IsAction`: actions on bundles.
* `FurtherProofs.Orbifold.IsFiniteQuotient.IsAction.metricBundle`,
  `FurtherProofs.Orbifold.IsFiniteQuotient.quaternionBundle`: the bundle over the quotient.

## Main results

* `FurtherProofs.Orbifold.IsFiniteQuotient.IsAction.isSmooth_metricBundle`,
  `FurtherProofs.Orbifold.IsFiniteQuotient.IsAction.deriv_metricBundle`: the smooth sections and
  their derivatives.
-/

open scoped Manifold ContDiff Topology Matrix MeasureTheory Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (sum_mul_smul transpose_mul_of_mem transpose_mem)

noncomputable section

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [Group G]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction G N]
  {X : Type*} [TopologicalSpace X] {p : N → X} {h : IsFiniteQuotient I G p} {n : ℕ}
  {T : InstantonKnot.MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The isometries `U g y` from the fibre over `y` to that over `g • y` are an action of the group
on the bundle `F`, which keeps the connection. -/
structure IsAction (hT : ∀ g, T.IsIsometry T (h.move g)) (F : InstantonKnot.MetricBundle T V)
    (U : G → N → V ≃ₗᵢ[ℝ] V) : Prop where
  mul_apply (g k : G) (y : N) (v : V) : U (g * k) y v = U g (k • y) (U k y v)
  isCovered (g : G) : F.IsCovered F (h.move g) (U g)
  readMap_form {g : G} {k l : T.Index} {x : N} (i : Fin n) (v : V) : g • x ∈ T.source k →
    x ∈ T.source l → F.readMap F (h.move g) (U g) k l x (F.form l i x v) =
      frameDeriv T.frame i (fun y => F.readMap F (h.move g) (U g) k l y v) x +
        ∑ j, spin hT g (g • x) i j • F.form k j (g • x) (F.readMap F (h.move g) (U g) k l x v)

variable {hT : ∀ g, T.IsIsometry T (h.move g)} {F : InstantonKnot.MetricBundle T V}
  {U : G → N → V ≃ₗᵢ[ℝ] V}

variable [Finite G] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]

namespace IsAction

variable (hU : IsAction hT F U)

/-- The isometry from the fibre over the chosen point of an orbit to a gauge. -/
private def gaugeTurn (_ : IsAction hT F U) (k : T.Index) (g b : G) (y : N) : V ≃ₗᵢ[ℝ] V :=
  (U (g⁻¹ * b) (b⁻¹ • y)).trans (F.turn k (g⁻¹ • y))

omit [Finite G] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N] in
private theorem gaugeTurn_symm (k l : T.Index) (g a b : G) (y : N) (v : V) :
    hU.gaugeTurn k g b y ((hU.gaugeTurn l a b y).symm v) =
      F.readMap F (h.move (g⁻¹ * a)) (U (g⁻¹ * a)) k l (a⁻¹ • y) v := by
  obtain ⟨w, rfl⟩ := (hU.gaugeTurn l a b y).surjective v
  rw [LinearIsometryEquiv.symm_apply_apply]
  show F.turn k (g⁻¹ • y) (U (g⁻¹ * b) (b⁻¹ • y) w) = F.turn k ((g⁻¹ * a) • a⁻¹ • y)
    (U (g⁻¹ * a) (a⁻¹ • y) ((F.turn l (a⁻¹ • y)).symm (F.turn l (a⁻¹ • y)
      (U (a⁻¹ * b) (b⁻¹ • y) w))))
  have h1 := hU.mul_apply (g⁻¹ * a) (a⁻¹ * b) (b⁻¹ • y) w
  rw [mul_smul a⁻¹, smul_inv_smul, mul_assoc, mul_inv_cancel_left] at h1
  rw [mul_smul, smul_inv_smul, LinearIsometryEquiv.symm_apply_apply, h1]

/-- The potentials in the gauges which the group carries. -/
private def gaugeForm (_ : IsAction hT F U) (k : T.Index) (g : G) (i : Fin n) (y : N) : V →ₗ[ℝ] V :=
  ∑ j, (spin hT (h.base y) y * (spin hT g y)ᵀ) i j • F.form k j (g⁻¹ • y)

private theorem sum_turn_smul_gaugeForm (k : T.Index) (g : G) (i : Fin n) (y : N) (v : V) :
    ∑ j, (coverFrame hT).turn (k, g) y i j • hU.gaugeForm k g j y v =
      ∑ j, T.turn k (g⁻¹ • y) i j • F.form k j (g⁻¹ • y) v := by
  have h1 : (coverFrame hT).turn (k, g) y * (spin hT (h.base y) y * (spin hT g y)ᵀ) =
      T.turn k (g⁻¹ • y) := by
    show T.turn k (g⁻¹ • y) * spin hT g y * (spin hT (h.base y) y)ᵀ *
      (spin hT (h.base y) y * (spin hT g y)ᵀ) = _
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (spin hT (h.base y) y),
      transpose_mul_of_mem (spin_mem hT _ y), mul_one, Matrix.mul_assoc,
      mul_eq_one_comm.1 (transpose_mul_of_mem (spin_mem hT g y)), mul_one]
  simp only [gaugeForm, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← sum_mul_smul, h1]

variable [FiniteDimensional ℝ V]

/-- The bundle over the manifold whose fibres are those over the chosen points of the orbits. -/
def coverBundle : InstantonKnot.MetricBundle (coverFrame hT) V where
  turn k y := hU.gaugeTurn k.1 k.2 (h.base y) y
  measurable_turn k v := by
    borelize V
    rw [← BorelSpace.measurable_eq (α := N)]
    refine h.measurable_comp_base (f := fun b y => hU.gaugeTurn k.1 k.2 b y v) fun b => ?_
    obtain ⟨w, hw, h1⟩ := InstantonKnot.MetricBundle.measurable_of_isCovered
      (hU.isCovered (k.2⁻¹ * b)) v
    rw [← BorelSpace.measurable_eq (α := N), ← BorelSpace.measurable_eq (α := V)] at hw
    have h2 (y : N) : hU.gaugeTurn k.1 k.2 b y v = F.turn k.1 (k.2⁻¹ • y) (w (k.2⁻¹ • y)) := by
      rw [h1 _ (mem_univ _)]
      show F.turn k.1 (k.2⁻¹ • y) (U (k.2⁻¹ * b) (b⁻¹ • y) v) =
        F.turn k.1 (k.2⁻¹ • y) (U (k.2⁻¹ * b) ((k.2⁻¹ * b)⁻¹ • k.2⁻¹ • y) v)
      rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul]
    simp only [h2]
    exact (F.stronglyMeasurable_turn k.1 hw.stronglyMeasurable).measurable.comp
      (h.contMDiff_smul k.2⁻¹).continuous.measurable
  contMDiffOn_turn k l v y hy := by
    refine ContMDiffAt.contMDiffWithinAt ?_
    simp only [gaugeTurn_symm]
    refine ContMDiffAt.comp y (g := fun x => F.readMap F (h.move (k.2⁻¹ * l.2)) (U (k.2⁻¹ * l.2))
      k.1 l.1 x v) ((hU.isCovered (k.2⁻¹ * l.2) k.1 l.1 (l.2⁻¹ • y) (mem_univ _) ?_
        hy.2).clm_apply contMDiffAt_const) (h.contMDiff_smul l.2⁻¹).contMDiffAt
    show (k.2⁻¹ * l.2) • l.2⁻¹ • y ∈ T.source k.1
    rw [mul_smul, smul_inv_smul]
    exact hy.1
  form k := hU.gaugeForm k.1 k.2
  contMDiffOn_form k i v :=
    ((F.contMDiffOn_form k.1 i v).comp (h.contMDiff_smul k.2⁻¹).contMDiffOn fun y hy => hy).congr
      fun y _ => hU.sum_turn_smul_gaugeForm k.1 k.2 i y v
  inner_form k i y v w := by
    simp only [gaugeForm, LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add,
      F.inner_form, mul_zero, Finset.sum_const_zero]
  turn_form k l i y v hk hl := by
    simp only [gaugeTurn_symm]
    set R := F.readMap F (h.move (k.2⁻¹ * l.2)) (U (k.2⁻¹ * l.2)) k.1 l.1 with hR
    have hk' : (k.2⁻¹ * l.2) • l.2⁻¹ • y ∈ T.source k.1 := by
      rw [mul_smul, smul_inv_smul]
      exact hk
    have h1 : MDifferentiableAt I 𝓘(ℝ, V) (fun x => R x v) (l.2⁻¹ • y) :=
      ((hU.isCovered (k.2⁻¹ * l.2) k.1 l.1 (l.2⁻¹ • y) (mem_univ _) hk' hl).clm_apply
        contMDiffAt_const).mdifferentiableAt (by simp)
    have h2 : frameDeriv (coverFrame hT).frame i (fun z => R (l.2⁻¹ • z) v) y =
        ∑ j, (spin hT (h.base y) y * (spin hT l.2 y)ᵀ) i j •
          frameDeriv T.frame j (fun x => R x v) (l.2⁻¹ • y) := by
      refine (congrArg (fun L : TangentSpace I y →L[ℝ] V => L ((coverFrame hT).frame i y))
        (mfderiv_comp y h1 ((h.contMDiff_smul l.2⁻¹).mdifferentiable (by simp) y))).trans ?_
      refine (congrArg (mfderiv I 𝓘(ℝ, V) (fun x => R x v) (l.2⁻¹ • y))
        (mfderiv_inv_smul_frame l.2 i y)).trans ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
    have h3 : (k.2⁻¹ * l.2) • l.2⁻¹ • y = k.2⁻¹ • y := by rw [mul_smul, smul_inv_smul]
    have h4 : spin hT (h.base y) y * (spin hT k.2 y)ᵀ = (spin hT (h.base y) y *
        (spin hT l.2 y)ᵀ) * spin hT (k.2⁻¹ * l.2) (k.2⁻¹ • y) := by
      have h5 := spin_mul hT k.2 (k.2⁻¹ * l.2) (k.2⁻¹ • y)
      rw [mul_inv_cancel_left, smul_inv_smul] at h5
      rw [h5, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ (spin hT _ _),
        transpose_mul_of_mem (spin_mem hT _ _), mul_one]
    have h5 (j : Fin n) := hU.readMap_form j v hk' hl
    rw [h3] at h5
    rw [h2]
    simp only [gaugeForm, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    rw [h4]
    generalize spin hT (h.base y) y * (spin hT l.2 y)ᵀ = A
    rw [sum_mul_smul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← smul_add, ← h5 j]

variable {hU} {m : G} {k : (coverFrame hT).Index} {y : N}

/-- At matched points the gauges correspond. -/
theorem turn_coverBundle
    (hy : (∀ k : G, k • y = y → k = 1) ∨ y = h.lift (p y) ∧ h.base (m • y) = m) :
    hU.coverBundle.turn (carry m k) (h.move m y) = hU.coverBundle.turn k y := by
  show (U ((m * k.2)⁻¹ * h.base (m • y)) ((h.base (m • y))⁻¹ • m • y)).trans
    (F.turn k.1 ((m * k.2)⁻¹ • m • y)) =
      (U (k.2⁻¹ * h.base y) ((h.base y)⁻¹ • y)).trans (F.turn k.1 (k.2⁻¹ • y))
  rw [h.base_smul hy, mul_inv_rev, mul_inv_rev, mul_smul, mul_smul, inv_smul_smul, mul_assoc,
    inv_mul_cancel_left]

theorem form_coverBundle (i : Fin n)
    (hy : (∀ k : G, k • y = y → k = 1) ∨ y = h.lift (p y) ∧ h.base (m • y) = m) :
    hU.coverBundle.form (carry m k) i (h.move m y) = hU.coverBundle.form k i y := by
  show ∑ j, (spin hT (h.base (m • y)) (m • y) * (spin hT (m * k.2) (m • y))ᵀ) i j •
    F.form k.1 j ((m * k.2)⁻¹ • m • y) =
      ∑ j, (spin hT (h.base y) y * (spin hT k.2 y)ᵀ) i j • F.form k.1 j (k.2⁻¹ • y)
  have h1 := mul_eq_one_comm.1 (transpose_mul_of_mem (spin_mem hT m (m • y)))
  rw [h.base_smul hy, spin_mul, spin_mul, mul_inv_rev, mul_smul, inv_smul_smul,
    Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (spin hT m _), h1, one_mul]

variable (hU)

/-- **The bundle over the quotient.** -/
def metricBundle : letI := h.orbifoldSpace; MetricBundle (metricFrame hT) V :=
  letI := h.orbifoldSpace
  { cover := (hU.coverBundle : InstantonKnot.MetricBundle (coverFrame hT) V)
    turn_carry := fun hm _ => turn_coverBundle (hU := hU) hm.2
    form_carry := fun i hm _ => form_coverBundle (hU := hU) i hm.2 }

variable {hU} {φ : N → V}

/-- The gauges of the given bundle are gauges of the other one. -/
private theorem read_coverBundle (k : T.Index) : hU.coverBundle.read (k, 1) φ =
    F.read k fun z => U (h.base z) ((h.base z)⁻¹ • z) (φ z) := by
  funext z
  show F.turn k ((1 : G)⁻¹ • z) (U ((1 : G)⁻¹ * h.base z) ((h.base z)⁻¹ • z) (φ z)) = _
  rw [inv_one, one_smul, one_mul]
  rfl

private theorem mem_source_one {k : T.Index} (hk : y ∈ T.source k) :
    y ∈ (coverFrame hT).source (k, 1) := by
  show (1 : G)⁻¹ • y ∈ T.source k
  rwa [inv_one, one_smul]

/-- **Sections** of the given bundle which are read in the fibres over the chosen points. -/
theorem isSmoothAt_coverBundle : hU.coverBundle.IsSmoothAt φ y ↔
    F.IsSmoothAt (fun z => U (h.base z) ((h.base z)⁻¹ • z) (φ z)) y := by
  rw [InstantonKnot.MetricBundle.isSmoothAt_iff (mem_source_one (T.mem_source_index y)),
    read_coverBundle]
  rfl

theorem isDiffAt_coverBundle : hU.coverBundle.IsDiffAt φ y ↔
    F.IsDiffAt (fun z => U (h.base z) ((h.base z)⁻¹ • z) (φ z)) y := by
  rw [InstantonKnot.MetricBundle.isDiffAt_iff (mem_source_one (T.mem_source_index y)),
    read_coverBundle]
  rfl

/-- The covariant derivatives of sections. -/
theorem deriv_coverBundle (hφ : hU.coverBundle.IsDiffAt φ y) (i : Fin n) :
    U (h.base y) ((h.base y)⁻¹ • y) (hU.coverBundle.deriv i φ y) = ∑ j, spin hT (h.base y) y i j •
      F.deriv j (fun z => U (h.base z) ((h.base z)⁻¹ • z) (φ z)) y := by
  have hk := T.mem_source_index y
  have h1 := InstantonKnot.MetricBundle.turn_deriv (mem_source_one hk) hφ i
  rw [read_coverBundle] at h1
  set s : N → V := fun z => U (h.base z) ((h.base z)⁻¹ • z) (φ z)
  have h2 (v : V) : hU.coverBundle.turn (T.index y, 1) y v =
      F.turn (T.index y) y (U (h.base y) ((h.base y)⁻¹ • y) v) := by
    show F.turn (T.index y) ((1 : G)⁻¹ • y) (U ((1 : G)⁻¹ * h.base y) ((h.base y)⁻¹ • y) v) = _
    rw [inv_one, one_smul, one_mul]
  have h3 (v : V) : hU.coverBundle.form (T.index y, 1) i y v =
      ∑ j, spin hT (h.base y) y i j • F.form (T.index y) j y v := by
    show (∑ j, (spin hT (h.base y) y * (spin hT 1 y)ᵀ) i j •
      F.form (T.index y) j ((1 : G)⁻¹ • y)) v = _
    rw [spin_one, Matrix.transpose_one, mul_one, inv_one, one_smul, LinearMap.sum_apply]
    rfl
  have h4 : frameDeriv (coverFrame hT).frame i (F.read (T.index y) s) y =
      ∑ j, spin hT (h.base y) y i j • frameDeriv T.frame j (F.read (T.index y) s) y :=
    (map_sum (mfderiv I 𝓘(ℝ, V) (F.read (T.index y) s) y)
      (fun j => spin hT (h.base y) y i j • T.frame j y) Finset.univ).trans
        (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
  refine (F.turn (T.index y) y).injective ?_
  rw [← h2, h1, h3, h4, ← Finset.sum_add_distrib, map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [map_smul, InstantonKnot.MetricBundle.turn_deriv hk (isDiffAt_coverBundle.1 hφ), smul_add]

include hU in
omit [MeasurableSpace N] [BorelSpace N] [Finite G] [T2Space N] [SigmaCompactSpace N]
  [FiniteDimensional ℝ V] in
theorem one_apply (v : V) : U 1 y v = v := by
  have h1 := hU.mul_apply 1 1 y v
  rw [one_mul, one_smul] at h1
  exact (U 1 y).injective h1.symm

omit [MeasurableSpace N] [BorelSpace N] [IsManifold I ∞ N] in
theorem _root_.FurtherProofs.Orbifold.IsFiniteQuotient.inv_base_smul (y : N) :
    (h.base y)⁻¹ • y = h.lift (p y) := by
  rw [inv_smul_eq_iff, h.base_smul_lift]

/-- **The smooth sections over the quotient.** -/
theorem isSmooth_metricBundle {f : X → V} : letI := h.orbifoldSpace
    hU.metricBundle.IsSmooth f ↔ F.IsSmooth fun y => U (h.base y) (h.lift (p y)) (f (p y)) := by
  have h1 : hU.coverBundle.IsSmooth (f ∘ p) ↔
      F.IsSmooth fun y => U (h.base y) (h.lift (p y)) (f (p y)) := by
    simp only [InstantonKnot.MetricBundle.isSmooth_iff, isSmoothAt_coverBundle, inv_base_smul,
      Function.comp_apply]
  exact h1

/-- **The covariant derivatives over the quotient.** -/
theorem deriv_metricBundle {f : X → V} {x : X}
    (hf : F.IsDiffAt (fun y => U (h.base y) (h.lift (p y)) (f (p y))) (h.lift x)) (i : Fin n) :
    letI := h.orbifoldSpace
    hU.metricBundle.deriv i f x =
      F.deriv i (fun y => U (h.base y) (h.lift (p y)) (f (p y))) (h.lift x) := by
  have h1 := deriv_coverBundle (hU := hU) (φ := f ∘ p) (y := h.lift x)
    (isDiffAt_coverBundle.2 (by simpa only [inv_base_smul, Function.comp_apply] using hf)) i
  rw [h.base_lift, hU.one_apply, spin_one] at h1
  refine Eq.trans (b := hU.coverBundle.deriv i (f ∘ p) (h.lift x)) rfl ?_
  simpa [inv_base_smul, Matrix.one_apply] using h1

end IsAction

section Quaternion

variable {F : InstantonKnot.QuaternionBundle T} {U : G → N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  (hU : IsAction hT F.toMetricBundle U) (hmul : ∀ g y q r, U g y (q * r) = U g y q * U g y r)

include hmul in
private theorem turn_mul_coverBundle (k : (coverFrame hT).Index) (y : N) (q r : ℍ[ℝ]) :
    hU.coverBundle.turn k y (q * r) = hU.coverBundle.turn k y q * hU.coverBundle.turn k y r :=
  (congrArg (F.turn k.1 (k.2⁻¹ • y)) (hmul _ _ q r)).trans (F.turn_mul _ _ _ _)

private theorem form_mul_coverBundle (k : (coverFrame hT).Index) (i : Fin n) (y : N) (q r : ℍ[ℝ]) :
    hU.coverBundle.form k i y (q * r) =
      hU.coverBundle.form k i y q * r + q * hU.coverBundle.form k i y r := by
  simp only [IsAction.coverBundle, IsAction.gaugeForm, LinearMap.sum_apply, LinearMap.smul_apply,
    F.form_mul, smul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm]

/-- **The bundle of quaternion algebras over the quotient.** -/
def quaternionBundle :
    letI := h.orbifoldSpace; QuaternionBundle (metricFrame hT) :=
  letI := h.orbifoldSpace
  { toMetricBundle := hU.metricBundle
    turn_mul := turn_mul_coverBundle hU hmul
    form_mul := form_mul_coverBundle hU }

end Quaternion

end FurtherProofs.Orbifold.IsFiniteQuotient
