/-
The bootstrap for critical connections of a bifold in axial gauges.
-/
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.CritFinite.PatchOverlap
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance

/-!
# The bootstrap in axial gauges

On a patch the critical equation says that the curvature is a combination, with fixed smooth
coefficients, of the components of the gradient of the perturbation.  In an axial gauge the form
is therefore bounded to the order to which the gauged gradient is, and a gradient that gains one
order over the forms gives bounds of all orders.

## Main definitions

* `GaugeAnalysis.Patch.starCoeff`, `GaugeAnalysis.Patch.gaugedValue`.

## Main results

* `GaugeAnalysis.Patch.formCurvature_gaugedForm`: the critical equation in a gauge.
* `GaugeAnalysis.isBoundedFamily_gaugedForm`: the bootstrap.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb Gauge.RadialGauge Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

/-- The antisymmetrised derivative of a pulled back field of linear maps. -/
theorem fderiv_pullback_sub {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {α : Coord 3 → Coord 3 →L[ℝ] 𝔸} {f : Coord 3 → Coord 3} {x : Coord 3}
    (hα : DifferentiableAt ℝ α (f x)) (hf : ContDiffAt ℝ ∞ f x) (v w : Coord 3) :
    fderiv ℝ (fun y => α (f y) (fderiv ℝ f y w)) x v -
        fderiv ℝ (fun y => α (f y) (fderiv ℝ f y v)) x w =
      fderiv ℝ α (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) -
        fderiv ℝ α (f x) (fderiv ℝ f x w) (fderiv ℝ f x v) := by
  have h2 := ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
    one_ne_zero).hasFDerivAt
  have h1 : HasFDerivAt (fun y => α (f y))
      ((fderiv ℝ α (f x)).comp (fderiv ℝ f x)) x :=
    hα.hasFDerivAt.comp x (hf.differentiableAt (by simp)).hasFDerivAt
  have hd : ∀ v w, fderiv ℝ (fun y => α (f y) (fderiv ℝ f y w)) x v =
      α (f x) (fderiv ℝ (fderiv ℝ f) x v w) +
        fderiv ℝ α (f x) (fderiv ℝ f x v) (fderiv ℝ f x w) := fun v w => by
    rw [(h1.clm_apply (h2.clm_apply (hasFDerivAt_const w x))).fderiv]
    simp
  rw [hd, hd,
    ((hf.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq v w]
  abel

/-- The pairs of indices in dimension three. -/
theorem eq_or_exists_pair : ∀ μ ν : Fin 3,
    μ = ν ∨ (∃ d : Fin 3, μ = d + 1 ∧ ν = d + 2) ∨ ∃ d : Fin 3, ν = d + 1 ∧ μ = d + 2 := by
  decide

/-- The curvature of a form is skew. -/
theorem formCurvature_swap {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (a : Fin 3 → Coord 3 → 𝔸) (μ ν : Fin 3) (x : Coord 3) :
    formCurvature a ν μ x = -formCurvature a μ ν x := by
  simp only [formCurvature]
  abel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S} {P : BifoldBundle A}

namespace Patch

variable (a : Patch A)

/-- The coefficients that take a one-form to minus the inverse star of it, read on the cube. -/
def starCoeff (g : BifoldMetric A) (d l : Fin 3) (x : Coord 3) : ℝ :=
  -(Real.sqrt (g.gram a.index (a.toFun x)).det *
    ∑ c, (jacobian a.toFun x).adjugate d c * (g.gram a.index (a.toFun x))⁻¹ c l)

/-- A component of a one-form in the chart of the patch, conjugated by a gauge. -/
def gaugedValue (ν : FrameOneForm A) (u : Coord 3 → End3) (l : Fin 3) : Coord 3 → End3 :=
  conj u fun y => ν a.index (a.toFun y) l

/-- The coefficients are smooth. -/
theorem contDiffOn_starCoeff (g : BifoldMetric A) (d l : Fin 3) :
    ContDiffOn ℝ ∞ (a.starCoeff g d l) a.source := by
  have hm : MapsTo a.toFun a.source (A.domain a.index) := fun x hx => (a.mapsTo hx).1
  have hJ : ∀ i j, ContDiffOn ℝ ∞ (fun x => jacobian a.toFun x i j) a.source := fun i j x hx =>
    (contDiffAt_jacobian (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hx)) i
      j).contDiffWithinAt
  refine ((((contDiffOn_sqrt_det g a.index).comp a.contDiffOn_toFun hm).mul
    (ContDiffOn.sum fun c _ => ?_))).neg
  refine ContDiffOn.mul ?_ ((contDiffOn_inv_gram g a.index c l).comp a.contDiffOn_toFun hm)
  simp only [adjugate_apply, det_apply']
  refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => ?_)
  simp only [updateRow_apply]
  split
  · exact contDiffOn_const
  · exact hJ _ _

variable {B : FrameOneForm A}

/-- **The curvature on a patch is the curvature pulled back.** -/
theorem formCurvature_pullForm (hB : P.IsConnection B) {x : Coord 3} (hx : x ∈ a.source)
    (μ ν : Fin 3) :
    formCurvature (a.pullForm B) μ ν x = ∑ c, ∑ d,
      (jacobian a.toFun x c μ * jacobian a.toFun x d ν) •
        curvature B a.index (a.toFun x) c d := by
  set p := a.toFun x
  have hp := (A.isOpen_domain a.index).mem_nhds (a.mapsTo hx).1
  have hBd : ∀ d, DifferentiableAt ℝ (fun y => B a.index y d) p := fun d =>
    ((hB.1 a.index d).contDiffAt hp).differentiableAt (by simp)
  have hα : DifferentiableAt ℝ (formPotential B a.index) p :=
    (((contDiffOn_formPotential (B := fun _ => B) (f := id) fun d => hB.1 a.index d)).contDiffAt
      hp).differentiableAt (by simp)
  have hpart : ∀ v w : Coord 3, fderiv ℝ (formPotential B a.index) p v w =
      ∑ c, ∑ d, (v c * w d) • pderiv c (fun y => B a.index y d) p := fun v w => by
    have e : fderiv ℝ (fun y => formPotential B a.index y w) p v =
        fderiv ℝ (formPotential B a.index) p v w := by
      simp [fderiv_clm_apply hα (differentiableAt_const w)]
    have hv : v = ∑ c, v c • EuclideanSpace.single c (1 : ℝ) := by ext i; simp [Pi.single_apply]
    rw [← e, Finset.sum_comm]
    simp only [formPotential_apply]
    rw [fderiv_fun_sum fun d _ => (hBd d).fun_const_smul (w d)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [fderiv_fun_const_smul (hBd d), _root_.smul_apply]
    conv_lhs => rw [hv, map_sum, Finset.smul_sum]
    simp [pderiv, smul_smul, mul_comm]
  have hd := fderiv_pullback_sub (α := formPotential B a.index) hα
    (a.contDiffOn_toFun.contDiffAt (a.isOpen_source.mem_nhds hx)) (EuclideanSpace.single μ 1)
    (EuclideanSpace.single ν 1)
  show fderiv ℝ (fun y => formPotential B a.index (a.toFun y)
      (fderiv ℝ a.toFun y (EuclideanSpace.single ν 1))) x (EuclideanSpace.single μ 1) -
      fderiv ℝ (fun y => formPotential B a.index (a.toFun y)
      (fderiv ℝ a.toFun y (EuclideanSpace.single μ 1))) x (EuclideanSpace.single ν 1) + _ = _
  have hb : ∀ v w : Coord 3, formPotential B a.index p v * formPotential B a.index p w =
      ∑ c, ∑ d, (v c * w d) • (B a.index p c * B a.index p d) := fun v w => by
    simp only [formPotential_apply, Finset.sum_mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm]
  set v := fderiv ℝ a.toFun x (EuclideanSpace.single μ 1)
  set w := fderiv ℝ a.toFun x (EuclideanSpace.single ν 1)
  rw [hd, hpart, hpart]
  show _ + (formPotential B a.index p v * formPotential B a.index p w -
    formPotential B a.index p w * formPotential B a.index p v) = _
  rw [hb, hb]
  have hJ : ∀ c d, jacobian a.toFun x c μ * jacobian a.toFun x d ν = v c * w d := fun c d => rfl
  simp only [hJ, curvature, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  congr 2 <;>
    (rw [Finset.sum_comm]
     exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by rw [mul_comm])

/-- **The critical equation on a patch.**  Where the star of the curvature is minus a one-form,
the components of the curvature are the combinations of this form by the coefficients. -/
theorem formCurvature_pullForm_of_critical (g : BifoldMetric A) {ν : FrameOneForm A}
    (hB : P.IsConnection B)
    (hcrit : ∀ y ∈ A.domain a.index, ∀ μ, starTwo g (curvature B) a.index y μ + ν a.index y μ = 0)
    {x : Coord 3} (hx : x ∈ a.source) (d : Fin 3) :
    formCurvature (a.pullForm B) (d + 1) (d + 2) x =
      ∑ l, a.starCoeff g d l x • ν a.index (a.toFun x) l := by
  set p := a.toFun x
  have hp : p ∈ A.domain a.index := (a.mapsTo hx).1
  set G := g.gram a.index p
  have hG := g.posDef_gram a.index p hp
  have hs : Real.sqrt G.det ≠ 0 := (sqrt_det_pos g hp).ne'
  have hF : ∀ c : Fin 3, curvature B a.index p (c + 1) (c + 2) =
      ∑ l, (-(Real.sqrt G.det * G⁻¹ c l)) • ν a.index p l := fun c => by
    have e : ∀ l, ν a.index p l = -((Real.sqrt G.det)⁻¹ •
        ∑ k, G l k • curvature B a.index p (k + 1) (k + 2)) := fun l =>
      eq_neg_of_add_eq_zero_right (hcrit p hp l)
    simp only [e, smul_neg, Finset.smul_sum, smul_smul, neg_mul, neg_smul, ← mul_assoc,
      ← Finset.sum_neg_distrib, neg_neg]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    have e2 : ∀ k, ∑ l, Real.sqrt G.det * G⁻¹ c l * (Real.sqrt G.det)⁻¹ * G l k =
        if c = k then 1 else 0 := fun k => by
      rw [← Matrix.one_apply, ← Matrix.nonsing_inv_mul G
        (isUnit_iff_ne_zero.2 hG.det_pos.ne'), Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ => by field_simp
    simp only [e2, ite_smul, one_smul, zero_smul_end3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [a.formCurvature_pullForm hB hx, sum_pullback_pair (jacobian a.toFun x)
    (curvature B a.index p) (fun c d => by simp only [curvature]; abel)
    (fun c => by simp [curvature])]
  simp only [hF, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, starCoeff, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => congrArg (· • _) (Finset.sum_congr rfl fun c _ => by ring)

/-- **The critical equation in a gauge.** -/
theorem formCurvature_gaugedForm (g : BifoldMetric A) {ν : FrameOneForm A}
    (hB : P.IsConnection B)
    (hcrit : ∀ y ∈ A.domain a.index, ∀ μ, starTwo g (curvature B) a.index y μ + ν a.index y μ = 0)
    {u : Coord 3 → End3} (hu : a.IsGauge B u) {x : Coord 3} (hx : x ∈ cube 3 1) (d : Fin 3) :
    formCurvature (a.gaugedForm B u) (d + 1) (d + 2) x =
      ∑ l, a.starCoeff g d l x • a.gaugedValue ν u l x := by
  have hxs := a.cube_subset le_rfl hx
  have hd : ∀ μ, DifferentiableAt ℝ (a.pullForm B μ) x := fun μ =>
    ((a.contDiffOn_pullForm hB μ).contDiffAt (a.isOpen_source.mem_nhds hxs)).differentiableAt
      (by simp)
  show fderiv ℝ (transformed u (a.pullForm B (d + 2)) _) x _ -
    fderiv ℝ (transformed u (a.pullForm B (d + 1)) _) x _ + _ = _
  rw [show a.gaugedForm B u = fun μ => transformed u (a.pullForm B μ)
    (EuclideanSpace.single μ 1) from rfl]
  beta_reduce
  rw [curvature_transformed (isOpen_cube 1) (hu.1.of_le (WithTop.coe_le_coe.2 le_top)) (hd _)
    (hd _) (fun y hy => mem_unitary_of_isRotation (hu.2.1 y hy)) hx]
  show star (u x) * formCurvature (a.pullForm B) (d + 1) (d + 2) x * u x = _
  rw [a.formCurvature_pullForm_of_critical g hB hcrit hxs, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ => by
    simp only [gaugedValue, conj, mul_smul_comm, smul_mul_assoc]

/-- A skew array whose pairs of components are the combinations of a bounded family by the
coefficients is bounded to the same order. -/
theorem isBoundedFamily_of_pairs (g : BifoldMetric A) {ι : Type*} {k : ℕ} {r : ℝ} (hr : r < 1)
    {F : ι → Fin 3 → Fin 3 → Coord 3 → End3} {N : ι → Fin 3 → Coord 3 → End3}
    (hN : ∀ l, IsBoundedFamily k (fun t => N t l) (cube 3 r))
    (hskew : ∀ t μ ν x, F t ν μ x = -F t μ ν x)
    (hpair : ∀ t, ∀ x ∈ cube 3 r, ∀ d : Fin 3,
      F t (d + 1) (d + 2) x = ∑ l, a.starCoeff g d l x • N t l x)
    (μ ν : Fin 3) : IsBoundedFamily k (fun t => F t μ ν) (cube 3 r) := by
  have hd : ∀ d : Fin 3, IsBoundedFamily k (fun t => F t (d + 1) (d + 2)) (cube 3 r) := fun d =>
    ((IsBoundedFamily.sum Finset.univ (isOpen_cube r) fun l _ =>
      (IsBoundedFamily.of_smooth (ι := ι) (isOpen_cube r) a.isOpen_source
        (a.contDiffOn_starCoeff g d l) (isCompact_closure_cube r) subset_closure
        ((closure_mono (show cube 3 r ⊆ cube 3 1 from fun _ hx μ => (hx μ).trans hr)).trans
          a.closure_subset)).bilinear (hN l) (ContinuousLinearMap.lsmul ℝ ℝ)).congr fun t x hx => by
      simpa using hpair t x hx d)
  rcases eq_or_exists_pair μ ν with rfl | ⟨c, rfl, rfl⟩ | ⟨c, rfl, rfl⟩
  · refine (IsBoundedFamily.const (isOpen_cube r) (0 : End3)).congr fun t x _ => ?_
    have h := hskew t μ μ x
    exact (smul_eq_zero (R := ℝ) (M := End3).1
      ((two_smul ℝ (F t μ μ x)).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left two_ne_zero
  · exact hd c
  · exact ((IsBoundedFamily.const (isOpen_cube r) (0 : End3)).sub (hd c)).congr
      fun t x _ => by simp [hskew t (c + 1) (c + 2)]

end Patch

variable {ι : Type} {B ν : ι → FrameOneForm A} {u : ι → Patch A → Coord 3 → End3}
  {s : Set (Patch A)}

/-- **The bootstrap.**  If the gauged gradients of a family of critical connections in axial
gauges are bounded, and bounded of order `k + 1` once the forms and their curvatures are bounded
of order `k`, then the forms and the gauged gradients are bounded of every order. -/
theorem isBoundedFamily_gaugedForm (g : BifoldMetric A) {P : ι → BifoldBundle A}
    (hB : ∀ t, (P t).IsConnection (B t)) (hu : ∀ t, ∀ a ∈ s, a.IsGauge (B t) (u t a))
    (hcrit : ∀ t i, ∀ y ∈ A.domain i, ∀ μ,
      starTwo g (curvature (B t)) i y μ + ν t i y μ = 0)
    (h0 : ∀ a ∈ s, ∀ l, ∀ r < 1,
      IsBoundedFamily 0 (fun t => a.gaugedValue (ν t) (u t a) l) (cube 3 r))
    (hgain : ∀ k, (∀ a ∈ s, ∀ μ, ∀ r < 1,
        IsBoundedFamily k (fun t => a.gaugedForm (B t) (u t a) μ) (cube 3 r)) →
      (∀ a ∈ s, ∀ μ d, ∀ r < 1,
        IsBoundedFamily k (fun t => formCurvature (a.gaugedForm (B t) (u t a)) μ d) (cube 3 r)) →
      ∀ a ∈ s, ∀ l, ∀ r < 1,
        IsBoundedFamily (k + 1) (fun t => a.gaugedValue (ν t) (u t a) l) (cube 3 r))
    (k : ℕ) : ∀ a ∈ s, ∀ r < 1, ∀ μ,
      IsBoundedFamily k (fun t => a.gaugedForm (B t) (u t a) μ) (cube 3 r) ∧
        IsBoundedFamily k (fun t => a.gaugedValue (ν t) (u t a) μ) (cube 3 r) := by
  have hF : ∀ k, (∀ a ∈ s, ∀ l, ∀ r < 1,
      IsBoundedFamily k (fun t => a.gaugedValue (ν t) (u t a) l) (cube 3 r)) →
      ∀ a ∈ s, ∀ μ d, ∀ r < 1,
        IsBoundedFamily k (fun t => formCurvature (a.gaugedForm (B t) (u t a)) μ d) (cube 3 r) :=
    fun k hk a ha μ d r hr => a.isBoundedFamily_of_pairs g hr
      (F := fun t => formCurvature (a.gaugedForm (B t) (u t a)))
      (fun l => hk a ha l r hr) (fun _ μ d => formCurvature_swap _ μ d)
      (fun t x hx d => a.formCurvature_gaugedForm g (hB t) (hcrit t a.index) (hu t a ha)
        (fun ν => (hx ν).trans hr) d) μ d
  have hform : ∀ k, (∀ a ∈ s, ∀ l, ∀ r < 1,
      IsBoundedFamily k (fun t => a.gaugedValue (ν t) (u t a) l) (cube 3 r)) →
      ∀ a ∈ s, ∀ μ, ∀ r < 1,
        IsBoundedFamily k (fun t => a.gaugedForm (B t) (u t a) μ) (cube 3 r) :=
    fun k hk a ha μ r hr => by
      have hsub : cube 3 r ⊆ cube 3 1 := fun _ hx ν => (hx ν).trans hr
      exact isBoundedFamily_of_axial
        (fun t ν => (a.contDiffOn_gaugedForm (hB t) (hu t a ha) ν).mono hsub)
        (fun t => ⟨fun x hx => (hu t a ha).2.2.2.1 x (hsub hx),
          fun x hx => (hu t a ha).2.2.2.2.1 x (hsub hx),
          fun x hx => (hu t a ha).2.2.2.2.2 x (hsub hx)⟩)
        (fun μ d => hF k hk a ha μ d r hr) μ
  have hall : ∀ k, ∀ a ∈ s, ∀ l, ∀ r < 1,
      IsBoundedFamily k (fun t => a.gaugedValue (ν t) (u t a) l) (cube 3 r) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact hgain k (hform k ih) (hF k ih)
  exact fun a ha r hr μ => ⟨hform k (hall k) a ha μ r hr, hall k a ha μ r hr⟩

end GaugeAnalysis
