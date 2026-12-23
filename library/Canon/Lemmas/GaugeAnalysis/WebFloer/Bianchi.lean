/-
The Bianchi identity of a connection on a bifold.
-/
import Canon.Lemmas.GaugeAnalysis.WebCovariance
import Canon.Lemmas.GaugeAnalysis.WebFloer.PathVelocity

/-!
# The Bianchi identity

The formal adjoint of the covariant derivative kills the star of the curvature.

## Main results

* `GaugeAnalysis.covAdjoint_starTwo_curvature`: the Bianchi identity.
* `GaugeAnalysis.hasDerivAt_pderiv`: derivatives in time and along a coordinate commute.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S : Set M} {A : BifoldAtlas 3 I M S}

/-- The raised and densitised star of a 2-form is the 2-form in cyclic order. -/
theorem raised_starTwo (g : BifoldMetric A) (β : FrameTwoForm A) {i : A.Index} {y : Coord 3}
    (hy : y ∈ A.domain i) (μ : Fin 3) :
    raised g (starTwo g β) i μ y = β i y (μ + 1) (μ + 2) := by
  have hp := g.posDef_gram i y hy
  have hu : IsUnit (g.gram i y).det := hp.det_pos.ne'.isUnit
  have hs : Real.sqrt (g.gram i y).det ≠ 0 := (Real.sqrt_pos.2 hp.det_pos).ne'
  show Real.sqrt (g.gram i y).det • ∑ ν, (g.gram i y)⁻¹ μ ν • ((Real.sqrt (g.gram i y).det)⁻¹ •
    ∑ d, g.gram i y ν d • β i y (d + 1) (d + 2)) = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e : ∀ d, (∑ ν, Real.sqrt (g.gram i y).det * ((g.gram i y)⁻¹ μ ν *
      ((Real.sqrt (g.gram i y).det)⁻¹ * g.gram i y ν d))) =
        (1 : Matrix (Fin 3) (Fin 3) ℝ) μ d := fun d => by
    rw [← Matrix.nonsing_inv_mul _ hu, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun ν _ => ?_
    field_simp
  simp only [e, Matrix.one_apply, ite_smul]
  refine (Finset.sum_eq_single μ (fun d _ hd => ?_) (by simp)).trans ?_
  · rw [if_neg (Ne.symm hd)]
    exact FlatModel.zero_smul_end _
  · rw [if_pos rfl]
    exact one_smul ℝ (β i y (μ + 1) (μ + 2))

/-- The algebra of the Bianchi identity. -/
theorem bianchi_cancel {R : Type*} [Ring R] (b : Fin 3 → R) (D : Fin 3 → Fin 3 → R)
    (T : Fin 3 → Fin 3 → Fin 3 → R) (hT : ∀ μ a c, T μ a c = T a μ c) :
    ∑ μ : Fin 3, (T μ (μ + 1) (μ + 2) - T μ (μ + 2) (μ + 1) +
      (D μ (μ + 1) * b (μ + 2) + b (μ + 1) * D μ (μ + 2) -
        (D μ (μ + 2) * b (μ + 1) + b (μ + 2) * D μ (μ + 1))) +
      (b μ * (D (μ + 1) (μ + 2) - D (μ + 2) (μ + 1) +
          (b (μ + 1) * b (μ + 2) - b (μ + 2) * b (μ + 1))) -
        (D (μ + 1) (μ + 2) - D (μ + 2) (μ + 1) +
          (b (μ + 1) * b (μ + 2) - b (μ + 2) * b (μ + 1))) * b μ)) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [show ((1 : Fin 3) + 1) = 2 from rfl, show ((1 : Fin 3) + 2) = 0 from rfl,
    show ((2 : Fin 3) + 1) = 0 from rfl, show ((2 : Fin 3) + 2) = 1 from rfl, zero_add,
    hT 1 0, hT 2 0, hT 2 1]
  noncomm_ring

/-- **The Bianchi identity:** the formal adjoint of the covariant derivative kills the star of the
curvature. -/
theorem covAdjoint_starTwo_curvature (g : BifoldMetric A) {B : FrameOneForm A} {i : A.Index}
    (hB : ∀ μ, ContDiffOn ℝ ∞ (fun y => B i y μ) (A.domain i)) {x : Coord 3}
    (hx : x ∈ A.domain i) : covAdjoint g B (starTwo g (curvature B)) i x = 0 := by
  have hr : ∀ μ, ∀ y ∈ A.domain i, raised g (starTwo g (curvature B)) i μ y =
      curvature B i y (μ + 1) (μ + 2) := fun μ y hy => raised_starTwo g _ hy μ
  have hb : ∀ μ, ContDiffAt ℝ ∞ (fun y => B i y μ) x := fun μ =>
    (hB μ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)
  have db : ∀ μ, DifferentiableAt ℝ (fun y => B i y μ) x := fun μ =>
    (hb μ).differentiableAt (by simp)
  have d1 : ∀ a c, DifferentiableAt ℝ (pderiv a fun y => B i y c) x := fun a c =>
    (((hb c).fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).clm_apply (differentiableAt_const _)
  have hd : ∀ μ a c, pderiv μ (fun y => curvature B i y a c) x =
      pderiv μ (pderiv a fun y => B i y c) x - pderiv μ (pderiv c fun y => B i y a) x +
        (pderiv μ (fun y => B i y a) x * B i x c + B i x a * pderiv μ (fun y => B i y c) x -
          (pderiv μ (fun y => B i y c) x * B i x a + B i x c * pderiv μ (fun y => B i y a) x)) := by
    intro μ a c
    have h1 : DifferentiableAt ℝ (fun y => B i y a * B i y c) x := (db a).clm_comp (db c)
    have h2 : DifferentiableAt ℝ (fun y => B i y c * B i y a) x := (db c).clm_comp (db a)
    rw [← pderiv_mul_end (db a) (db c), ← pderiv_mul_end (db c) (db a)]
    show fderiv ℝ ((pderiv a (fun y => B i y c) - pderiv c fun y => B i y a) +
      ((fun y => B i y a * B i y c) - fun y => B i y c * B i y a)) x _ = _
    rw [fderiv_add ((d1 a c).sub (d1 c a)) (h1.sub h2), fderiv_sub (d1 a c) (d1 c a),
      fderiv_sub h1 h2]
    rfl
  have hp : ∀ μ, pderiv μ (raised g (starTwo g (curvature B)) i μ) x =
      pderiv μ (fun y => curvature B i y (μ + 1) (μ + 2)) x := fun μ => by
    have e : raised g (starTwo g (curvature B)) i μ =ᶠ[𝓝 x]
        fun y => curvature B i y (μ + 1) (μ + 2) :=
      eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => hr μ y hy
    simp [pderiv, e.fderiv_eq]
  show -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ,
    (pderiv μ (raised g (starTwo g (curvature B)) i μ) x +
    (B i x μ * raised g (starTwo g (curvature B)) i μ x -
      raised g (starTwo g (curvature B)) i μ x * B i x μ))) = 0
  simp only [hp, hr _ x hx, hd]
  refine (congrArg (fun X : End3 => -((Real.sqrt (g.gram i x).det)⁻¹ • X))
    (bianchi_cancel (fun μ => B i x μ) (fun a c => pderiv a (fun y => B i y c) x)
      (fun μ a c => pderiv μ (pderiv a fun y => B i y c) x)
      fun μ a c => pderiv_comm (hb c) μ a)).trans ?_
  exact (congrArg Neg.neg (FlatModel.smul_zero_end _)).trans neg_zero

/-- Derivatives in time and along a coordinate commute. -/
theorem hasDerivAt_pderiv {B : ℝ → FrameOneForm A} {i : A.Index} {μ : Fin 3}
    (h : ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => B p.1 i p.2 μ) (univ ×ˢ A.domain i)) {t : ℝ}
    {x : Coord 3} (hx : x ∈ A.domain i) (ν : Fin 3) :
    HasDerivAt (fun s => pderiv ν (fun y => B s i y μ) x)
      (pderiv ν (fun y => (velocity B t).2 i y μ) x) t := by
  set f := fun p : ℝ × Coord 3 => B p.1 i p.2 μ
  set v : ℝ × Coord 3 := (0, EuclideanSpace.single ν 1)
  have hv : ∀ (φ : ℝ × Coord 3 → End3) (s : ℝ), DifferentiableAt ℝ φ (s, x) →
      pderiv ν (fun y => φ (s, y)) x = fderiv ℝ φ (s, x) v := fun φ s hφ => by
    have e := hφ.hasFDerivAt.comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    exact congrArg (fun L : Coord 3 →L[ℝ] End3 => L (EuclideanSpace.single ν 1)) e.fderiv
  have hf := contDiffAt_path h (t := t) hx
  have hd : DifferentiableAt ℝ (fderiv ℝ f) (t, x) :=
    (hf.fderiv_right (m := (1 : WithTop ℕ∞)) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero
  have e : ∀ u u', fderiv ℝ (fun p => fderiv ℝ f p u) (t, x) u' =
      fderiv ℝ (fderiv ℝ f) (t, x) u' u := fun u u' => by
    rw [fderiv_clm_apply hd (differentiableAt_const u)]
    simp
  have h1 := ((hd.clm_apply (differentiableAt_const v)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
  refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s =>
    hv f s ((contDiffAt_path h hx).differentiableAt (by simp)))
  have hV : (fun y => (velocity B t).2 i y μ) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f (t, y) (1, 0) :=
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => (hasDerivAt_path h hy).deriv
  rw [pderiv, hV.fderiv_eq]
  refine Eq.trans ?_ (hv (fun p => fderiv ℝ f p (1, 0)) t
    (hd.clm_apply (differentiableAt_const _))).symm
  rw [e, e]
  exact (hf.isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).eq _ _

end GaugeAnalysis

end
