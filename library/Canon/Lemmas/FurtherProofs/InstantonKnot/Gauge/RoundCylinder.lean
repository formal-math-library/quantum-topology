/-
Cylinders over round manifolds of dimension three.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderRiemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Round

/-!
# Cylinders over round three-manifolds

The curvature of the cylinder over a round manifold of dimension three is not negative on self-dual
two-forms.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.IsRound.riemann_eq`: the curvature in a gauge.
* `FurtherProofs.InstantonKnot.MetricFrame.IsRound.isPositivelyCurved_cylinder`: cylinders.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- The curvature of a round manifold in a gauge. -/
theorem IsRound.riemann_eq {n : ℕ} {T : MetricFrame I M n} (hT : T.IsRound) {k : T.Index} {x : M}
    (hk : x ∈ T.source k) (i j m l : Fin n) : T.riemann k i j x m l =
      (1 : Matrix (Fin n) (Fin n) ℝ) i m * (1 : Matrix (Fin n) (Fin n) ℝ) j l -
        (1 : Matrix (Fin n) (Fin n) ℝ) j m * (1 : Matrix (Fin n) (Fin n) ℝ) i l := by
  set G := (MetricBundle.trivial T ℝ).forms
  obtain ⟨p, hp⟩ := (G.turn k x).surjective (WithLp.toLp 2 (Pi.single l 1))
  have h0 (i : Fin n) : ∑ b, T.turn k x i b * p b = (1 : Matrix (Fin n) (Fin n) ℝ) i l := by
    refine (((MetricBundle.trivial T ℝ).forms_turn_apply k x p i).symm.trans
      (congrArg (fun q : PiLp 2 fun _ : Fin n => ℝ => q i) hp)).trans ?_
    simp [Matrix.one_apply, Pi.single_apply]
  have h1 (i j : Fin n) :
      ∑ a, T.turn k x i a * T.turn k x j a = (1 : Matrix (Fin n) (Fin n) ℝ) i j := by
    rw [← T.turn_mul_transpose k x]
    rfl
  have h2 : G.gaugeCurvature k i j x (G.turn k x p) m = T.riemann k i j x m l := by
    rw [MetricBundle.forms_gaugeCurvature_apply _ hk, MetricBundle.gaugeCurvature_trivial hk, hp]
    simp [Pi.single_apply]
  have h3 (a b : Fin n) : G.turn k x (G.curvatureMap a b x p) m =
      T.turn k x m a * p b - T.turn k x m b * p a := by
    refine ((MetricBundle.trivial T ℝ).forms_turn_apply k x _ m).trans ?_
    change ∑ l, T.turn k x m l * G.curvatureMap a b x p l = _
    simp only [G, hT a b x p, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← h2, ← MetricBundle.sum_turn_curvatureMap hk, ← h1 i m, ← h1 j m, ← h0 j, ← h0 i,
    mul_comm (∑ a, T.turn k x j a * T.turn k x m a)]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h3, smul_eq_mul,
    Finset.sum_mul_sum, mul_sub, Finset.sum_sub_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_ <;> ring

/-- The curvature of the cylinder on self-dual forms. -/
private theorem sum_inner_riemann {p : PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    {r : Fin 4 → Fin 4 → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hr : ∀ j i m, r j i m = Fin.cases 0 (fun j => Fin.cases 0 (fun i => Fin.cases 0 (fun m =>
      (1 : Matrix (Fin 3) (Fin 3) ℝ) j m • p i.succ -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i m • p j.succ) m) i) j) :
    ∑ j, ∑ i, ⟪(-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] j)) p,
      (-ContinuousLinearMap.adjoint (valueSymbol ℍ[ℝ] i)) (r j i)⟫ =
        -4 * ∑ i : Fin 3, ‖p i.succ‖ ^ 2 := by
  rw [sum_inner_adjoint_eq]
  · simp [Fin.sum_univ_succ, PropertyP.selfDual, hr, Matrix.one_apply, valueSymbol_apply,
      symbolMatrix, PiLp.inner_apply]
    ring
  · intro i j
    ext m : 1
    rw [PiLp.neg_apply, hr, hr]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      refine Fin.cases ?_ (fun m => ?_) m <;> simp

/-- **The cylinder over a round manifold** of dimension three is positively curved. -/
theorem IsRound.isPositivelyCurved_cylinder {T : MetricFrame I M 3} (hT : T.IsRound) :
    T.cylinder.IsPositivelyCurved := by
  intro (x : ℝ × M) w
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set k := T.index x.2
  have hk : x.2 ∈ T.source k := T.mem_source_index x.2
  have hk' : x ∈ T.cylinder.source k := hk
  set F := MetricBundle.trivial T.cylinder ℍ[ℝ]
  rw [F.isParallelSymbol_valueSymbol.adjoint.sum_inner_curvatureMap hk',
    sum_inner_riemann (p := F.values.turn k x w) fun j i m => ?_]
  · have h : 0 ≤ ∑ i : Fin 3, ‖F.values.turn k x w i.succ‖ ^ 2 := by positivity
    linarith
  rw [MetricBundle.values_gaugeCurvature_apply _ hk', PiLp.add_apply,
    MetricBundle.forms_gaugeCurvature_apply _ hk', MetricBundle.gaugeCurvature_trivial hk',
    zero_add, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, T.cylinder_riemann hk, Fin.sum_univ_succ (n := 3)]
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    refine Fin.cases ?_ (fun m => ?_) m <;>
    simp [hT.riemann_eq hk, Matrix.one_apply, sub_smul, Finset.sum_sub_distrib, ite_smul]

end FurtherProofs.InstantonKnot.MetricFrame
