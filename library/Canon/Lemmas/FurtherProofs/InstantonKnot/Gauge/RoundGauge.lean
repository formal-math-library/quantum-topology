/-
Round manifolds: the curvature in gauges, and isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Round

/-!
# Round manifolds in gauges

A manifold is round if its Riemannian curvature in each gauge is that of the round sphere. So
manifolds which are isometric to a round one are round.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isRound_iff`: the Riemannian curvature.
* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.isRound`: isometries.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **Round manifolds in a gauge.** -/
theorem MetricFrame.isRound_iff {n : ℕ} {T : MetricFrame I M n} :
    T.IsRound ↔ ∀ ⦃k : T.Index⦄ ⦃x : M⦄, x ∈ T.source k → ∀ i j m l, T.riemann k i j x m l =
      (if m = i ∧ l = j then 1 else 0) - if m = j ∧ l = i then 1 else 0 := by
  set G := (MetricBundle.trivial T ℝ).forms
  have h0 {k : T.Index} {x : M} (hk : x ∈ T.source k) (i j : Fin n)
      (a : PiLp 2 fun _ : Fin n => ℝ) (m : Fin n) :
      G.gaugeCurvature k i j x a m = ∑ l, T.riemann k i j x m l * a l := by
    rw [MetricBundle.forms_gaugeCurvature_apply _ hk, MetricBundle.gaugeCurvature_trivial hk]
    exact zero_add _
  have h1 (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin n => ℝ) (m : Fin n) :
      G.turn k x a m = ∑ l, T.turn k x m l * a l :=
    (MetricBundle.trivial T ℝ).forms_turn_apply k x a m
  have hR (k : T.Index) (x : M) (i m : Fin n) :
      ∑ a, T.turn k x i a * T.turn k x m a = if i = m then 1 else 0 := by
    have h := congrFun (congrFun (T.turn_mul_transpose k x) i) m
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have hR' (k : T.Index) (x : M) (a b : Fin n) :
      ∑ i, T.turn k x i a * T.turn k x i b = if a = b then 1 else 0 := by
    have h := congrFun (congrFun (T.transpose_mul_turn k x) a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 (R S : Fin n → ℝ) (P Q : Fin n → ℝ) (p q : Fin n → ℝ) :
      ∑ a, ∑ b, R a * S b * (P a * p b - Q b * q a) =
        (∑ a, R a * P a) * (∑ b, S b * p b) - (∑ a, R a * q a) * ∑ b, S b * Q b := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun b _ => by ring
  refine ⟨fun h k x hk i j m l => ?_, fun h i j x p m => ?_⟩
  · obtain ⟨p, hp⟩ := (G.turn k x).surjective (WithLp.toLp 2 (Pi.single l 1))
    have h3 := h0 hk i j (WithLp.toLp 2 (Pi.single l 1)) m
    have h4 (a b : Fin n) : G.turn k x (G.curvatureMap a b x p) m =
        T.turn k x m a * p b - T.turn k x m b * p a := by
      rw [h1]
      simp [G, h a b x p, mul_sub]
    have h5 (j : Fin n) : ∑ b, T.turn k x j b * p b = if l = j then 1 else 0 := by
      rw [← h1, hp]
      simp [Pi.single_apply, eq_comm]
    rw [← hp, ← MetricBundle.sum_turn_curvatureMap hk, hp] at h3
    simp [h4, h2, h5, hR, Pi.single_apply] at h3
    rw [← h3]
    grind
  · set k := T.index x
    have hk : x ∈ T.source k := T.mem_source_index x
    have h3 (a b : Fin n) (q : PiLp 2 fun _ : Fin n => ℝ) (m : Fin n) :
        G.gaugeCurvature k a b x q m =
          (if m = a then 1 else 0) * q b - (if m = b then 1 else 0) * q a := by
      rw [h0 hk]
      simp [h hk, sub_mul, ite_and]
    have h4 (j : Fin n) : ∑ b, T.turn k x b j * G.turn k x p b = p j := by
      simp only [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [← mul_assoc, ← Finset.sum_mul, hR']
    have h5 : G.curvatureMap i j x p =
        WithLp.toLp 2 fun m => (if m = i then p j else 0) - if m = j then p i else 0 := by
      refine (G.turn k x).injective (PiLp.ext fun m => ?_)
      have h6 : G.turn k x (G.curvatureMap i j x p) = ∑ a, ∑ b,
          (T.turn k x a i * T.turn k x b j) • G.gaugeCurvature k a b x (G.turn k x p) := by
        simp [MetricBundle.curvatureMap, k]
      rw [h6, h1]
      simp [h3, mul_sub, ← h4, Finset.mul_sum, mul_assoc, mul_left_comm]
    exact congrArg (· m) h5

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [BoundarylessManifold I' N]

/-- **Isometric manifolds** are round. -/
theorem MetricFrame.IsIsometry.isRound {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
    {j : OpenPartialHomeomorph N M} (hj : T'.IsIsometry T j) (ht : j.target = univ)
    (hT' : T'.IsRound) : T.IsRound := by
  obtain ⟨S, hS, hm, h, -⟩ := hj.exists_regauge
  have h1 : (T.regauge S hS hm).IsRound := fun i l y a m => by
    have hy : y ∈ j.target := ht ▸ mem_univ y
    have h2 := (h.trivial (V := ℝ)).forms.curvatureMap_eq (j.map_target hy) i l
    rw [j.right_inv hy] at h2
    rw [← h2]
    exact hT' i l _ a m
  have h2 (k : T.Index) (i j m : Fin n) :
      (T.regauge S hS hm).leviCivita k i j m = T.leviCivita k i j m := by
    funext y
    simp only [MetricFrame.leviCivita, T.bracket_regauge hS hm]
  refine MetricFrame.isRound_iff.2 fun k x hk i l m p => ?_
  refine Eq.trans ?_ (MetricFrame.isRound_iff.1 h1 (k := k) hk i l m p)
  simp only [MetricFrame.riemann, h2, T.bracket_regauge hS hm, T.gauge_regauge hS hm]

end FurtherProofs.InstantonKnot
