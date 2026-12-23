/-
Operators of Dirac type on the smooth sections of a metric bundle over a closed orbifold.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.Dirac
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Readings

/-!
# Operators of Dirac type over a closed orbifold

Let `σ i` be skew operators on the fibre of a metric bundle with the Clifford relations, which the
gauges turn in the same way as the frame of the orbifold.  An operator `∑ i, σ i ∇ i + Y` with a
smooth `Y` is then a system of Dirac type in every chart.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.exists_isDirac`: the operator in the charts.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open InstantonKnot (sum_sum_coord_mul_pos)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [T2Space X] [OrbifoldSpace I X] [CompactSpace X]
  {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {σ : Fin n → V →L[ℝ] V}
  (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hturn : ∀ k, ∀ u ∈ T.cover.source k, ∀ i p,
    F.cover.turn k u (σ i p) = ∑ j, T.cover.turn k u j i • σ j (F.cover.turn k u p))
  {Y : X → V →L[ℝ] V} (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, V) ∞
    (fun u => F.cover.turn k u (Y (proj u) ((F.cover.turn k u).symm p))) (T.cover.source k))
  {D : End ℝ (SmoothSection F)} (hD : ∀ u x, D u x = ∑ i, σ i (F.deriv i u x) + Y x (u x))
include hskew hcl hturn hY hD

/-- **An operator of Dirac type in the charts.** -/
theorem exists_isDirac (hsymm : D.IsSymmetric) :
    ∃ a b, F.readings.IsDirac (finBasis ℝ E) D a b := by
  classical
  set b := finBasis ℝ E
  let κ : T.chartIndex → T.cover.Index := fun c => T.cover.index (lift (c : X))
  let φ : T.chartIndex → PartialEquiv (Cover I X) E := fun c => chart I (c : X)
  let Z : T.chartIndex → Fin n → E → E := fun c l =>
    chartVectorField (T.cover.gauge (κ c) l) (lift (c : X) : Cover I X)
  have hφ (c : T.chartIndex) : T.windowImage c ⊆ (φ c).target := inter_subset_left
  have hk (c : T.chartIndex) {y : E} (hy : y ∈ T.windowImage c) :
      (φ c).symm y ∈ T.cover.source (κ c) := T.window_subset_gauge c hy.2
  have hZ (c : T.chartIndex) (l : Fin n) : ContDiffOn ℝ ∞ (Z c l) (T.windowImage c) := fun y hy =>
    (T.cover.contDiffAt_chartVectorField (κ c) l _ (hφ c hy) (hk c hy)).contDiffWithinAt
  have hc (c : T.chartIndex) (m l) : ContDiffOn ℝ ∞ (fun y => b.coord m (Z c l y))
      (T.windowImage c) :=
    (LinearMap.toContinuousLinearMap (b.coord m)).contDiff.comp_contDiffOn (hZ c l)
  let P : T.chartIndex → Cover I X → V →L[ℝ] V := fun c v =>
    ∑ l, σ l ∘L LinearMap.toContinuousLinearMap
      (∑ j, T.cover.turn (κ c) v l j • F.cover.form (κ c) j v) +
    ((F.cover.turn (κ c) v).toContinuousLinearEquiv : V →L[ℝ] V) ∘L Y (proj v) ∘L
      ((F.cover.turn (κ c) v).symm.toContinuousLinearEquiv : V →L[ℝ] V)
  have hP (c : T.chartIndex) (v : Cover I X) (p : V) : P c v p =
      ∑ l, σ l (∑ j, T.cover.turn (κ c) v l j • F.cover.form (κ c) j v p) +
        F.cover.turn (κ c) v (Y (proj v) ((F.cover.turn (κ c) v).symm p)) := by simp [P]
  have hcomp (c : T.chartIndex) {w : Cover I X → V}
      (hw : ContMDiffOn I 𝓘(ℝ, V) ∞ w (T.cover.source (κ c))) :
      ContDiffOn ℝ ∞ (fun y => w ((φ c).symm y)) (T.windowImage c) :=
    (hw.comp ((contMDiffOn_extChartAt_symm _).mono (hφ c)) fun y hy => hk c hy).contDiffOn
  refine ⟨fun c m y => ∑ l, b.coord m (Z c l y) • σ l, fun c y => P c ((φ c).symm y), hsymm,
    fun c m => ?_, fun c => ?_, fun c u y hy => ?_, fun c => ?_⟩
  · exact ContDiffOn.sum fun l _ => (hc c m l).smul contDiffOn_const
  · refine contDiffOn_clm_apply.2 fun p => ContDiffOn.congr (ContDiffOn.add (ContDiffOn.sum
      fun l _ => (σ l).contDiff.comp_contDiffOn (hcomp c (F.cover.contMDiffOn_form (κ c) l p)))
        (hcomp c (hY (κ c) p))) fun y _ => hP c _ p
  · set v : Cover I X := (φ c).symm y
    have hv : v ∈ T.cover.source (κ c) := hk c hy
    have hu : F.cover.IsSmooth (u ∘ proj) := u.isSmooth
    have hr (l : Fin n) : fderiv ℝ (F.readings.read c u) y (Z c l y) =
        ∑ j, T.cover.turn (κ c) v l j •
          frameDeriv T.cover.frame j (F.cover.read (κ c) (u ∘ proj)) v := by
      refine (fderiv_comp_extChartAt_symm_chartVectorField (T.cover.gauge (κ c) l) _ (hφ c hy)
        ((hu.contMDiffAt hv).mdifferentiableAt (by simp))).trans ?_
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
    have hs : ∑ m, (∑ l, b.coord m (Z c l y) • σ l) (fderiv ℝ (F.readings.read c u) y (b m)) =
        ∑ l, σ l (∑ j, T.cover.turn (κ c) v l j •
          frameDeriv T.cover.frame j (F.cover.read (κ c) (u ∘ proj)) v) := by
      simp only [← hr, _root_.sum_apply, _root_.smul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e := congrArg (fun v => σ l (fderiv ℝ (F.readings.read c u) y v)) (b.sum_repr (Z c l y))
      simp only [map_sum, map_smul] at e
      exact e
    have e1 : (F.cover.turn (κ c) v).symm (F.readings.read c u y) = u (proj v) :=
      (F.cover.turn (κ c) v).symm_apply_apply _
    have e2 : F.readings.read c (D u) y = F.cover.turn (κ c) v (D u (proj v)) := rfl
    rw [hs, hP, e2, hD, map_add, map_sum, e1, ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    have e3 (i : Fin n) : F.deriv i u (proj v) = F.cover.deriv i (u ∘ proj) v :=
      congrFun (u.isSmooth.deriv_comp_proj i) v
    simp only [e3, hturn (κ c) v hv,
      InstantonKnot.MetricBundle.turn_deriv hv ((hu.isSmoothAt v).isDiffAt), map_add, map_sum,
      map_smul, smul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  · refine ⟨fun m m' y => ∑ l, b.coord m (Z c l y) * b.coord m' (Z c l y), fun m m' =>
      ContDiffOn.sum fun l _ => (hc c m l).mul (hc c m' l), fun m m' y _ p q => ?_,
      fun y hy p hp => ?_⟩
    · have h := congrArg (fun A : V →L[ℝ] V => A p) (FrameDiracType.sum_smul_comp_add_comp hcl
        (fun l => b.coord m (Z c l y)) fun l => b.coord m' (Z c l y))
      have h1 := FrameDiracType.inner_sum_smul_skew hskew
      have h2 : ∀ f g : Fin n → ℝ, ⟪(∑ l, f l • σ l) p, (∑ l, g l • σ l) q⟫ =
          -⟪(∑ l, g l • σ l) ((∑ l, f l • σ l) p), q⟫ := fun f g => by rw [h1 g, neg_neg]
      rw [h2, h2, ← neg_add, ← inner_add_left, add_comm]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply] at h
      rw [h]
      simp [real_inner_smul_left]
    · obtain ⟨B, hB⟩ := T.cover.exists_basis_chartVectorField (κ c) _ (hφ c hy) (hk c hy)
      have h := sum_sum_coord_mul_pos b B hp
      simp only [hB] at h
      exact h

end FurtherProofs.Orbifold.MetricBundle
