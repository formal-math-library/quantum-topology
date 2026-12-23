/-
Operators of Dirac type on the smooth sections of a metric bundle over a closed manifold.
-/
import Canon.Lemmas.Analysis.DiracSystem.Readings
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.SmoothSection

/-!
# Operators of Dirac type over a closed manifold

Let `σ i` be skew operators on the fibre of a metric bundle with the Clifford relations, which the
gauges turn in the same way as the frame of the manifold.  An operator `∑ i, σ i ∇ i + Y` with a
smooth `Y` is then a system of Dirac type in every chart.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricBundle.readings`: the readings of the smooth sections.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isDirac`: the operator in the charts.
-/

open Set Module MeasureTheory Manifold
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The products of the coordinates of a basis are positive. -/
theorem sum_sum_coord_mul_pos {E V ι κ : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι] [Fintype κ] (b : Basis κ ℝ E)
    (B : Basis ι ℝ E) {p : κ → V} (hp : p ≠ 0) :
    0 < ∑ l, ∑ m, (∑ j, b.coord l (B j) * b.coord m (B j)) * ⟪p l, p m⟫ := by
  classical
  have h1 : ∑ l, ∑ m, (∑ j, b.coord l (B j) * b.coord m (B j)) * ⟪p l, p m⟫ =
      ∑ j, ‖∑ l, b.coord l (B j) • p l‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [real_inner_comm]
      ring
  rw [h1]
  refine (Finset.sum_nonneg fun j _ => sq_nonneg _).lt_of_ne' fun h0 => hp ?_
  have h2 : ∀ j, ∑ l, b.coord l (B j) • p l = 0 := fun j => by
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 j (Finset.mem_univ j)
  funext m
  have h3 : ∀ l, ∑ j, B.repr (b m) j * b.coord l (B j) = if m = l then 1 else 0 := fun l => by
    have h := congrArg (b.coord l) (B.sum_repr (b m))
    rw [map_sum, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  calc p m = ∑ l, (∑ j, B.repr (b m) j * b.coord l (B j)) • p l := by
        simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ∑ j, B.repr (b m) j • ∑ l, b.coord l (B j) • p l := by
        simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun j _ => by rw [h2, smul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

namespace MetricBundle

/-- The readings of the smooth sections in the charts. -/
def readings (F : MetricBundle T V) : DiracSystem.Readings V (SmoothSection F)
    (DiracSystem.SectionCharts.chartIndex I T.Base) (finBasis ℝ E).addHaar :=
  F.sectionCharts.readings (finBasis ℝ E).addHaar

/-- The reading of a section in a chart. -/
theorem readings_read (F : MetricBundle T V)
    (c : DiracSystem.SectionCharts.chartIndex I T.Base) (u : SmoothSection F) :
    F.readings.read c u = F.read (T.index (c : T.Base)) u ∘ (extChartAt I (c : T.Base)).symm :=
  rfl

variable {F : MetricBundle T V} {σ : Fin n → V →L[ℝ] V}
  (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
  (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p)
  (hturn : ∀ k, ∀ x ∈ T.source k, ∀ i p,
    F.turn k x (σ i p) = ∑ j, T.turn k x j i • σ j (F.turn k x p))
  {Y : M → V →L[ℝ] V} (hY : ∀ k p, ContMDiffOn I 𝓘(ℝ, V) ∞
    (fun x => F.turn k x (Y x ((F.turn k x).symm p))) (T.source k))
  {D : End ℝ (SmoothSection F)} (hD : ∀ u x, D u x = ∑ i, σ i (F.deriv i u x) + Y x (u x))
include hskew hcl hturn hY hD

/-- **An operator of Dirac type in the charts.** -/
theorem exists_isDirac (hsymm : D.IsSymmetric) :
    ∃ a b, F.readings.IsDirac (finBasis ℝ E) D a b := by
  classical
  set b := finBasis ℝ E
  let X : T.Base → Fin n → E → E := fun c l =>
    chartVectorField (T.gauge (T.index c) l) (Refined.toBase c)
  have hX : ∀ c : T.Base, ∀ l, ContDiffOn ℝ ∞ (X c l) (extChartAt I c).target := fun c l y hy =>
    (T.contDiffAt_chartVectorField (T.index c) l (Refined.toBase c)
      (Refined.extChartAt_target_subset c hy) (Refined.toBase_symm_mem c hy)).contDiffWithinAt
  have hc : ∀ c : T.Base, ∀ m l, ContDiffOn ℝ ∞ (fun y => b.coord m (X c l y))
      (extChartAt I c).target := fun c m l =>
    (LinearMap.toContinuousLinearMap (b.coord m)).contDiff.comp_contDiffOn (hX c l)
  let Z : T.Base → M → V →L[ℝ] V := fun c x =>
    ∑ l, σ l ∘L LinearMap.toContinuousLinearMap
      (∑ j, T.turn (T.index c) x l j • F.form (T.index c) j x) +
    ((F.turn (T.index c) x).toContinuousLinearEquiv : V →L[ℝ] V) ∘L Y x ∘L
      ((F.turn (T.index c) x).symm.toContinuousLinearEquiv : V →L[ℝ] V)
  have hZ : ∀ (c : T.Base) x p, Z c x p = ∑ l, σ l (∑ j, T.turn (T.index c) x l j •
      F.form (T.index c) j x p) + F.turn (T.index c) x (Y x ((F.turn (T.index c) x).symm p)) :=
    fun c x p => by simp [Z]
  have hcomp : ∀ (c : T.Base) {w : M → V}, ContMDiffOn I 𝓘(ℝ, V) ∞ w (T.source (T.index c)) →
      ContDiffOn ℝ ∞ (fun y => w ((extChartAt I c).symm y)) (extChartAt I c).target :=
    fun c w hw => (hw.comp ((contMDiffOn_extChartAt_symm (n := ∞) (I := I) (M := M)
      (Refined.toBase c)).mono (Refined.extChartAt_target_subset c)) fun y hy =>
        Refined.toBase_symm_mem c hy).contDiffOn
  refine ⟨fun c m y => ∑ l, b.coord m (X c l y) • σ l,
    fun c y => Z c ((extChartAt I (c : T.Base)).symm y), hsymm, fun c m => ?_, fun c => ?_,
    fun c u y hy => ?_, fun c => ?_⟩
  · exact ContDiffOn.sum fun l _ => (hc c m l).smul contDiffOn_const
  · refine contDiffOn_clm_apply.2 fun p => ContDiffOn.congr (ContDiffOn.add (ContDiffOn.sum
      fun l _ => (σ l).contDiff.comp_contDiffOn (hcomp c (F.contMDiffOn_form (T.index (c : T.Base))
        l p))) (hcomp c (hY (T.index (c : T.Base)) p))) fun y _ => hZ c _ p
  · set k := T.index (c : T.Base)
    set x : M := (extChartAt I (c : T.Base)).symm y
    have hk : x ∈ T.source k := Refined.toBase_symm_mem (c : T.Base) hy
    have hy' := Refined.extChartAt_target_subset (c : T.Base) hy
    have hr : ∀ l, fderiv ℝ (F.readings.read c u) y (X c l y) =
        ∑ j, T.turn k x l j • frameDeriv T.frame j (F.read k u) x := fun l => by
      refine (fderiv_comp_extChartAt_symm_chartVectorField (T.gauge k l)
        (Refined.toBase (c : T.Base)) hy'
        ((u.isSmooth.contMDiffAt hk).mdifferentiableAt (by simp))).trans ?_
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)
    have hs : ∑ m, (∑ l, b.coord m (X c l y) • σ l) (fderiv ℝ (F.readings.read c u) y (b m)) =
        ∑ l, σ l (∑ j, T.turn k x l j • frameDeriv T.frame j (F.read k u) x) := by
      simp only [← hr, _root_.sum_apply, _root_.smul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e := congrArg (fun v => σ l (fderiv ℝ (F.readings.read c u) y v)) (b.sum_repr (X c l y))
      simp only [map_sum, map_smul] at e
      exact e
    rw [hs, hZ]
    have e : F.readings.read c (D u) y = F.turn k x (D u x) := rfl
    have hu : (F.turn k x).symm (F.readings.read c u y) = u x := (F.turn k x).symm_apply_apply (u x)
    rw [e, hD, map_add, map_sum, hu, ← add_assoc, ← Finset.sum_add_distrib]
    refine congrArg (· + _) ?_
    simp only [hturn k x hk, F.turn_deriv hk (u.isSmooth.isDiffAt x), map_add, map_sum, map_smul,
      smul_add, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm
  · refine ⟨fun m m' y => ∑ l, b.coord m (X c l y) * b.coord m' (X c l y), fun m m' =>
      ContDiffOn.sum fun l _ => (hc c m l).mul (hc c m' l), fun m m' y _ p q => ?_,
      fun y hy p hp => ?_⟩
    · have h := congrArg (fun A : V →L[ℝ] V => A p) (FrameDiracType.sum_smul_comp_add_comp hcl
        (fun l => b.coord m (X c l y)) fun l => b.coord m' (X c l y))
      have h1 := FrameDiracType.inner_sum_smul_skew hskew
      have h2 : ∀ f g : Fin n → ℝ, ⟪(∑ l, f l • σ l) p, (∑ l, g l • σ l) q⟫ =
          -⟪(∑ l, g l • σ l) ((∑ l, f l • σ l) p), q⟫ := fun f g => by rw [h1 g, neg_neg]
      rw [h2, h2, ← neg_add, ← inner_add_left, add_comm]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply] at h
      rw [h]
      simp [real_inner_smul_left]
    · obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField (T.index (c : T.Base))
        (Refined.toBase (c : T.Base)) (Refined.extChartAt_target_subset _ hy)
        (Refined.toBase_symm_mem _ hy)
      have h := sum_sum_coord_mul_pos b B hp
      simp only [hB] at h
      exact h

end MetricBundle

end FurtherProofs.InstantonKnot

end
