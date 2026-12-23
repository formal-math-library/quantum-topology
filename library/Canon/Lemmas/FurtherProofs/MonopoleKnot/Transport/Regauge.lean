/-
Pairs of a one-form and a spinor in turned frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Regauge
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.GaugeEquation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Gauge

/-!
# Pairs in turned frames

The frames at the points of a four-manifold and the identifications of the spinors are turned.  The
pairs of a one-form and a spinor form the same bundle in other frames.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpinTurn.pair`: a pair in the turned frames.
* `FurtherProofs.MonopoleKnot.SpinTurn.target`: a value of the equations in the turned frames.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.pairs_regauge`: the bundle of pairs.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4}

namespace SpinTurn

variable (A : SpinTurn M) (x : M)

theorem matrix_mul_transpose : A.matrix x * (A.matrix x)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (A.mem x)).1

/-- A pair at a point in the turned frames. -/
def pair : PairSpace ≃ₗᵢ[ℝ] PairSpace :=
  (rotateForm (A.matrix x) (A.matrix_mul_transpose x)).withLpProdCongr 2
    (Unitary.mulLeft ℝ ℍ[ℝ] (A.left x))

/-- A value of the equations at a point in the turned frames. -/
def target : PairSpace ≃ₗᵢ[ℝ] PairSpace :=
  (rotateForm (PropertyP.valueTurn (A.matrix x))
    (valueTurn_mul_transpose (A.mem x))).withLpProdCongr 2 (Unitary.mulLeft ℝ ℍ[ℝ] (A.right x))

end SpinTurn

/-- Bundles with the same gauges and connections are equal. -/
private theorem metricBundle_ext {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F F' : MetricBundle T V} (h : ∀ k x p, F.turn k x p = F'.turn k x p)
    (h' : ∀ k i x p, F.form k i x p = F'.form k i x p) : F = F' := by
  have h1 : F.turn = F'.turn := funext₂ fun k x => LinearIsometryEquiv.ext (h k x)
  have h2 : F.form = F'.form := funext₂ fun k i => funext fun x => LinearMap.ext (h' k i x)
  obtain ⟨⟩ := F
  obtain ⟨⟩ := F'
  subst h1 h2
  rfl

namespace SpincBundle

variable [CompleteSpace E] (S : SpincBundle T) (A : SpinTurn M)

/-- The gauges of pairs in the turned frames. -/
theorem turn_pairs_regauge (k : T.Index) (x : M) (p : PairSpace) :
    (S.regauge A).pairs.turn k x p = S.pairs.turn k x ((A.pair x).symm p) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  exact (sum_smul_sum_smul (T.turn k x) (A.matrix x)ᵀ (fun j => p.fst j) i).symm

/-- The gauges of values of the equations in the turned frames. -/
theorem turn_targets_regauge (k : T.Index) (x : M) (p : PairSpace) :
    (S.regauge A).targets.turn k x p = S.targets.turn k x ((A.target x).symm p) := by
  refine ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) rfl)
  have h1 : PropertyP.valueTurn (T.turn k x * (A.matrix x)ᵀ) =
      PropertyP.valueTurn (T.turn k x) * (PropertyP.valueTurn (A.matrix x))ᵀ := by
    have h2 := valueTurn_mul (mul_mem (T.turn_mem k x) (transpose_mem (A.mem x))) (A.mem x)
    rw [Matrix.mul_assoc, transpose_mul_of_mem (A.mem x), mul_one] at h2
    rw [h2, Matrix.mul_assoc, valueTurn_mul_transpose (A.mem x), mul_one]
  refine Eq.trans ?_ (sum_smul_sum_smul (PropertyP.valueTurn (T.turn k x))
    (PropertyP.valueTurn (A.matrix x))ᵀ (fun j => p.fst j) i).symm
  rw [← h1]
  rfl

theorem measurable_turn_pair (k : T.Index) (p : PairSpace) :
    @Measurable M PairSpace (borel M) (borel PairSpace) fun x =>
      S.pairs.turn k x ((A.pair x).symm p) :=
  (funext fun x => S.turn_pairs_regauge A k x p : _ = _) ▸ (S.regauge A).pairs.measurable_turn k p

/-- The connection on one-forms in the turned frames. -/
private theorem form_forms_regauge (k : T.Index) (i : Fin 4) (x : M)
    (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    (MetricBundle.trivial (T.regauge A.matrix A.mem A.measurable_matrix) ℝ).forms.form k i x a =
      ∑ l, A.matrix x i l • (MetricBundle.trivial T ℝ).forms.form k l x a := by
  refine PiLp.ext fun j => ?_
  have h (T : MetricFrame I M 4) (k : T.Index) (i : Fin 4) :
      (MetricBundle.trivial T ℝ).forms.form k i x a j = -(T.connection k i x).mulVec a j := by
    rw [MetricBundle.forms_form_apply]
    simp [Matrix.mulVec, dotProduct]
  rw [ofLp_sum, Finset.sum_apply]
  refine (h _ _ _).trans ?_
  simp only [PiLp.smul_apply, h, connection_regauge, Matrix.sum_mulVec, Matrix.smul_mulVec,
    Finset.sum_apply, Pi.smul_apply, smul_neg, Finset.sum_neg_distrib]

/-- The bundle of pairs in the turned frames. -/
theorem pairs_regauge : (S.regauge A).pairs =
    S.pairs.regauge A.mem A.measurable_matrix A.pair (S.measurable_turn_pair A) :=
  metricBundle_ext (S.turn_pairs_regauge A) fun k i x p => by
    have h1 : (∑ l, A.matrix x i l • S.pairs.form k l x) p =
        ∑ l, A.matrix x i l • S.pairs.form k l x p := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    let q (l : Fin 4) : PairSpace := A.matrix x i l • S.pairs.form k l x p
    refine Eq.trans (ofLp_injective 2 (Prod.ext ?_ ?_)) h1.symm
    · exact (form_forms_regauge (T := T) A k i x p.fst).trans
        (map_sum (fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) q Finset.univ).symm
    · refine Eq.trans ?_ (map_sum (sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]) q Finset.univ).symm
      exact LinearMap.sum_apply Finset.univ (fun l => A.matrix x i l • S.plus.form k l x) p.snd

end SpincBundle

end FurtherProofs.MonopoleKnot
