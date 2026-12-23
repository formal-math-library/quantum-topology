/-
The first Pontryagin form of a bundle with fibre `ℝ³`, in a frame.
-/
import Canon.InstantonFloer.Admissible.UniversalClass
import Canon.Lemmas.GaugeAnalysis.WebFrameAlgebra
import Canon.Lemmas.Manifold.ChernWeil.FrameForms
import Canon.Lemmas.Manifold.ChernWeil.TraceForm

/-!
# The first Pontryagin form in a frame

Take a connection on a bundle with fibre `ℝ³` whose curvature is skew in a frame.  There `-1/4`
times the Chern-Weil form of `-tr X² / 8π²` is written with the inner product of `so(3)`.  For the
curvature of a universal connection these are the functions and the two-forms from which the classes
of points and surfaces are made.

## Main results

* `InstantonFloer.Admissible.chernWeilForm_eq_slantFunction`: on four vectors of the parameters.
* `InstantonFloer.Admissible.chernWeilForm_eq_slantTwoForm`: on two of them and two of the fibre.
-/

open Bundle Module MvPolynomial InstantonWeb
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace InstantonFloer.Admissible

/-- The trace of a product whose first factor is skew. -/
theorem trace_mul_of_skew {R : End3} (hR : star R = -R) (S : End3) :
    LinearMap.trace ℝ _ ((R * S : End3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) =
      -(2 * innerEnd R S) := by
  have h : star R * S = -(R * S) := by rw [hR, neg_mul]
  rw [GaugeAnalysis.innerEnd_eq_trace, h, mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact (neg_eq_iff_eq_neg.2 (map_neg (LinearMap.trace ℝ _) _)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B] [T2Space B] {ι : Type*}
  {Z : VectorBundleCore ℝ B (EuclideanSpace ℝ (Fin 3)) ι} [Z.IsContMDiff I ∞]
  {cov : CovariantDerivative I (EuclideanSpace ℝ (Fin 3)) Z.Fiber}
  {K : (x : B) → TangentSpace I x [⋀^Fin 2]→L[ℝ] (Z.Fiber x →L[ℝ] Z.Fiber x)}
  {η : (q : ℕ) → (x : B) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ}

variable
  (h : cov.IsRealChernWeilForm (C (-(1 / (8 * Real.pi ^ 2))) * ∑ i, ∑ j, X (i, j) * X (j, i) :
    MvPolynomial (Fin 3 × Fin 3) ℝ) η) (hK : ChernWeil.IsCurvature cov K) {k : ι} {x : B}
  (hx : x ∈ Z.baseSet k) {v : Fin 4 → TangentSpace I x}
include h hK hx

/-- **The first Pontryagin form in a frame** in which the curvature has the skew values `R`. -/
theorem neg_quarter_mul_chernWeilForm {R : Fin 4 → Fin 4 → End3}
    (hR : ∀ l m, l < m → ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v l, v m] z) =
      R l m (Z.coordChange (Z.indexAt x) k x z)) (hs : ∀ m, star (R 0 m) = -R 0 m) :
    -(1 / 4) * η 4 x v = -(1 / (8 * Real.pi ^ 2)) * (innerEnd (R 0 1) (R 2 3) -
      innerEnd (R 0 2) (R 1 3) + innerEnd (R 0 3) (R 1 2)) := by
  have ht {m l' m' : Fin 4} (h1 : 0 < m) (h2 : l' < m') : LinearMap.trace ℝ (Z.Fiber x)
      (K x ![v 0, v m] * K x ![v l', v m'] : Z.Fiber x →L[ℝ] Z.Fiber x) =
        -(2 * innerEnd (R 0 m) (R l' m')) := by
    rw [← trace_mul_of_skew (hs m)]
    let e : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearEquiv.ofLinearMap
      (Z.coordChange (Z.indexAt x) k x).toLinearMap (Z.coordChange k (Z.indexAt x) x).toLinearMap
      (LinearMap.ext fun z => (Z.coordChange_comp k _ k x ⟨⟨hx, Z.mem_baseSet_at x⟩, hx⟩ z).trans
        (Z.coordChange_self k x hx z))
      (LinearMap.ext fun z => (Z.coordChange_comp _ k _ x
        ⟨⟨Z.mem_baseSet_at x, hx⟩, Z.mem_baseSet_at x⟩ z).trans
          (Z.coordChange_self _ x (Z.mem_baseSet_at x) z))
    let f : Module.End ℝ (EuclideanSpace ℝ (Fin 3)) :=
      (K x ![v 0, v m] * K x ![v l', v m'] : Z.Fiber x →L[ℝ] Z.Fiber x).toLinearMap
    refine (LinearMap.trace_conj' f e).symm.trans (congrArg _ (LinearMap.ext fun z => ?_))
    exact (hR 0 m h1 _).trans (congrArg (R 0 m) ((hR l' m' h2 _).trans
      (congrArg (R l' m') (e.apply_symm_apply z))))
  rw [h.trace_apply hK, ht (by decide) (by decide), ht (by decide) (by decide),
    ht (by decide) (by decide)]
  ring

variable {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] {A : BifoldAtlas 3 I' M (∅ : Set M)}
  {P : BifoldBundle A} {i : A.Index} {y : Coord 3}

/-- **The first Pontryagin form on four vectors of the parameters**, with the vertical curvatures
`γ`. -/
theorem chernWeilForm_eq_slantFunction {γ : Fin 4 → Fin 4 → FrameZeroForm A}
    (hγ : ∀ l m, P.IsZeroForm (γ l m))
    (hR : ∀ l m, l < m → ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v l, v m] z) =
      γ l m i y (Z.coordChange (Z.indexAt x) k x z)) :
    -(1 / 4) * η 4 x v = slantFunction γ i y := by
  rw [neg_quarter_mul_chernWeilForm h hK hx (R := fun l m => γ l m i y) hR
    fun m => (hγ 0 m).2.2.1 i y, slantFunction]

/-- **The first Pontryagin form on two vectors of the parameters and two of the fibre**, with the
horizontal vectors `b` and `c` of vertical curvature `γ`. -/
theorem chernWeilForm_eq_slantTwoForm {B' b c : FrameOneForm A} {γ : FrameZeroForm A}
    (hγ : P.IsZeroForm γ) (hb : P.IsOneForm b) {μ ν : Fin 3}
    (h01 : ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v 0, v 1] z) =
      γ i y (Z.coordChange (Z.indexAt x) k x z))
    (h02 : ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v 0, v 2] z) =
      b i y μ (Z.coordChange (Z.indexAt x) k x z))
    (h03 : ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v 0, v 3] z) =
      b i y ν (Z.coordChange (Z.indexAt x) k x z))
    (h12 : ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v 1, v 2] z) =
      c i y μ (Z.coordChange (Z.indexAt x) k x z))
    (h13 : ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v 1, v 3] z) =
      c i y ν (Z.coordChange (Z.indexAt x) k x z))
    (h23 : ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v 2, v 3] z) =
      curvature B' i y μ ν (Z.coordChange (Z.indexAt x) k x z)) :
    -(1 / 4) * η 4 x v = slantTwoForm B' b c γ i y μ ν := by
  let R : Fin 4 → Fin 4 → End3 := ![![0, γ i y, b i y μ, b i y ν], ![0, 0, c i y μ, c i y ν],
    ![0, 0, 0, curvature B' i y μ ν], 0]
  have hR : ∀ l m, l < m → ∀ z, Z.coordChange (Z.indexAt x) k x (K x ![v l, v m] z) =
      R l m (Z.coordChange (Z.indexAt x) k x z) := by
    intro l m hlm
    fin_cases l <;> fin_cases m <;> first | exact absurd hlm (by decide) | assumption
  have hs (m : Fin 4) : star (R 0 m) = -R 0 m := by
    fin_cases m
    · exact (star_zero End3).trans neg_zero.symm
    · exact hγ.2.2.1 i y
    · exact hb.2.2.1 i y μ
    · exact hb.2.2.1 i y ν
  rw [neg_quarter_mul_chernWeilForm h hK hx hR hs, slantTwoForm]
  show _ * (innerEnd (γ i y) (curvature B' i y μ ν) - innerEnd (b i y μ) (c i y ν) +
    innerEnd (b i y ν) (c i y μ)) = _
  ring

end InstantonFloer.Admissible
