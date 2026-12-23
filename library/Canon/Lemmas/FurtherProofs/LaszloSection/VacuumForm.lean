/-
The logarithmic derivatives of the values of a vacuum.
-/
import Canon.Lemmas.FurtherProofs.LaszloSection.GluingForm

/-!
# The form of a vacuum

The bundle of a representation on the conjugate of the curve of a point of Teichmüller space is
glued by a word, and a matrix function holomorphic off the marked point has the periods of a tangent
cocycle.  The linear form of the gluing at this function, divided by the value of a vacuum at the
orbit vector of the word, depends on the vacuum, the representation and the cocycle only.

## Main definitions

* `FurtherProofs.LaszloSection.IsFrameExpansion`: expansions of the frame of a gluing.
* `FurtherProofs.LaszloSection.IsPeriodExpansion`: expansions of functions with given periods.
* `FurtherProofs.LaszloSection.vacuumForm`: the quotient.

## Main results

* `FurtherProofs.LaszloSection.gluingForm_eq_mul_of_holomorphic`: functions with periods that
  differ by those of a holomorphic function.
* `FurtherProofs.LaszloSection.gluingForm_eq_vacuumForm_mul`: the quotient is the same for all
  gluings.
-/

open FlatConnection LaszloLoops LaszloRoute Matrix QuantumRep.SUn Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {g N : ℕ}

/-- The matrix `P` expands at the marked point the frame of a gluing by the word `w` of the bundle
with the multipliers `R` on the conjugate of the curve of `h`. -/
def IsFrameExpansion (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) (w : List (RootFactor N))
    (P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)) : Prop :=
  ∃ (r : ℝ) (A B : ℂ → Matrix (Fin N) (Fin N) ℂ), 0 < r ∧
    IsGluingData (mirrorMarking h) R w r A B ∧ IsMatrixExpansion P.1 fun s => A (Complex.I + s)

/-- The matrix `X` expands at the marked point a matrix function with the periods `c`, twisted by
the matrices `R`. -/
def IsPeriodExpansion (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (R c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ)
    (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) : Prop :=
  ∃ α, HasPeriods h R c α ∧ IsMatrixExpansion X fun s => α (Complex.I + s)

/-- The quotient of the linear form of a gluing of the bundle with the multipliers `R`, at a
function with the periods `c`, by the value of the vacuum `φ`. -/
def vacuumForm (hN : 2 ≤ N) {K : ℕ} (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (φ : Module.Dual ℂ (vacuumModule hN K)) (R c : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  haveI : NeZero N := ⟨by omega⟩
  Classical.epsilon fun b => ∃ w P X, IsFrameExpansion h R w P ∧ IsPeriodExpansion h R c X ∧
    φ (loopOrbitVector hN K w) ≠ 0 ∧
      gluingForm hN P w φ ((P⁻¹).1 * X * P.1) = b * φ (loopOrbitVector hN K w)

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {R c c' : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)}
  {P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
  {X X' : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}

/-- Differences expand differences. -/
theorem isMatrixExpansion_sub {F F' : ℂ → Matrix (Fin N) (Fin N) ℂ} (hX : IsMatrixExpansion X F)
    (hX' : IsMatrixExpansion X' F') : IsMatrixExpansion (X - X') fun s => F s - F' s :=
  fun i j => expansionPairs.sub_mem (x := (X i j, fun s => F s i j))
    (y := (X' i j, fun s => F' s i j)) (hX i j) (hX' i j)

/-- Multiples expand multiples. -/
theorem isMatrixExpansion_smul {F : ℂ → Matrix (Fin N) (Fin N) ℂ} (hX : IsMatrixExpansion X F)
    (a : ℂ) : IsMatrixExpansion (a • X) fun s => a • F s :=
  fun i j => (hX i j).smul_series a

/-- Numbers commute with products of matrices of series. -/
theorem mul_smul_mul (a : ℂ) (X Y Z : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
    Y * a • X * Z = a • (Y * X * Z) := by
  have h (X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)) :
      a • X = Matrix.scalar (Fin N) (HahnSeries.C a) * X := by
    ext1 i j
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, Matrix.smul_apply, HahnSeries.C_mul_eq_smul]
  rw [h, h, ← mul_assoc Y, ← (Matrix.scalar_commute _ (Commute.all _) Y).eq, mul_assoc _ Y,
    mul_assoc]

/-- The frame is holomorphic at the marked point after multiplication with the word. -/
theorem IsFrameExpansion.mul_wordSeries_mem (hP : IsFrameExpansion h R w P) :
    P * wordSeries w ∈ regularLoops N := by
  obtain ⟨r, A, B, hr, hAB, hPA⟩ := hP
  choose c hc hc0 using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt
    ((hAB.differentiableOn_disc i j).analyticAt (Metric.ball_mem_nhds 0 hr))
  have h1 : (P * wordSeries w).1 = Matrix.of c := by
    refine Matrix.ext fun i j => LaurentSeries.IsExpansionAtZero.eq_series
      ((hPA.mul (isMatrixExpansion_loopMatrix w)) i j) ((hc i j).of_eventuallyEq ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
      with s hs hs'
    rw [hAB.eq_mul s hs' hs]
  rw [mem_regularLoops_iff, h1]
  exact hc0

/-- **Functions with periods that differ by those of a holomorphic function.** -/
theorem gluingForm_eq_mul_of_holomorphic [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N)
    (hh : IsTeichmullerPoint h) (hR : ∀ x, R x * star (R x) = 1) {K : ℕ}
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    (hP : IsFrameExpansion h R w P) (hX : IsPeriodExpansion h R c X)
    (hX' : IsPeriodExpansion h R c' X') {H : ℂ → Matrix (Fin N) (Fin N) ℂ} {a : ℂ}
    (hH : DifferentiableOn ℂ H upperHalfPlaneSet)
    (hHc : HasPeriods h R (fun x => c' x - a • c x) H) :
    gluingForm hN P w φ ((P⁻¹).1 * X' * P.1) = a * gluingForm hN P w φ ((P⁻¹).1 * X * P.1) := by
  have hP0 := hP.mul_wordSeries_mem
  obtain ⟨r, A, B, hr, hAB, hPA⟩ := hP
  obtain ⟨α, hα, hXα⟩ := hX
  obtain ⟨α', hα', hXα'⟩ := hX'
  have hI : upperHalfPlaneSet ∈ 𝓝 Complex.I :=
    isOpen_upperHalfPlaneSet.mem_nhds (by simp [upperHalfPlaneSet])
  have hHe : ∀ i j, AnalyticAt ℂ (fun s => H (Complex.I + s) i j) 0 := fun i j => by
    have h1 : AnalyticAt ℂ (fun z => H z i j) (Complex.I + 0) := by
      rw [add_zero]
      exact (differentiableOn_pi.1 (differentiableOn_pi.1 hH i) j).analyticAt hI
    exact h1.fun_comp (by fun_prop)
  choose y hy hy0 using fun i j => LaurentSeries.exists_isExpansionAtZero_of_analyticAt (hHe i j)
  have hY : IsMatrixExpansion (Matrix.of y) fun s => H (Complex.I + s) := hy
  let f : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z =>
    (A z).adjugate * (α' z - a • α z - H z) * A z
  have hf : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => f z i j := by
    refine fun i j => ⟨?_, fun x z hz => congrFun (congrFun (?_ : f _ = f _) i) j⟩
    · have h1 := fun i j => differentiableOn_adjugate hAB.isHolomorphicOffOrbit i j
      simp only [IsHolomorphicOffOrbit, f, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply]
      exact DifferentiableOn.fun_sum fun l _ => (DifferentiableOn.fun_sum fun k _ =>
        (h1 i k).fun_mul (((hα'.isHolomorphicOffOrbit k l).fun_sub
          ((hα.isHolomorphicOffOrbit k l).const_smul a)).fun_sub
            (hHc.isHolomorphicOffOrbit k l))).fun_mul (hAB.isHolomorphicOffOrbit l j)
    · have hz' : ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) ∉
          markedOrbit (mirrorMarking h) := fun hm =>
        hz ((smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
      have hR1 : (R x).adjugate * R x = 1 := by
        have h2 := hAB.det_eq_one _ hz'
        rw [hAB.map_generator x z hz, Matrix.det_mul, hAB.det_eq_one z hz, mul_one] at h2
        rw [Matrix.adjugate_mul, h2, one_smul]
      have hR2 : star (R x) * R x = 1 := mul_eq_one_comm.1 (hR x)
      simp only [f]
      rw [hAB.map_generator x z hz, hα.map_generator x z hz, hα'.map_generator x z hz,
        hHc.map_generator x z hz, Matrix.adjugate_mul_distrib]
      calc _ = (A z).adjugate * ((R x).adjugate * R x) * (α' z - a • α z - H z) *
            (star (R x) * R x) * A z := by
            simp only [smul_add, mul_sub, sub_mul, mul_assoc, mul_add, add_mul, Matrix.mul_smul,
              Matrix.smul_mul]
            abel
        _ = _ := by rw [hR1, hR2, mul_one, mul_one]
  have hfX : IsMatrixExpansion ((P⁻¹).1 * (X' - a • X - Matrix.of y) * P.1)
      fun s => f (Complex.I + s) := by
    rw [show (P⁻¹).1 = P.1.adjugate from Matrix.SpecialLinearGroup.coe_inv P]
    exact (hPA.adjugate.mul (isMatrixExpansion_sub (isMatrixExpansion_sub hXα'
      (isMatrixExpansion_smul hXα a)) hY)).mul hPA
  have h1 := gluingForm_eq_zero_of_isRegular hN hg hh hAB hPA hφ hf hfX
  have h2 := gluingForm_conj_eq_zero hN (φ := φ) hP0 (X := Matrix.of y) hy0
  rw [mul_sub, sub_mul, map_sub, h2, sub_zero, mul_sub, sub_mul, map_sub, sub_eq_zero] at h1
  rw [h1, mul_smul_mul, map_smul, smul_eq_mul]

/-- **The form of a vacuum** gives the linear forms of all gluings of a bundle. -/
theorem gluingForm_eq_vacuumForm_mul [NeZero N] (hg : 2 ≤ g) (hN : 2 ≤ N)
    (hh : IsTeichmullerPoint h) (hR : ∀ x, R x * star (R x) = 1) {K : ℕ}
    {φ : Module.Dual ℂ (vacuumModule hN K)} (hφ : φ ∈ vacuaFibre hN K (mirrorMarking h))
    (hP : IsFrameExpansion h R w P) (hX : IsPeriodExpansion h R c X)
    (h0 : φ (loopOrbitVector hN K w) ≠ 0) : gluingForm hN P w φ ((P⁻¹).1 * X * P.1) =
      vacuumForm hN h φ R c * φ (loopOrbitVector hN K w) := by
  obtain ⟨w', P', X', hP', hX', -, hb⟩ := Classical.epsilon_spec (p := fun b => ∃ w P X,
    IsFrameExpansion h R w P ∧ IsPeriodExpansion h R c X ∧ φ (loopOrbitVector hN K w) ≠ 0 ∧
      gluingForm hN P w φ ((P⁻¹).1 * X * P.1) = b * φ (loopOrbitVector hN K w))
    ⟨_, w, P, X, hP, hX, h0, (div_mul_cancel₀ _ h0).symm⟩
  have h1 := gluingForm_eq_mul_of_holomorphic hg hN hh hR hφ hP' hX' hX (H := 0) (a := 1)
    (differentiableOn_const _) ⟨fun i j => differentiableOn_const _, fun x z _ => by simp⟩
  obtain ⟨r, A, B, hr, hAB, hPA⟩ := hP
  obtain ⟨r', A', B', hr', hAB', hPA'⟩ := hP'
  obtain ⟨χ, -, hχ⟩ := gluingForm_eq_pow_mul hN hg hh hr' hr hAB' hAB hPA' hPA
  rw [(hχ K φ hφ).2, (hχ K φ hφ).1, h1, one_mul, hb, mul_left_comm]
  rfl

end FurtherProofs.LaszloSection
