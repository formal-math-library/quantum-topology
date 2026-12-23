/-
Invariant readings between the frames of two configurations.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Entry
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Equations
import Canon.Lemmas.Gauge.SeifertFlow.CrossingKernel.Planar
import Canon.Lemmas.Gauge.SeifertFlow.ContactInvariant

/-!
# Invariant readings

A periodic reading with no twisted derivative along the fibre vanishes in the entries whose fibre
components differ by no integer, and is in the others the fibre phase times its entry on the slice
`φ = 0`. There the twisted derivative along the base is the covariant derivative of the shifted
difference of the two lines.

* `Gauge.SeifertFlow.entryLine`, `Gauge.SeifertFlow.sliceEntry`: the line and the entry.
* `Gauge.SeifertFlow.IsInvariantReading`: the readings.
* `Gauge.SeifertFlow.IsInvariantReading.frameEntry_eq`, `frameEntry_eq_zero`: their entries.
* `Gauge.SeifertFlow.frameEntry_chartDeriv_of_exp`: the derivative along the base.
* `Gauge.SeifertFlow.isInvariantReading_chartValue`, `isInvariantReading_chartFunction`,
  `isInvariantReading_chartLift`: the readings of a pair killed by the Lie derivative.
-/

open Set Function Filter Topology Manifold3.SeifertBlocks
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

/-- The integers of the line between the lines `i` and `j`, shifted by `k` along the fibre. -/
def entryLine (α : Fin 3 → ℤ) (n n' : Fin 3 → Fin 2 → ℤ) (k : ℤ) (i j : Fin 2) (l : Fin 3) : ℤ :=
  n l i - n' l j + k * α l

/-- Between lines whose fibre components differ by `k` the form of the line is the connection form
of the shifted difference on the base and `k` along the fibre. -/
theorem entryForm_eq {α : Fin 3 → ℤ} (β : Fin 3 → ℤ) (n n' : Fin 3 → Fin 2 → ℤ)
    {c c' : Fin 2 → ℝ} {k : ℤ} {i j : Fin 2} (h : c i - c' j = k) (z : ℂ) (v : ℝ × ℂ) :
    entryForm α β n n' c c' i j z v =
      k * v.1 + connectionForm (entryLine α n n' k i j) β z v.2 := by
  simp only [entryForm, h, entryLine, connectionForm, sum_apply, _root_.smul_apply, smul_eq_mul,
    mul_add, Finset.mul_sum, Int.cast_add, Int.cast_sub, Int.cast_mul]
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine congrArg ((k : ℝ) * v.1 + ·) (Finset.sum_congr rfl fun l _ => ?_)
  ring

/-- The entry `(i, j)` of a reading on the slice `φ = 0`, zero at the punctures. -/
def sliceEntry (G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (ℝ × ℂ → MatrixValues) →ₗ[ℝ] ℂ → ℂ where
  toFun s := ({0, 1}ᶜ : Set ℂ).indicator fun z => frameEntry (G (0, z)) (G' (0, z)) i j (s (0, z))
  map_add' s t := by
    rw [← indicator_add']
    exact congrArg _ (funext fun z => map_add _ _ _)
  map_smul' r s := funext fun z => by
    by_cases h : z ∈ ({0, 1}ᶜ : Set ℂ)
    · simp [indicator_of_mem h]
    · simp [indicator_of_notMem h]

/-- The entry on the slice off the punctures. -/
theorem sliceEntry_apply (G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2)
    (s : ℝ × ℂ → MatrixValues) {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    sliceEntry G G' i j s z = frameEntry (G (0, z)) (G' (0, z)) i j (s (0, z)) :=
  indicator_of_mem hz fun y => frameEntry (G (0, y)) (G' (0, y)) i j (s (0, y))

/-- The entry on the slice at a puncture. -/
theorem sliceEntry_of_notMem (G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2)
    (s : ℝ × ℂ → MatrixValues) {z : ℂ} (hz : z ∉ ({0, 1}ᶜ : Set ℂ)) :
    sliceEntry G G' i j s z = 0 :=
  indicator_of_notMem hz fun y => frameEntry (G (0, y)) (G' (0, y)) i j (s (0, y))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- A smooth periodic reading with no twisted derivative along the fibre. -/
structure IsInvariantReading (B : Manifold3.SeifertBlocks o α β a b)
    (Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues))
    (s : ℝ × ℂ → MatrixValues) : Prop where
  /-- The reading is differentiable on the chart. -/
  differentiableAt : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → DifferentiableAt ℝ s p
  /-- The reading is periodic. -/
  periodic : ∀ φ z, z ∈ ({0, 1}ᶜ : Set ℂ) → s (φ + 2 * Real.pi, z) = s (φ, z)
  /-- The twisted derivative along the fibre vanishes. -/
  invariant : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1}ᶜ : Set ℂ) → chartDeriv B Φ s p ((1 : ℝ), 0) = 0

variable {B : Manifold3.SeifertBlocks o α β a b} {n n' : Fin 3 → Fin 2 → ℤ} {c c' : Fin 2 → ℝ}
  {G G' : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ}

section Entries

variable (hG : IsPantsFrame α β a b n G) (hG' : IsPantsFrame α β a b n' G')
  {f f' : skewHermitianForms (𝓡 3) M} (hf : HasReading B G (lineForm α β n c) f.1)
  (hf' : HasReading B G' (lineForm α β n' c') f'.1) {s : ℝ × ℂ → MatrixValues}

include hG hG' in
/-- The entries of a differentiable reading are differentiable. -/
theorem differentiableAt_frameEntry {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ))
    (hs : DifferentiableAt ℝ s p) (i j : Fin 2) :
    DifferentiableAt ℝ (fun q => frameEntry (G q) (G' q) i j (s q)) p := by
  have hn : (univ : Set ℝ) ×ˢ ({0, 1} : Set ℂ)ᶜ ∈ 𝓝 p :=
    (isOpen_univ.prod (toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl).mem_nhds ⟨trivial, hp⟩
  exact ((LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℝ ℂ i j : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℂ)).differentiableAt).comp p
      ((((hG.contDiffOn.contDiffAt hn).differentiableAt (by simp)).star.mul
        (valueMatrix.toContinuousLinearMap.differentiableAt.comp p hs)).mul
          ((hG'.contDiffOn.contDiffAt hn).differentiableAt (by simp)))

include hG hG' in
/-- The entries on the slice of a differentiable reading are differentiable. -/
theorem differentiableAt_sliceEntry {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ))
    (hs : DifferentiableAt ℝ s ((0 : ℝ), z)) (i j : Fin 2) :
    DifferentiableAt ℝ (sliceEntry G G' i j s) z :=
  ((differentiableAt_frameEntry hG hG' (p := ((0 : ℝ), z)) hz hs i j).comp z
    ((differentiableAt_const (0 : ℝ)).prodMk differentiableAt_id)).congr_of_eventuallyEq
      (eventually_of_mem ((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.mem_nhds hz)
        fun _ hy => sliceEntry_apply G G' i j s hy)

include hG hG' hf hf' in
/-- **Along the base.** An entry which is the fibre phase of `k` times `y` has as twisted
derivative the phase times the covariant derivative of `y`. -/
theorem frameEntry_chartDeriv_of_exp {i j : Fin 2} {k : ℤ} (hk : c i - c' j = k) {y : ℂ → ℂ}
    {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) (hs : DifferentiableAt ℝ s p)
    (hy : DifferentiableAt ℝ y p.2)
    (h : ∀ q : ℝ × ℂ, q.2 ∈ ({0, 1}ᶜ : Set ℂ) → frameEntry (G q) (G' q) i j (s q) =
      Complex.exp (-(k * q.1 : ℝ) * Complex.I) * y q.2) (v : ℝ × ℂ) :
    frameEntry (G p) (G' p) i j (chartDeriv B (matrixPair (𝓡 3) M (f, f')).1 s p v) =
      Complex.exp (-(k * p.1 : ℝ) * Complex.I) *
        covariantDeriv (connectionForm (entryLine α n n' k i j) β) y p.2 v.2 := by
  have hev : (fun q => frameEntry (G q) (G' q) i j (s q)) =ᶠ[𝓝 p]
      fun q => Complex.exp (-(k * q.1 : ℝ) * Complex.I) * y q.2 :=
    eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hp) h
  have hd : HasFDerivAt (fun q : ℝ × ℂ => Complex.exp (-(k * q.1 : ℝ) * Complex.I) * y q.2) _ p :=
    (((Complex.ofRealCLM.hasFDerivAt.comp p
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_mul (k : ℝ))).neg).mul_const
        Complex.I).cexp.mul (hy.hasFDerivAt.comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  rw [frameEntry_chartDeriv hG hG' hf hf' hp hs, hev.fderiv_eq, hev.eq_of_nhds, hd.fderiv,
    covariantDeriv_apply, entryForm_eq β n n' hk]
  simp
  ring

include hG hG' hf hf' in
/-- An invariant reading turns along each fibre with the difference of the fibre components. -/
theorem IsInvariantReading.deriv_frameEntry
    (hs : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 s) {z : ℂ}
    (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) (i j : Fin 2) :
    (Differentiable ℝ fun φ : ℝ => frameEntry (G (φ, z)) (G' (φ, z)) i j (s (φ, z))) ∧
      ∀ φ : ℝ, deriv (fun φ : ℝ => frameEntry (G (φ, z)) (G' (φ, z)) i j (s (φ, z))) φ +
        ((c i - c' j : ℝ) : ℂ) * Complex.I *
          frameEntry (G (φ, z)) (G' (φ, z)) i j (s (φ, z)) = 0 := by
  have hd : ∀ φ : ℝ, HasDerivAt (fun φ : ℝ => frameEntry (G (φ, z)) (G' (φ, z)) i j (s (φ, z)))
      (fderiv ℝ (fun q => frameEntry (G q) (G' q) i j (s q)) (φ, z) ((1 : ℝ), (0 : ℂ))) φ :=
    fun φ => by
      have h1 : HasDerivAt (fun ψ : ℝ => ((ψ, z) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) φ :=
        (hasDerivAt_id φ).prodMk (hasDerivAt_const φ z)
      exact ((differentiableAt_frameEntry hG hG' (p := (φ, z)) hz
        (hs.differentiableAt (φ, z) hz) i j).hasFDerivAt).comp_hasDerivAt φ h1
  refine ⟨fun φ => (hd φ).differentiableAt, fun φ => ?_⟩
  have h := frameEntry_chartDeriv hG hG' hf hf' (p := (φ, z)) hz (hs.differentiableAt _ hz) i j
    ((1 : ℝ), (0 : ℂ))
  rw [hs.invariant (φ, z) hz, map_zero] at h
  rw [(hd φ).deriv]
  simp only [entryForm, map_zero, add_zero, mul_one] at h
  exact h.symm

include hG hG' hf hf' in
/-- **An integral entry.** It is the fibre phase times the entry on the slice. -/
theorem IsInvariantReading.frameEntry_eq
    (hs : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 s) {i j : Fin 2} {k : ℤ}
    (hk : c i - c' j = k) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    frameEntry (G p) (G' p) i j (s p) =
      Complex.exp (-(k * p.1 : ℝ) * Complex.I) * sliceEntry G G' i j s p.2 := by
  obtain ⟨hd, he⟩ := hs.deriv_frameEntry hG hG' hf hf' hp i j
  rw [hk] at he
  rw [sliceEntry_apply G G' i j s hp]
  exact eq_exp_mul_of_fibre hd he p.1

include hG hG' hf hf' in
/-- **An entry without integral difference.** It vanishes. -/
theorem IsInvariantReading.frameEntry_eq_zero
    (hs : IsInvariantReading B (matrixPair (𝓡 3) M (f, f')).1 s) {i j : Fin 2}
    (hk : ∀ k : ℤ, c i - c' j ≠ k) {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1}ᶜ : Set ℂ)) :
    frameEntry (G p) (G' p) i j (s p) = 0 := by
  obtain ⟨hd, he⟩ := hs.deriv_frameEntry hG hG' hf hf' hp i j
  refine eq_zero_of_fibre hd he (fun φ => ?_) hk p.1
  rw [hG.periodic φ p.2 hp, hG'.periodic φ p.2 hp, hs.periodic φ p.2 hp]

end Entries

/-- A one-form read on constant vectors is periodic. -/
theorem chartValue_periodic (hβ : ∀ i, 0 < β i) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] W) (u : ℝ × ℂ) (φ : ℝ)
    {z : ℂ} (hz : z ∈ ({0, 1}ᶜ : Set ℂ)) :
    chartValue B η u (φ + 2 * Real.pi, z) = chartValue B η u (φ, z) := by
  have hev : ∀ᶠ q in 𝓝 ((φ, z) : ℝ × ℂ), B.chart (q + (2 * Real.pi, 0)) = B.chart q :=
    eventually_of_mem (((toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl.preimage
      continuous_snd).mem_nhds hz) fun q hq =>
        (B.chart_eq_iff hβ _ q.1 (by simpa using hq) hq).2 ⟨by simp, 1, by simp⟩
  have hT : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) B.chart ((φ, z) + (2 * Real.pi, 0)) :=
    (B.contMDiffAt_chart hβ (by simpa using hz)).mdifferentiableAt (by simp)
  have key : ∀ x y : M, x = y → ∀ w : EuclideanSpace ℝ (Fin 3),
      (η x : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] W) ![w] =
        (η y : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] W) ![w] := by
    rintro x _ rfl w
    rfl
  have h : chartValue B η u ((φ, z) + (2 * Real.pi, 0)) = chartValue B η u (φ, z) :=
    (congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
      (η _ : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] W) ![w])
        (mfderiv_add_right hev hT u)).trans (key _ _ hev.self_of_nhds _)
  simpa using h

variable (hβ : ∀ i, 0 < β i)
  {Φ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] (MatrixValues →L[ℝ] MatrixValues)}
  (hF : ∀ (x : M) (v : TangentSpace (𝓡 3) x),
    twistedCurvature Φ x ((B.fibreData hβ).field x) v = 0)
  (hΦ : Manifold.IsSmoothForm (𝓡 3) Φ)
  {v : valuedForms (𝓡 3) M MatrixValues 1 × valuedForms (𝓡 3) M MatrixValues 3}
  (hv : ((B.fibreData hβ).circleCalculus hF hΦ).liePair v = 0)

include hv in
/-- The one-form of an invariant pair on a constant vector. -/
theorem isInvariantReading_chartValue (u : ℝ × ℂ) :
    IsInvariantReading B Φ (chartValue B v.1.1 u) where
  differentiableAt p hp := (contDiffAt_chartValue hβ v.1.2 u hp).differentiableAt (by simp)
  periodic φ _ hz := chartValue_periodic hβ v.1.1 u φ hz
  invariant p hp := by
    rw [← lie_chart hβ hF hΦ v.1 hp u,
      show ((B.fibreData hβ).circleCalculus hF hΦ).lie 0 v.1 = 0 from congrArg Prod.fst hv]
    rfl

include hv in
/-- The function of an invariant pair. -/
theorem isInvariantReading_chartFunction :
    IsInvariantReading B Φ
      (chartFunction B (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).1) where
  differentiableAt p hp :=
    (contDiffAt_chartFunction hβ (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).2
      hp).differentiableAt (by simp)
  periodic φ z hz := by
    have key : ∀ x y : M, x = y →
        (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).1 x ![] =
          (((B.fibreData hβ).circleCalculus hF hΦ).star 3 0 v.2).1 y ![] := by
      rintro x _ rfl
      rfl
    exact key _ _ ((B.chart_eq_iff hβ _ _ hz hz).2 ⟨rfl, 1, by simp⟩)
  invariant p hp := by
    rw [← lieZero_chart hβ hF hΦ _ hp,
      (B.isStarInvariant_fibreData hβ hF hΦ).lieZero_star v.2,
      show ((B.fibreData hβ).circleCalculus hF hΦ).lie 2 v.2 = 0 from congrArg Prod.snd hv,
      map_zero]
    rfl

include hv in
/-- The horizontal components of an invariant pair. -/
theorem isInvariantReading_chartLift (w : ℂ) :
    IsInvariantReading B Φ (chartLift B v.1.1 w) where
  differentiableAt p hp := differentiableAt_chartLift hβ v.1.2 w hp
  periodic φ z hz := by
    simp only [chartLift, chartValue_periodic hβ v.1.1 _ φ hz]
  invariant p hp := by
    have h := chartDeriv_chartValue_lift (B := B) (Φ := Φ) hβ v.1.2 w hp ((1 : ℝ), 0)
    rw [(isInvariantReading_chartValue hβ hF hΦ hv _).invariant p hp, map_zero,
      _root_.zero_apply, zero_smul, add_zero] at h
    exact h.symm

end Gauge.SeifertFlow

end
