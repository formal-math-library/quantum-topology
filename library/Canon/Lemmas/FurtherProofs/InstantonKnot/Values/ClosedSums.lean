/-
Anti-self-dual connections on closed four-manifolds which have a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Stretching
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ExistsVolume
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.Integral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.OtherParameters
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ClosedPoint
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfaceForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneFactor
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.SphereBivector

/-!
# Closed sums

Let all anti-self-dual connections of a bundle over a closed four-manifold be regular and have the
dimension four.  The integrals of the four-form of a point and of the square of the two-form of a
surface over them are two numbers.  The equation may have a perturbation.

A closed sum is a closed four-manifold with longer and longer necks between two halves with one end
each.  Later its numbers are compared with those of other halves.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.HasNumbers P β p q`: the number `p` of a point and the
  number `q` of two copies of the surface which is dual to `β`.
* `FurtherProofs.InstantonKnot.QuaternionBundle.HasNumbers F β p q`: these numbers without a
  perturbation.
* `FurtherProofs.InstantonKnot.Half I X K ε`: the halves.
* `FurtherProofs.InstantonKnot.Half.HasFlatNumber L x m`: the anti-self-dual connections of
  dimension zero on a half.
* `FurtherProofs.InstantonKnot.ClosedSum I M L R`: the closed sums of two halves.
-/

open scoped Manifold ContDiff Real
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Numbers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- The solutions of the equation of anti-self-duality with the perturbation `P` over a closed
four-manifold are regular and have the dimension four.  With one invariant orientation the integral
over them of the four-form of a point is `p`, for each point, and that of the square of the two-form
of `β` is `q`. -/
structure Perturbation.HasNumbers (P : Perturbation F)
    (β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) (p q : ℝ) : Prop where
  isRegularPoint {A : M → FormSpace} : F.IsSolution P.toFun A → P.IsRegularPoint 4 A
  exists_signs : ∃ o : (P.family Unit).Signs univ, o.IsInvariant ∧
    -(1 / (2 * π ^ 2)) * P.problem.integral univ o.sgn (F.pointClassForm.onPairs Unit) =
      p * T.volume.real univ ∧
    (1 / (4 * π ^ 2)) ^ 2 * P.problem.integral univ o.sgn
      (((F.surfaceForm β).wedge (F.surfaceForm β)).onPairs Unit) = q

/-- The numbers for the anti-self-dual connections of the bundle `F`. -/
abbrev QuaternionBundle.HasNumbers (F : QuaternionBundle T)
    (β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) (p q : ℝ) : Prop :=
  (0 : Perturbation F).HasNumbers β p q

end Numbers

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

/-- A half: the product of a surface and a plane, locally, with a bundle and one end with the slice
`K`, which is late for `ε = 1` and early for `ε = -1`. -/
structure Half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] (K : SliceDatum J) (ε : ℝ) where
  /-- The metric. -/
  frame : MetricFrame I X 4
  exists_hasPlaneFactor : ∃ κ, frame.HasPlaneFactor κ
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  /-- The end. -/
  ends : bundle.Ends (Sum.elim (fun _ : Unit => K) Empty.elim) (Sum.elim (fun _ => ε) Empty.elim)

/-- The limit `x` at the only end. -/
def singleLimit {K : SliceDatum J} (x : K.CriticalClass) :
    ∀ k : Unit ⊕ Empty, (Sum.elim (fun _ => K) Empty.elim k : SliceDatum J).CriticalClass
  | .inl _ => x

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {X Y : Type*} [TopologicalSpace X] [ChartedSpace H₁ X]
  [IsManifold I₁ ∞ X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [ChartedSpace H₁ Y]
  [IsManifold I₁ ∞ Y] [MeasurableSpace Y] [BorelSpace Y] {K : SliceDatum J}

/-- The anti-self-dual connections on the half `L` are regular, and their dimensions are multiples
of four.  Those of dimension zero have the limit `x`, and they have `m` classes. -/
structure Half.HasFlatNumber {ε : ℝ} [I₁.Boundaryless] [T2Space X] [J.Boundaryless]
    (L : Half I₁ X K ε) (x : K.CriticalClass) (m : ℕ) : Prop where
  isRegularUpTo (d : ℤ) : L.ends.IsRegularUpTo 0 d
  four_dvd {A : X → FormSpace} {d : ℤ} : A ∈ L.ends.solutions 0 →
    (0 : Perturbation L.bundle).problem.HasDimension ((), A) d → 4 ∣ d
  solutions_eq_empty {y : K.CriticalClass} : y ≠ x → (0 : Perturbation L.bundle).problem.solutions
    (L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit y) 0) = ∅
  number_eq : (0 : Perturbation L.bundle).problem.number
    (L.ends.ofDimension (0 : Perturbation L.bundle).problem (singleLimit x) 0) (fun _ _ => 1) = m

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- The closed four-manifold `M` consists of the halves `L` and `R`.  For each `n` there are a
metric and a bundle on it with a neck of the length `n + 1`. -/
structure ClosedSum (L : Half I₁ X K 1) (R : Half I₁ Y K (-1)) where
  /-- The metrics. -/
  frame : ℕ → MetricFrame I M 4
  exists_hasPlaneFactor (n : ℕ) : ∃ κ, (frame n).HasPlaneFactor κ
  /-- The bundles. -/
  bundle (n : ℕ) : QuaternionBundle (frame n)
  /-- The time on the left half. -/
  leftTime : X → ℝ
  /-- The time on the right half. -/
  rightTime : Y → ℝ
  /-- The necks. -/
  neck (n : ℕ) : LongNeck L.frame leftTime R.frame rightTime (frame n) (n + 1)
  /-- There are no ends. -/
  ends (n : ℕ) : (bundle n).Ends (Sum.elim Empty.elim Empty.elim : Empty ⊕ Empty → SliceDatum J)
    (Sum.elim Empty.elim Empty.elim)
  isStretching : LongNeck.IsStretching atTop neck L.ends R.ends ends
    ((0 : Perturbation L.bundle).family Unit) ((0 : Perturbation R.bundle).family Unit)
    (fun n => (0 : Perturbation (bundle n)).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ())
    fun _ _ _ => ((), ())

variable {I M}

/-- For long necks the numbers of the closed sum `S` are `p` and `q`, where the surfaces are two
fibres of the projection to the torus, whose area is `π`. -/
def ClosedSum.HasNumbers [I.Boundaryless] [T2Space M] [CompactSpace M] {L : Half I₁ X K 1}
    {R : Half I₁ Y K (-1)} (S : ClosedSum I M L R) (p q : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, (S.bundle n).HasNumbers (fun _ => surfaceBivector (1 / π)) (p n) (q n)

end FurtherProofs.InstantonKnot
