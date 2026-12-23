/-
Sections over a manifold with a long neck, glued from sections over its halves.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Connection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Basic

/-!
# Glued sections

Over a manifold with a long neck two sections over the halves are glued to a section which changes
slowly from one to the other along the neck.  If both tend to the same limit on their ends, the
glued section is close to each of them on its half.

## Main definitions

* `FurtherProofs.InstantonKnot.LongNeck.weight X`: the part of the left half.
* `FurtherProofs.InstantonKnot.LongNeck.glue X f g`: the glued section.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.isSmooth_glue`: glued sections are smooth.
* `FurtherProofs.InstantonKnot.LongNeck.isConnection_glue`: glued connections.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_zero contDiff_neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {n : ℕ} {T : MetricFrame I M n}
  {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  (X : LongNeck T' s T'' s' T r) {V : Type*} {f : L → V} {g : R → V} {y : M}

/-- The weight of the left half: one on the left of the neck, zero on its right. -/
def weight (y : M) : ℝ := neckLeft (X.time y / r) ^ 2

/-- The weights of both halves have the sum one. -/
theorem weight_add (y : M) : X.weight y + X.swap.weight y = 1 := X.neckLeft_sq_add y

theorem weight_nonneg (y : M) : 0 ≤ X.weight y := sq_nonneg _

theorem weight_le_one (y : M) : X.weight y ≤ 1 := by
  linarith [X.weight_add y, X.swap.weight_nonneg y]

theorem weight_eq_zero (hy : r / 2 ≤ X.time y) : X.weight y = 0 := by
  rw [weight, neckLeft_eq_zero (by rw [le_div_iff₀ X.pos]; linarith), zero_pow two_ne_zero]

theorem contMDiff_weight : ContMDiff I 𝓘(ℝ) ∞ X.weight :=
  ((contDiff_neckLeft.pow 2).comp (contDiff_id.div_const r)).comp_contMDiff X.isNeckTime.contMDiff

section Module

variable [AddCommGroup V] [Module ℝ V]

/-- **The glued section**: `f` on the left half and `g` on the right half, with a slow change along
the neck. -/
def glue (f : L → V) (g : R → V) (y : M) : V :=
  X.weight y • f (X.left.symm y) + X.swap.weight y • g (X.right.symm y)

theorem swap_glue (f : L → V) (g : R → V) : X.swap.glue g f = X.glue f g := by
  funext y
  have h : X.swap.swap.weight y = X.weight y := by simp [weight]
  rw [glue, glue, h, add_comm]
  rfl

/-- The difference from the left section. -/
theorem glue_sub (f : L → V) (g : R → V) (y : M) : X.glue f g y - f (X.left.symm y) =
    X.swap.weight y • (g (X.right.symm y) - f (X.left.symm y)) := by
  rw [glue, ← sub_eq_of_eq_add' (X.weight_add y).symm]
  module

/-- The glued section on the left of the neck. -/
theorem glue_eq (f : L → V) (g : R → V) (hy : X.time y ≤ -(r / 2)) :
    X.glue f g y = f (X.left.symm y) := by
  rw [← sub_eq_zero, glue_sub, X.swap.weight_eq_zero (by rw [swap_time]; linarith), zero_smul]

end Module

variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}

private theorem isSmooth_weight_smul (hF' : F'.IsIdentification F X.left) (hf : F'.IsSmooth f) :
    F.IsSmooth fun y => X.weight y • f (X.left.symm y) := by
  have h := (X.isSharedCutoff.symm.isSmooth_smul_comp hF'.symm hf).smul X.isSharedCutoff.contMDiff'
  simpa [weight, smul_smul, sq] using h

/-- **Glued sections are smooth.** -/
theorem isSmooth_glue (hF' : F'.IsIdentification F X.left) (hF'' : F''.IsIdentification F X.right)
    (hf : F'.IsSmooth f) (hg : F''.IsSmooth g) : F.IsSmooth (X.glue f g) :=
  (X.isSmooth_weight_smul hF' hf).add (X.swap.isSmooth_weight_smul hF'' hg)

/-- **Glued connections.** -/
theorem isConnection_glue [CompleteSpace E] [CompleteSpace E'] [CompleteSpace E'']
    {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
    {A : L → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {B : R → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hF' : F'.IsIdentification F.toMetricBundle X.left)
    (hF'' : F''.IsIdentification F.toMetricBundle X.right) (hA : F'.IsConnection A)
    (hB : F''.IsConnection B) : F.IsConnection (X.glue A B) := by
  refine ⟨X.isSmooth_glue hF'.forms hF''.forms hA.1 hB.1, fun y i => ?_⟩
  show (X.weight y • A (X.left.symm y) i + X.swap.weight y • B (X.right.symm y) i).re = 0
  rw [Quaternion.re_add, Quaternion.re_smul, Quaternion.re_smul, hA.2, hB.2, smul_zero, smul_zero,
    add_zero]

end FurtherProofs.InstantonKnot.LongNeck
