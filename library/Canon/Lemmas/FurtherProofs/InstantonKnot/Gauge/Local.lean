/-
Connections in a gauge.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Piece
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Quaternion

/-!
# Connections in a gauge

A connection of a bundle of quaternion algebras is given by its difference from the reference
connection.  In a gauge it is a one-form with values in the imaginary quaternions on the domain of
the gauge, with components along the smooth frame of the gauge.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.localForm`: the connection in a gauge.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.re_localForm`: it has imaginary values.
* `FurtherProofs.InstantonKnot.QuaternionBundle.contMDiff_localForm`: it is smooth.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace QuaternionBundle

variable (F : QuaternionBundle T) (k : T.Index)

/-- The connection with the difference `A` from the reference connection, in a gauge. -/
def localForm (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) (x : T.piece k) : ℍ[ℝ] :=
  ∑ j, T.turn k x i j • (F.potential k j x + F.turn k x (A x j))

variable {F k} {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The connection in a gauge has imaginary values. -/
theorem re_localForm (hA : ∀ x i, (A x i).re = 0) (i : Fin n) (x : T.piece k) :
    (F.localForm k A i x).re = 0 := by
  have h (s : Finset (Fin n)) (f : Fin n → ℍ[ℝ]) (hf : ∀ i, (f i).re = 0) :
      (∑ i ∈ s, f i).re = 0 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Quaternion.re_add, ih, hf, add_zero]
  exact h _ _ fun j => by simp [hA]

/-- The connection in a gauge is smooth if the difference from the reference connection is. -/
theorem contMDiff_localForm {i : Fin n} (hA : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun x => ∑ j, T.turn k x i j • F.turn k x (A x j)) (T.source k)) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (F.localForm k A i) := by
  have h1 := (F.contMDiffOn_potential k i).add hA
  intro x
  refine ((h1.contMDiffAt ((T.isOpen_source k).mem_nhds x.2)).comp x
    (contMDiff_subtype_val x)).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [localForm, smul_add, Finset.sum_add_distrib]
  rfl

end QuaternionBundle

end FurtherProofs.InstantonKnot
