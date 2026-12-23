/-
The series of the weights of a completed sum of chord diagrams.
-/
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.Jacobi.SO3Colours.ConnectedSum
import Canon.Lemmas.Jacobi.TensorColours.Series
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The weight series with a representation for every circle

The series of a completed sum of chord diagrams has at `hᵈ` the weight of the term of degree `d`
times `zᵈ`.  If only scalars commute with the matrices of every circle it turns connected sums
into products, and the powers of the diagram with one chord into powers of the Casimir scalar.

## Main definitions and results

* `Jacobi.colouredSeries`
* `Jacobi.colouredSeries_connectedSum`, `Jacobi.colouredSeries_foldr_connectedSum`
* `Jacobi.colouredChordWeight_theta_pow`
-/

noncomputable section

namespace Jacobi

open ChordDiagram

variable {K : Type*} [Field K] {p : ℕ} {d : Fin p → ℕ}
  {X : ∀ s, Fin 3 → Matrix (Fin (d s)) (Fin (d s)) K} (hX : IsSpinFamily X) (z : K)

/-- The series of the weights of the terms of a completed sum, scaled by powers of `z`. -/
def colouredSeries : ChordDiagram.Space.Completed K p →ₗ[K] PowerSeries K where
  toFun x := PowerSeries.mk fun n => z ^ n * colouredChordWeight hX (x.term n)
  map_add' x y := by
    ext n
    rw [map_add, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← mul_add,
      ← map_add]
    rfl
  map_smul' a x := by
    ext n
    rw [RingHom.id_apply, map_smul, PowerSeries.coeff_mk, PowerSeries.coeff_mk, smul_eq_mul,
      mul_left_comm, ← smul_eq_mul (a := a), ← map_smul]
    rfl

/-- The coefficients of the weight series. -/
theorem coeff_colouredSeries (x : ChordDiagram.Space.Completed K p) (n : ℕ) :
    PowerSeries.coeff n (colouredSeries hX z x) = z ^ n * colouredChordWeight hX (x.term n) :=
  (PowerSeries.coeff_mk n fun k => z ^ k * colouredChordWeight hX (x.term k) :)

/-- The weight series turns a connected sum into a product. -/
theorem colouredSeries_connectedSum (i : Fin p)
    (hsc : ∀ Q, (∀ b, Commute Q (X i b)) → ∃ r : K, Q = r • 1)
    (a : ChordDiagram.Space.Completed K 1) (x : ChordDiagram.Space.Completed K p) :
    PowerSeries.C (d i : K) *
        colouredSeries hX z (ChordDiagram.Space.Completed.connectedSum i a x) =
      colouredSeries (hX.single i) z a * colouredSeries hX z x :=
  (congrArg (fun n : ℕ => PowerSeries.C (n : K) * _) (Fintype.card_fin (d i)).symm).trans
    (tensorSeries_connectedSum (J := fun s => Fin (d s)) (X := X) (isStructureTensor_epsilon K)
      hX z i hsc a x)

/-- The weight series of connected sums along all circles of a list. -/
theorem colouredSeries_foldr_connectedSum (hd : ∀ i, (d i : K) ≠ 0)
    (hsc : ∀ i Q, (∀ b, Commute Q (X i b)) → ∃ r : K, Q = r • 1) (l : List (Fin p))
    (a : Fin p → ChordDiagram.Space.Completed K 1) (x : ChordDiagram.Space.Completed K p) :
    colouredSeries hX z
        (l.foldr (fun i y => ChordDiagram.Space.Completed.connectedSum i (a i) y) x) =
      (l.map fun i => PowerSeries.C (d i : K)⁻¹ * colouredSeries (hX.single i) z (a i)).prod *
        colouredSeries hX z x :=
  (tensorSeries_foldr_connectedSum (J := fun s => Fin (d s)) (X := X) (isStructureTensor_epsilon K)
    hX z (fun i => by simpa using hd i) hsc l a x).trans (by simp only [Fintype.card_fin]; rfl)

section OneCircle

variable {n : ℕ} {Y : Fin 3 → Matrix (Fin n) (Fin n) K}
  (hY : IsSpinFamily (S := Fin 1) (d := fun _ => n) fun _ => Y)

/-- The weight of the circle without chords is the dimension. -/
theorem colouredChordWeight_one : colouredChordWeight hY 1 = (n : K) :=
  (tensorChordWeight_one (isStructureTensor_epsilon K) (N := Fin n) hY).trans
    (congrArg Nat.cast (Fintype.card_fin n))

/-- The weight of a power of the diagram with one chord, if the Casimir element is the scalar
`c`. -/
theorem colouredChordWeight_theta_pow (hn : (n : K) ≠ 0) {c : K}
    (hc : ∑ a, Y a * Y a = c • 1) (hsc : ∀ Q, (∀ b, Commute Q (Y b)) → ∃ r : K, Q = r • 1)
    (k : ℕ) :
    colouredChordWeight hY
        (ChordDiagram.Space.of K (OnCircles.mk ![[0, 0]] (by decide)) ^ k) =
      (n : K) * c ^ k :=
  (tensorChordWeight_theta_pow (isStructureTensor_epsilon K) (N := Fin n) hY (by simpa using hn) hc
    hsc k).trans (by rw [Fintype.card_fin])

end OneCircle

end Jacobi

end
