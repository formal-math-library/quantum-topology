import Canon.Lemmas.Complexity.NumberField.IntegerCombination
import Canon.Lemmas.Complexity.PolyTime.CoordinateList
import Canon.Lemmas.Diagram.MarkedCode
import Canon.Lemmas.JonesCounting.Coordinates
import Canon.Lemmas.JonesCounting.Decode
import Canon.Lemmas.JonesCounting.EighthRootValue
import Canon.Lemmas.JonesCounting.FourthRootValue
import Canon.Lemmas.JonesCounting.ReadWord
import Canon.Lemmas.JonesCounting.SixthRootValue
import Canon.Lemmas.JonesCounting.TwelfthRootValue
import Canon.Lemmas.JonesCounting.WordFP
import Canon.Lemmas.JonesCounting.WriteWord

/-!
# The Jones polynomial at the special roots of unity, by a machine in polynomial time

Let `ω` be a second, third, fourth or sixth root of unity and `z` a square root of `ω`. The
value at `t ^ (1 / 2) = z` of the Jones polynomial of an oriented link diagram is then computed
in polynomial time: this file assembles the polynomial-time half of the dichotomy of Jaeger,
Vertigan and Welsh from the values at the four kinds of points and the machine end.

* `Complexity.injective_coordinateCode`: the word of a vector in a basis determines the vector.
* `Complexity.PolyTime.map_coordinateList_sum_zsmul`: the numerators and denominators of the
  coordinates of an integer combination of fixed vectors, the coefficients computed in
  polynomial time.
* `JonesCounting.inFP_eval₂_jones_of_polyTime`: if the value of the Jones polynomial is an
  integer combination of powers of `s` whose coefficients are computed in polynomial time from
  the numbers and bits of the word of the diagram, then the value, written in a basis, lies in
  FP.
* `JonesCounting.pow_six_eq_one_or_of_sq_eq`: the four kinds of points.
* `JonesCounting.exists_polyTime_eval₂_jones_of_root`: the coefficients at each of them.
* `JonesDichotomy.inFP_jones_of_pow_eq_one`: the polynomial-time half of the dichotomy.
-/

namespace Complexity

open Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The word that writes a vector in a basis determines the vector. -/
theorem injective_coordinateCode {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin n) ℚ V) : Function.Injective (coordinateCode b) := by
  intro x y h
  have h₁ : JonesCounting.coordList (fun i => b.repr x i) =
      JonesCounting.coordList fun i => b.repr y i := by
    have h₂ := congrArg intPairs h
    rw [coordinateCode, coordinateCode, intPairs_intListCode, intPairs_intListCode,
      JonesCounting.map_coordinateList, JonesCounting.map_coordinateList] at h₂
    exact h₂
  refine b.repr.injective (Finsupp.ext fun i => Rat.ext ?_ ?_)
  · have hn := congrArg (fun l => JonesCounting.coordNum l i) h₁
    have hs := congrArg (fun l => JonesCounting.coordNeg l i) h₁
    simp only [JonesCounting.coordNum_coordList, JonesCounting.coordNeg_coordList] at hn hs
    rw [decide_eq_decide] at hs
    omega
  · have hd := congrArg (fun l => JonesCounting.coordDen l i) h₁
    simpa only [JonesCounting.coordDen_coordList] using hd

variable {α : Type} [PCode α]

/-- **The word of an integer combination of fixed vectors.** Let `v` be finitely many vectors of
a rational vector space with a basis `b`, and let natural numbers `P c j`, `Q c j` be computed in
polynomial time. Then the list of the absolute values and signs of the numerators and
denominators of the coordinates of `∑ j, (P c j - Q c j) • v j` is computed in polynomial
time. -/
theorem PolyTime.map_coordinateList_sum_zsmul {n M : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℚ V] (b : Module.Basis (Fin n) ℚ V) (v : Fin M → V) {P Q : α → Fin M → ℕ}
    (hP : PolyTime P) (hQ : PolyTime Q) :
    PolyTime fun c => (coordinateList b (∑ j, ((P c j : ℤ) - (Q c j : ℤ)) • v j)).map
      fun z : ℤ => (z.natAbs, decide (z < 0)) := by
  obtain ⟨d, a, hd, ha, hx⟩ := exists_polyTime_intVec_of_sum_zsmul b v hP hQ
  exact PolyTime.map_coordinateList_of_repr b hd ha hx

end Complexity

namespace JonesCounting

open Complexity Computability Diagram LinkPoly

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **From the coefficients to the machine.** Let `s` be a unit of a commutative ring `K` that
is a rational vector space with a finite basis `b`. If natural numbers `P p j`, `Q p j`,
computed in polynomial time from a list of numbers and a list of bits, are such that the value
at `t ^ (1 / 2) = s` of the Jones polynomial of every oriented diagram with at least one
component is `∑ j, (P p j - Q p j) • s ^ j` at the numbers and bits `p` of its word, then this
value, written in the basis `b`, is computed from the word of the diagram by a machine in
polynomial time. -/
theorem inFP_eval₂_jones_of_polyTime {K : Type} [CommRing K] [Module ℚ K] (s : Kˣ) {n : ℕ}
    (b : Module.Basis (Fin n) ℚ K) {M : ℕ} {P Q : List ℕ × List Bool → Fin M → ℕ}
    (hP : PolyTime P) (hQ : PolyTime Q)
    (h : ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
      0 < D.numComponentsB →
      LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
        ∑ j : Fin M, ((P p j : ℤ) - (Q p j : ℤ)) • (s : K) ^ (j : ℕ)) :
    InFP
      (fun x : {x : Σ D : PD, D.Orientation // 0 < x.1.numComponentsB} =>
        x.1.1.recordCode x.1.2 ++
          ((List.ofFn fun c => x.1.1.isOver ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => x.1.2.out ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
            List.ofFn x.1.2.loopDir).map Γ'.bit)
      (coordinateCode b)
      (fun x => LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones x.1.1 x.1.2)) := by
  have hL := PolyTime.map_coordinateList_sum_zsmul b (fun j : Fin M => (s : K) ^ (j : ℕ)) hP hQ
  have hF := polyTime_flatMap_binaryInt.comp (hL.comp polyTime_readNatsBits)
  refine inFP_of_polyTime_word (PD.markedCode_injective.comp Subtype.val_injective)
    (injective_coordinateCode b) hF fun x => ?_
  obtain ⟨⟨D, o⟩, hD⟩ := x
  have hrec : IsRecordOf D o (D.numCrossings ::
      ((List.finRange D.numCrossings).flatMap (D.recordList o) ++ List.replicate D.loops 0),
      (List.ofFn fun c => D.isOver ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        (List.ofFn fun c => o.out ((c, 0) : Fin D.numCrossings × ZMod 4)) ++
        List.ofFn o.loopDir) := ⟨rfl, rfl⟩
  change ((coordinateList b (∑ j : Fin M, ((P (readNatsBits (natListCode _ ++ List.map Γ'.bit _))
    j : ℤ) - (Q (readNatsBits (natListCode _ ++ List.map Γ'.bit _)) j : ℤ)) •
      (s : K) ^ (j : ℕ))).map fun z : ℤ => (z.natAbs, decide (z < 0))).flatMap
        (fun a => Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma]) = _
  rw [readNatsBits_natListCode_append, ← h D o _ hrec hD, flatMap_map_natAbs_eq_intListCode]
  rfl

/-- A square root `z` of a second, third, fourth or sixth root of unity `ω` in a field is a
sixth root of unity, a square root of `-1`, a fourth root of `-1`, or a root of
`X ^ 4 - X ^ 2 + 1`. -/
theorem pow_six_eq_one_or_of_sq_eq {F : Type*} [Field F] {ω z : F} (hz : z ^ 2 = ω)
    (hk : ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) :
    z ^ 6 = 1 ∨ z ^ 2 = -1 ∨ z ^ 4 = -1 ∨ z ^ 4 - z ^ 2 + 1 = 0 := by
  have h4 : z ^ 4 = 1 → z ^ 6 = 1 ∨ z ^ 2 = -1 := by
    intro h
    have h' : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Or.inl (by linear_combination (z ^ 4 + z ^ 2 + 1) * h1)
    · exact Or.inr (by linear_combination h1)
  obtain ⟨k, hk, h⟩ := hk
  subst hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rcases h4 (by linear_combination h) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · exact Or.inl (by linear_combination h)
  · have h' : (z ^ 4 - 1) * (z ^ 4 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · rcases h4 (by linear_combination h1) with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl (by linear_combination h1)))
  · have h' : (z ^ 6 - 1) * (z ^ 6 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact Or.inl (by linear_combination h1)
    · have h'' : (z ^ 2 + 1) * (z ^ 4 - z ^ 2 + 1) = 0 := by linear_combination h1
      rcases mul_eq_zero.1 h'' with h2 | h2
      · exact Or.inr (Or.inl (by linear_combination h2))
      · exact Or.inr (Or.inr (Or.inr h2))

/-- **The values of the Jones polynomial at the square roots of the second, third, fourth and
sixth roots of unity, from the word of a diagram.** Let `s` be a unit of a field of
characteristic zero that is a sixth root of unity, a square root of `-1`, a fourth root of `-1`
or a root of `X ^ 4 - X ^ 2 + 1`. For some `M` there are natural numbers `P p j`, `Q p j` with
`j < M`, computed in polynomial time from a list of numbers and a list of bits, such that the
value at `t ^ (1 / 2) = s` of the Jones polynomial of every oriented diagram with at least one
component is `∑ j, (P p j - Q p j) • s ^ j` at the numbers and bits `p` of its word. -/
theorem exists_polyTime_eval₂_jones_of_root {K : Type*} [Field K] [CharZero K] (s : Kˣ)
    (hs : (s : K) ^ 6 = 1 ∨ (s : K) ^ 2 = -1 ∨ (s : K) ^ 4 = -1 ∨
      (s : K) ^ 4 - (s : K) ^ 2 + 1 = 0) :
    ∃ (M : ℕ) (P Q : List ℕ × List Bool → Fin M → ℕ), PolyTime P ∧ PolyTime Q ∧
      ∀ (D : PD) (o : D.Orientation) (p : List ℕ × List Bool), IsRecordOf D o p →
        0 < D.numComponentsB →
        LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones D o) =
          ∑ j : Fin M, ((P p j : ℤ) - (Q p j : ℤ)) • (s : K) ^ (j : ℕ) := by
  rcases hs with h | h | h | h
  · obtain ⟨P, Q, hP, hQ, hv⟩ := exists_polyTime_eval₂_jones_of_isRecordOf s h
    exact ⟨1, P, Q, hP, hQ, hv⟩
  · obtain ⟨P, Q, hP, hQ, hv⟩ := exists_polyTime_eval₂_jones_of_sq_eq_neg_one s h
    exact ⟨4, P, Q, hP, hQ, fun D o p hp _ => hv D o p hp⟩
  · obtain ⟨P, Q, hP, hQ, hv⟩ := exists_polyTime_eval₂_jones_of_eighth_root s h
    exact ⟨8, P, Q, hP, hQ, hv⟩
  · obtain ⟨P, Q, hP, hQ, hv⟩ := exists_polyTime_eval₂_jones_of_twelfth_root s h
    exact ⟨12, P, Q, hP, hQ, hv⟩

end JonesCounting

namespace JonesDichotomy

open IntermediateField LinkPoly JonesCounting

/-- **The polynomial-time half of the dichotomy.** Let `ω` be a second, third, fourth or sixth
root of unity, `z` a square root of `ω` and `s` the unit `z` of the field `ℚ(z)`. The value at
`t ^ (1 / 2) = z` of the Jones polynomial of an oriented diagram with at least one component,
written in a basis `b` of `ℚ(z)` over `ℚ`, is computed from the word of the diagram by a
machine in polynomial time. -/
theorem inFP_jones_of_pow_eq_one {ω z : ℂ} (hz : z ^ 2 = ω)
    (hk : ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ω ^ k = 1) (s : (ℚ⟮z⟯)ˣ)
    (hs : ((s : ℚ⟮z⟯) : ℂ) = z) {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮z⟯) :
    Complexity.InFP
      (fun x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} =>
        x.1.1.recordCode x.1.2 ++
          ((List.ofFn fun c => x.1.1.isOver ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => x.1.2.out ((c, 0) : Fin x.1.1.numCrossings × ZMod 4)) ++
            List.ofFn x.1.2.loopDir).map Computability.Γ'.bit)
      (Complexity.coordinateCode b)
      (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s (jones x.1.1 x.1.2)) := by
  have hroot : ((s : ℚ⟮z⟯)) ^ 6 = 1 ∨ ((s : ℚ⟮z⟯)) ^ 2 = -1 ∨ ((s : ℚ⟮z⟯)) ^ 4 = -1 ∨
      ((s : ℚ⟮z⟯)) ^ 4 - ((s : ℚ⟮z⟯)) ^ 2 + 1 = 0 := by
    rcases pow_six_eq_one_or_of_sq_eq hz hk with h | h | h | h
    · exact Or.inl (Subtype.ext (by push_cast; rw [hs]; exact h))
    · exact Or.inr (Or.inl (Subtype.ext (by push_cast; rw [hs]; exact h)))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by push_cast; rw [hs]; exact h))))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by push_cast; rw [hs]; exact h))))
  obtain ⟨M, P, Q, hP, hQ, hv⟩ := exists_polyTime_eval₂_jones_of_root s hroot
  exact inFP_eval₂_jones_of_polyTime s b hP hQ hv

end JonesDichotomy
