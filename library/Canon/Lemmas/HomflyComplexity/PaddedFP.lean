import Canon.Lemmas.Diagram.NormalisedCode
import Canon.Lemmas.JonesCounting.RecordWords
import Canon.Lemmas.JonesCounting.RootsFP

/-!
# The padded value of the Jones polynomial at the easy points, from the record word

The inputs of `LinkPoly.homflyPT_complexity` are the oriented diagrams with a component in which
every crossing is numbered from the end where the under strand enters and every component without
crossings has the direction `true`, written as their record words; the values are written in a
basis of a field with every numeral padded to a width that is a polynomial in the length of the
word. This file is the machine end of the polynomial-time clauses of that theorem.

* `LinkPoly.inFP_paddedCoordinateCode_jones_of_polyTime`: if the value at a unit `σ` is an
  integer combination of powers of `σ` whose coefficients are computed in polynomial time from
  the numbers and the bits of the word of a diagram, then the padded value is computed in
  polynomial time from the record word: the numbers are read from the word
  (`Complexity.readNatsBits`), the bits of such a diagram are known
  (`JonesCounting.normalisedBits`), the coordinates in lowest terms are computed by
  `Complexity.PolyTime.map_coordinateList_sum_zsmul` and written padded by
  `Complexity.polyTime_flatMap_paddedBinaryInt`.
* `LinkPoly.inFP_paddedCoordinateCode_jones_of_pow_eq_one`: the case of a unit whose square has
  a power `2`, `3`, `4` or `6` equal to one, by the values of
  `JonesCounting.exists_polyTime_eval₂_jones_of_root`.
-/

namespace LinkPoly

open Complexity Computability Diagram JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **The padded machine end.** Let `σ` be a unit of a ring `K` with a basis `β` over `ℚ`, and
let the value at `t ^ (1 / 2) = σ` of the Jones polynomial of every oriented diagram with a
component be `∑ j, (P q j - Q q j) • σ ^ j` at the numbers and bits `q` of its word, with
natural numbers `P q j`, `Q q j` computed in polynomial time. Then, for every polynomial `p`,
the value written in the basis `β`, with every numeral padded to `p` of the length of the
record word, is computed in polynomial time from the record word of a diagram each of whose
crossings is numbered from the end where the under strand enters and each of whose components
without crossings has the direction `true`. -/
theorem inFP_paddedCoordinateCode_jones_of_polyTime {K : Type*} [CommRing K] [Module ℚ K]
    {m : ℕ} (β : Module.Basis (Fin m) ℚ K) (σ : Kˣ) {M : ℕ}
    {P Q : List ℕ × List Bool → Fin M → ℕ} (hP : PolyTime P) (hQ : PolyTime Q)
    (h : ∀ (D : PD) (o : D.Orientation) (q : List ℕ × List Bool), IsRecordOf D o q →
      0 < D.numComponentsB →
      LaurentPolynomial.eval₂ (Int.castRingHom K) σ (jones D o) =
        ∑ j : Fin M, ((P q j : ℤ) - (Q q j : ℤ)) • (σ : K) ^ (j : ℕ))
    (p : Polynomial ℕ) :
    InFP
      (fun x : {x : Σ D : PD, D.Orientation // 0 < x.1.numComponentsB ∧
        (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
          x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
        ∀ i, x.2.loopDir i = true} => x.1.1.recordCode x.1.2)
      (fun u : List Γ' => u)
      (fun x => paddedCoordinateCode β (p.eval (x.1.1.recordCode x.1.2).length)
        (LaurentPolynomial.eval₂ (Int.castRingHom K) σ (jones x.1.1 x.1.2))) := by
  -- the numbers of the word with the bits of a normalised diagram
  have hq : PolyTime fun u : List Γ' =>
      ((readNatsBits u).1, normalisedBits (readNatsBits u).1) :=
    polyTime_readNatsBits.fst.prodMk (polyTime_normalisedBits.comp polyTime_readNatsBits.fst)
  have hpairs := PolyTime.map_coordinateList_sum_zsmul β (fun j : Fin M => (σ : K) ^ (j : ℕ))
    (hP.comp hq) (hQ.comp hq)
  have hwidth : PolyTime fun u : List Γ' => List.replicate (p.eval u.length) () :=
    ((polyTime_unary_eval p).comp (polyTime_id (α := List Γ')).length).congr fun u => by
      rw [List.length_replicate]
  have hF := polyTime_flatMap_paddedBinaryInt.comp (hwidth.prodMk hpairs)
  refine inFP_of_polyTime_word (fun x y hxy => ?_) (fun _ _ e => e) hF fun x => ?_
  · exact Subtype.ext (Subtype.mk.inj
      (@Diagram.PD.recordCode_injective_of_normalised ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩ hxy))
  · have hval := h x.1.1 x.1.2 _
      (isRecordOf_readNatsBits_recordCode x.2.2.1 x.2.2.2) x.2.1
    simp only [List.length_replicate]
    rw [← hval, flatMap_map_natAbs_eq_paddedIntListCode]
    rfl

/-- **The padded value at the easy points is computed in polynomial time.** Let `σ` be a unit
of a field `K` of characteristic zero with a basis `β` over `ℚ`, such that a power `2`, `3`,
`4` or `6` of `σ ^ 2` is one. Then, for every polynomial `p`, the value at `t ^ (1 / 2) = σ` of
the Jones polynomial, written in the basis `β` with every numeral padded to `p` of the length of
the record word, is computed in polynomial time from the record word of a diagram with a
component each of whose crossings is numbered from the end where the under strand enters and
each of whose components without crossings has the direction `true`. -/
theorem inFP_paddedCoordinateCode_jones_of_pow_eq_one {K : Type*} [Field K] [CharZero K]
    [Module ℚ K] {m : ℕ} (β : Module.Basis (Fin m) ℚ K) (σ : Kˣ)
    (hk : ∃ k ∈ ({2, 3, 4, 6} : Finset ℕ), ((σ : K) ^ 2) ^ k = 1) (p : Polynomial ℕ) :
    InFP
      (fun x : {x : Σ D : PD, D.Orientation // 0 < x.1.numComponentsB ∧
        (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
          x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
        ∀ i, x.2.loopDir i = true} => x.1.1.recordCode x.1.2)
      (fun u : List Γ' => u)
      (fun x => paddedCoordinateCode β (p.eval (x.1.1.recordCode x.1.2).length)
        (LaurentPolynomial.eval₂ (Int.castRingHom K) σ (jones x.1.1 x.1.2))) := by
  obtain ⟨M, P, Q, hP, hQ, h⟩ :=
    exists_polyTime_eval₂_jones_of_root σ (pow_six_eq_one_or_of_sq_eq rfl hk)
  exact inFP_paddedCoordinateCode_jones_of_polyTime β σ hP hQ h p

end LinkPoly
