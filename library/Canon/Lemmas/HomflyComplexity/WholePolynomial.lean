import Canon.Complexity.Counting
import Canon.Diagram.Alternating
import Canon.Lemmas.Complexity.NumberField.MonomialEval
import Canon.Lemmas.Complexity.PolyTime.CoordinateList
import Canon.Lemmas.Complexity.PolyTime.NatGcd
import Canon.Lemmas.Diagram.NormalisedCode
import Canon.Lemmas.JonesCounting.QueryReducible
import Canon.Lemmas.JonesCounting.RecordCodeJones
import Canon.Lemmas.JonesCounting.WriteWord
import Canon.Lemmas.LinkPoly.HomflyJones
import Canon.Lemmas.LinkPoly.HomflyMonomialLength
import Canon.Lemmas.LinkPoly.JonesCoordinateSize
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Computing the whole HOMFLY-PT polynomial is #P-hard

The problem of the Jones dichotomy takes an oriented diagram by its record word followed by
three rows of bits and writes the value of its Jones polynomial at a point.  The problem here
takes the diagrams that are numbered as a planar-diagram code numbers them, by their record
words alone, and writes the whole HOMFLY-PT polynomial as the list of its monomials
(`Complexity.monomialCode`).  A reduction by questions to the first problem at
`t ^ (1 / 2) = 2`, where the field of the values is `ℚ`, is carried to the second one
(`Complexity.QueryReducible.transfer`): the rows of bits are dropped from the question; the
answer, the list of monomials of the diagram with the same record word, is evaluated at
`a = 1 / 4`, `z = 3 / 2` (`Complexity.exists_polyTime_repr_eval₂_monomialCode`), where the
HOMFLY-PT polynomial takes the value of the Jones polynomial
(`LinkPoly.eval₂_homflyPT_eq_eval₂_jones`); the value, a fraction of natural numbers, is brought
to lowest terms by Euclid's algorithm (`Complexity.PolyTime.natGcd`) and written out.  The list
of monomials is no longer than a polynomial in the length of the question
(`LinkPoly.exists_polynomial_length_monomialCode_homflyPT_le`).

## Main results

* `Complexity.coordinateCode_eq_of_repr_eq`: the word of a vector of a one-dimensional space
  with coordinate `(A - B) / d`.
* `LinkPoly.sharpPHard_monomialCode_homflyPT_of_queryReducible`: the transfer, for a field of
  dimension one over `ℚ` and any way of writing the diagrams that begins with the record word.
* `LinkPoly.sharpPHard_monomialCode_homflyPT_of_jones`: the same for the problem of the Jones
  dichotomy at `t ^ (1 / 2) = 2`.
-/

namespace Complexity

open PCode Computability

attribute [local instance] Complexity.instPCodeMachineLetter

/-- The absolute values and the signs of the numerator and the denominator of the fraction
`(A - B) / d` in lowest terms, for natural numbers `A`, `B` and `d`. -/
def lowestPairs (A B d : ℕ) : List (ℕ × Bool) :=
  [((A - B + (B - A)) / Nat.gcd (A - B + (B - A)) d, decide (A < B)),
    (d / Nat.gcd (A - B + (B - A)) d, false)]

/-- The word that writes a vector of a one-dimensional rational vector space whose coordinate
is `(A - B) / d`, for natural numbers `A`, `B` and `d ≠ 0`: it is written from the numerator and
the denominator of this fraction in lowest terms. -/
theorem coordinateCode_eq_of_repr_eq {V : Type*} [AddCommGroup V] [Module ℚ V]
    (b : Module.Basis (Fin 1) ℚ V) (v : V) (A B : ℕ) {d : ℕ} (hd : d ≠ 0)
    (h : b.repr v 0 = ((A : ℚ) - B) / d) :
    coordinateCode b v =
      (lowestPairs A B d).flatMap fun a => Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma] := by
  rw [coordinateCode, ← flatMap_map_natAbs_eq_intListCode]
  congr 1
  have hlist : coordinateList b v = [(b.repr v 0).num, ((b.repr v 0).den : ℤ)] := by
    simp [coordinateList, List.finRange_succ]
  have hden : ∀ k : ℕ, decide ((k : ℤ) < 0) = false := fun k =>
    decide_eq_false (not_lt.2 (Int.natCast_nonneg k))
  rw [hlist, h, List.map_cons, List.map_cons, List.map_nil, natAbs_num_sub_div A B hd,
    Int.natAbs_natCast, den_sub_div A B hd, hden, lowestPairs,
    decide_eq_decide.2 (num_sub_div_neg_iff A B hd)]

/-- The word of the fraction `(A - B) / d` in lowest terms is computed in polynomial time from
the three natural numbers. -/
theorem PolyTime.flatMap_lowestPairs {α : Type} [PCode α] {A B d : α → ℕ} (hA : PolyTime A)
    (hB : PolyTime B) (hd : PolyTime d) :
    PolyTime fun c => (lowestPairs (A c) (B c) (d c)).flatMap fun a =>
      Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma] := by
  have hl : PolyTime fun c => lowestPairs (A c) (B c) (d c) := by
    unfold lowestPairs
    fun_prop
  exact polyTime_flatMap_binaryInt.comp hl

end Complexity

namespace LinkPoly

open Diagram Complexity Computability PCode

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **Computing the HOMFLY-PT polynomial is #P-hard when an evaluation of the Jones polynomial
is.** Let `K` be a field of dimension one over `ℚ` with basis `b`, and `s` a unit of `K` such
that `s - s⁻¹` is a unit `z₀`. Suppose that every function in #P is computed by questions to
the problem that sends an oriented diagram `ι a` with at least one component, written as its
record word followed by some bits, to the value of its Jones polynomial at `t ^ (1 / 2) = s`,
written in the basis `b`. Then the problem that sends the record word of an oriented diagram
with at least one component, presented as its planar-diagram code presents it, to the list of
monomials of its HOMFLY-PT polynomial is #P-hard: the question about `ι a` is answered by
evaluating the polynomial of the diagram with the same record word at `a = s⁻²`,
`z = s - s⁻¹`. -/
theorem sharpPHard_monomialCode_homflyPT_of_queryReducible {K : Type} [Field K] [Algebra ℚ K]
    (b : Module.Basis (Fin 1) ℚ K) (s z₀ : Kˣ) (hz₀ : (z₀ : K) = s - ((s⁻¹ : Kˣ) : K))
    {α : Type} (ι : α → Σ D : PD, D.Orientation) (hpos : ∀ a, 0 < (ι a).1.numComponentsB)
    (enc : α → List Γ')
    (henc : ∀ a, ∃ bs : List Bool, enc a = (ι a).1.recordCode (ι a).2 ++ bs.map Γ'.bit)
    (hQ : ∀ g : List Bool → ℕ, SharpP g → QueryReducible g enc (coordinateCode b)
      fun a => LaurentPolynomial.eval₂ (Int.castRingHom K) s (jones (ι a).1 (ι a).2)) :
    SharpPHard
      (fun x : {x : Σ D : PD, D.Orientation // 0 < x.1.numComponentsB ∧
        (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
          x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
        ∀ i, x.2.loopDir i = true} => x.1.1.recordCode x.1.2)
      monomialCode (fun x => homflyPT x.1.1 x.1.2) := by
  refine sharpPHard_of_queryReducible fun g hg => ?_
  obtain ⟨S, hS, hSspec⟩ := exists_polyTime_strip
  obtain ⟨B, hB⟩ := exists_polynomial_length_monomialCode_homflyPT_le
  obtain ⟨P, M, Dn, hP, hM, hD, hspec⟩ := exists_polyTime_repr_eval₂_monomialCode b (s ^ 2)⁻¹ z₀
  -- the record word is cut out of the question
  have hstrip : ∀ a, S (enc a) = (ι a).1.recordCode (ι a).2 := fun a => by
    obtain ⟨bs, hbs⟩ := henc a
    rw [hbs]
    exact hSspec _ bs
  have hle : ∀ a, ((ι a).1.recordCode (ι a).2).length ≤ (enc a).length := fun a => by
    obtain ⟨bs, hbs⟩ := henc a
    rw [hbs, List.length_append]
    exact Nat.le_add_right _ _
  -- the bound on the exponents, in unary, and the three numbers of the value
  have hU : PolyTime fun p : List Γ' × List Γ' => List.replicate (6 * p.1.length) () := by
    have h : PolyTime fun p : List Γ' × List Γ' =>
        (List.replicate p.1.length ()).flatMap fun _ => List.replicate 6 () :=
      PolyTime.flatMap (g := fun (_ : List Γ' × List Γ') (_ : Unit) => List.replicate 6 ())
        (polyTime_const _) (polyTime_length.comp PolyTime.fst')
    exact h.congr fun p => List.eq_replicate_iff.2
      ⟨by simp [List.length_flatMap, mul_comm], fun _ _ => rfl⟩
  have harg : PolyTime fun p : List Γ' × List Γ' =>
      (List.replicate (6 * p.1.length) (), intPairs p.2) :=
    hU.prodMk (polyTime_intPairs.comp PolyTime.snd')
  have hC : PolyTime fun p : List Γ' × List Γ' =>
      (lowestPairs (P (List.replicate (6 * p.1.length) (), intPairs p.2))
        (M (List.replicate (6 * p.1.length) (), intPairs p.2))
        (Dn (List.replicate (6 * p.1.length) (), intPairs p.2))).flatMap fun a =>
          Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma] :=
    PolyTime.flatMap_lowestPairs (hP.comp harg) (hM.comp harg) (hD.comp harg)
  refine (hQ g hg).transfer hS hC B (fun a => ?_) (fun a a' e => ?_) fun a a' e => ?_
  · obtain ⟨D', o', h₁, h₂, h₃, h₄⟩ := PD.exists_normalised_recordCode_eq (ι a).1 (ι a).2
    exact ⟨⟨⟨D', o'⟩, h₄ ▸ hpos a, h₁, h₂⟩, h₃.trans (hstrip a).symm⟩
  · rw [hstrip a] at e
    refine (hB _ _).trans (Polynomial.eval_mono_nat B ?_)
    have h₁ := a'.1.1.numCrossings_add_loops_le_length_recordCode a'.1.2
    have h₂ := hle a
    rw [e] at h₁
    exact h₁.trans h₂
  · rw [hstrip a] at e
    have hne : 0 < a'.1.1.numCrossings + a'.1.1.loops := by
      by_contra h
      have h' : a'.1.1.numCrossings = 0 ∧ a'.1.1.loops = 0 := by omega
      exact absurd (a'.1.1.numComponents_eq_zero_iff.2 h') a'.2.1.ne'
    have hbound : MonomialBounded (6 * (enc a).length)
        (2 ^ (4 * a'.1.1.numCrossings + a'.1.1.loops)) (homflyPT a'.1.1 a'.1.2) := by
      have h₁ := a'.1.1.numCrossings_add_loops_le_length_recordCode a'.1.2
      have h₂ := hle a
      rw [e] at h₁
      have h₃ := monomialBounded_homflyPT a'.1.1 a'.1.2
      exact fun j i => ⟨(h₃ j i).1, fun h => ⟨((h₃ j i).2 h).1.trans (by omega),
        ((h₃ j i).2 h).2.trans (by omega)⟩⟩
    obtain ⟨hd, hrepr⟩ := hspec _ _ _ hbound
    rw [← JonesCounting.jones_eq_of_recordCode_eq e,
      ← eval₂_homflyPT_eq_eval₂_jones s z₀ hz₀ a'.1.1 a'.1.2 hne]
    exact (coordinateCode_eq_of_repr_eq b _ _ _ hd hrepr).symm

open IntermediateField in
/-- **Computing the HOMFLY-PT polynomial is #P-hard**, given that every function in #P is
computed by questions to the value of the Jones polynomial of alternating diagrams at
`t ^ (1 / 2) = 2`: the field `ℚ⟮2⟯` has dimension one over `ℚ`, and the value at
`t ^ (1 / 2) = 2` is the value of the HOMFLY-PT polynomial at `a = 1 / 4`, `z = 3 / 2`. -/
theorem sharpPHard_monomialCode_homflyPT_of_jones
    (hQ : ∀ (s : (ℚ⟮(2 : ℂ)⟯)ˣ), ((s : ℚ⟮(2 : ℂ)⟯) : ℂ) = 2 →
      ∀ (b : Module.Basis (Fin 1) ℚ ℚ⟮(2 : ℂ)⟯) (g : List Bool → ℕ), SharpP g →
      QueryReducible g
        (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
            x.1.1.IsAlternating} =>
          x.1.1.1.recordCode x.1.1.2 ++
            ((List.ofFn fun c => x.1.1.1.isOver ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
              (List.ofFn fun c => x.1.1.2.out ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
              List.ofFn x.1.1.2.loopDir).map Computability.Γ'.bit)
        (Complexity.coordinateCode b)
        (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮(2 : ℂ)⟯) s
          (jones x.1.1.1 x.1.1.2))) :
    SharpPHard
      (fun x : {x : Σ D : PD, D.Orientation // 0 < x.1.numComponentsB ∧
        (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
          x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
        ∀ i, x.2.loopDir i = true} => x.1.1.recordCode x.1.2)
      monomialCode (fun x => homflyPT x.1.1 x.1.2) := by
  -- the field `ℚ⟮2⟯` is `ℚ`
  have hbot : ℚ⟮(2 : ℂ)⟯ = ⊥ :=
    adjoin_simple_eq_bot_iff.2 (mem_bot.2 ⟨2, by simp⟩)
  have hrank : Module.finrank ℚ ℚ⟮(2 : ℂ)⟯ = 1 := by
    rw [hbot]
    exact IntermediateField.finrank_bot
  have : Module.Finite ℚ ℚ⟮(2 : ℂ)⟯ := Module.finite_of_finrank_pos (by rw [hrank]; norm_num)
  let b : Module.Basis (Fin 1) ℚ ℚ⟮(2 : ℂ)⟯ := Module.finBasisOfFinrankEq ℚ _ hrank
  -- the points `s = 2` and `z₀ = s - s⁻¹ = 3 / 2`
  let s : (ℚ⟮(2 : ℂ)⟯)ˣ := Units.mk0 2 two_ne_zero
  have hs : ((s : ℚ⟮(2 : ℂ)⟯) : ℂ) = 2 := rfl
  have hz : (s : ℚ⟮(2 : ℂ)⟯) - ((s⁻¹ : (ℚ⟮(2 : ℂ)⟯)ˣ) : ℚ⟮(2 : ℂ)⟯) ≠ 0 := by
    rw [Units.val_inv_eq_inv_val]
    simp only [s, Units.val_mk0]
    norm_num
  exact sharpPHard_monomialCode_homflyPT_of_queryReducible b s (Units.mk0 _ hz) rfl
    (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
      x.1.1.IsAlternating} => x.1.1) (fun x => x.1.2) _ (fun x => ⟨_, rfl⟩) (hQ s hs b)

end LinkPoly
