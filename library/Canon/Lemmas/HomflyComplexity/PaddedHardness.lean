import Canon.Diagram.Alternating
import Canon.Lemmas.Diagram.NormalisedCode
import Canon.Lemmas.HomflyComplexity.PaddedCode
import Canon.Lemmas.HomflyComplexity.Selection
import Canon.Lemmas.JonesCounting.QueryReducible
import Canon.Lemmas.JonesCounting.RecordCodeJones
import Canon.Lemmas.JonesCounting.WriteWord
import Canon.Lemmas.LinkPoly.JonesCoordinateSize
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.NumberTheory.NumberField.Basic

/-!
# Hardness of the Jones polynomial on record words, with padded coordinates in a number field

The evaluation problem of the Jones dichotomy takes an oriented diagram by its record word
followed by three rows of bits and writes the value, an element of `ℚ(z)`, in a basis of `ℚ(z)`.
The evaluation problem of the HOMFLY-PT polynomial takes the diagrams that are numbered as a
planar-diagram code numbers them, by their record words alone, and writes the value in a basis
`β` of a number field `F` that contains `z`, every numeral padded to a given width.  A reduction
by questions to the first problem is carried to the second one
(`Complexity.QueryReducible.transfer`): the rows of bits are dropped from the questions, and the
coordinates of the value in a suitable basis of `ℚ(z)` are read, at fixed places, among its
padded coordinates in the basis `β` (`Module.Basis.exists_basis_repr_eq_repr_comp`).

* `LinkPoly.sharpPHard_padded_jones_of_queryReducible`: the second problem is #P-hard if every
  function in #P is computed by questions to the first one, for every basis of `ℚ(z)`.
-/

namespace LinkPoly

open Complexity Computability IntermediateField PCode JonesCounting

attribute [local instance] Complexity.instPCodeMachineLetter

/-- **From the Jones dichotomy's problem to record words and padded coordinates.** Let `σ` be a
unit of a number field `F` inside `ℂ`, equal to the complex number `z`, and let `s'` be `z` as a
unit of `ℚ(z)`. Suppose that, for every basis `b` of `ℚ(z)` over `ℚ`, every function in #P is
computed by questions to the problem of writing in the basis `b` the value at `t ^ (1 / 2) = z`
of the Jones polynomial of an alternating oriented diagram with a component, given by its
record word followed by its three rows of bits. Then for every basis `β` of `F` and every
polynomial `p`, the problem of writing in the basis `β`, with the numerals padded to `p ℓ`
digits, `ℓ` the length of the input, the value at `t ^ (1 / 2) = σ` of the Jones polynomial of
an oriented diagram with a component, numbered as a planar-diagram code numbers it and given by
its record word alone, is #P-hard. -/
theorem sharpPHard_padded_jones_of_queryReducible {F : Subfield ℂ} [NumberField F] {m : ℕ}
    (β : Module.Basis (Fin m) ℚ F) (σ : Fˣ) {z : ℂ} (hσ : ((σ : F) : ℂ) = z) (s' : (ℚ⟮z⟯)ˣ)
    (hs' : ((s' : ℚ⟮z⟯) : ℂ) = z)
    (hQ : ∀ {n : ℕ} (b : Module.Basis (Fin n) ℚ ℚ⟮z⟯) {g : List Bool → ℕ}, SharpP g →
      QueryReducible g
        (fun x : {x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB} //
            x.1.1.IsAlternating} =>
          x.1.1.1.recordCode x.1.1.2 ++
            ((List.ofFn fun c => x.1.1.1.isOver ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
              (List.ofFn fun c => x.1.1.2.out ((c, 0) : Fin x.1.1.1.numCrossings × ZMod 4)) ++
              List.ofFn x.1.1.2.loopDir).map Γ'.bit)
        (coordinateCode b)
        (fun x => LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s' (jones x.1.1.1 x.1.1.2)))
    (p : Polynomial ℕ) :
    SharpPHard
      (fun x : {x : Σ D : Diagram.PD, D.Orientation // 0 < x.1.numComponentsB ∧
          (∀ c, x.1.isOver ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false ∧
            x.2.out ((c, 0) : Fin x.1.numCrossings × ZMod 4) = false) ∧
          ∀ i, x.2.loopDir i = true} => x.1.1.recordCode x.1.2)
      (fun u : List Γ' => u)
      (fun x => paddedCoordinateCode β (p.eval (x.1.1.recordCode x.1.2).length)
        (LaurentPolynomial.eval₂ (Int.castRingHom F) σ (jones x.1.1 x.1.2))) := by
  obtain ⟨S, hS, hSspec⟩ := exists_polyTime_strip
  -- the field `ℚ(z)` inside `F`
  have hzF : z ∈ F := hσ ▸ (σ : F).2
  have hle : ∀ v : ℚ⟮z⟯, (v : ℂ) ∈ F := by
    have h : ℚ⟮z⟯ ≤ F.toIntermediateField (fun q => by
        rw [eq_ratCast]
        exact SubfieldClass.ratCast_mem F q) := adjoin_simple_le_iff.2 hzF
    exact fun v => h v.2
  let φ : ℚ⟮z⟯ →+* F := (algebraMap ℚ⟮z⟯ ℂ).codRestrict F hle
  have hφ : ∀ v : ℚ⟮z⟯, ((φ v : F) : ℂ) = v := fun _ => rfl
  have hφs : Units.map (φ : ℚ⟮z⟯ →* F) s' = σ := by
    apply Units.ext
    apply Subtype.ext
    rw [Units.coe_map, hσ]
    exact hs'
  have hval : ∀ (D : Diagram.PD) (o : D.Orientation),
      φ (LaurentPolynomial.eval₂ (Int.castRingHom ℚ⟮z⟯) s' (jones D o)) =
        LaurentPolynomial.eval₂ (Int.castRingHom F) σ (jones D o) := fun D o => by
    rw [map_eval₂, hφs]
    congr 1
  have hS' : ∀ (D : Diagram.PD) (o : D.Orientation) (bs : List Bool),
      S (D.recordCode o ++ bs.map Γ'.bit) = D.recordCode o := fun D o bs => hSspec _ bs
  -- a basis of `ℚ(z)` whose coordinates are among the coordinates in the basis `β`
  obtain ⟨n, b, τ, hb⟩ := Module.Basis.exists_basis_repr_eq_repr_comp β
    φ.toRatAlgHom.toLinearMap φ.injective
  obtain ⟨Bq, hBq⟩ := exists_polynomial_length_coordinateCode_eval₂_jones_le β σ
  have hC : PolyTime fun q : List Γ' × List Γ' =>
      (selectCoords τ (intPairs q.2)).flatMap fun a => Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma] :=
    polyTime_flatMap_binaryInt.comp
      ((polyTime_selectCoords τ).comp (polyTime_intPairs.comp PolyTime.snd'))
  refine sharpPHard_of_queryReducible fun g hg => (hQ b hg).transfer hS hC
    (Polynomial.C (2 * m) * (p + Polynomial.C 2) + Bq) (fun a => ?_) (fun a a' ha => ?_)
    fun a a' ha => ?_
  · -- the record word of a question is the word of a diagram numbered as a code numbers it
    obtain ⟨D', o', h₁, h₂, h₃, h₄⟩ :=
      Diagram.PD.exists_normalised_recordCode_eq a.1.1.1 a.1.1.2
    refine ⟨⟨⟨D', o'⟩, h₄ ▸ a.1.2, h₁, h₂⟩, ?_⟩
    exact h₃.trans (hS' _ _ _).symm
  · -- the padded words are short
    have hrec : a'.1.1.recordCode a'.1.2 = a.1.1.1.recordCode a.1.1.2 := ha.trans (hS' _ _ _)
    have hlen : (a.1.1.1.recordCode a.1.1.2).length ≤
        (a.1.1.1.recordCode a.1.1.2 ++
          ((List.ofFn fun c => a.1.1.1.isOver ((c, 0) : Fin a.1.1.1.numCrossings × ZMod 4)) ++
            (List.ofFn fun c => a.1.1.2.out ((c, 0) : Fin a.1.1.1.numCrossings × ZMod 4)) ++
            List.ofFn a.1.1.2.loopDir).map Γ'.bit).length := by
      rw [List.length_append]
      exact Nat.le_add_right _ _
    refine (length_paddedCoordinateCode_le β _ _).trans ?_
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_C, hrec]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Polynomial.eval_mono_nat p hlen) _)) ((hBq _ _).trans (Polynomial.eval_mono_nat Bq ?_))
    refine (Diagram.PD.numCrossings_add_loops_le_length_recordCode a'.1.1 a'.1.2).trans ?_
    rw [hrec]
    exact hlen
  · -- the coordinates in the basis `b` are read among the padded coordinates in the basis `β`
    have hrec : a'.1.1.recordCode a'.1.2 = a.1.1.1.recordCode a.1.1.2 := ha.trans (hS' _ _ _)
    change ((selectCoords τ (intPairs (paddedCoordinateCode β _ _))).flatMap fun a =>
      Γ'.bit a.2 :: binaryNat a.1 ++ [Γ'.comma]) = coordinateCode b _
    rw [intPairs_paddedCoordinateCode, selectCoords_coordList, jones_eq_of_recordCode_eq hrec,
      ← hval, coordinateCode, ← flatMap_map_natAbs_eq_intListCode, map_coordinateList]
    congr 1
    unfold coordList
    refine List.flatMap_congr fun j _ => ?_
    rw [hb]
    rfl

end LinkPoly
