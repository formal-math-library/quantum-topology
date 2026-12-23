/-
Foams of the `I`-shaped web that do not vanish with the parameter.
-/
import Canon.Lemmas.FoamCategories.Sl2.StateSpace
import Canon.Lemmas.FoamCategories.Sl2.ThickMoves
import Mathlib.Tactic

/-!
# The saddles do not vanish

Over two uprights labelled `1` the difference of the two dots, and with it the saddles to and
from the `I`-shaped web and the identity of this web, survive setting the parameter to zero; so
does the identity of the rung labelled `2` over `2, 0`.

* `FoamCat.Sl2.SaddleNonzero.create_notMem`, `FoamCat.Sl2.SaddleNonzero.annihilate_notMem`: the
  saddles.
* `FoamCat.Sl2.SaddleNonzero.one_notMem`, `FoamCat.Sl2.SaddleNonzero.one_notMem_double`: the two
  identities.
-/

namespace FoamCat.Sl2.SaddleNonzero

open PresentedBicategory

noncomputable section

/-- The two uprights labelled `2`, `0`. -/
def twoZero : Labels 2 := ![2, 0]

/-- The two uprights labelled `1`, `1`. -/
def oneOne : Labels 2 := ![1, 1]

/-- On `1, 1` no multiple of the difference of the two dots vanishes with the parameter: in a
digon on `2, 0` this difference has the value `2`. -/
theorem smul_dots_notMem {n : ℤ} (hn₀ : n ≠ 0) :
    n • (foamCell (some oneOne) [] (.dot 1) [] - foamCell (some oneOne) [] (.dot 0) []) ∉
      zeroIdeal (some oneOne) [] [] := by
  intro h
  have hv : wordAct Rung.act [Rung.single ((-1, 0) : Step 2)] (some twoZero) = some oneOne := by
    decide
  rw [← hv] at h
  have hw := whisk_mem_ideal (R := relationsZero) [Rung.single ((1, 0) : Step 2)]
    [Rung.single ((-1, 0) : Step 2)] h
  rw [map_smul, map_sub, whisk_foamCell, whisk_foamCell] at hw
  simp only [List.append_nil, List.nil_append] at hw
  have hs : _ ∈ zeroIdeal (some twoZero) [Rung.single ((-1, 0) : Step 2)] [.single (-1, 0)] :=
    foamIdeal_le_zeroIdeal (mem_foamIdeal
      (Or.inr (Or.inl (LocalRelation.dot_slide_source ((-1, 0) : Step 2) twoZero rfl rfl)))
      (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
  have ht : _ ∈ zeroIdeal (some twoZero) [Rung.single ((-1, 0) : Step 2)] [.single (-1, 0)] :=
    foamIdeal_le_zeroIdeal (mem_foamIdeal
      (Or.inl (IsotopyRelation.dot_target ((-1, 0) : Step 2) twoZero rfl rfl))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
  have hs' := whisk_mem_ideal (R := relationsZero) (a := some twoZero)
    [Rung.single ((1, 0) : Step 2)] [] hs
  have ht' := whisk_mem_ideal (R := relationsZero) (a := some twoZero)
    [Rung.single ((1, 0) : Step 2)] [] ht
  rw [map_add] at hs'
  rw [map_sub] at ht'
  have e : ∀ (u v : List (Rung 2)) {lo hi : List (Rung 2)} (p : Piece 2 lo hi),
      whisk ℤ [Rung.single ((1, 0) : Step 2)] [] (foamCell (some twoZero) u p v) =
        foamCell (some twoZero) (Rung.single ((1, 0) : Step 2) :: u) p v := fun u v _ _ p => by
    simpa using whisk_foamCell (x := some twoZero) [Rung.single ((1, 0) : Step 2)] [] u p v
  rw [e, e] at hs' ht'
  rw [show Step.source ((-1, 0) : Step 2) = 0 from rfl] at hs'
  rw [show Step.target ((-1, 0) : Step 2) = 1 from rfl] at ht'
  simp only [List.append_nil] at hs' ht'
  set d := foamCell (some twoZero) [Rung.single ((1, 0) : Step 2)] (.rungDot (-1, 0)) []
  have hd : n • (d + d) ∈ zeroIdeal (some twoZero)
      [Rung.single ((1, 0) : Step 2), .single (-1, 0)]
      [Rung.single ((1, 0) : Step 2), .single (-1, 0)] := by
    rw [show d + d = foamCell (some twoZero) [Rung.single ((1, 0) : Step 2)] (.dot 1)
        [.single (-1, 0)] - foamCell (some twoZero) [Rung.single ((1, 0) : Step 2)] (.dot 0)
        [.single (-1, 0)] + (d + foamCell (some twoZero) [Rung.single ((1, 0) : Step 2)] (.dot 0)
        [.single (-1, 0)]) + (d - foamCell (some twoZero) [Rung.single ((1, 0) : Step 2)] (.dot 1)
        [.single (-1, 0)]) by abel, smul_add, smul_add]
    exact add_mem (add_mem hw (Submodule.smul_mem _ n hs')) (Submodule.smul_mem _ n ht')
  set a : Step 2 := (1, 0)
  have hc : foamCell (some twoZero) [] (.create a) [] ∈
      foamCells (some twoZero) [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some twoZero) [] (.annihilate a) [] ∈
      foamCells (some twoZero) [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have h₁ := mul_mem_ideal_of_mem_cells' hc (mul_mem_ideal_of_mem_cells hd hn)
  have hrel : _ ∈ zeroIdeal (some twoZero) [] [.single a, .single a.reverse] :=
    foamIdeal_le_zeroIdeal (mem_foamIdeal
      (Or.inl (IsotopyRelation.rungDot_create (x := some twoZero) a))
      (sub_mem (mul_mem_cells hc (foamCell_mem_of_eq rfl rfl))
        (mul_mem_cells hc (foamCell_mem_of_eq rfl rfl))))
  have h₂ := mul_mem_ideal_of_mem_cells hrel hn
  have hb := LocalRelation.bubble_two_dot (x := some twoZero) a twoZero rfl rfl rfl
  rw [show digonSign a twoZero = 1 from rfl, one_smul] at hb
  have h₃ : _ ∈ zeroIdeal (some twoZero) [] [] := foamIdeal_le_zeroIdeal
    (mem_foamIdeal (Or.inr (Or.inl hb)) (sub_mem (mul_mem_cells (mul_mem_cells hc
      (foamCell_mem_of_eq rfl rfl)) hn) (one_mem_cells _ _)))
  refine Colouring.smul_one_notMem_relationsZero (ℓ := twoZero)
    (fun j => by fin_cases j <;> decide) (fun c hc => bottom_of_mem_foamCells hc)
    (mul_ne_zero hn₀ two_ne_zero) ?_
  convert add_mem (sub_mem (sub_mem (add_mem h₁ (Submodule.smul_mem _ n h₂))
    (Submodule.smul_mem _ n h₃)) (Submodule.smul_mem _ n h₃)) (Submodule.smul_mem _ n h₂) using 1
  rw [mul_smul, two_smul]
  simp only [d, a, Step.reverse, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, sub_mul,
    mul_assoc]
  module

/-- On `1, 1` the difference of the two dots does not vanish with the parameter. -/
theorem dots_notMem :
    foamCell (some oneOne) [] (.dot 1) [] - foamCell (some oneOne) [] (.dot 0) [] ∉
      zeroIdeal (some oneOne) [] [] := fun h =>
  smul_dots_notMem one_ne_zero (by rwa [one_smul])

/-- The step of the lower rung of the `I`-shaped web. -/
def lower : Step 2 := (-1, 0)

/-- The `I`-shaped word. -/
def iShape : List (Rung 2) := [.single lower, .single lower.reverse]

/-- No multiple of the creation of the `I`-shaped web vanishes. -/
theorem smul_create_notMem {n : ℤ} (hn₀ : n ≠ 0) :
    n • foamCell (some oneOne) [] (.create lower) [] ∉ zeroIdeal (some oneOne) [] iShape := by
  intro hz
  have hc : foamCell (some oneOne) [] (.create lower) [] ∈ foamCells (some oneOne) [] iShape :=
    foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some oneOne) [] (.annihilate lower) [] ∈
      foamCells (some oneOne) iShape [] := foamCell_mem_of_eq rfl rfl
  have hs : _ ∈ zeroIdeal (some oneOne) [] [] := foamIdeal_le_zeroIdeal (mem_foamIdeal
    (Or.inr (Or.inl (LocalRelation.saddle (x := some oneOne) lower oneOne rfl rfl rfl)))
    (sub_mem (mul_mem_cells hc hn)
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))))
  refine smul_dots_notMem hn₀ ?_
  have h := sub_mem (mul_mem_ideal_of_mem_cells hz hn) (zsmul_mem hs n)
  rw [smul_mul_assoc, smul_sub, sub_sub_cancel] at h
  exact h

/-- The creation of the `I`-shaped web does not vanish. -/
theorem create_notMem :
    foamCell (some oneOne) [] (.create lower) [] ∉ zeroIdeal (some oneOne) [] iShape := fun h =>
  smul_create_notMem one_ne_zero (by rwa [one_smul])

/-- The annihilation of the `I`-shaped web does not vanish. -/
theorem annihilate_notMem :
    foamCell (some oneOne) [] (.annihilate lower) [] ∉ zeroIdeal (some oneOne) iShape [] := by
  intro hz
  have hc : foamCell (some oneOne) [] (.create lower) [] ∈ foamCells (some oneOne) [] iShape :=
    foamCell_mem_of_eq rfl rfl
  have hn : foamCell (some oneOne) [] (.annihilate lower) [] ∈
      foamCells (some oneOne) iShape [] := foamCell_mem_of_eq rfl rfl
  have hs : _ ∈ zeroIdeal (some oneOne) [] [] := foamIdeal_le_zeroIdeal (mem_foamIdeal
    (Or.inr (Or.inl (LocalRelation.saddle (x := some oneOne) lower oneOne rfl rfl rfl)))
    (sub_mem (mul_mem_cells hc hn)
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))))
  refine dots_notMem ?_
  convert sub_mem (mul_mem_ideal_of_mem_cells' hc hz) hs using 1
  rw [sub_sub_cancel]
  rfl

/-- The identity of the `I`-shaped web does not vanish. -/
theorem one_notMem : (1 : Cell 2) ∉ zeroIdeal (some oneOne) iShape iShape := fun h =>
  create_notMem <| by
    have h' := mul_mem_ideal_of_mem_cells'
      (show foamCell (some oneOne) [] (.create lower) [] ∈ foamCells (some oneOne) [] iShape from
        foamCell_mem_of_eq rfl rfl) h
    rw [mul_one] at h'
    exact h'

/-- No multiple of the identity of a rung labelled `2` over `2`, `0` vanishes. -/
theorem smul_one_notMem_double {n : ℤ} (hn₀ : n ≠ 0) :
    n • (1 : Cell 2) ∉ zeroIdeal (some twoZero) [Rung.double lower] [.double lower] := by
  intro h
  have hw : n • (1 : Cell 2) ∈ zeroIdeal (some twoZero) [.double lower.reverse, .double lower]
      [.double lower.reverse, .double lower] := by
    have h' := whisk_mem_ideal (R := relationsZero) (a := some twoZero)
      [Rung.double lower.reverse] [] h
    simp only [map_zsmul, map_one, List.append_nil, List.singleton_append] at h'
    exact h'
  obtain ⟨α, hα, β, hβ, -, hβα⟩ :=
    ladderIso_cancelThick (ℓ := twoZero) (a := lower.reverse) rfl rfl
  simp only [Step.reverse_reverse] at hα hβ hβα
  refine Colouring.smul_one_notMem_relationsZero (ℓ := twoZero)
    (fun j => by fin_cases j <;> decide) (fun c hc => bottom_of_mem_foamCells hc) hn₀ ?_
  convert sub_mem (mul_mem_ideal_of_mem_cells' hβ.1 (mul_mem_ideal_of_mem_cells hw hα.1))
    (zsmul_mem (foamIdeal_le_zeroIdeal hβα) n) using 1
  rw [smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, sub_sub_cancel]

/-- The identity of a rung labelled `2` over `2`, `0` does not vanish. -/
theorem one_notMem_double :
    (1 : Cell 2) ∉ zeroIdeal (some twoZero) [Rung.double lower] [.double lower] := fun h =>
  smul_one_notMem_double one_ne_zero (by rwa [one_smul])

end

end FoamCat.Sl2.SaddleNonzero
