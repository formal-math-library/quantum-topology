/-
The local moves of ladders as factorisations of identity foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.DerivedRelations
import Canon.Lemmas.FoamCategories.Sl2.LocalRelations

/-!
# Local moves of ladders in the foam 2-category

A rung labelled `2` factors through two rungs labelled `1`; opposite rungs at different nodes,
and opposite rungs between two uprights labelled `1`, factor through the same rungs in the other
order; a digon, and a circle on a sheet labelled `2`, factor through the empty ladder.  These are
the relations of foams read as decompositions of identities.

## Main results

* `FoamCat.Sl2.factors_double`, `FoamCat.Sl2.factors_exchange`, `FoamCat.Sl2.factors_square`,
  `FoamCat.Sl2.factors_tube`, `FoamCat.Sl2.factors_neck`.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} [FoamRelations m] {x : Option (Labels m)} {u v : List (Rung m)}

/-- A rung labelled `2` factors through two rungs labelled `1`. -/
theorem factors_double (a : Step m) : Factors {[.single a, .single a]} x [.double a] := by
  have h1 : foamCell x [] (.split a) [] ∈ foamCells x [.double a] [.single a, .single a] :=
    foamCell_mem_of_eq rfl rfl
  have h2 : foamCell x [.single a] (.rungDot a) [] ∈
      foamCells x [.single a, .single a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  have h3 : foamCell x [] (.merge a) [] ∈ foamCells x [.single a, .single a] [.double a] :=
    foamCell_mem_of_eq rfl rfl
  refine factors_singleton_of_sub_mem (r := (a.1 : ℤ)) (Int.units_coe_mul_self a.1) h1
    (mul_mem_cells h2 h3) ?_
  rw [← mul_assoc]
  exact FoamRelations.split_dot_merge a

/-- Opposite rungs at different nodes, and any two rungs at different nodes that are not
neighbours with the same direction, factor through the other order. -/
theorem factors_exchange (a b : Step m) (h : a.2 ≠ b.2) (h' : ¬Adjacent a b) :
    Factors {[.single b, .single a]} x [.single a, .single b] := by
  have h1 : foamCell x [] (.exchange a b) [] ∈
      foamCells x [.single a, .single b] [.single b, .single a] := foamCell_mem_of_eq rfl rfl
  have h2 : foamCell x [] (.exchange b a) [] ∈
      foamCells x [.single b, .single a] [.single a, .single b] := foamCell_mem_of_eq rfl rfl
  refine factors_singleton_of_sub_mem (r := 1) rfl h1 h2 ?_
  rw [one_smul]
  exact mem_of_isotopy (.exchange_inverse a b h h' ·)
    (sub_mem (mul_mem_cells h1 h2) (one_mem_cells _ _))

/-- Opposite rungs between two uprights labelled `1` factor through the other order. -/
theorem factors_square (a : Step m) {ℓ : Labels m} (hx : x = some ℓ) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    Factors {[.single a.reverse, .single a]} x [.single a, .single a.reverse] := by
  have h2 : sideways x a.reverse ∈
      foamCells x [.single a.reverse, .single a] [.single a, .single a.reverse] := by
    simpa using sideways_mem_cells (x := x) a.reverse
  refine factors_singleton_of_sub_mem (r := 1) rfl (sideways_mem_cells a) h2 ?_
  rw [one_smul]
  exact FoamRelations.square a hx hs ht

omit [FoamRelations m] in
/-- The sign of a digon squares to one. -/
theorem digonSign_mul_self (a : Step m) (ℓ : Labels m) : digonSign a ℓ * digonSign a ℓ = 1 := by
  rw [digonSign, mul_mul_mul_comm, Int.units_coe_mul_self, one_mul, ← mul_pow]
  norm_num

/-- A digon between labels differing by `1` factors through the empty ladder. -/
theorem factors_tube (a : Step m) {ℓ : Labels m} (hx : x = some ℓ)
    (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    Factors {[]} x [.single a, .single a.reverse] := by
  have h1 : foamCell x [] (.annihilate a) [] ∈
      foamCells x [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have h2 : foamCell x [] (.create a) [] ∈
      foamCells x [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  exact factors_singleton_of_sub_mem (digonSign_mul_self a ℓ) h1 h2 (FoamRelations.tube a hx h)

/-- A circle on a sheet labelled `2` factors through the empty ladder. -/
theorem factors_neck (a : Step m) {ℓ : Labels m} (hx : x = some ℓ) (hs : ℓ a.source = 0)
    (ht : ℓ a.target = 2) :
    Factors {[]} x [.single a, .single a.reverse] := by
  have h1 : foamCell x [] (.annihilate a) [] ∈
      foamCells x [.single a, .single a.reverse] [] := foamCell_mem_of_eq rfl rfl
  have h2 : foamCell x [] (.create a) [] ∈
      foamCells x [] [.single a, .single a.reverse] := foamCell_mem_of_eq rfl rfl
  have h3 : foamCell x [.single a] (.rungDot a.reverse) [] ∈
      foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have h4 : foamCell x [] (.rungDot a) [.single a.reverse] ∈
      foamCells x [.single a, .single a.reverse] [.single a, .single a.reverse] :=
    foamCell_mem_of_eq rfl rfl
  have e : ∀ A B : Cell m, (1 : Cell m) =
      digonSign a ℓ • (A + B) - digonSign a ℓ • (A + B - digonSign a ℓ • 1) := fun A B => by
    rw [smul_sub _ _ (digonSign a ℓ • (1 : Cell m)), smul_smul, digonSign_mul_self, one_smul,
      sub_sub_cancel]
  rw [Factors, e (foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] *
      foamCell x [.single a] (.rungDot a.reverse) [])
    (foamCell x [] (.rungDot a) [.single a.reverse] * foamCell x [] (.annihilate a) [] *
      foamCell x [] (.create a) [])]
  refine sub_mem (Submodule.smul_mem _ _ (add_mem ?_ ?_))
    (Submodule.smul_mem _ _ (ideal_le_throughSet (FoamRelations.neck a hx hs ht)))
  · rw [mul_assoc]
    exact mul_mem_throughSet rfl h1 (mul_mem_cells h2 h3)
  · exact mul_mem_throughSet rfl (mul_mem_cells h4 h1) h2

end FoamCat.Sl2
