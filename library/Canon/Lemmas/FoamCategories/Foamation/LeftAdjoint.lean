/-
A rung of F is left adjoint to the rung of E.
-/
import Canon.FoamCategories.Foamation
import Canon.Lemmas.FoamCategories.Sideways.MergeAdjoint

/-!
# A rung of `F` is left adjoint to the rung of `E`

* `FoamCat.isWebAdjoint_rung_left`: the unit is `cupEFFoam`, the counit `capFEFoam`.
* `FoamCat.IsWebAdjoint.unit_unique`, `FoamCat.IsWebAdjoint.counit_unique`: two adjunctions of the
  same webs with one of the two foams in common have the other in common.
-/

universe u

open PresentedBicategory

namespace FoamCat

variable {k : Type u} [CommRing k] {n : ℕ}

/-- A rung of `F` of label `1` is left adjoint to that of `E`. -/
theorem isWebAdjoint_rung_left (L : List ℕ) (a b : ℕ) (R : List ℕ) (ha : a + 1 ≤ n)
    (hb : b + 1 ≤ n) :
    IsWebAdjoint k n (some (eraseZeros (L ++ [a + 1, b] ++ R)))
      (some (eraseZeros (L ++ [a, b + 1] ++ R))) (fRung L a b 1) (eRung L a b 1)
      (cupEFFoam k L a b R) (capFEFoam k L a b R) := by
  have h₁ := isWebAdjoint_split (k := k) L a 1 (b :: R) (n := n) ha
  have h₂ := isWebAdjoint_merge (k := k) (L ++ [a]) 1 b R (n := n) (by omega)
  simp only [List.append_assoc, List.cons_append, List.nil_append, Nat.add_comm 1 b] at h₁ h₂ ⊢
  simpa [eRung, fRung, placed, cupEFFoam, capFEFoam] using h₁.comp h₂

/-- The counit of an adjunction is determined by the unit. -/
theorem IsWebAdjoint.counit_unique {o o' : Option (List ℕ)} {S M : List WebStep}
    {η ε ε' : FoamCell k} (h : IsWebAdjoint k n o o' S M η ε)
    (h' : IsWebAdjoint k n o o' S M η ε') : FoamEq k n o' (S ++ M) [] ε ε' := by
  have key := whisk_foamMate_mul_counit h h' (one_mem_cells _ _)
  have hm := ((foamMate_one h').whisk S [] rfl (X := S ++ M) (Y := S ++ M) (by simp) (by simp))
  simpa using (hm.mul_right h.counit_mem).symm.trans key

/-- The unit of an adjunction is determined by the counit. -/
theorem IsWebAdjoint.unit_unique {o o' : Option (List ℕ)} {S M : List WebStep}
    {η η' ε : FoamCell k} (h : IsWebAdjoint k n o o' S M η ε)
    (h' : IsWebAdjoint k n o o' S M η' ε) : FoamEq k n o [] (M ++ S) η η' := by
  have hx : FoamEq k n o ([] ++ []) ((M ++ S) ++ (M ++ S))
      (whisk k [] [] η' * whisk k (M ++ S) [] η)
      (whisk k [] [] η * whisk k [] (M ++ S) η') :=
    FoamEq.exchange h.unit_mem rfl h'.unit_mem
  have hm : whisk k M S ε ∈ foamCells k n o ((M ++ S) ++ (M ++ S)) (M ++ S) :=
    whisk_mem _ _ h.counit_mem h.act_left (by simp) (by simp)
  have hz := (h'.zigzag_right).whisk [] S h.act_left (X := M ++ S) (Y := M ++ S) (by simp) (by simp)
  have hz' := h.zigzag_left.whisk M [] rfl (X := M ++ S) (Y := M ++ S) (by simp) (by simp)
  rw [map_one, map_mul] at hz hz'
  have e := hx.mul_right hm
  have e₁ := FoamEq.mul_left h.unit_mem hz
  have e₂ := FoamEq.mul_left h'.unit_mem hz'
  simp only [whisk_whisk, whisk_nil, List.append_nil, List.nil_append, mul_assoc, mul_one]
    at e e₁ e₂
  exact e₁.symm.trans (e.symm.trans e₂)

end FoamCat
