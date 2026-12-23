/-
Two equal thin rungs and the divided square of a generating 1-morphism.
-/
import Canon.Lemmas.FoamCategories.Sl2.GradedCalculus
import Canon.Lemmas.FoamCategories.Sl2.SkewHoweRelations
import Canon.Lemmas.KacMoody.Brundan.Subst
import Canon.KacMoody.DividedPower.Idempotent

/-!
# The idempotent of a divided square in foams

Two equal thin rungs avoid the zero object where the rung labelled `2` does, and opening, a dot
and closing a rung labelled `2` is a sign.  So the idempotent of `E_i^(2)` or `F_i^(2)` goes to
minus the sign of the direction times closing, opening and a dot on the upper rung.

* `FoamCat.Sl2.wordAct_single_single`: where two equal thin rungs go.
* `FoamCat.Sl2.split_dotLeft_merge`: the bubble with a dot on its upper half.
* `FoamCat.Sl2.uFoamImage_blockIdem_two`: the image of the idempotent.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {x : Option (Labels m)}

/-- Two equal thin rungs go where the rung labelled `2` goes. -/
theorem wordAct_single_single (a : Step m) (x : Option (Labels m)) :
    wordAct Rung.act [.single a, .single a] x = (Rung.double a).act x := by
  rcases x with _ | ℓ
  · rw [wordAct_none, Rung.act_none]
  show (Rung.single a).act ((Rung.single a).act (some ℓ)) = _
  have hne := a.source_ne_target
  have hs := (ℓ a.source).isLt
  have ht := (ℓ a.target).isLt
  simp only [Rung.act]
  by_cases h₁ : (Rung.single a).label ≤ (ℓ (Rung.single a).step.source : ℕ) ∧
      (ℓ (Rung.single a).step.target : ℕ) + (Rung.single a).label ≤ 2
  · rw [dif_pos h₁]
    dsimp only
    by_cases h₂ : (Rung.double a).label ≤ (ℓ (Rung.double a).step.source : ℕ) ∧
        (ℓ (Rung.double a).step.target : ℕ) + (Rung.double a).label ≤ 2
    · rw [dif_pos h₂]
      refine (dif_pos ?_).trans (congrArg some (funext fun j => Fin.ext ?_))
      · simp [Rung.step, Rung.label, Function.update_of_ne hne] at h₂ ⊢
        omega
      · simp only [Rung.step, Rung.label, Function.update_apply] at h₂ ⊢
        split_ifs <;> simp_all
        omega
    · rw [dif_neg h₂]
      refine dif_neg ?_
      simp [Rung.step, Rung.label, Function.update_of_ne hne] at h₂ ⊢
      omega
  · rw [dif_neg h₁]
    dsimp only
    refine Eq.symm (dif_neg ?_)
    simp [Rung.step, Rung.label] at h₁ ⊢
    omega

/-- A bubble in a rung labelled `2` with a dot on its upper half is minus the sign of the rung. -/
theorem split_dotLeft_merge (a : Step m) :
    foamCell x [] (.split a) [] * foamCell x [] (.rungDot a) [.single a] *
        foamCell x [] (.merge a) [] + (a.1 : ℤ) • 1 ∈
      foamIdeal x [.double a] [.double a] := by
  set S := foamCell x [] (.split a) []
  set M := foamCell x [] (.merge a) []
  set Y := foamCell x [.single a] (.rungDot a) []
  set D := foamCell x [] (.rungDot a) [.single a]
  set s : ℤ := (a.1 : ℤ)
  have hss : s * s = 1 := Int.units_coe_mul_self a.1
  have hS : S ∈ foamCells x [.double a] [.single a, .single a] := foamCell_mem_of_eq rfl rfl
  have hM : M ∈ foamCells x [.single a, .single a] [.double a] := foamCell_mem_of_eq rfl rfl
  have hY : Y ∈ foamCells x [.single a, .single a] [.single a, .single a] :=
    foamCell_mem_of_eq rfl rfl
  have hD : D ∈ foamCells x [.single a, .single a] [.single a, .single a] :=
    foamCell_mem_of_eq rfl rfl
  have hSM : S * M ∈ foamIdeal x [.double a] [.double a] :=
    mem_foamIdeal (Or.inr (Or.inl (.split_merge a))) (mul_mem_cells hS hM)
  have hSYM : S * Y * M - s • 1 ∈ foamIdeal x [.double a] [.double a] :=
    mem_foamIdeal (Or.inr (Or.inl (.split_dot_merge a)))
      (sub_mem (mul_mem_cells (mul_mem_cells hS hY) hM)
        (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  have hneck : Y * (M * S) - M * S * D - s • 1 ∈
      foamIdeal x [.single a, .single a] [.single a, .single a] :=
    mem_foamIdeal (Or.inr (Or.inl (.neck_rungs a)))
      (sub_mem (sub_mem (mul_mem_cells hY (mul_mem_cells hM hS))
        (mul_mem_cells (mul_mem_cells hM hS) hD)) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  have key : S * D * M + s • 1 = s • (S * Y * Y * M * (S * M)) -
      s • (S * Y * (Y * (M * S) - M * S * D - s • 1) * M) -
      s • ((S * Y * M - s • 1) * (S * D * M)) - (S * Y * M - s • 1) := by
    simp only [mul_sub, sub_mul, smul_sub, mul_smul_comm, smul_mul_assoc, smul_smul, hss,
      one_smul, one_mul, mul_one, mul_assoc]
    abel
  rw [key]
  exact sub_mem (sub_mem (sub_mem
    (Submodule.smul_mem _ s (mul_mem_ideal_of_mem_cells'
      (mul_mem_cells (mul_mem_cells (mul_mem_cells hS hY) hY) hM) hSM))
    (Submodule.smul_mem _ s (mul_mem_ideal_of_mem_cells
      (mul_mem_ideal_of_mem_cells' (mul_mem_cells hS hY) hneck) hM)))
    (Submodule.smul_mem _ s (mul_mem_ideal_of_mem_cells hSYM
      (mul_mem_cells (mul_mem_cells hS hD) hM)))) hSYM

open KacMoody in
/-- **The idempotent of a divided square** goes to minus the sign of the direction times closing,
opening and a dot on the upper rung. -/
theorem uFoamImage_blockIdem_two (lam : Fin (m - 1) → ℤ) (e : ℤˣ) (i : Fin (m - 1)) :
    uFoamImage x (blockIdem ℤ (slRoot m) lam e i 2 [] []) +
        (e : ℤ) • (mergeSplit x [] (e, i) [] * foamCell x [] (.rungDot (e, i)) [.single (e, i)]) ∈
      foamIdeal x [.single (e, i), .single (e, i)] [.single (e, i), .single (e, i)] := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · rw [blockIdem, if_pos rfl, map_smul]
    simp [longCross, stairDots, strandCross, strandDot, List.range_succ, uFoamImage,
      foamImage_cross, foamImage_dot, pass, singles]
  set a : Step m := (-1, i) with ha
  have hF : (upStep i).reverse = a := by simp [Step.reverse, ha]
  have hU : a.reverse = upStep i := by simp [Step.reverse, ha]
  set X := foamCell x [] (.create a) [.single a, .single a] *
      foamCell x [.single a] (.create a) [.single (upStep i), .single a, .single a] *
      mergeSplit x [.single a, .single a] (upStep i) [.single a, .single a] *
      foamCell x [.single a, .single a, .single (upStep i)] (.annihilate (upStep i)) [.single a] *
      foamCell x [.single a, .single a] (.annihilate (upStep i)) [] with hX
  set Z := foamCell x [] (.create a) [.single a, .single a] *
      foamCell x [.single a] (.rungDot (upStep i)) [.single a, .single a] *
      foamCell x [.single a] (.annihilate (upStep i)) [.single a] with hZ
  set D := foamCell x [] (.rungDot a) [.single a] with hD
  let w : List (Rung m) := [.single a, .single a]
  have hτ : mergeSplit x [] a [] ∈ foamCells x w w := mergeSplit_mem_cells [] a []
  have hrot : X - mergeSplit x [] a [] ∈ foamIdeal x w w := by
    set b : Step m := upStep i
    have c₁ : foamCell x [] (.create a) [.single a, .single a] ∈
        foamCells x w [.single a, .single b, .single a, .single a] :=
      foamCell_mem_of_eq (p := .create a) rfl (by simp [Piece.cod, hU])
    have c₂ : foamCell x [.single a] (.create a) [.single b, .single a, .single a] ∈
        foamCells x [.single a, .single b, .single a, .single a]
          [.single a, .single a, .single b, .single b, .single a, .single a] :=
      foamCell_mem_of_eq (p := .create a) rfl (by simp [Piece.cod, hU])
    have c₃ : mergeSplit x [.single a, .single a] b [.single a, .single a] ∈
        foamCells x [.single a, .single a, .single b, .single b, .single a, .single a]
          [.single a, .single a, .single b, .single b, .single a, .single a] :=
      mergeSplit_mem_cells [.single a, .single a] b [.single a, .single a]
    have c₄ : foamCell x [.single a, .single a, .single b] (.annihilate b) [.single a] ∈
        foamCells x [.single a, .single a, .single b, .single b, .single a, .single a]
          [.single a, .single a, .single b, .single a] :=
      foamCell_mem_of_eq (p := .annihilate b) (by simp [Piece.dom, hF]) rfl
    have c₅ : foamCell x [.single a, .single a] (.annihilate b) [] ∈
        foamCells x [.single a, .single a, .single b, .single a] w :=
      foamCell_mem_of_eq (p := .annihilate b) (by simp [Piece.dom, hF]) rfl
    have hc : X ∈ foamCells x w w :=
      mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells c₁ c₂) c₃) c₄) c₅
    have h := IsotopyRelation.mergeSplit_rotate (x := x) b
    simp only [hF, foamCell_create_congr hF] at h
    exact mem_foamIdeal (Or.inl h) (sub_mem hc hτ)
  have hturn : Z - D ∈ foamIdeal x w w := by
    have h := whisk_mem_ideal (R := relations) [] [Rung.single a] (a := x)
      (rungDot_turn (x := wordAct Rung.act [Rung.single a] x) a)
    rw [map_sub, map_mul, map_mul, whisk_foamCell, whisk_foamCell, whisk_foamCell, whisk_foamCell,
      foamCell_rungDot_congr hU, foamCell_annihilate_congr hU] at h
    exact h
  rw [blockIdem, if_neg (by decide : (-1 : ℤˣ) ≠ 1), map_smul]
  have e₁ : uFoamImage x (longCross ℤ (slRoot m) lam (-1) i 2 [] [] *
      stairDots ℤ (slRoot m) lam (-1) i 2 [] []) = -(X * Z) := by
    simp [longCross, stairDots, strandCross, strandDot, List.range_succ, uFoamImage,
      foamImage_unit, foamImage_counit, foamImage_cross, foamImage_dot, pass, singles, hX, hZ,
      foamCell_create_congr ha, ha, mul_assoc]
  rw [e₁]
  have hsub : X * Z - mergeSplit x [] a [] * D ∈ foamIdeal x w w := by
    have e : X * Z - mergeSplit x [] a [] * D =
        (X - mergeSplit x [] a []) * (Z - D) + (X - mergeSplit x [] a []) * D +
          mergeSplit x [] a [] * (Z - D) := by noncomm_ring
    rw [e]
    have hDc : D ∈ foamCells x w w := foamCell_mem_of_eq rfl rfl
    exact add_mem (add_mem (mul_mem_ideal_of_mem_cells hrot (ideal_le_cells _ _ _ hturn))
      (mul_mem_ideal_of_mem_cells hrot hDc)) (mul_mem_ideal_of_mem_cells' hτ hturn)
  convert hsub using 1
  simp [Nat.choose]
  abel

end FoamCat.Sl2
