/-
A polygon model of every genus at least two.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.PolygonModel
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Surface

/-!
# A polygon model exists

The symmetric model of the closed surface, read on the group of the symmetric word itself, has all
the properties of a polygon model.

## Main statements

* `GarsideBaxter.HigherTeichmuller.polygonLetter_eq_sidePairing`: the letters are the pairings.
* `GarsideBaxter.HigherTeichmuller.nonempty_polygonModel`: a polygon model exists.
-/

open FockGoncharov
open GarsideBaxter.Anosov (isInPositiveOrder_comp)
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {r : ℕ}

/-- The letters of the model are the pairings of the sides. -/
theorem polygonLetter_eq_sidePairing (j : Fin (4 * r + 6)) :
    polygonLetter r j = sidePairing j := by
  unfold polygonLetter sidePairing
  by_cases hj : (j : ℕ) % 2 = 0
  · rw [if_pos hj, if_pos (Nat.even_iff.2 hj)]
    rfl
  · rw [if_neg hj, if_neg (mt Nat.even_iff.1 hj), cyclePlace_add_halfTurn]
    rfl

/-- **A polygon model exists** in every genus at least two. -/
theorem nonempty_polygonModel (r : ℕ) : Nonempty (PolygonModel r) := by
  obtain ⟨ρ, hdf, hend, ⟨ha, ha', hb, hb'⟩, hpair, h0, h1, htwist⟩ :=
    exists_surfaceModel r (MulEquiv.refl (CellGroup r))
  simp only [MulEquiv.refl_symm, MulEquiv.refl_apply, polygonLetter_eq_sidePairing]
    at ha ha' hb hb' hpair h0 h1 htwist
  refine ⟨⟨ρ, hdf, polygonVertex r, axisSource r 0, axisSource r (halfTurn r),
    fun j => (hend j).1, ⟨ha, ha'⟩, ⟨hb, hb'⟩, fun j => ⟨(hpair j).1, (hpair j).2.1⟩,
    fun j k w hk hk' hw hw' => ?_, ⟨h0, h1, ?_⟩, ?_, ?_⟩⟩
  · have e : j + halfTurn r + halfTurn r = j := by rw [add_assoc, halfTurn_add_halfTurn, add_zero]
    have h := (hpair (j + halfTurn r)).2.2 k w hk hk' (by rwa [← halfTurn, e])
      (by rwa [← halfTurn, e])
    rwa [← halfTurn, e, sidePairing_add_halfTurn, map_inv] at h
  · have h := htwist 1 0 (Fin.ne_of_val_ne (by simp))
      (Fin.ne_of_val_ne (show (0 : ℕ) ≠ 2 * r + 3 from (Nat.succ_pos _).ne))
    convert isInPositiveOrder_comp h (f := Fin.castSucc) Fin.strictMono_castSucc using 1
    funext i
    fin_cases i <;> rfl
  · have h := isInPositiveOrder_quarterPoint (n := 2 * r + 3)
      (t := Fin.cons 1 fun j : Fin (4 * r + 6) => 3 + 4 * ((j : ℕ) : ℝ)) ?_ ?_
    · convert h using 1
      funext i
      refine Fin.cases ?_ (fun j => rfl) i
      simp [axisSource, Function.comp]
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · norm_num
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.val_castSucc, Fin.val_succ]
        push_cast
        linarith
    · intro i j
      have hb : ∀ k : Fin (4 * r + 7), (1 : ℝ) ≤ Fin.cons (α := fun _ => ℝ) 1
          (fun j : Fin (4 * r + 6) => 3 + 4 * ((j : ℕ) : ℝ)) k ∧ Fin.cons (α := fun _ => ℝ) 1
          (fun j : Fin (4 * r + 6) => 3 + 4 * ((j : ℕ) : ℝ)) k < 1 + 8 * (2 * r + 3 : ℕ) := by
        refine Fin.cases ⟨le_rfl, by simp; positivity⟩ fun k => ?_
        have : ((k : ℕ) : ℝ) + 1 ≤ ((4 * r + 6 : ℕ) : ℝ) := by exact_mod_cast k.isLt
        simp only [Fin.cons_succ]
        push_cast at this ⊢
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      linarith [(hb i).1, (hb j).2]
  · have h := isInPositiveOrder_quarterPoint (n := 2 * r + 3)
      (t := Fin.cons (1 + 4 * ((2 * r + 3 : ℕ) : ℝ)) fun j : Fin (4 * r + 6) =>
        3 + 4 * (((j : ℕ) + (2 * r + 3) : ℕ) : ℝ)) ?_ ?_
    · convert h using 1
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp only [Fin.cons_succ, Function.comp, polygonVertex]
        refine quarterPoint_congr_mod 3 ?_
        rw [Fin.val_add]
        exact (Nat.mod_modEq _ _).of_dvd ⟨1, by ring⟩
    · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · norm_num
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.val_castSucc, Fin.val_succ]
        push_cast
        linarith
    · intro i j
      have hb : ∀ k : Fin (4 * r + 7), 1 + 4 * ((2 * r + 3 : ℕ) : ℝ) ≤ Fin.cons (α := fun _ => ℝ)
          (1 + 4 * ((2 * r + 3 : ℕ) : ℝ)) (fun j : Fin (4 * r + 6) =>
            3 + 4 * (((j : ℕ) + (2 * r + 3) : ℕ) : ℝ)) k ∧ Fin.cons (α := fun _ => ℝ)
          (1 + 4 * ((2 * r + 3 : ℕ) : ℝ)) (fun j : Fin (4 * r + 6) =>
            3 + 4 * (((j : ℕ) + (2 * r + 3) : ℕ) : ℝ)) k < 1 + 12 * (2 * r + 3 : ℕ) := by
        refine Fin.cases ⟨le_rfl, ?_⟩ fun k => ?_
        · simp only [Fin.cons_zero]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]
        have : ((k : ℕ) : ℝ) + 1 ≤ ((4 * r + 6 : ℕ) : ℝ) := by exact_mod_cast k.isLt
        simp only [Fin.cons_succ]
        push_cast at this ⊢
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      linarith [(hb i).1, (hb j).2]

end GarsideBaxter.HigherTeichmuller
