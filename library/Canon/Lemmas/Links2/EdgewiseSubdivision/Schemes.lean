/-
The colour schemes of the edgewise subdivision.
-/
import Canon.Published2.EdgewiseSubdivision.Basic
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.AffineSpace.Midpoint
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The colour schemes of the edgewise subdivision

From each column of a colour scheme to the next one exactly one entry grows, and it grows by one.
So a colour scheme is given by the rows in which the columns grow, and there are `k ^ d` of them.
-/

open Finset

namespace Published2.EdgewiseSubdivision

variable {k d : ℕ}

/-- The colour scheme in which the column after `x` grows in the row `s x`. -/
def ofRows (s : Fin d → Fin k) (i : Fin k) (j : Fin (d + 1)) : Fin (d + 1) :=
  ⟨#{x : Fin d | toLex (s x, x.castSucc) < toLex (i, j)},
    Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin d))⟩

private theorem val_ofRows (s : Fin d → Fin k) (i : Fin k) (j : Fin (d + 1)) :
    (ofRows s i j : ℕ) = #{x : Fin d | toLex (s x, x.castSucc) < toLex (i, j)} :=
  rfl

private theorem toLex_lt (i : Fin k) (x : Fin d) : toLex (i, x.castSucc) < toLex (i, x.succ) :=
  Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, x.castSucc_lt_succ⟩)

private theorem toLex_le {i i' : Fin k} {x : Fin d} {j : Fin (d + 1)}
    (h : toLex (i, x.castSucc) < toLex (i', j)) : toLex (i, x.succ) ≤ toLex (i', j) := by
  rcases Prod.Lex.toLex_lt_toLex.1 h with h | ⟨h, h'⟩
  · exact Prod.Lex.toLex_le_toLex.2 (.inl h)
  · exact Prod.Lex.toLex_le_toLex.2 (.inr ⟨h, Fin.castSucc_lt_iff_succ_le.1 h'⟩)

private theorem injective_of_lt {s : Fin d → Fin k} {f : Fin d → Fin (d + 1)}
    (hf : ∀ x y, toLex (s x, x.castSucc) < toLex (s y, y.castSucc) → f x < f y) :
    Function.Injective fun x => (f x : ℕ) := by
  intro x y h
  rcases lt_trichotomy (toLex (s x, x.castSucc)) (toLex (s y, y.castSucc)) with h' | h' | h'
  · exact absurd (Fin.ext h) (hf x y h').ne
  · exact Fin.castSucc_injective d (congrArg (fun p => (ofLex p).2) h')
  · exact absurd (Fin.ext h) (hf y x h').ne'

/-- From the column `x` to the next one exactly the entry in the row `s x` grows, by one. -/
theorem val_ofRows_succ (s : Fin d → Fin k) (i : Fin k) (x : Fin d) :
    (ofRows s i x.succ : ℕ) = ofRows s i x.castSucc + if s x = i then 1 else 0 := by
  have h : (if s x = i then 1 else 0) = ∑ y, if y = x then (if s x = i then 1 else 0) else 0 := by
    simp
  rw [val_ofRows, val_ofRows, card_filter, card_filter, h, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [Prod.Lex.toLex_lt_toLex, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
  rcases eq_or_ne y x with rfl | hyx
  · rcases eq_or_ne (s y) i with h | h <;> simp [h]
  · simp [hyx, hyx.le_iff_lt]

private theorem ofRows_lt_iff {s : Fin d → Fin k} {i : Fin k} {x : Fin d} :
    ofRows s i x.castSucc < ofRows s i x.succ ↔ s x = i := by
  rw [Fin.lt_def, val_ofRows_succ]
  split_ifs with h <;> simp [h]

private theorem monotone_ofRows (s : Fin d → Fin k) :
    Monotone fun p : Fin k ×ₗ Fin (d + 1) => ofRows s (ofLex p).1 (ofLex p).2 := by
  refine fun p q hpq => Fin.le_def.2 ?_
  rw [val_ofRows, val_ofRows]
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.trans_le hpq

theorem isColorScheme_ofRows (s : Fin d → Fin k) : IsColorScheme (ofRows s) := by
  have key {j j' : Fin (d + 1)} (h : ∀ i, ofRows s i j = ofRows s i j') : ¬ j < j' := by
    intro hlt
    obtain ⟨x, rfl⟩ := Fin.exists_castSucc_eq.2 (hlt.trans_le (Fin.le_last _)).ne
    have h1 : ofRows s (s x) x.succ ≤ ofRows s (s x) j' :=
      monotone_ofRows s (a := toLex (s x, x.succ)) (b := toLex (s x, j'))
        (toLex_le (Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, hlt⟩)))
    exact (ofRows_lt_iff.2 rfl).not_ge (h1.trans_eq (h (s x)).symm)
  exact ⟨monotone_ofRows s, fun j j' h => le_antisymm
    (not_lt.1 (key fun i => (congrFun h i).symm)) (not_lt.1 (key (congrFun h)))⟩

/-- Every colour scheme is given by the rows in which its columns grow. -/
theorem exists_eq_ofRows {χ : Fin k → Fin (d + 1) → Fin (d + 1)} (hχ : IsColorScheme χ) :
    ∃ s, ofRows s = χ := by
  have hle {i i' : Fin k} {j j' : Fin (d + 1)} (h : toLex (i, j) ≤ toLex (i', j')) :
      χ i j ≤ χ i' j' := hχ.monotone h
  have (x : Fin d) : ∃ i, χ i x.castSucc < χ i x.succ := by
    by_contra! h
    exact x.castSucc_lt_succ.ne (hχ.injective (funext fun i => le_antisymm
      (hle (toLex_lt i x).le) (h i)))
  choose s hs using this
  refine ⟨s, funext fun i => funext fun j => Fin.ext ?_⟩
  have h1 : #{x : Fin d | toLex (s x, x.castSucc) < toLex (i, j)} ≤ χ i j := by
    rw [← card_range (χ i j : ℕ)]
    refine card_le_card_of_injOn (fun x => (χ (s x) x.castSucc : ℕ)) (fun x hx => ?_)
      (injective_of_lt fun x y h => (hs x).trans_le (hle (toLex_le h))).injOn
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
    exact mem_coe.2 (mem_range.2 ((hs x).trans_le (hle (toLex_le hx))))
  have h2 : #{x : Fin d | ¬ toLex (s x, x.castSucc) < toLex (i, j)} ≤ d - χ i j := by
    rw [← Nat.card_Ioc]
    refine card_le_card_of_injOn (fun x => (χ (s x) x.succ : ℕ)) (fun x hx => ?_)
      (injective_of_lt fun x y h => (hle (toLex_le h)).trans_lt (hs y)).injOn
    simp only [mem_coe, mem_filter, mem_univ, true_and, not_lt] at hx
    exact mem_coe.2 (mem_Ioc.2 ⟨(hle hx).trans_lt (hs x), Fin.is_le _⟩)
  have h3 := card_filter_add_card_filter_not (s := univ)
    fun x : Fin d => toLex (s x, x.castSucc) < toLex (i, j)
  rw [card_univ, Fintype.card_fin] at h3
  have h4 := (χ i j).is_le
  rw [val_ofRows]
  omega

/-- The colour schemes and the sequences of rows. -/
noncomputable def rowsEquiv (k d : ℕ) :
    (Fin d → Fin k) ≃ {χ : Fin k → Fin (d + 1) → Fin (d + 1) // IsColorScheme χ} :=
  .ofBijective (fun s => ⟨ofRows s, isColorScheme_ofRows s⟩) ⟨fun s t h => funext fun x => by
    have h1 : ofRows s = ofRows t := congrArg Subtype.val h
    exact (ofRows_lt_iff.1 (h1 ▸ ofRows_lt_iff.2 rfl)).symm,
    fun χ => (exists_eq_ofRows χ.2).imp fun _ h => Subtype.ext h⟩

/-- The simplices of the subdivision have equal volumes: the barycentric coordinates of the
vertices, multiplied by `k`, have the determinant `± k`. -/
theorem abs_det_ofRows (s : Fin d → Fin k) :
    |(Matrix.of fun j c => (#{i | ofRows s i j = c} : ℤ)).det| = k := by
  have hg (x : Fin d) : ∃ g : Fin d, g.castSucc = ofRows s (s x) x.castSucc :=
    Fin.exists_castSucc_eq.2 ((ofRows_lt_iff.2 rfl).trans_le
      (Fin.le_last (ofRows s (s x) x.succ))).ne
  choose g hg using hg
  have hgi : Function.Injective g := fun x y h =>
    injective_of_lt (s := s) (f := fun x => ofRows s (s x) x.castSucc)
      (fun x y h => (ofRows_lt_iff.2 rfl).trans_le (monotone_ofRows s (toLex_le h)))
      (by simp only [← hg, h])
  let σ : Equiv.Perm (Fin d) := .ofBijective g (Finite.injective_iff_bijective.1 hgi)
  let H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := .of fun j c => #{i | ofRows s i j ≤ c}
  have h1 : H.det = (Matrix.of fun j c => (#{i | ofRows s i j = c} : ℤ)).det := by
    refine Matrix.det_eq_of_forall_col_eq_smul_add_pred 1 (fun j => ?_) fun j c => ?_
    · simp [H]
    · simp only [H, Matrix.of_apply, Pi.one_apply, one_mul, natCast_card_filter, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [Fin.le_castSucc_iff]
      rcases lt_trichotomy (ofRows s i j) c.succ with h | h | h
      · simp [h, h.le, h.ne]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
  let B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    .of fun j c => Fin.cases (H 0 c) (fun x => if (g x).castSucc = c then -1 else 0) j
  have h2 : H.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_pred 1 (fun c => rfl) fun x c => ?_
    have h3 : (if (g x).castSucc = c then -1 else 0 : ℤ) =
        ∑ i, if i = s x then (if (g x).castSucc = c then -1 else 0) else 0 := by simp
    simp only [B, H, Matrix.of_apply, Fin.cases_succ, Pi.one_apply, one_mul, natCast_card_filter]
    rw [h3, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i (s x) with rfl | hi
    · have h4 : ofRows s (s x) x.succ = (g x).succ := Fin.ext (by
        rw [val_ofRows_succ, if_pos rfl, ← hg]
        rfl)
      simp only [h4, ← hg, ← Fin.castSucc_lt_iff_succ_le, if_true]
      rcases lt_trichotomy (g x).castSucc c with h | h | h
      · simp [h, h.le, h.ne]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    · rw [show ofRows s i x.succ = ofRows s i x.castSucc from Fin.ext (by
        rw [val_ofRows_succ, if_neg hi.symm, add_zero]), if_neg hi, zero_add]
  have h5 : B.submatrix Fin.succ Fin.castSucc = -σ.permMatrix ℤ := by
    ext x c
    simp only [B, σ, Matrix.submatrix_apply, Matrix.of_apply, Fin.cases_succ, Matrix.neg_apply,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some_iff, Equiv.ofBijective_apply,
      Fin.castSucc_inj]
    split_ifs <;> simp
  rw [← h1, h2, Matrix.det_succ_column B (Fin.last d), Fin.sum_univ_succ, sum_eq_zero, add_zero]
  · rw [show (0 : Fin (d + 1)).succAbove = Fin.succ from rfl, Fin.succAbove_last, h5,
      Matrix.det_neg, Matrix.det_permutation]
    simp [abs_mul, B, H, Fin.le_last]
  · intro x _
    simp [B]

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The pullback of a cochain as a sum over the sequences of rows. -/
theorem pullback_eq_sum {A : Type*} [AddCommGroup A] (f : (Fin (d + 1) → P) → A)
    (v : Fin (d + 1) → P) : pullback k f v =
      ∑ s : Fin d → Fin k, (orientation (ofRows s) : ℤ) • f (simplex (ofRows s) v) := by
  classical
  refine (sum_nbij ofRows (fun s _ => ?_) ?_ ?_ fun _ _ => rfl).symm
  · exact mem_filter.2 ⟨mem_univ _, isColorScheme_ofRows s⟩
  · exact fun s _ t _ h => (rowsEquiv k d).injective (Subtype.ext h)
  · exact fun χ hχ => (exists_eq_ofRows (mem_filter.1 hχ).2).imp fun s h =>
      ⟨mem_coe.2 (mem_univ s), h⟩

/-- For `k = 2` the vertices are the midpoints of the edges and the vertices themselves. -/
theorem simplex_two (χ : Fin 2 → Fin (d + 1) → Fin (d + 1)) (v : Fin (d + 1) → P)
    (j : Fin (d + 1)) : simplex χ v j = midpoint ℝ (v (χ 0 j)) (v (χ 1 j)) := by
  rw [simplex, centroid_pair_fin, midpoint, AffineMap.lineMap_apply, invOf_eq_inv]

end Published2.EdgewiseSubdivision
