import Canon.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.Contraction
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# A line with its sheets

An edge of a line with a triangle in each of its sheets, and the end over the other edges of these
triangles.

## Main definitions

* `FurtherTheory.EulerExamples.book x c`: the edge with its triangles (`c = 0`) and the end
  (`c = 1`).
-/

open Finset DefectTQFT

open scoped TensorProduct

universe u

noncomputable section

namespace FurtherTheory.EulerExamples

variable {k : Type u} [Field k] (x : LineMultimodule k)

open Classical in
/-- The sheet `i` has the vertex `i + 2` away from the line. -/
def stratum (s : Finset ℕ) : Σ i, trivialRTLabels k PEmpty.{u + 2} i :=
  if h : ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s then ⟨2, (x.sheet h.choose).surface⟩ else ⟨1, x⟩

open Classical in
/-- The sign of the sheet of a simplex, negative for simplices away from the vertex `0`. -/
def bookSign (s : Finset ℕ) : ℤˣ :=
  (if h : ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s then -(x.sheet h.choose).sign else 1) *
    if 1 ∈ s ∧ s ≠ {0, 1} then -1 else 1

open Classical in
/-- The faces of the book. -/
def bookLabel (c : ℕ) (s : Finset ℕ) : Option (Σ i, trivialRTLabels k PEmpty.{u + 2} i) :=
  if s.Nonempty ∧ (∃ v < x.size + 2, s ⊆ {0, 1, v}) ∧ s.card + c ≤ (stratum x s).1 + 1 then
    some (stratum x s) else none

variable {x} {s : Finset ℕ} {c : ℕ}

theorem eq_of_subset {v w : ℕ} (hs : s ⊆ {0, 1, v}) (hw : w + 2 ∈ s) : w + 2 = v := by
  have := hs hw
  simp only [mem_insert, mem_singleton] at this
  omega

theorem stratum_of_mem {i : Fin x.size} {v : ℕ} (hi : (i : ℕ) + 2 ∈ s) (hs : s ⊆ {0, 1, v}) :
    stratum x s = ⟨2, (x.sheet i).surface⟩ := by
  have h : ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s := ⟨i, hi⟩
  have hi : h.choose = i := Fin.ext (Nat.add_right_cancel
    ((eq_of_subset hs h.choose_spec).trans (eq_of_subset hs hi).symm))
  exact (dif_pos h).trans (by rw [hi])

theorem stratum_of_subset (hs : s ⊆ {0, 1}) : stratum x s = ⟨1, x⟩ :=
  dif_neg fun ⟨i, hi⟩ => by simpa using hs hi

theorem bookLabel_of_mem {i : Fin x.size} (hi : (i : ℕ) + 2 ∈ s) (hs : s ⊆ {0, 1, (i : ℕ) + 2})
    (hc : s.card + c ≤ 3) : bookLabel x c s = some ⟨2, (x.sheet i).surface⟩ :=
  (if_pos ⟨⟨_, hi⟩, ⟨_, Nat.add_lt_add_right i.isLt 2, hs⟩, (stratum_of_mem hi hs).symm ▸ hc⟩).trans
    (congrArg some (stratum_of_mem hi hs))

theorem bookLabel_of_subset (h : s.Nonempty) (hs : s ⊆ {0, 1}) (hc : s.card + c ≤ 2) :
    bookLabel x c s = some ⟨1, x⟩ :=
  (if_pos ⟨h, ⟨0, Nat.succ_pos _, hs.trans (by decide)⟩,
    (stratum_of_subset (x := x) hs).symm ▸ hc⟩).trans (congrArg some (stratum_of_subset hs))

theorem eq_of_bookLabel {z} (h : bookLabel x c s = some z) :
    s.Nonempty ∧ s ⊆ {0, 1} ∧ z = ⟨1, x⟩ ∨
      ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s ∧ s ⊆ {0, 1, (i : ℕ) + 2} ∧ z = ⟨2, (x.sheet i).surface⟩ :=
        by
  unfold bookLabel at h
  split_ifs at h with h₀
  obtain ⟨h₁, ⟨v, hv, hs⟩, -⟩ := h₀
  obtain rfl := Option.some_inj.1 h
  by_cases h₂ : ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s
  · obtain ⟨i, hi⟩ := h₂
    obtain rfl := eq_of_subset hs hi
    exact .inr ⟨i, hi, hs, stratum_of_mem hi hs⟩
  · have hs' : s ⊆ {0, 1} := fun w hw => by
      have hw' := hs hw
      simp only [mem_insert, mem_singleton] at hw' ⊢
      by_contra hn
      exact h₂ ⟨⟨w - 2, by omega⟩, by rwa [Nat.sub_add_cancel (by omega)]⟩
    exact .inl ⟨h₁, hs', stratum_of_subset hs'⟩

variable (x)

/-- An edge of a line from `0` to `1` with the triangle `0`, `1`, `i + 2` in every sheet `i`
(`c = 0`), or the end over the edges from `0` over `i + 2` to `1` (`c = 1`). -/
def book (c : ℕ) : StratifiedComplex (trivialRTLabels k PEmpty.{u + 2}) c where
  label := bookLabel x c
  label_empty := if_neg fun h => by simpa using h.1
  finite_faces := (range (x.size + 2)).powerset.finite_toSet.subset fun s hs => by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    refine mem_powerset.2 fun v hv => mem_range.2 ?_
    rcases eq_of_bookLabel hz with ⟨-, h, -⟩ | ⟨i, -, h, -⟩
    · have := h hv
      simp only [mem_insert, mem_singleton] at this
      omega
    · have := h hv
      simp only [mem_insert, mem_singleton] at this
      omega
  isSome_of_subset s t hs hts ht := by
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hs
    have hc : s.card + c ≤ z.1 + 1 := by
      unfold bookLabel at hz
      split_ifs at hz with h
      exact Option.some_inj.1 hz ▸ h.2.2
    have hst := card_le_card hts
    rcases eq_of_bookLabel hz with ⟨-, h, rfl⟩ | ⟨i, hi, h, rfl⟩
    · rw [bookLabel_of_subset ht (hts.trans h) ((Nat.add_le_add_right hst c).trans hc)]
      rfl
    · by_cases hi' : (i : ℕ) + 2 ∈ t
      · rw [bookLabel_of_mem hi' (hts.trans h) ((Nat.add_le_add_right hst c).trans hc)]
        rfl
      · have ht' : t ⊆ {0, 1} := fun v hv => by
          have := h (hts hv)
          simp only [mem_insert, mem_singleton] at this ⊢
          rcases this with h | h | rfl
          exacts [.inl h, .inr h, absurd hv hi']
        have h' := card_lt_card (hts.ssubset_of_ne fun e => hi' (e ▸ hi))
        rw [bookLabel_of_subset ht ht' (Nat.le_of_lt_succ
          ((Nat.add_lt_add_right h' c).trans_le hc))]
        rfl
  card_le s y hy := by
    unfold bookLabel at hy
    split_ifs at hy with h
    exact Option.some_inj.1 hy ▸ h.2.2
  orient := StratifiedComplex.topOrient (bookLabel x c) c (bookSign x)
  orient_eq_one := StratifiedComplex.topOrient_eq_one _ _ _

namespace Book

/-- The edge of the line. -/
def line : LineCell (book x 0) :=
  .mk {0, 1} x (bookLabel_of_subset (insert_nonempty _ _) subset_rfl le_rfl) rfl

/-- The ends of the line. -/
def tip (m : Fin 2) : LineCell (book x 1) :=
  .mk {(m : ℕ)} x (bookLabel_of_subset (singleton_nonempty _) (by revert m; decide) le_rfl) rfl

/-- The triangle in a sheet. -/
def page (i : Fin x.size) : SurfaceCell (book x 0) :=
  .mk {0, 1, (i : ℕ) + 2} (x.sheet i).surface (bookLabel_of_mem (by simp) subset_rfl card_le_three)
    (by simp)

/-- The edges of the triangle in a sheet off the line. -/
def side (i : Fin x.size) (m : Fin 2) : SurfaceCell (book x 1) :=
  .mk {(m : ℕ), (i : ℕ) + 2} (x.sheet i).surface (bookLabel_of_mem (by simp)
    (insert_subset (by fin_cases m <;> simp) (by simp)) (Nat.add_le_add_right card_le_two 1))
    (congrArg (· + 1) (card_pair (by omega)))

theorem eq_line (e : LineCell (book x 0)) : e = line x := by
  rcases eq_of_bookLabel e.label_eq with ⟨-, h, -⟩ | ⟨i, -, -, h⟩
  · exact LineCell.ext_cell
      (eq_of_subset_of_card_le h (show ({0, 1} : Finset ℕ).card ≤ e.cell.card from
      (show e.cell.card = 2 from e.card_eq).ge))
  · exact absurd (congrArg Sigma.fst h) (by simp)

theorem exists_surface {c : ℕ} (t : SurfaceCell (book x c)) :
    ∃ i : Fin x.size, (i : ℕ) + 2 ∈ t.cell ∧ t.cell ⊆ {0, 1, (i : ℕ) + 2} := by
  rcases eq_of_bookLabel t.label_eq with ⟨-, -, h⟩ | ⟨i, hi, h, -⟩
  · exact absurd (congrArg Sigma.fst h) (by simp)
  · exact ⟨i, hi, h⟩

theorem page_bijective : Function.Bijective (page x) := by
  refine ⟨fun i j h => ?_, fun t => ?_⟩
  · have h' : (i : ℕ) + 2 ∈ ({0, 1, (j : ℕ) + 2} : Finset ℕ) :=
      (congrArg SurfaceCell.cell h).subset
        (show (i : ℕ) + 2 ∈ ({0, 1, (i : ℕ) + 2} : Finset ℕ) by simp)
    exact Fin.ext (Nat.add_right_cancel (eq_of_subset subset_rfl h'))
  · obtain ⟨i, -, h⟩ := exists_surface x t
    exact ⟨i, (SurfaceCell.ext_cell (eq_of_subset_of_card_le h
      (card_le_three.trans (show t.cell.card = 3 from t.card_eq).ge))).symm⟩

theorem side_bijective : Function.Bijective fun p : Fin x.size × Fin 2 => side x p.1 p.2 := by
  refine ⟨fun ⟨i, m⟩ ⟨j, l⟩ h => ?_, fun t => ?_⟩
  · have h' : ({(m : ℕ), (i : ℕ) + 2} : Finset ℕ) = {(l : ℕ), (j : ℕ) + 2} :=
      congrArg SurfaceCell.cell h
    have h₁ : (m : ℕ) ∈ ({(l : ℕ), (j : ℕ) + 2} : Finset ℕ) := h' ▸ mem_insert_self _ _
    have h₂ : (i : ℕ) + 2 ∈ ({(l : ℕ), (j : ℕ) + 2} : Finset ℕ) :=
      h' ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h₁ h₂
    exact Prod.ext (Fin.ext (show (i : ℕ) = j by omega)) (Fin.ext (show (m : ℕ) = l by omega))
  · obtain ⟨i, hi, h⟩ := exists_surface x t
    have hc : t.cell.card = 2 := Nat.add_right_cancel t.card_eq
    obtain ⟨v, hv⟩ := card_eq_one.1 ((card_erase_of_mem hi).trans (by rw [hc]))
    have hv' : v ∈ t.cell.erase ((i : ℕ) + 2) := hv ▸ mem_singleton_self v
    have hv₂ := h (mem_of_mem_erase hv')
    have hv₃ := ne_of_mem_erase hv'
    simp only [mem_insert, mem_singleton] at hv₂
    refine ⟨(i, ⟨v, by omega⟩), SurfaceCell.ext_cell ?_⟩
    change {v, (i : ℕ) + 2} = t.cell
    rw [← insert_erase hi, hv, pair_comm]

/-- The edges of the triangles. -/
theorem exists_eq_side {t : SurfaceCell (book x 0)} {e : Finset ℕ} (he : e ⊆ t.cell)
    (hc : e.card = 2) :
    ∃ i, page x i = t ∧ (e = {0, 1} ∨ ∃ m, e = (side x i m).cell) := by
  obtain ⟨i, rfl⟩ := (page_bijective x).2 t
  refine ⟨i, rfl, ?_⟩
  by_cases hi : (i : ℕ) + 2 ∈ e
  · obtain ⟨⟨j, m⟩, h⟩ := (side_bijective x).2 (.mk e (x.sheet i).surface
      (bookLabel_of_mem hi he (by omega)) (by omega))
    have h' : ({(m : ℕ), (j : ℕ) + 2} : Finset ℕ) = e := congrArg SurfaceCell.cell h
    have hj : (j : ℕ) + 2 = i + 2 :=
      eq_of_subset (he : e ⊆ {0, 1, (i : ℕ) + 2}) (h' ▸ mem_insert_of_mem (mem_singleton_self _))
    exact .inr ⟨m, h'.symm.trans (congrArg (fun n => {(m : ℕ), n}) hj)⟩
  · refine .inl (eq_of_subset_of_card_le (fun v hv => ?_) (hc ▸ card_le_two))
    have := he hv
    change v ∈ ({0, 1, (i : ℕ) + 2} : Finset ℕ) at this
    simp only [mem_insert, mem_singleton] at this ⊢
    rcases this with h | h | rfl
    exacts [.inl h, .inr h, absurd hv hi]

theorem tip_bijective : Function.Bijective (tip x) := by
  refine ⟨fun a b h => Fin.ext (singleton_injective (congrArg LineCell.cell h)), fun p => ?_⟩
  rcases eq_of_bookLabel p.label_eq with ⟨-, h, -⟩ | ⟨i, -, -, h⟩
  · obtain ⟨v, hv⟩ := card_eq_one.1 (Nat.add_right_cancel p.card_eq)
    have := h (hv ▸ mem_singleton_self v)
    simp only [mem_insert, mem_singleton] at this
    exact ⟨⟨v, by omega⟩, LineCell.ext_cell hv.symm⟩
  · exact absurd (congrArg Sigma.fst h) (by simp)

theorem eq_of_joined {s : Finset ℕ} {t t' : SurfaceCell (book x 0)}
    (h : SurfaceJoined (book x 0) s t t') : t = t' := by
  have hp {i : Fin x.size} (t : SurfaceCell (book x 0)) (hi : (i : ℕ) + 2 ∈ t.cell) : t =
    page x i := by
    obtain ⟨j, rfl⟩ := (page_bijective x).2 t
    rw [Fin.ext (Nat.add_right_cancel (eq_of_subset subset_rfl hi))]
  induction h with
  | refl => rfl
  | @tail b c _ h ih =>
    obtain ⟨f, σ, -, hf, hf', -, hσ⟩ := h
    rcases eq_of_bookLabel hσ with ⟨-, -, h⟩ | ⟨i, hi, -, -⟩
    · exact absurd (congrArg Sigma.fst h) (by simp)
    · exact ih.trans ((hp b (hf hi)).trans (hp c (hf' hi)).symm)

/-- A sum over the simplices of a sheet. -/
theorem finsum_surface (i : Fin x.size) (w : Finset ℕ → ℤ) :
    ∑ᶠ s : {s // (∃ τ, (book x 0).label s = some ⟨2, τ⟩) ∧
      ∃ t' : SurfaceCell (book x 0), SurfaceJoined (book x 0) ∅ (page x i) t' ∧ s ⊆ t'.cell}, w s =
      ∑ u ∈ ({0, 1} : Finset ℕ).powerset, w (insert ((i : ℕ) + 2) u) := by
  have hi {u : Finset ℕ} (hu : u ∈ ({0, 1} : Finset ℕ).powerset) : (i : ℕ) + 2 ∉ u := fun h => by
    simpa using mem_powerset.1 hu h
  let S : Set (Finset ℕ) := {s | (∃ τ, (book x 0).label s = some ⟨2, τ⟩) ∧
    ∃ t' : SurfaceCell (book x 0), SurfaceJoined (book x 0) ∅ (page x i) t' ∧ s ⊆ t'.cell}
  have h : S = (({0, 1} : Finset ℕ).powerset.image (insert ((i : ℕ) + 2)) : Finset (Finset ℕ)) := by
    refine Set.ext fun s => ⟨fun ⟨⟨τ, hτ⟩, t', ht, hs⟩ => ?_, fun hs => ?_⟩
    · obtain rfl := eq_of_joined x ht
      rcases eq_of_bookLabel hτ with ⟨-, -, h⟩ | ⟨j, hj, -, -⟩
      · exact absurd (congrArg Sigma.fst h) (by simp)
      have hj' : j = i := Fin.ext (Nat.add_right_cancel (eq_of_subset subset_rfl (hs hj)))
      refine mem_coe.2 (mem_image.2 ⟨s.erase ((i : ℕ) + 2), mem_powerset.2 fun v hv => ?_,
        insert_erase (hj' ▸ hj)⟩)
      have h₁ := hs (mem_of_mem_erase hv)
      have h₂ := ne_of_mem_erase hv
      change v ∈ ({0, 1, (i : ℕ) + 2} : Finset ℕ) at h₁
      simp only [mem_insert, mem_singleton] at h₁ ⊢
      omega
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 (mem_coe.1 hs)
      have hu' : insert ((i : ℕ) + 2) u ⊆ {0, 1, (i : ℕ) + 2} :=
        insert_subset (by simp) ((mem_powerset.1 hu).trans (by simp))
      exact ⟨⟨_, bookLabel_of_mem (mem_insert_self _ _) hu'
        ((card_le_card hu').trans card_le_three)⟩,
        page x i, .refl, hu'⟩
  refine (finsum_set_coe_eq_finsum_mem (f := w) S).trans ?_
  rw [h, finsum_mem_coe_finset, sum_image fun u hu v hv h => ?_]
  rw [← erase_insert (hi hu), h, erase_insert (hi hv)]

theorem bookSign_of_mem {s : Finset ℕ} {i : Fin x.size} (hi : (i : ℕ) + 2 ∈ s)
    (hs : s ⊆ {0, 1, (i : ℕ) + 2}) :
    bookSign x s = -(x.sheet i).sign * if 1 ∈ s then -1 else 1 := by
  have h : ∃ i : Fin x.size, (i : ℕ) + 2 ∈ s := ⟨i, hi⟩
  have hi' : h.choose = i := Fin.ext (Nat.add_right_cancel (eq_of_subset hs h.choose_spec))
  have hs' : s ≠ {0, 1} := fun e => by simpa using e.subset hi
  exact congrArg₂ (· * ·) ((dif_pos h).trans (by rw [hi']))
    (if_congr (and_iff_left hs') rfl rfl)

theorem bookSign_of_subset {s : Finset ℕ} (hs : s ⊆ {0, 1}) :
    bookSign x s = if 1 ∈ s ∧ s ≠ {0, 1} then -1 else 1 :=
  (congrArg (· * _) (dif_neg fun ⟨i, hi⟩ => by simpa using hs hi)).trans (one_mul _)

theorem orient_line : (book x 0).orient (line x).cell = 1 :=
  (if_pos ⟨_, (line x).label_eq, (line x).card_eq⟩).trans
    ((bookSign_of_subset x subset_rfl).trans (if_neg fun h => h.2 rfl))

theorem orient_page (i : Fin x.size) : (book x 0).orient (page x i).cell = (x.sheet i).sign :=
  (if_pos ⟨_, (page x i).label_eq, (page x i).card_eq⟩).trans ((bookSign_of_mem x
    (by simp) subset_rfl).trans ((congrArg _ (if_pos (by simp))).trans
      ((mul_neg_one _).trans (neg_neg _))))

theorem sheetSign_page (i : Fin x.size) : sheetSign (line x) (page x i) = (x.sheet i).sign := by
  have h₃ : shuffleSign (line x).cell ((page x i).cell \ (line x).cell) = 1 := by
    have h : ((line x).cell ×ˢ ((page x i).cell \ (line x).cell)).filter (fun p => p.2 < p.1) = ∅ :=
      filter_eq_empty_iff.2 fun p hp => by
        change p ∈ ({0, 1} : Finset ℕ) ×ˢ (({0, 1, (i : ℕ) + 2} : Finset ℕ) \ {0, 1}) at hp
        simp only [mem_product, mem_sdiff, mem_insert, mem_singleton] at hp
        omega
    rw [shuffleSign, h, card_empty, pow_zero]
  rw [sheetSign, orient_line, orient_page, h₃]
  simp

theorem sheetSign_side (i : Fin x.size) (m : Fin 2) :
    sheetSign (tip x m) (side x i m) = (x.sheet i).sign := by
  have h₁ : (book x 1).orient (tip x m).cell = if (m : ℕ) = 1 then -1 else 1 := by
    refine (if_pos ⟨_, (tip x m).label_eq, (tip x m).card_eq⟩).trans
      ((bookSign_of_subset x
        (by change {(m : ℕ)} ⊆ ({0, 1} : Finset ℕ); revert m; decide)).trans (if_congr ?_ rfl rfl))
    change 1 ∈ ({(m : ℕ)} : Finset ℕ) ∧ ({(m : ℕ)} : Finset ℕ) ≠ {0, 1} ↔ _
    revert m
    decide
  have h₂ : (book x 1).orient (side x i m).cell = -(x.sheet i).sign * if (m : ℕ) =
    1 then -1 else 1 :=
    (if_pos ⟨_, (side x i m).label_eq, (side x i m).card_eq⟩).trans ((bookSign_of_mem x
      (mem_insert_of_mem (mem_singleton_self _)) (insert_subset (by fin_cases m <;> simp)
        (by simp))).trans (congrArg _ (if_congr (by simp [eq_comm]) rfl rfl)))
  have h₃ : shuffleSign (tip x m).cell ((side x i m).cell \ (tip x m).cell) = 1 := by
    have h : ((tip x m).cell ×ˢ ((side x i m).cell \ (tip x m).cell)).filter (fun p => p.2 < p.1) =
        ∅ := filter_eq_empty_iff.2 fun p hp => by
      change p ∈ ({(m : ℕ)} : Finset ℕ) ×ˢ (({(m : ℕ), (i : ℕ) + 2} : Finset ℕ) \ {(m : ℕ)}) at hp
      simp only [mem_product, mem_sdiff, mem_insert, mem_singleton] at hp
      omega
    rw [shuffleSign, h, card_empty, pow_zero]
  rw [sheetSign, h₁, h₂, h₃]
  fin_cases m <;> simp

/-- There is no region between the sheets. -/
theorem not_isTurn {c : ℕ} (e : LineCell (book x c)) (p q : ℕ) : ¬ IsTurn e p q := by
  rintro ⟨hpq, hp, hq, h, -⟩
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  have h₁ := (book x c).card_le hz
  have h₂ : (z.1 : ℕ) ≤ 2 := by
    rcases eq_of_bookLabel hz with ⟨-, -, rfl⟩ | ⟨i, -, -, rfl⟩
    exacts [one_le_two, le_rfl]
  rw [card_insert_of_notMem fun h => (mem_insert.1 h).elim hpq hp, card_insert_of_notMem hq] at h₁
  have := e.card_eq
  omega

/-- The edge has a marking that numbers the sheets in their order. -/
theorem exists_marking_line : ∃ n : Marking (line x), ∀ i h, n.number ⟨page x i, h⟩ = i := by
  let f (i : Fin x.size) : {t : SurfaceCell (book x 0) // (line x).cell ⊆ t.cell} :=
    ⟨page x i, show ({0, 1} : Finset ℕ) ⊆ {0, 1, (i : ℕ) + 2} from by simp [insert_subset_iff]⟩
  let e := Equiv.ofBijective f ⟨fun i j h => (page_bijective x).1 (congrArg Subtype.val h), fun t =>
    let ⟨i, hi⟩ := (page_bijective x).2 t.1
    ⟨i, Subtype.ext hi⟩⟩
  refine ⟨⟨e.symm, fun t => ?_, fun _ _ ⟨_, _, _, _, _, _, _, _, h⟩ =>
    absurd h (not_isTurn x _ _ _)⟩,
    fun i _ => e.symm_apply_apply i⟩
  obtain ⟨i, rfl⟩ := e.surjective t
  exact (congrArg x.sheet (e.symm_apply_apply i)).trans (Prod.ext rfl (sheetSign_page x i).symm)

/-- The ends have markings that a symmetry turns against the order of the sheets. -/
theorem exists_marking_tip (m : Fin 2) (r : ℕ) (hr : x.IsSymmetry r) :
    ∃ n : Marking (tip x m), ∀ i h, n.number ⟨side x i m, h⟩ = (finRotate x.size ^ r) i := by
  let f (i : Fin x.size) : {t : SurfaceCell (book x 1) // (tip x m).cell ⊆ t.cell} :=
    ⟨side x i m, singleton_subset_iff.2 (mem_insert_self _ _)⟩
  let e := Equiv.ofBijective f ⟨fun i j h => congrArg Prod.fst ((side_bijective x).1
    (a₁ := (i, m)) (a₂ := (j, m)) (congrArg Subtype.val h)), fun t => by
      obtain ⟨⟨i, l⟩, hi⟩ := (side_bijective x).2 t.1
      have h : (m : ℕ) ∈ ({(l : ℕ), (i : ℕ) + 2} : Finset ℕ) :=
        singleton_subset_iff.1 (t.2.trans (congrArg SurfaceCell.cell hi).ge)
      simp only [mem_insert, mem_singleton] at h
      exact ⟨i, Subtype.ext ((congrArg (side x i) (Fin.ext (show (m : ℕ) = l by omega))).trans hi)⟩⟩
  refine ⟨⟨e.symm.trans (finRotate x.size ^ r), fun t => ?_, fun _ _ ⟨_, _, _, _, _, _, _, _, h⟩ =>
    absurd h (not_isTurn x _ _ _)⟩, fun i _ => congrArg _ (e.symm_apply_apply i)⟩
  obtain ⟨i, rfl⟩ := e.surjective t
  exact (congrArg (fun i => x.sheet ((finRotate x.size ^ r) i)) (e.symm_apply_apply i)).trans
    ((hr i).trans (Prod.ext rfl (sheetSign_side x i m).symm))

/-- Basis indices on the end. -/
abbrev Colouring : Type (u + 1) :=
  (∀ s : SurfaceCell (book x 1), Fin s.label.rank) × ∀ p : LineCell (book x 1), Fin p.label.rank

theorem colouring_bijective : Function.Bijective fun a : Colouring x =>
    ((fun i m => a.1 (side x i m), fun m => a.2 (tip x m)) :
      (∀ i : Fin x.size, Fin 2 → Fin (x.sheet i).surface.rank) × (Fin 2 → Fin x.rank)) := by
  let e := Equiv.ofBijective _ (side_bijective x)
  let e' := Equiv.ofBijective _ (tip_bijective x)
  refine ⟨fun a b h => ?_, fun ⟨r, q⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    refine Prod.ext (funext fun s => ?_) (funext fun p => ?_)
    · obtain ⟨⟨i, m⟩, rfl⟩ := (side_bijective x).2 s
      exact congrFun₂ h₁ i m
    · obtain ⟨m, rfl⟩ := (tip_bijective x).2 p
      exact congrFun h₂ m
  · exact ⟨(e.piCongrLeft (fun s => Fin s.label.rank) fun p => r p.1 p.2,
      e'.piCongrLeft (fun p => Fin p.label.rank) q), Prod.ext (funext₂ fun i m =>
        e.piCongrLeft_apply_apply (fun s => Fin s.label.rank) (fun p => r p.1 p.2) (i, m))
        (funext fun m => e'.piCongrLeft_apply_apply (fun p => Fin p.label.rank) q m)⟩

end Book

/-- A product of sums, each with coefficients. -/
theorem sum_smul_prod_ofFn {B : Type*} [Ring B] [Algebra k B] {n : ℕ} {ι : Fin n → Type*}
    [∀ i, Fintype (ι i)] (c : ∀ i, ι i → k) (T : ∀ i, ι i → B) :
    ∑ r : ∀ i, ι i, (∏ i, c i (r i)) • (List.ofFn fun i => T i (r i)).prod =
      (List.ofFn fun i => ∑ j, c i j • T i j).prod := by
  have h := (MultilinearMap.mkPiAlgebraFin k n B).map_sum fun i j => c i j • T i j
  simp only [MultilinearMap.map_smul_univ, MultilinearMap.mkPiAlgebraFin_apply] at h
  exact h.symm

/-- The contraction of a strand that ends in a counit. -/
theorem sum_counit_smul_copairingVec (A : SurfaceAlgebra k) (z : A.carrier) :
    ∑ j : Fin A.rank, A.frobenius.counit (z * A.vec j) • A.copairingVec j = z := by
  let F := (LinearMap.lsmul k A.carrier).comp (A.frobenius.counit ∘ₗ LinearMap.mulLeft k z)
  have key : ∀ e, TensorProduct.lift F e = TensorProduct.lid k A.carrier
      (A.frobenius.counit.rTensor A.carrier ((z ⊗ₜ[k] 1) * e)) := fun e => by
    induction e using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [F]
    | add p q hp hq => simp [mul_add, map_add, hp, hq]
  rw [Fin.sum_univ_eq_sum_range fun j => A.frobenius.counit (z * A.vec j) • A.copairingVec j]
  exact (A.sum_range_copairing F).trans ((key _).trans
    (SurfaceContraction.lid_rTensor_counit_tmul_mul_copairing _ z))

namespace Book

variable (i : Fin x.size)

/-- The product of the vectors on a sheet in the order in which its algebra acts. -/
def along (p q : (x.sheet i).surface.carrier) : (x.sheet i).surface.carrier :=
  (x.sheet i).surface.euler * if (x.sheet i).sign = 1 then p * q else q * p

theorem act_along (p q : (x.sheet i).surface.carrier) :
    x.act i (along x i p q) = x.act i (x.sheet i).surface.euler * x.act i p * x.act i q := by
  have hψ (z : (x.sheet i).surface.carrier) :
      x.act i ((x.sheet i).surface.euler * z) = x.act i (x.sheet i).surface.euler * x.act i z := by
    by_cases h : (x.sheet i).sign = 1
    · rw [x.act_mul, if_pos h]
    · rw [← Subalgebra.mem_center_iff.1 ((x.sheet i).surface.euler : Subalgebra.center k _).2 z,
        x.act_mul, if_neg h]
  rw [along, hψ, mul_assoc]
  split_ifs with h
  · rw [x.act_mul, if_pos h]
  · rw [x.act_mul, if_neg h]

theorem counit_along (p q r : (x.sheet i).surface.carrier) :
    (x.sheet i).surface.frobenius.counit ((x.sheet i).surface.euler *
      (if (x.sheet i).sign = 1 then List.ofFn ![p, q, r] else (List.ofFn ![p, q, r]).reverse).prod)
        =
        (x.sheet i).surface.frobenius.counit (along x i p q * r) := by
  rcases Int.units_eq_one_or (x.sheet i).sign with h | h
  · rw [along, h, if_pos rfl, if_pos rfl]
    simp [List.ofFn_succ, mul_assoc]
  · have hψ : q * p * (x.sheet i).surface.euler = (x.sheet i).surface.euler * (q * p) :=
      Subalgebra.mem_center_iff.1
        ((x.sheet i).surface.euler : Subalgebra.center k (x.sheet i).surface.carrier).2 _
    rw [along, h, if_neg (by decide), if_neg (by decide), ← hψ,
      (x.sheet i).surface.frobenius.counit_mul_comm _ r,
      (x.sheet i).surface.frobenius.counit_mul_comm (x.sheet i).surface.euler]
    simp [List.ofFn_succ, mul_assoc]

/-- A sum over the basis indices on the strands of the line. -/
theorem sum_strands (w : ∀ i : Fin x.size, (x.sheet i).surface.carrier)
    (L : Module.End k x.carrier →ₗ[k] k) :
    ∑ r : ∀ i : Fin x.size, Fin (x.sheet i).surface.rank,
      (∏ i, (x.sheet i).surface.frobenius.counit (w i * (x.sheet i).surface.vec (r i))) *
        L (List.ofFn fun i => x.act i ((x.sheet i).surface.copairingVec (r i))).prod =
      L (List.ofFn fun i => x.act i (w i)).prod := by
  have h (i : Fin x.size) : x.act i (w i) = ∑ j : Fin (x.sheet i).surface.rank,
      (x.sheet i).surface.frobenius.counit (w i * (x.sheet i).surface.vec j) •
        x.act i ((x.sheet i).surface.copairingVec j) := by
    simp only [← map_smul, ← map_sum]
    rw [sum_counit_smul_copairingVec]
  simp only [h, ← sum_smul_prod_ofFn, map_sum, map_smul, smul_eq_mul]

/-- A sum over pairs of basis indices. -/
theorem sum_pair {B E : Type*} [AddCommGroup B] [Module k B] [AddCommGroup E] [Module k E] {n : ℕ}
    {c : Fin n → E →ₗ[k] k} {e : Fin n → E} (h : ∀ y, ∑ j, c j y • e j = y)
    (T : E →ₗ[k] E →ₗ[k] B) (y : Fin 2 → E) :
    ∑ β : Fin 2 → Fin n, (∏ m, c (β m) (y m)) • T (e (β 0)) (e (β 1)) = T (y 0) (y 1) := by
  conv_rhs => rw [← h (y 0), ← h (y 1)]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← Fintype.sum_equiv (finTwoArrowEquiv (Fin n)).symm (fun p => (c p.1 (y 0) * c p.2 (y 1)) •
    T (e p.1) (e p.2)) _ fun p => by simp [finTwoArrowEquiv], Fintype.sum_prod_type, sum_comm]
  simp only [smul_sum, smul_smul, mul_comm]

/-- A sum over the basis indices on the sheets at the end. -/
theorem sum_sides [Fintype (Colouring x)] (y : ∀ i : Fin x.size, Fin 2 →
    (x.sheet i).surface.carrier)
    (L : Fin x.rank → Fin x.rank → Module.End k x.carrier →ₗ[k] k) :
    ∑ a : Colouring x, (∏ i, ∏ m, (x.sheet i).surface.coord (a.1 (side x i m)) (y i m)) *
      L (a.2 (tip x 0)) (a.2 (tip x 1)) (List.ofFn fun i => x.act i (along x i
        ((x.sheet i).surface.vec (a.1 (side x i 1)))
          ((x.sheet i).surface.vec (a.1 (side x i 0))))).prod =
      ∑ p, ∑ q, L p q (List.ofFn fun i => x.act i (along x i (y i 1) (y i 0))).prod := by
  let P (i : Fin x.size) : (x.sheet i).surface.carrier →ₗ[k] (x.sheet i).surface.carrier →ₗ[k]
      Module.End k x.carrier :=
    (LinearMap.mul k (Module.End k x.carrier)).flip.compl₁₂ (x.act i)
      (LinearMap.mulLeft k (x.act i (x.sheet i).surface.euler) ∘ₗ x.act i)
  have hP (i : Fin x.size) (p q) : x.act i (along x i p q) = P i q p := act_along x i p q
  have hA (A : SurfaceAlgebra k) (y : A.carrier) : ∑ j : Fin A.rank, A.coord j y • A.vec j = y := by
    rw [Fin.sum_univ_eq_sum_range fun j => A.coord j y • A.vec j]
    exact A.sum_coord_smul_vec y
  simp only [hP]
  refine (Fintype.sum_bijective _ (colouring_bijective x) _ (fun r =>
    (∏ i, ∏ m, (x.sheet i).surface.coord (r.1 i m) (y i m)) * L (r.2 0) (r.2 1) (List.ofFn fun i =>
      P i ((x.sheet i).surface.vec (r.1 i 0)) ((x.sheet i).surface.vec (r.1 i 1))).prod)
        fun a => rfl).trans ?_
  have hE := (sum_smul_prod_ofFn (fun i (β : Fin 2 → Fin (x.sheet i).surface.rank) =>
    ∏ m, (x.sheet i).surface.coord (β m) (y i m)) _).trans (congrArg (fun f => (List.ofFn f).prod)
      (funext fun i => sum_pair (hA (x.sheet i).surface.toSurfaceAlgebra) (P i) (y i)))
  refine (Fintype.sum_prod_type _).trans (sum_comm.trans ((sum_congr rfl fun q _ => ?_).trans
    (((finTwoArrowEquiv (Fin x.rank)).sum_comp fun q => L q.1 q.2 _).trans
      (Fintype.sum_prod_type _))))
  rw [← hE, map_sum]
  exact sum_congr rfl fun r _ => ((L (q 0) (q 1)).map_smul _ _).symm

/-- A sum over the basis indices on the end. -/
theorem sum_end [Fintype (Colouring x)] (R : Module.End k x.carrier)
    (y : ∀ i : Fin x.size, Fin 2 → (x.sheet i).surface.carrier) (v : x.carrier)
    (φ : Module.Dual k x.carrier) :
    ∑ a : Colouring x, x.coord (a.2 (tip x 1)) (R ((List.ofFn fun i => x.act i (along x i
        ((x.sheet i).surface.vec (a.1 (side x i 1)))
          ((x.sheet i).surface.vec (a.1 (side x i 0))))).prod (x.vec (a.2 (tip x 0))))) *
      ((∏ i, ∏ m, (x.sheet i).surface.coord (a.1 (side x i m)) (y i m)) *
        x.coord (a.2 (tip x 0)) v * φ (x.vec (a.2 (tip x 1)))) =
      φ (R ((List.ofFn fun i => x.act i (along x i (y i 1) (y i 0))).prod v)) := by
  have hx (v : x.carrier) : ∑ j : Fin x.rank, x.coord j v • x.vec j = v := by
    refine (sum_congr rfl fun i _ => ?_).trans ((Module.finBasis k x.carrier).sum_repr v)
    rw [LineMultimodule.coord, LineMultimodule.vec, dif_pos i.2, dif_pos i.2]
    rfl
  refine (sum_congr rfl fun a _ => ?_).trans ((sum_sides x y fun p q => (x.coord p v *
    φ (x.vec q)) • x.coord q ∘ₗ R ∘ₗ LinearMap.applyₗ (x.vec p)).trans ?_)
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    smul_eq_mul]
    ring
  · conv_rhs => rw [← hx v]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine sum_congr rfl fun p _ => ?_
    conv_rhs => rw [← hx (R _)]
    simp only [map_sum, map_smul, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun q _ => by
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        smul_eq_mul]
      ring

end Book

end FurtherTheory.EulerExamples
