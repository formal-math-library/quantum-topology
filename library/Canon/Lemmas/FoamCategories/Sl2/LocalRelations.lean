/-
The listed relations of sl2 foams hold in the evaluation.
-/
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Gauge
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Square
import Canon.Lemmas.FoamCategories.Sl2.FoamModel.Triple

/-!
# The local relations of foams

A local relation is a combination of foams that evaluates to zero however it is closed off. The
relations by which foams are calculated do so: two dots, dots that slide across seams, bubbles,
tubes and necks, saddles, squares, folds, and three rungs that pass each other.

* `FoamCat.Sl2.LocalRelation.of_listed`: the listed relations are local relations.
* `FoamCat.Sl2.FoamRelations.all`, `FoamCat.Sl2.FoamRelations.listed`: the largest and the smallest
  family of relations of foams.
-/

open PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

namespace LocalRelation

open Colouring

variable {m : ℕ} {x : Option (Labels m)} {u v : List (Rung m)} {ρ : Cell m}

/-- A homogeneous combination of foams that the model of two pigments kills is a local relation. -/
theorem of_pathOp (hc : ρ ∈ foamCells x u v)
    (hd : ∃ d, ρ ∈ PreCell.homogeneousPart ℤ Gen.degree d)
    (h : ∀ {K : Type} [Field K] {y : Bool → K}, y false ≠ y true → y false + y true = 0 →
      ∀ {s}, IsPath fits rungMove x u s → pathOp ℤ (genOp y) ρ (Finsupp.single s 1) = 0) :
    LocalRelation x u v ρ :=
  ⟨ρ, hc, hd, fun _ hs => (evaluation_eq_zero_iff genericVar_ne hc hs).2
    (h genericVar_ne genericVar_add hs), FurtherTheory.PresentedBaseChange.toRing_int ρ⟩

/-- The signed label difference at a step. -/
theorem gap_signed (a : Step m) {ℓ : Labels m} (hx : x = some ℓ) :
    (a.1 : ℤ) * a.gapAt x = (ℓ a.target : ℤ) - ℓ a.source := by
  subst hx
  exact a.gap_signed ℓ

/-- Two dots on a facet labelled `1` are the parameter. -/
theorem two_dots (j : Fin m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ j = 1) :
    LocalRelation x [] []
      (foamCell x [] (.dot j) [] * foamCell x [] (.dot j) [] - foamCell x [] .param []) :=
  of_pathOp (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (foamCell_mem_of_eq rfl rfl))
    ⟨4, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart dot_mem dot_mem) rfl)
      param_mem⟩
    fun _ hy' => pathOp_two_dots hy' hx h

/-- Dot sliding across the seam where a rung joins an upright labelled `1` to give `2`. -/
theorem dot_slide_target (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ a.target = 1) :
    LocalRelation x [.single a] [.single a]
      (foamCell x [] (.rungDot a) [] + foamCell x [.single a] (.dot a.target) []) :=
  of_pathOp (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
    ⟨2, add_mem rungDot_mem dot_mem⟩ fun _ hy' => pathOp_dot_slide_target hy' hx h

/-- Dot sliding across the seam where a rung leaves an upright labelled `2` to give `1`. -/
theorem dot_slide_source (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (h : ℓ a.source = 2) :
    LocalRelation x [.single a] [.single a]
      (foamCell x [] (.rungDot a) [] + foamCell x [] (.dot a.source) [.single a]) :=
  of_pathOp (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
    ⟨2, add_mem rungDot_mem dot_mem⟩ fun _ hy' => pathOp_dot_slide_source hy' hx h

/-- The two saddles between two uprights labelled `1` give the difference of their dots. -/
theorem saddle (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    LocalRelation x [] []
      (foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) [] -
        (foamCell x [] (.dot a.right) [] - foamCell x [] (.dot a.left) [])) := by
  refine of_pathOp
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
    ⟨2, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart create_mem annihilate_mem) ?_)
      (sub_mem dot_mem dot_mem)⟩
    fun _ hy' => pathOp_saddle hy' hx hs ht
  simp [gap_signed a hx, hs, ht]

/-- A bubble in a sheet where labels differing by `1` are joined is a sign. -/
theorem bubble (a : Step m) (ℓ : Labels m) (hx : x = some ℓ)
    (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    LocalRelation x [] []
      (foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) [] - digonSign a ℓ • 1) := by
  refine of_pathOp
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart create_mem annihilate_mem) ?_)
      (smul_one_mem _)⟩
    fun _ _ => pathOp_bubble hx h
  simp [gap_signed a hx, h]

/-- A bubble in a sheet labelled `2` with undotted sheets labelled `1` vanishes. -/
theorem bubble_two (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
    (ht : ℓ a.target = 2) :
    LocalRelation x [] [] (foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) []) :=
  of_pathOp (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
    ⟨_, mul_mem_homogeneousPart create_mem annihilate_mem⟩ fun _ _ => pathOp_bubble_two hx hs ht

/-- A bubble in a sheet labelled `2` with one dot is a sign. -/
theorem bubble_two_dot (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
    (ht : ℓ a.target = 2) :
    LocalRelation x [] []
      (foamCell x [] (.create a) [] * foamCell x [] (.rungDot a) [.single a.reverse] *
        foamCell x [] (.annihilate a) [] - digonSign a ℓ • 1) := by
  refine of_pathOp
    (sub_mem (mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl)
      (foamCell_mem_of_eq rfl rfl)) (foamCell_mem_of_eq rfl rfl))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart create_mem rungDot_mem) annihilate_mem) ?_) (smul_one_mem _)⟩
    fun hy _ => pathOp_bubble_two_dot hy hx hs ht
  simp [gap_signed a hx, hs, ht]

/-- A tube between sheets whose labels differ by `1` is cut with a sign. -/
theorem tube (a : Step m) (ℓ : Labels m) (hx : x = some ℓ)
    (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    LocalRelation x [.single a, .single a.reverse] [.single a, .single a.reverse]
      (foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] - digonSign a ℓ • 1) := by
  refine of_pathOp
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart annihilate_mem create_mem) ?_)
      (smul_one_mem _)⟩
    fun _ _ => pathOp_tube hx h
  simp [gap_signed a hx, h]

/-- The neck-cutting relation of a digon on a sheet labelled `2`. -/
theorem neck (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 0)
    (ht : ℓ a.target = 2) :
    LocalRelation x [.single a, .single a.reverse] [.single a, .single a.reverse]
      (foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] *
          foamCell x [.single a] (.rungDot a.reverse) [] +
        foamCell x [] (.rungDot a) [.single a.reverse] * foamCell x [] (.annihilate a) [] *
          foamCell x [] (.create a) [] - digonSign a ℓ • 1) := by
  refine of_pathOp
    (sub_mem (add_mem
      (mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
        (foamCell_mem_of_eq rfl rfl))
      (mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
        (foamCell_mem_of_eq rfl rfl))) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    ⟨0, sub_mem (add_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart annihilate_mem create_mem) rungDot_mem) ?_)
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart rungDot_mem annihilate_mem) create_mem) ?_)) (smul_one_mem _)⟩
    fun hy hy' => pathOp_neck hy hy' hx hs ht <;>
  simp [gap_signed a hx, hs, ht]

/-- An undotted bubble in a rung labelled `2` vanishes. -/
theorem split_merge (a : Step m) :
    LocalRelation x [.double a] [.double a]
      (foamCell x [] (.split a) [] * foamCell x [] (.merge a) []) :=
  of_pathOp (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
    ⟨_, mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl)
      (foamCell_mem (d := -1) fun _ _ => rfl)⟩ fun _ _ => pathOp_split_merge

/-- A bubble in a rung labelled `2` with one dot is a sign. -/
theorem split_dot_merge (a : Step m) :
    LocalRelation x [.double a] [.double a]
      (foamCell x [] (.split a) [] * foamCell x [.single a] (.rungDot a) [] *
        foamCell x [] (.merge a) [] - (a.1 : ℤ) • 1) :=
  of_pathOp
    (sub_mem (mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl)
      (foamCell_mem_of_eq rfl rfl)) (foamCell_mem_of_eq rfl rfl))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    ⟨0, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart (foamCell_mem (d := -1) fun _ _ => rfl) rungDot_mem)
      (foamCell_mem (d := -1) fun _ _ => rfl)) (by norm_num)) (smul_one_mem _)⟩
    fun hy _ => pathOp_split_dot_merge hy

/-- The neck-cutting relation between two rungs labelled `1`. -/
theorem neck_rungs (a : Step m) :
    LocalRelation x [.single a, .single a] [.single a, .single a]
      (foamCell x [.single a] (.rungDot a) [] * mergeSplit x [] a [] -
        mergeSplit x [] a [] * foamCell x [] (.rungDot a) [.single a] - (a.1 : ℤ) • 1) :=
  of_pathOp
    (sub_mem (sub_mem
      (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (mergeSplit_mem_cells [] a []))
      (mul_mem_cells (mergeSplit_mem_cells [] a []) (foamCell_mem_of_eq rfl rfl)))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
    ⟨0, sub_mem (sub_mem
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart rungDot_mem mergeSplit_mem)
        (by norm_num))
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart mergeSplit_mem rungDot_mem)
        (by norm_num))) (smul_one_mem _)⟩
    fun hy _ => pathOp_neck_rungs hy

/-- Saddles between neighbouring rungs give the difference of their dots. -/
theorem saddle_rungs (a b : Step m) (h : a.1 = b.1) (hb : (b.2 : ℕ) = a.2 + 1) :
    LocalRelation x [.single a, .single b] [.single a, .single b]
      (foamCell x [] (.exchange a b) [] * foamCell x [] (.exchange b a) [] -
        (foamCell x [.single a] (.rungDot b) [] - foamCell x [] (.rungDot a) [.single b])) := by
  refine of_pathOp
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
    ⟨2, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart exchange_mem exchange_mem) ?_)
      (sub_mem rungDot_mem rungDot_mem)⟩
    fun _ _ => pathOp_saddle_rungs_right h hb
  simp [Adjacent, h, hb]

/-- Saddles between neighbouring rungs give the difference of their dots. -/
theorem saddle_rungs' (a b : Step m) (h : a.1 = b.1) (hb : (a.2 : ℕ) = b.2 + 1) :
    LocalRelation x [.single a, .single b] [.single a, .single b]
      (foamCell x [] (.exchange a b) [] * foamCell x [] (.exchange b a) [] -
        (foamCell x [] (.rungDot a) [.single b] - foamCell x [.single a] (.rungDot b) [])) := by
  refine of_pathOp
    (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
    ⟨2, sub_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart exchange_mem exchange_mem) ?_)
      (sub_mem rungDot_mem rungDot_mem)⟩
    fun _ _ => pathOp_saddle_rungs_left h hb
  simp [Adjacent, h, hb]

/-- The square relation: the isotopic squares between two uprights labelled `1`. -/
theorem square (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    LocalRelation x [.single a, .single a.reverse] [.single a, .single a.reverse]
      (sideways x a * sideways x a.reverse - 1) := by
  have hr := sideways_mem_cells (x := x) a.reverse
  rw [Step.reverse_reverse] at hr
  exact of_pathOp (sub_mem (mul_mem_cells (sideways_mem_cells a) hr) (one_mem_cells _ _))
    ⟨0, sub_mem (mem_homogeneousPart_of_eq
      (mul_mem_homogeneousPart (sideways_mem a) (sideways_mem a.reverse)) rfl)
      one_mem_homogeneousPart⟩
    fun hy _ => pathOp_square hy hx hs ht

/-- A fold on the right of a rung leaving two uprights labelled `1` is a sign. -/
theorem fold_right (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    LocalRelation x [.single a] [.single a]
      (foamCell x [.single a] (.create a) [] * mergeSplit x [] a [.single a.reverse] *
        foamCell x [.single a] (.annihilate a) [] + 1) := by
  refine of_pathOp
    (add_mem (mul_mem_cells (mul_mem_cells (foamCell_mem_of_eq rfl rfl)
      (mergeSplit_mem_cells [] a [.single a.reverse])) (foamCell_mem_of_eq rfl rfl))
      (one_mem_cells _ _))
    ⟨0, add_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart create_mem mergeSplit_mem) annihilate_mem) ?_)
      one_mem_homogeneousPart⟩
    fun hy _ => pathOp_fold_right hy hx hs ht
  simp [gap_signed a hx, hs, ht]

/-- A fold on the left of a rung reaching two uprights labelled `1` is a sign. -/
theorem fold_left (a : Step m) (ℓ : Labels m) (hx : x = some ℓ) (hs : ℓ a.source = 2)
    (ht : ℓ a.target = 0) :
    LocalRelation x [.single a] [.single a]
      (foamCell x [] (.create a.reverse) [.single a] * mergeSplit x [.single a.reverse] a [] *
        foamCell x [] (.annihilate a.reverse) [.single a] + 1) := by
  refine of_pathOp
    (add_mem (mul_mem_cells (mul_mem_cells
      (foamCell_mem_of_eq rfl (by simp [Piece.cod, Step.reverse_reverse]))
      (mergeSplit_mem_cells [.single a.reverse] a []))
      (foamCell_mem_of_eq (by simp [Piece.dom, Step.reverse_reverse]) rfl)) (one_mem_cells _ _))
    ⟨0, add_mem (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart create_mem mergeSplit_mem) annihilate_mem) ?_)
      one_mem_homogeneousPart⟩
    fun hy _ => pathOp_fold_left hy hx hs ht
  have hg := gap_signed a hx
  obtain ⟨-, -, h3, -⟩ := a.gapChange_self
  simp only [hs, ht, Fin.val_zero, Fin.val_two, Nat.cast_zero, Nat.cast_ofNat, zero_sub] at hg
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h3, Step.gapAt_reverse]
  simp only [Step.reverse, Units.val_neg]
  linear_combination (2 : ℤ) * hg + 4 * a.sign_sq

/-- The two ways of passing three rungs past each other differ by the correction of equal outer
rungs. -/
theorem triple (a b c : Step m) (hab : CanPass a b) (hbc : CanPass b c) (hac : CanPass a c) :
    LocalRelation x [.single a, .single b, .single c] [.single c, .single b, .single a]
      (pass x [] a b [.single c] * pass x [.single b] a c [] * pass x [] b c [.single a] -
        pass x [.single a] b c [] * pass x [] a c [.single b] * pass x [.single c] a b [] -
        passingCorrection a b c • 1) := by
  refine of_pathOp (sub_mem (sub_mem
    (mul_mem_cells (mul_mem_cells (pass_mem_cells _ _ rfl rfl) (pass_mem_cells _ _ rfl rfl))
      (pass_mem_cells _ _ rfl rfl))
    (mul_mem_cells (mul_mem_cells (pass_mem_cells _ _ rfl rfl) (pass_mem_cells _ _ rfl rfl))
      (pass_mem_cells _ _ rfl rfl))) ?_) ?_ fun hy _ => pathOp_triple hy hab hbc hac
  · by_cases h : a = c
    · subst h
      exact Submodule.smul_mem _ _ (one_mem_cells _ _)
    · simp [passingCorrection, h]
  by_cases hc : passingCorrection a b c = 0
  · refine ⟨_, sub_mem (sub_mem
      (mul_mem_homogeneousPart (mul_mem_homogeneousPart pass_mem pass_mem) pass_mem)
      (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
        (mul_mem_homogeneousPart pass_mem pass_mem) pass_mem) (by ring))) ?_⟩
    simp [hc]
  have hh : a = c ∧ a.1 = b.1 ∧ ((b.2 : ℕ) = a.2 + 1 ∨ (a.2 : ℕ) = b.2 + 1) := by
    unfold passingCorrection at hc
    split_ifs at hc with h1 h2 h3
    · exact ⟨h1.1, h1.2, Or.inl h2⟩
    · exact ⟨h1.1, h1.2, Or.inr h3⟩
    all_goals exact absurd rfl hc
  obtain ⟨rfl, hs, hp⟩ := hh
  have hne : a ≠ b := fun e => by subst e; omega
  have hA : Adjacent a b := ⟨hs, hp.symm⟩
  have hB : Adjacent b a := ⟨hs.symm, hp⟩
  refine ⟨0, sub_mem (sub_mem
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart pass_mem pass_mem) pass_mem) ?_)
    (mem_homogeneousPart_of_eq (mul_mem_homogeneousPart
      (mul_mem_homogeneousPart pass_mem pass_mem) pass_mem) ?_)) (smul_one_mem _)⟩ <;>
  simp [hne, Ne.symm hne, hA, hB]

/-- The listed relations are local relations. -/
theorem of_listed (h : ListedRelation x u v ρ) : LocalRelation x u v ρ := by
  have succ {a : Step m} {ℓ : Labels m} (hs : ℓ a.source = 1) (ht : ℓ a.target = 2) :
      (ℓ a.target : ℕ) = ℓ a.source + 1 ∧ digonSign a ℓ = -1 := by
    have e : (ℓ a.target : ℕ) = ℓ a.source + 1 := by rw [hs, ht]; rfl
    exact ⟨e, by rw [digonSign_of_succ e, hs]; rfl⟩
  cases h with
  | two_dots j ℓ hx h => exact two_dots j ℓ hx h
  | dot_slide a ℓ hx h => exact dot_slide_target a ℓ hx h
  | saddle a ℓ hx hs ht => exact saddle a ℓ hx hs ht
  | bubble a ℓ hx hs ht => simpa [(succ hs ht).2] using bubble a ℓ hx (succ hs ht).1
  | tube a ℓ hx hs ht => simpa [(succ hs ht).2] using tube a ℓ hx (succ hs ht).1
  | bubble_dot a ℓ hx hs ht =>
    simpa only [digonSign_eq_sign hs ht] using bubble_two_dot a ℓ hx hs ht
  | neck a ℓ hx hs ht => simpa only [digonSign_eq_sign hs ht] using neck a ℓ hx hs ht
  | split_dot_merge a => exact split_dot_merge a
  | neck_rungs a => exact neck_rungs a
  | square a ℓ hx hs ht => exact square a ℓ hx hs ht

end LocalRelation

variable {m : ℕ}

/-- All relations of foams. -/
instance FoamRelations.all : FoamRelations m where
  rel := relations
  listed_subset _ _ _ _ := Or.imp_right (Or.imp_left LocalRelation.of_listed)
  subset_relations _ _ _ := subset_rfl

/-- The relations of the largest family. -/
@[simp]
theorem FoamRelations.rel_all : (FoamRelations.rel : Option (Labels m) → _) = relations := rfl

/-- The listed relations of foams. -/
abbrev FoamRelations.listed : FoamRelations m where
  rel := listedRelations
  listed_subset _ _ _ := subset_rfl
  subset_relations _ _ _ _ := Or.imp_right (Or.imp_left LocalRelation.of_listed)

end FoamCat.Sl2
