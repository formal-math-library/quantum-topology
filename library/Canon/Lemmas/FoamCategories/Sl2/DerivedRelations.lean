/-
Local relations of sl2 foams that follow from the listed ones.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderMoves

/-!
# Relations that follow from the listed ones

Bubbles, tubes, necks, saddles, sideways moves and the passing of three rungs in the forms in which
foams are calculated. They follow from isotopy and the ten local relations
`FoamCat.Sl2.ListedRelation`, and so hold for every `FoamCat.Sl2.FoamRelations`.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {a b c : Step m}

/-- The common upright of two rungs at neighbouring nodes with the same direction. -/
theorem Step.ends_of_next (h : a.1 = b.1) (hb : (b.2 : ℕ) = a.2 + 1) :
    a.1 = 1 ∧ b.target = a.source ∧ a.target ≠ b.source ∨
      a.1 = -1 ∧ b.source = a.target ∧ a.source ≠ b.target := by
  rcases Int.units_eq_one_or a.1 with e | e
  · refine Or.inl ⟨e, ?_, ?_⟩ <;>
    simp [Step.source, Step.target, Step.left, Step.right, ← h, e, Fin.ext_iff] <;> omega
  · refine Or.inr ⟨e, ?_, ?_⟩ <;>
    simp [Step.source, Step.target, Step.left, Step.right, ← h, e, Fin.ext_iff,
      show ¬((-1 : ℤˣ) = 1) by decide] <;> omega

variable [FoamRelations m] {x : Option (Labels m)} {ℓ : Labels m}

/-- The empty ladder. -/
def LadderOver.bottom (x : Option (Labels m)) : LadderOver FoamRelations.rel x := ⟨[]⟩

theorem LadderOver.label_bottom (hx : x = some ℓ) (j : Fin m) : (bottom x).label j = ℓ j := by
  subst hx
  rfl

namespace FoamRelations

open LadderOver

/-- A dot slides with a sign across the seam where a rung leaves an upright labelled `2`. -/
theorem dot_slide_source (a : Step m) (hx : x = some ℓ) (h : ℓ a.source = 2) :
    foamCell x [] (.rungDot a) [] + foamCell x [] (.dot a.source) [.single a] ∈
      foamIdeal x [.single a] [.single a] := by
  have e := dot_eq_neg_source (u := bottom x) (a := a) (by rw [label_bottom hx, h]; rfl)
  exact Hom₂.mk_eq_zero_iff.1 (eq_neg_iff_add_eq_zero.1 e)

/-- A bubble in a sheet where labels differing by `1` are joined is a sign. -/
theorem bubble (a : Step m) (hx : x = some ℓ) (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) [] - digonSign a ℓ • 1 ∈
      foamIdeal x [] [] := by
  have := (ℓ a.target).isLt
  have e : cup rfl (bottom x) ≫ cap (a := a) rfl (bottom x) = digonSign a ℓ • 𝟙 _ := by
    rw [digonSign_of_succ h]
    rcases Nat.eq_zero_or_pos (ℓ a.source) with hs | hs
    · rw [hs, pow_zero, one_smul]
      exact cup_cap_detour rfl (by rw [label_bottom hx, hs]) (by rw [label_bottom hx]; omega)
    · rw [show (ℓ a.source : ℕ) = 1 by omega, pow_one, neg_one_smul]
      exact cup_cap_bubble rfl (by rw [label_bottom hx]; omega) (by rw [label_bottom hx]; omega)
  exact Hom₂.mk_eq_mk_iff.1 e

/-- A tube between sheets whose labels differ by `1` is cut with a sign. -/
theorem tube (a : Step m) (hx : x = some ℓ) (h : (ℓ a.target : ℕ) = ℓ a.source + 1) :
    foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] - digonSign a ℓ • 1 ∈
      foamIdeal x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  have := (ℓ a.target).isLt
  have e : cap (a := a) rfl (bottom x) ≫ cup rfl (bottom x) = digonSign a ℓ • 𝟙 _ := by
    rw [digonSign_of_succ h]
    rcases Nat.eq_zero_or_pos (ℓ a.source) with hs | hs
    · rw [hs, pow_zero, one_smul]
      exact cap_cup_detour rfl (by rw [label_bottom hx, hs]) (by rw [label_bottom hx]; omega)
    · rw [show (ℓ a.source : ℕ) = 1 by omega, pow_one, neg_one_smul]
      exact cap_cup_tube rfl (by rw [label_bottom hx]; omega) (by rw [label_bottom hx]; omega)
  exact Hom₂.mk_eq_mk_iff.1 e

/-- A bubble in a sheet labelled `2` with undotted sheets labelled `1` vanishes. -/
theorem bubble_two (a : Step m) (hx : x = some ℓ) (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell x [] (.create a) [] * foamCell x [] (.annihilate a) [] ∈ foamIdeal x [] [] :=
  Hom₂.mk_eq_zero_iff.1 (cup_cap_two (u := bottom x) (a := a) rfl
    (by rw [label_bottom hx, hs]; rfl) (by rw [label_bottom hx, ht]; rfl))

/-- A bubble in a sheet labelled `2` with one dot is a sign. -/
theorem bubble_dot (a : Step m) (hx : x = some ℓ) (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell x [] (.create a) [] * foamCell x [] (.rungDot a) [.single a.reverse] *
        foamCell x [] (.annihilate a) [] - digonSign a ℓ • 1 ∈ foamIdeal x [] [] := by
  rw [digonSign_eq_sign hs ht]
  exact mem_of_listed (Or.inr (Or.inl (.bubble_dot a ℓ hx hs ht)))
    (sub_mem (foamCell_mul_mul_mem rfl rfl rfl rfl) (Submodule.smul_mem _ _ (one_mem_cells _ _)))

/-- The neck-cutting relation of a digon on a sheet labelled `2`. -/
theorem neck (a : Step m) (hx : x = some ℓ) (hs : ℓ a.source = 0) (ht : ℓ a.target = 2) :
    foamCell x [] (.annihilate a) [] * foamCell x [] (.create a) [] *
          foamCell x [.single a] (.rungDot a.reverse) [] +
        foamCell x [] (.rungDot a) [.single a.reverse] * foamCell x [] (.annihilate a) [] *
          foamCell x [] (.create a) [] - digonSign a ℓ • 1 ∈
      foamIdeal x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  rw [digonSign_eq_sign hs ht]
  exact mem_of_listed (Or.inr (Or.inl (.neck a ℓ hx hs ht)))
    (sub_mem (add_mem (foamCell_mul_mul_mem rfl rfl rfl rfl) (foamCell_mul_mul_mem rfl rfl rfl rfl))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))

/-- An undotted bubble in a rung labelled `2` vanishes. -/
theorem split_merge (a : Step m) :
    foamCell x [] (.split a) [] * foamCell x [] (.merge a) [] ∈
      foamIdeal x [.double a] [.double a] :=
  Hom₂.mk_eq_zero_iff.1 (LadderOver.split_merge a (bottom x))

/-- A bubble in a rung labelled `2` with one dot is a sign. -/
theorem split_dot_merge (a : Step m) :
    foamCell x [] (.split a) [] * foamCell x [.single a] (.rungDot a) [] *
        foamCell x [] (.merge a) [] - (a.1 : ℤ) • 1 ∈ foamIdeal x [.double a] [.double a] :=
  mem_of_listed (Or.inr (Or.inl (.split_dot_merge a)))
    (sub_mem (foamCell_mul_mul_mem rfl rfl rfl rfl) (Submodule.smul_mem _ _ (one_mem_cells _ _)))

/-- The neck-cutting relation of a digon in a rung labelled `2`. -/
theorem neck_rungs (a : Step m) :
    foamCell x [.single a] (.rungDot a) [] * mergeSplit x [] a [] -
        mergeSplit x [] a [] * foamCell x [] (.rungDot a) [.single a] - (a.1 : ℤ) • 1 ∈
      foamIdeal x [.single a, .single a] [.single a, .single a] :=
  mem_of_listed (Or.inr (Or.inl (.neck_rungs a)))
    (sub_mem (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (mergeSplit_mem_cells [] a []))
      (mul_mem_cells (mergeSplit_mem_cells [] a []) (foamCell_mem_of_eq rfl rfl)))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))

/-- The neck-cutting relation of a digon in a rung labelled `2`, with the dots exchanged. -/
theorem neck_rungs_left (a : Step m) :
    foamCell x [] (.rungDot a) [.single a] * mergeSplit x [] a [] -
        mergeSplit x [] a [] * foamCell x [.single a] (.rungDot a) [] + (a.1 : ℤ) • 1 ∈
      foamIdeal x [.single a, .single a] [.single a, .single a] := by
  have e : dot a _ ≫ pinch a (bottom x) - pinch a _ ≫ (single a).map (dot a _) =
      -((a.1 : ℤ) • 𝟙 _) := by
    rw [← dot_pinch, dot_single, Preadditive.neg_comp, Preadditive.comp_neg]
    abel
  rw [foamCell_cons]
  exact Hom₂.mk_eq_zero_iff.1 (eq_neg_iff_add_eq_zero.1 e)

/-- The two squares between two uprights labelled `1` are isotopic. -/
theorem square (a : Step m) (hx : x = some ℓ) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    sideways x a * sideways x a.reverse - 1 ∈
      foamIdeal x [.single a, .single a.reverse] [.single a, .single a.reverse] := by
  have h := sideways_mem_cells (x := x) a.reverse
  rw [Step.reverse_reverse] at h
  exact mem_of_listed (Or.inr (Or.inl (.square a ℓ hx hs ht)))
    (sub_mem (mul_mem_cells (sideways_mem_cells a) h) (one_mem_cells _ _))

/-- A creation followed by a sideways move is minus the opposite creation. -/
theorem create_sideways (a : Step m) (hx : x = some ℓ) (hs : ℓ a.source = 1) (ht : ℓ a.target = 1) :
    foamCell x [] (.create a) [] * sideways x a + foamCell x [] (.create a.reverse) [] ∈
      foamIdeal x [] [.single a.reverse, .single a] := by
  have e := cup_slide (u := bottom x) (a := a) rfl a.reverse_reverse
    (by rw [label_bottom hx, hs]; rfl) (by rw [label_bottom hx, ht]; rfl)
  simp only [sideways, mergeSplit, mul_assoc]
  simp only [foamCell_cons]
  simp only [slide, pinch, Functor.map_comp, Category.assoc] at e
  exact Hom₂.mk_eq_zero_iff.1 (eq_neg_iff_add_eq_zero.1 e)

/-- A sideways move followed by an annihilation is minus the opposite annihilation. -/
theorem sideways_annihilate (a : Step m) (hx : x = some ℓ) (hs : ℓ a.source = 1)
    (ht : ℓ a.target = 1) :
    sideways x a * foamCell x [] (.annihilate a.reverse) [] + foamCell x [] (.annihilate a) [] ∈
      foamIdeal x [.single a, .single a.reverse] [] := by
  have e := slide_cap (u := bottom x) (b := a) a.reverse_reverse rfl
    (by rw [label_bottom hx, a.source_reverse, ht]; rfl)
    (by rw [label_bottom hx, a.target_reverse, hs]; rfl)
  simp only [sideways, mergeSplit, mul_assoc]
  simp only [foamCell_cons]
  simp only [slide, pinch, Functor.map_comp, Category.assoc] at e
  exact Hom₂.mk_eq_zero_iff.1 (eq_neg_iff_add_eq_zero.1 e)

/-- The two saddles between a rung and its right neighbour give the difference of their dots. -/
theorem saddle_rungs (a b : Step m) (h : a.1 = b.1) (hb : (b.2 : ℕ) = a.2 + 1) :
    foamCell x [] (.exchange a b) [] * foamCell x [] (.exchange b a) [] -
      (foamCell x [.single a] (.rungDot b) [] - foamCell x [] (.rungDot a) [.single b]) ∈
        foamIdeal x [.single a, .single b] [.single a, .single b] := by
  have hn : a.2 ≠ b.2 := fun e => by rw [e] at hb; omega
  have e : cross a b (bottom x) ≫ cross b a _ = (single a).map (dot b _) - dot a _ := by
    rcases Step.ends_of_next h hb with ⟨e, hj, hk⟩ | ⟨e, hj, hk⟩
    · simp [cross_cross_source hn h hj hk, e]
    · simp [cross_cross_target hn h hj hk, e]
  rw [foamCell_cons]
  exact Hom₂.mk_eq_mk_iff.1 e

/-- The two saddles between a rung and its left neighbour give the difference of their dots. -/
theorem saddle_rungs' (a b : Step m) (h : a.1 = b.1) (hb : (a.2 : ℕ) = b.2 + 1) :
    foamCell x [] (.exchange a b) [] * foamCell x [] (.exchange b a) [] -
      (foamCell x [] (.rungDot a) [.single b] - foamCell x [.single a] (.rungDot b) []) ∈
        foamIdeal x [.single a, .single b] [.single a, .single b] := by
  have hn : a.2 ≠ b.2 := fun e => by rw [e] at hb; omega
  have e : cross a b (bottom x) ≫ cross b a _ = dot a _ - (single a).map (dot b _) := by
    rcases Step.ends_of_next h.symm hb with ⟨e, hj, hk⟩ | ⟨e, hj, hk⟩
    · simp [cross_cross_target hn h hj.symm hk.symm, h, e]
    · simp [cross_cross_source hn h hj.symm hk.symm, h, e]
  rw [foamCell_cons]
  exact Hom₂.mk_eq_mk_iff.1 e

/-- The two ways of passing a rung through two equal neighbours of the same direction differ by a
sign. -/
theorem triple_neighbour (a b : Step m) (h : Adjacent a b) :
    foamCell x [] (.exchange a b) [.single a] * mergeSplit x [.single b] a [] *
        foamCell x [] (.exchange b a) [.single a] -
      foamCell x [.single a] (.exchange b a) [] * mergeSplit x [] a [.single b] *
        foamCell x [.single a] (.exchange a b) [] - passingCorrection a b a • 1 ∈
      foamIdeal x [.single a, .single b, .single a] [.single a, .single b, .single a] := by
  have hn : a.2 ≠ b.2 := fun e => by
    have := h.2
    rw [e] at this
    omega
  have e : cross a b _ ≫ (single b).map (pinch a (bottom x)) ≫ cross b a _ -
      (single a).map (cross b a _) ≫ pinch a _ ≫ (single a).map (cross a b _) =
        passingCorrection a b a • 𝟙 _ := by
    rcases h.2 with hb | hb
    · have hb' : ¬(b.2 : ℕ) = b.2 + 1 + 1 := by omega
      rcases Step.ends_of_next h.1.symm hb with ⟨e, hj, hk⟩ | ⟨e, hj, hk⟩
      · rw [triple_target hn h.1 hj.symm hk.symm]
        simp [passingCorrection, h.1, e, hb, hb']
      · rw [triple_source hn h.1 hj.symm hk.symm]
        simp [passingCorrection, h.1, e, hb, hb']
    · rcases Step.ends_of_next h.1 hb with ⟨e, hj, hk⟩ | ⟨e, hj, hk⟩
      · rw [triple_source hn h.1 hj hk]
        simp [passingCorrection, ← h.1, e, hb]
      · rw [triple_target hn h.1 hj hk]
        simp [passingCorrection, ← h.1, e, hb]
  simp only [mergeSplit, mul_assoc]
  simp only [foamCell_cons]
  simp only [pinch, Functor.map_comp, Category.assoc] at e
  exact Hom₂.mk_eq_mk_iff.1 e

/-- The two ways of passing three rungs past each other differ by the correction of equal outer
rungs. -/
theorem triple (a b c : Step m) (hab : CanPass a b) (hbc : CanPass b c) (hac : CanPass a c) :
    pass x [] a b [.single c] * pass x [.single b] a c [] * pass x [] b c [.single a] -
        pass x [.single a] b c [] * pass x [] a c [.single b] * pass x [.single c] a b [] -
        passingCorrection a b c • 1 ∈
      foamIdeal x [.single a, .single b, .single c] [.single c, .single b, .single a] := by
  by_cases h : a = c ∧ Adjacent a b
  · obtain ⟨rfl, h⟩ := h
    have hn : a ≠ b := fun e => by
      have := h.2
      rw [e] at this
      omega
    simpa [pass, hn, hn.symm] using triple_neighbour a b h
  · have h' : a = c → ¬Adjacent a b := not_and.1 h
    rw [passingCorrection_eq_zero h', zero_smul, sub_zero]
    exact mem_of_listed (Or.inl (.pass_triple a b c hab hbc hac h')) (sub_mem
      (mul_mem_cells (mul_mem_cells (pass_mem_cells _ _ rfl rfl) (pass_mem_cells _ _ rfl rfl))
        (pass_mem_cells _ _ rfl rfl))
      (mul_mem_cells (mul_mem_cells (pass_mem_cells _ _ rfl rfl) (pass_mem_cells _ _ rfl rfl))
        (pass_mem_cells _ _ rfl rfl)))

end FoamRelations

end FoamCat.Sl2
