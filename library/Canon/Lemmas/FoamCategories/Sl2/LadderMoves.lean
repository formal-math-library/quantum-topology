/-
Consequences of the listed relations of sl2 foams on top of a ladder.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderRelations

/-!
# Consequences of the listed relations

Equations between elementary foams on top of a ladder that follow from the listed local relations
and isotopy.

* `fold_left`, `fold_right`: a fold beside a rung is a sign.
* `cup_slide`, `slide_cap`: a slide move beside a creation or an annihilation.
* `dot_eq_neg_source`: a dot slides across the other kind of seam.
* `cross_cross_source`, `cross_cross_target`: neighbouring rungs moved past each other and back.
* `triple_source`, `triple_target`: three rungs brought into the opposite order in two ways.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {a b c : Step m}

theorem Step.source_eq (h : a.reverse = b) : b.source = a.target := h ▸ a.source_reverse

theorem Step.target_eq (h : a.reverse = b) : b.target = a.source := h ▸ a.target_reverse

/-- Opposite rungs are not neighbours with the same direction. -/
theorem Step.not_adjacent (hd : a.1 = c.1) (h : a.reverse = b) : ¬Adjacent b c := by
  rintro ⟨e, -⟩
  rw [← h, ← hd] at e
  rcases Int.units_eq_one_or a.1 with e' | e' <;> simp [Step.reverse, e'] at e

namespace LadderOver

variable [FoamRelations m] {x : Option (Labels m)} {u v : LadderOver FoamRelations.rel x}

/-- A dot slides round an annihilation. -/
theorem dot_cap (h : a.reverse = b) (h' : b.reverse = a) (u : LadderOver FoamRelations.rel x) :
    dot a _ ≫ cap h u = (single a).map (dot b u) ≫ cap h u := by
  have e : dot b u = cup h' _ ≫ (single b).map (dot a _ ≫ cap h u) := by
    rw [← Category.id_comp (dot b u), ← zigzag_left h' h, Category.assoc, dot_naturality,
      cup_dot_assoc, Functor.map_comp]
  rw [e, Functor.map_comp, Category.assoc, cap_naturality, zigzag_right_assoc]

/-- An undotted bubble in a sheet labelled `2` vanishes. -/
theorem cup_cap_two (h : a.reverse = b) (hs : u.label a.source = 0) (ht : u.label a.target = 2) :
    cup h u ≫ cap h u = 0 := by
  have d := cup_dot_cap h hs ht
  have d' : cup h u ≫ (single a).map (dot b u) ≫ cap h u = (a.1 : ℤ) • 𝟙 _ := by
    rw [← cup_dot_assoc, d]
  have n := congrArg (fun t => cup h u ≫ t ≫ cap h u) (neck h hs ht)
  simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc, d', Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, Category.comp_id] at n
  rw [reassoc_of% d] at n
  simp only [Preadditive.zsmul_comp, Category.id_comp, add_eq_right] at n
  rcases Int.units_eq_one_or a.1 with e | e <;> simpa [e] using n

/-- The dots on two equal rungs are opposite. -/
theorem dot_single (a : Step m) (u : LadderOver FoamRelations.rel x) :
    dot a ((single a).obj u) = -(single a).map (dot a u) := by
  by_cases h0 : ((single a).obj ((single a).obj u)).top = none
  · rw [eq_zero_of_none h0 (dot a _), eq_zero_of_none h0 (-_)]
  rw [top_single_eq_none, not_or, not_lt] at h0
  obtain ⟨hs, ht⟩ := label_of_single h0.1
  obtain ⟨-, ht', -⟩ := label_single hs ht
  rw [dot_eq_neg (by omega), dot_of_target (by omega)]

/-- A dot and the closing and opening of two rungs. -/
theorem dot_pinch (a : Step m) (u : LadderOver FoamRelations.rel x) :
    dot a _ ≫ pinch a u + pinch a u ≫ dot a _ = -((a.1 : ℤ) • 𝟙 _) := by
  rw [← neck_rungs, dot_single, Preadditive.neg_comp, Preadditive.comp_neg]
  abel

/-- A dot and the closing and opening of two rungs. -/
theorem map_dot_pinch (a : Step m) (u : LadderOver FoamRelations.rel x) :
    (single a).map (dot a u) ≫ pinch a u + pinch a u ≫ (single a).map (dot a u) =
      (a.1 : ℤ) • 𝟙 _ := by
  rw [← neck_rungs, dot_single, Preadditive.comp_neg, sub_neg_eq_add]

/-- An undotted bubble in a rung labelled `2` vanishes. -/
theorem split_merge (a : Step m) (u : LadderOver FoamRelations.rel x) :
    split a u ≫ merge a u = 0 := by
  have d := split_dot_merge a u
  have n := congrArg (fun t => split a u ≫ t ≫ merge a u) (map_dot_pinch a u)
  simp only [pinch, Preadditive.comp_add, Preadditive.add_comp, Category.assoc, d,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, Category.id_comp,
    split_dot_merge_assoc, add_eq_left] at n
  rcases Int.units_eq_one_or a.1 with e | e <;> simpa [e] using n

/-- A slide move before an annihilation. -/
@[reassoc]
theorem map_slide_cap (h : a.reverse = b) (h' : b.reverse = a)
    (u : LadderOver FoamRelations.rel x) :
    (single a).map (slide h h' u) ≫ cap h _ = pinch a _ ≫ (single a).map (cap h u) := by
  rw [slide, Functor.map_comp, Category.assoc, cap_naturality, zigzag_right_assoc h h']

/-- A slide move carries the annihilation to minus the opposite one. -/
theorem slide_cap (h : a.reverse = b) (h' : b.reverse = a) (hs : u.label a.source = 1)
    (ht : u.label a.target = 1) : slide h' h u ≫ cap h u = -cap h' u := by
  obtain ⟨l1, l2, -⟩ := label_single (a := a) (u := u) (by omega) (by omega)
  have hST := slide_slide h' h (u := u) (by rwa [Step.source_eq h]) (by rwa [Step.target_eq h])
  have e1 : cup h _ ≫ (single a).map (slide h' h u) ≫ dot a _ ≫ pinch a _ ≫
      (single a).map (cap h u) = (a.1 : ℤ) • 𝟙 _ := by
    rw [← map_slide_cap h h', dot_naturality_assoc, ← Functor.map_comp_assoc, hST,
      CategoryTheory.Functor.map_id, Category.id_comp, cup_dot_cap h (by omega) (by omega)]
  have e2 : cup h _ ≫ (single a).map (slide h' h u) ≫ pinch a _ ≫ dot a _ ≫
      (single a).map (cap h u) = 0 := by
    rw [← dot_naturality, ← map_slide_cap_assoc h h', ← Functor.map_comp_assoc, hST,
      CategoryTheory.Functor.map_id, Category.id_comp,
      reassoc_of% cup_cap_two h (u := (single a).obj u) (by omega) (by omega), Limits.zero_comp]
  have e := congrArg (fun t => cup h _ ≫ (single a).map (slide h' h u) ≫ t ≫
    (single a).map (cap h u)) (dot_pinch a ((single b).obj u))
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, e1, e2, add_zero,
    Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, ← Functor.map_comp] at e
  have e' : cup h _ ≫ (single a).map (slide h' h u ≫ cap h u) = -𝟙 _ :=
    a.1.isUnit.smul_left_cancel.1 (by rw [smul_neg, e, neg_neg])
  have e := congrArg (fun t => (single b).map t ≫ cap h' u) e'
  simpa only [Functor.map_comp _ (cup h _), Category.assoc, cap_naturality,
    zigzag_right_assoc h' h, Functor.map_neg, CategoryTheory.Functor.map_id, Preadditive.neg_comp,
    Category.id_comp] using e

/-- A fold on the left of a rung is a sign. -/
theorem fold_left (h : a.reverse = b) (h' : b.reverse = a) (hs : u.label b.source = 2)
    (ht : u.label b.target = 0) :
    cup h _ ≫ (single a).map (pinch b u) ≫ cap h _ = -𝟙 _ := by
  obtain ⟨l1, l2, -⟩ := label_single (a := b) (u := u) (by omega) (by omega)
  have e := slide_cap h h' (u := (single b).obj u) (by rw [← Step.target_eq h]; omega)
    (by rw [← Step.source_eq h]; omega)
  rw [slide, Category.assoc, Functor.map_comp, Category.assoc, cap_naturality] at e
  have e' := congrArg (fun t => (single b).map (cup h u) ≫ t) e
  simpa only [cup_naturality_assoc, ← Functor.map_comp_assoc, pinch_naturality,
    cap_naturality_assoc, Functor.map_comp_assoc _ (pinch b u), zigzag_right h' h,
    Preadditive.comp_neg, Category.comp_id] using e'

/-- A fold on the right of a rung is a sign. -/
theorem fold_right (h : a.reverse = b) (h' : b.reverse = a) (hs : u.label a.source = 1)
    (ht : u.label a.target = 1) :
    (single a).map (cup h u) ≫ pinch a _ ≫ (single a).map (cap h u) = -𝟙 _ := by
  obtain ⟨l1, l2, -⟩ := label_single (a := a) (u := u) (by omega) (by omega)
  have hST := slide_slide h' h (u := u) (by rwa [Step.source_eq h]) (by rwa [Step.target_eq h])
  have hb : (b.1 : ℤ) = -(a.1 : ℤ) := by rw [← h]; simp [Step.reverse]
  have e1 : cup h _ ≫ (single a).map (cup h _ ≫ (single a).map
      ((single b).map (dot b ((single a).obj u)) ≫ pinch b _ ≫ (single b).map (cap h' u))) =
      cup h _ ≫ dot a _ ≫ (single a).map (slide h' h u) := by
    rw [Functor.map_comp _ ((single b).map _), ← cup_naturality_assoc, Functor.map_comp,
      cup_dot_assoc, slide]
  have e2 : cup h _ ≫ (single a).map (cup h _ ≫ (single a).map
      (pinch b _ ≫ (single b).map (dot b ((single a).obj u)) ≫ (single b).map (cap h' u))) =
      dot a u ≫ cup h _ ≫ (single a).map (slide h' h u) := by
    rw [← Functor.map_comp (single b), dot_cap h' h, Functor.map_comp (single b),
      ← pinch_naturality_assoc, Functor.map_comp _ ((single b).map _),
      ← cup_naturality_assoc, Functor.map_comp, ← cup_naturality_assoc, slide]
  have e3 : cup h _ ≫ (single a).map (cup h _ ≫ (single a).map ((single b).map (cap h' u))) =
      (single a).map (cup h u) := by
    rw [← cup_naturality, Functor.map_comp, zigzag_left_assoc h h']
  have e := congrArg (fun t => (cup h _ ≫ (single a).map (cup h _ ≫ (single a).map
    (t ≫ (single b).map (cap h' u)))) ≫ (single a).map (slide h h' u) ≫ cap h _)
      (map_dot_pinch b ((single a).obj u))
  simp only [Preadditive.add_comp, Category.assoc _ _ ((single b).map (cap h' u)),
    Functor.map_add, Preadditive.comp_add, e1, e2, hb, Preadditive.zsmul_comp, Category.id_comp,
    Functor.map_zsmul, Preadditive.comp_zsmul, e3] at e
  simp only [Category.assoc, ← Functor.map_comp_assoc, hST, CategoryTheory.Functor.map_id,
    Category.id_comp, cup_dot_cap h (u := (single a).obj u) (by omega) (by omega),
    cup_cap_two h (u := (single a).obj u) (by omega) (by omega), Limits.comp_zero, add_zero] at e
  rw [← map_slide_cap h h']
  exact a.1.isUnit.smul_left_cancel.1 (by
    rw [smul_neg, e, neg_smul, neg_neg, Functor.map_comp_assoc])

/-- A slide move carries the creation to minus the opposite one. -/
theorem cup_slide (h : a.reverse = b) (h' : b.reverse = a) (hs : u.label a.source = 1)
    (ht : u.label a.target = 1) : cup h u ≫ slide h h' u = -cup h' u := by
  rw [slide, cup_naturality_assoc, ← Functor.map_comp, fold_right h h' hs ht, Functor.map_neg,
    CategoryTheory.Functor.map_id, Preadditive.comp_neg, Category.comp_id]

/-- Neck-cutting in a sheet labelled `2` between two uprights labelled `1`. -/
theorem cap_cup_saddle (h : a.reverse = b) (h' : b.reverse = a) (hs : u.label a.source = 1)
    (ht : u.label a.target = 1) :
    cap h u ≫ cup h u =
      (a.1 : ℤ) • ((single a).map ((single b).map (dotAt a.source u)) - dot a _) := by
  have c := cup_slide h' h (u := u) (by rwa [Step.source_eq h]) (by rwa [Step.target_eq h])
  have e := congrArg (fun t => cup h' _ ≫ (single b).map (t ≫ (single a).map (cap h u)))
    (neck_rungs a ((single b).obj u))
  have e1 : cup h' _ ≫ (single b).map ((single a).map (dot a _) ≫ pinch a _ ≫
      (single a).map (cap h u)) = dot a _ ≫ slide h h' u := by
    rw [Functor.map_comp, ← cup_naturality_assoc, slide]
  have e2 : cup h' _ ≫ (single b).map (pinch a _ ≫ dot a _ ≫ (single a).map (cap h u)) =
      (single a).map ((single b).map (dotAt a.source u)) ≫ slide h h' u := by
    rw [← dot_naturality, slide_naturality, ← dot_of_source hs, slide, Category.assoc,
      ← Functor.map_comp, Category.assoc]
  simp only [Preadditive.sub_comp, Category.assoc, Functor.map_sub, Preadditive.comp_sub, e1, e2,
    Preadditive.zsmul_comp, Category.id_comp, Functor.map_zsmul, Preadditive.comp_zsmul,
    ← cup_naturality] at e
  have e3 := congrArg (fun t => t ≫ slide h' h u) e
  simp only [Preadditive.sub_comp, Category.assoc, slide_slide h h' hs ht, Category.comp_id,
    Preadditive.zsmul_comp, c, Preadditive.comp_neg, smul_neg] at e3
  refine a.1.isUnit.smul_left_cancel.1 ?_
  rw [smul_smul, Int.units_coe_mul_self, one_smul, ← neg_sub, e3, neg_neg]

/-- A dot changes its sign when it slides across the seam where a rung leaves a facet labelled
`2`. -/
theorem dot_eq_neg_source (hs : u.label a.source = 2) :
    dot a u = -dotAt a.source ((single a).obj u) := by
  by_cases h0 : ((single a).obj u).top = none
  · rw [eq_zero_of_none h0 (dot a u), eq_zero_of_none h0 (-_)]
  rw [top_single_eq_none, not_or, not_lt] at h0
  obtain ⟨l1, -⟩ := label_single h0.1 h0.2
  have h : a.reverse = a.reverse := rfl
  have h' : a.reverse.reverse = a := a.reverse_reverse
  have e := dot_eq_neg (a := a.reverse) (u := (single a).obj u) (by rw [a.target_reverse]; omega)
  rw [a.target_reverse] at e
  rw [← Category.comp_id (dot a u), ← zigzag_right h h', ← dot_naturality_assoc, dot_cap h h', e,
    Functor.map_neg, Preadditive.neg_comp, cap_naturality, Preadditive.comp_neg,
    zigzag_right_assoc h h']

/-- An exchange turned by a quarter the other way is an exchange. -/
theorem cross_rotate' (h : a.reverse = b) (h' : b.reverse = a) (hc : a.2 ≠ c.2)
    (u : LadderOver FoamRelations.rel x) :
    (single a).map ((single c).map (cup h' u) ≫ cross c b _) ≫ cap h _ = cross a c u := by
  rw [← cross_rotate h h' hc, Functor.map_comp, Functor.map_comp _ (cup h' _), Category.assoc,
    Category.assoc, cap_naturality, zigzag_right_assoc h h', cross_naturality_assoc,
    ← Functor.map_comp, zigzag_right h h', CategoryTheory.Functor.map_id, Category.comp_id]

/-- A foam between a creation and an annihilation, in a rung that moves past another one and
back. -/
theorem map_cup_cross_map (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (h : a.reverse = b)
    (h' : b.reverse = a) (f : (single a).obj u ⟶ (single a).obj u) :
    ((single c).map (cup h' u) ≫ cross c b _) ≫ (single b).map ((single c).map f) ≫ cross b c _ ≫
      (single c).map (cap h' u) = (single c).map (cup h' u ≫ (single b).map f ≫ cap h' u) := by
  have hb : b.2 ≠ c.2 := by rwa [← h]
  rw [cross_naturality_assoc, Category.assoc, cross_cross_assoc hb.symm
    fun e => Step.not_adjacent hd h ⟨e.1.symm, e.2.symm⟩, Functor.map_comp, Functor.map_comp]

/-- Two rungs moved past each other and back, in terms of a tube between them. -/
theorem cross_cross_eq (hn : a.2 ≠ c.2) (h : a.reverse = b) (h' : b.reverse = a)
    (u : LadderOver FoamRelations.rel x) :
    cross a c u ≫ cross c a u =
      (single a).map ((single c).map (cup h' u) ≫ cross c b _) ≫ (cap h _ ≫ cup h _) ≫
        (single a).map (cross b c _ ≫ (single c).map (cap h' u)) := by
  have hb : b.2 ≠ c.2 := by rwa [← h]
  rw [← cross_rotate' h h' hn, ← cross_rotate h' h hb]
  simp only [Category.assoc]

/-- Two rungs moved past each other and back, where the tube between them can be cut. -/
theorem cross_cross_of_tube (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (h : a.reverse = b)
    (h' : b.reverse = a) {n : ℤ}
    (e : cap h ((single c).obj ((single a).obj u)) ≫ cup h _ = n • 𝟙 _) :
    cross a c u ≫ cross c a u = n • (single a).map ((single c).map (cup h' u ≫ cap h' u)) := by
  have l := map_cup_cross_map hn hd h h' (𝟙 ((single a).obj u))
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at l
  rw [cross_cross_eq hn h h' u, e, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, ← Functor.map_comp, l]

/-- Two rungs moved past each other and back, where the tube between them is a neck in a sheet
labelled `2`. -/
theorem cross_cross_of_saddle (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (h : a.reverse = b)
    (h' : b.reverse = a) (hs : ((single c).obj ((single a).obj u)).label a.source = 1)
    (ht : ((single c).obj ((single a).obj u)).label a.target = 1) :
    cross a c u ≫ cross c a u =
      (a.1 : ℤ) • ((single a).map (((single c).map (cup h' u) ≫ cross c b _) ≫
        (single b).map (dotAt a.source _) ≫ cross b c _ ≫ (single c).map (cap h' u)) -
          dot a _ ≫ (single a).map ((single c).map (cup h' u ≫ cap h' u))) := by
  have l := map_cup_cross_map hn hd h h' (𝟙 ((single a).obj u))
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at l
  rw [cross_cross_eq hn h h' u, cap_cup_saddle h h' hs ht, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Preadditive.sub_comp, Preadditive.comp_sub, dot_naturality_assoc,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, l]

/-- Morphisms into the zero object are zero. -/
theorem eq_zero_of_none' (h : v.top = none) (f : u ⟶ v) : f = 0 := by
  rw [← Category.comp_id f, id_eq_zero h, Limits.comp_zero]

/-- Neighbouring rungs moved past each other and back, where the lower one ends at the start of the
upper one. -/
theorem cross_cross_source (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (hj : c.target = a.source)
    (hk : a.target ≠ c.source) (u : LadderOver FoamRelations.rel x) :
    cross a c u ≫ cross c a u = (a.1 : ℤ) • ((single a).map (dot c u) - dot a _) := by
  by_cases h0 : ((single a).obj ((single c).obj u)).top = none
  · rw [eq_zero_of_none h0 (cross a c u ≫ _), eq_zero_of_none h0 (_ • _)]
  rw [top_single_eq_none, not_or, not_lt] at h0
  have hk' := a.source_ne_target
  obtain ⟨hs, ht⟩ := label_of_single h0.1
  obtain ⟨hs₁, ht₁, hj₁⟩ := label_single hs ht
  have hk₁ := hj₁ _ hk (hj ▸ hk'.symm)
  rw [hj] at ht ht₁
  rcases Nat.eq_zero_or_pos (u.label a.source) with q | q
  · have hC : ((single a).obj u).top = none := top_single_eq_none.2 (Or.inl q)
    rw [eq_zero_of_none' (top_single_of_none hC _) (cross a c u), Limits.zero_comp,
      dot_of_source (a := a) (by omega), dot_of_target (a := c) (by rwa [hj]), hj, sub_self,
      smul_zero]
  obtain ⟨hs₂, ht₂, hj₂⟩ := label_single (a := a) (u := u) (by omega) (by omega)
  have hc₂ := hj₂ c.source (fun e => c.source_ne_target (e.trans hj.symm)) hk.symm
  obtain ⟨hs₃, ht₃, hj₃⟩ := label_single (a := c) (u := (single a).obj u) (by omega)
    (by rw [hj]; omega)
  have hk₃ := hj₃ _ hk (hj ▸ hk'.symm)
  rw [hj] at ht₃
  have h' : a.reverse.reverse = a := a.reverse_reverse
  rcases Nat.eq_zero_or_pos (u.label a.target) with p | p
  · have l := cup_cap_detour h' (u := u) (by rw [a.source_reverse]; omega)
      (by rw [a.target_reverse]; omega)
    have e := dot_of_target (a := c) (u := (single a).obj u) (by rw [hj]; omega)
    rw [cross_cross_of_saddle hn hd rfl h' (by omega) (by omega), ← hj, ← e, l,
      map_dot_cross_assoc (a := a.reverse) hn, Category.assoc, cross_cross_assoc (b := a.reverse)
        hn.symm fun e => Step.not_adjacent hd rfl ⟨e.1.symm, e.2.symm⟩, dot_naturality_assoc,
      ← Functor.map_comp, l]
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  have l := cup_cap_saddle h' (u := u) (by rw [a.source_reverse]; omega)
    (by rw [a.target_reverse]; omega)
  rw [cross_cross_of_tube hn hd rfl h' (n := -1) (by
    rw [cap_cup_tube _ (by omega) (by omega), neg_one_smul]), l, a.source_reverse,
    a.target_reverse, dot_eq_neg (a := c) (by rw [hj]; omega), dot_eq_neg (a := a) (by omega), hj,
    ← single_map_dotAt c hk (hj ▸ hk'.symm)]
  simp [Step.reverse, smul_sub]
  abel

/-- Neighbouring rungs moved past each other and back, where the lower one starts at the end of the
upper one. -/
theorem cross_cross_target (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (hj : c.source = a.target)
    (hk : a.source ≠ c.target) (u : LadderOver FoamRelations.rel x) :
    cross a c u ≫ cross c a u = (a.1 : ℤ) • (dot a _ - (single a).map (dot c u)) := by
  by_cases h0 : ((single a).obj ((single c).obj u)).top = none
  · rw [eq_zero_of_none h0 (cross a c u ≫ _), eq_zero_of_none h0 (_ • _)]
  rw [top_single_eq_none, not_or, not_lt] at h0
  have hk' := a.source_ne_target
  obtain ⟨hs, ht⟩ := label_of_single h0.1
  obtain ⟨hs₁, ht₁, hj₁⟩ := label_single hs ht
  have hk₁ := hj₁ _ (hj ▸ hk') hk
  rw [hj] at hs hs₁
  rcases Nat.lt_or_ge 1 (u.label a.target) with q | q
  · have hC : ((single a).obj u).top = none := top_single_eq_none.2 (Or.inr q)
    rw [eq_zero_of_none' (top_single_of_none hC _) (cross a c u), Limits.zero_comp,
      dot_eq_neg_source (a := c) (by rw [hj]; omega), dot_eq_neg (a := a) (by omega), hj,
      Functor.map_neg, sub_self, smul_zero]
  obtain ⟨hs₂, ht₂, hj₂⟩ := label_single (a := a) (u := u) (by omega) (by omega)
  have hc₂ := hj₂ c.target hk.symm (fun e => c.source_ne_target (hj.trans e.symm))
  obtain ⟨hs₃, ht₃, hj₃⟩ := label_single (a := c) (u := (single a).obj u)
    (by rw [hj]; omega) (by omega)
  have hk₃ := hj₃ _ (hj ▸ hk') hk
  rw [hj] at hs₃
  have h' : a.reverse.reverse = a := a.reverse_reverse
  have := u.label_le_two a.source
  rcases Nat.lt_or_ge 1 (u.label a.source) with p | p
  · have l := cup_cap_bubble h' (u := u) (by rw [a.source_reverse]; omega)
      (by rw [a.target_reverse]; omega)
    rw [cross_cross_of_saddle hn hd rfl h' (by omega) (by omega), l,
      ← single_map_dotAt c (hj ▸ hk') hk, map_cup_cross_map hn hd rfl h',
      ← neg_neg (dotAt a.source ((single a).obj u)), ← dot_eq_neg_source (by omega),
      dot_eq_neg (by omega), neg_neg, cap_naturality, reassoc_of% l,
      dot_of_source (a := c) (by rw [hj]; omega), hj]
    simp [neg_add_eq_sub]
  have l := cup_cap_saddle h' (u := u) (by rw [a.source_reverse]; omega)
    (by rw [a.target_reverse]; omega)
  rw [cross_cross_of_tube hn hd rfl h' (n := 1) (by
    rw [cap_cup_detour _ (by omega) (by omega), one_smul]), l, a.source_reverse, a.target_reverse,
    dot_of_source (a := c) (by rw [hj]; omega), dot_of_source (a := a) (by omega), hj,
    ← single_map_dotAt c (hj ▸ hk') hk]
  simp [Step.reverse, smul_sub]
  abel

/-- Three rungs, the first equal to the last: the last one moves to the first one and back. -/
theorem pass_right (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (h : a.reverse = b) (h' : b.reverse = a)
    {n : ℤ} (e : cap h' u ≫ cup h' u = n • 𝟙 _)
    (hs : ((single c).obj ((single a).obj u)).label a.source = 1)
    (ht : ((single c).obj ((single a).obj u)).label a.target = 1) :
    (single a).map (cross c a u) ≫ pinch a _ ≫ (single a).map (cross a c u) = -(n • 𝟙 _) := by
  have hb : b.2 ≠ c.2 := by rwa [← h]
  have e1 : (cross b c _ ≫ (single c).map (cap h' u)) ≫ (single c).map (cup h' u) ≫ cross c b _ =
      n • 𝟙 ((single b).obj ((single c).obj ((single a).obj u))) := by
    rw [Category.assoc, ← Functor.map_comp_assoc, e, Functor.map_zsmul, Preadditive.zsmul_comp,
      Preadditive.comp_zsmul, CategoryTheory.Functor.map_id, Category.id_comp,
      cross_cross hb (Step.not_adjacent hd h)]
  rw [← cross_rotate h' h hb, ← cross_rotate' h h' hn, Functor.map_comp, Category.assoc,
    pinch_naturality_assoc, Functor.map_comp _ _ (cap h _), ← Functor.map_comp_assoc,
    ← Functor.map_comp, ← Functor.map_comp, e1]
  simp [fold_right h h' hs ht]

/-- Three rungs, the first equal to the last: the first one moves to the last one and back. -/
theorem pass_left (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (h : a.reverse = b) (h' : b.reverse = a)
    {n : ℤ} (e : cap h ((single c).obj ((single a).obj ((single a).obj u))) ≫ cup h _ = n • 𝟙 _)
    (hs : u.label a.source = 2) (ht : u.label a.target = 0) :
    cross a c _ ≫ (single c).map (pinch a u) ≫ cross c a _ = -(n • 𝟙 _) := by
  have hb : b.2 ≠ c.2 := by rwa [← h]
  rw [← cross_rotate' h h' hn, ← cross_rotate h' h hb, cup_naturality_assoc]
  simp only [Category.assoc, reassoc_of% e, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, ← Functor.map_comp]
  rw [← Category.assoc ((single c).map (cup h' _)), map_cup_cross_map hn hd h h',
    fold_left h' h hs ht]
  simp

/-- Three rungs, the first equal to the last and the middle one ending where they start, are brought
into the opposite order in two ways. -/
theorem triple_source (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (hj : c.target = a.source)
    (hk : a.target ≠ c.source) (u : LadderOver FoamRelations.rel x) :
    cross a c _ ≫ (single c).map (pinch a u) ≫ cross c a _ -
      (single a).map (cross c a u) ≫ pinch a _ ≫ (single a).map (cross a c u) = 𝟙 _ := by
  by_cases h0 : ((single a).obj ((single c).obj ((single a).obj u))).top = none
  · rw [eq_zero_of_none h0 (_ - _), id_eq_zero h0]
  rw [top_single_eq_none, not_or, not_lt] at h0
  have hk' := a.source_ne_target
  obtain ⟨s₂, t₂⟩ := label_of_single h0.1
  obtain ⟨s₁, t₁⟩ := label_of_single s₂
  obtain ⟨s₁', t₁', j₁⟩ := label_single s₁ t₁
  obtain ⟨s₂', t₂', j₂⟩ := label_single s₂ t₂
  have c₁ := j₁ c.source (fun e => c.source_ne_target (e.trans hj.symm)) hk.symm
  have k₂ := j₂ _ hk (hj ▸ hk'.symm)
  rw [hj] at t₂ t₂'
  have h' : a.reverse.reverse = a := a.reverse_reverse
  have := u.label_le_two a.source
  rcases Nat.lt_or_ge 1 (u.label a.source) with q | q
  · have hC : ((single c).obj u).top = none := top_single_eq_none.2 (Or.inr (by rwa [hj]))
    obtain ⟨s₃, t₃, j₃⟩ := label_single (a := a) (u := (single a).obj u) (by omega) (by omega)
    have c₃ := j₃ c.source (fun e => c.source_ne_target (e.trans hj.symm)) hk.symm
    obtain ⟨s₄, t₄, j₄⟩ := label_single (a := c) (u := (single a).obj ((single a).obj u))
      (by omega) (by rw [hj]; omega)
    have k₄ := j₄ _ hk (hj ▸ hk'.symm)
    rw [hj] at t₄
    rw [eq_zero_of_none' (top_single_of_none hC _) (cross c a u), pass_left hn hd rfl h' (n := -1)
      (by rw [cap_cup_tube _ (by omega) (by omega), neg_one_smul]) (by omega) (by omega)]
    simp
  · have hA : ((single a).obj ((single a).obj u)).top = none :=
      top_single_eq_none.2 (Or.inl (by omega))
    rw [eq_zero_of_none' (top_single_of_none hA _) (cross a c ((single a).obj u)),
      Limits.zero_comp, pass_right hn hd rfl h' (n := 1) (by
        rw [cap_cup_detour _ (by rw [a.source_reverse]; omega) (by rw [a.target_reverse]; omega),
          one_smul]) (by omega) (by omega)]
    simp

/-- Three rungs, the first equal to the last and the middle one starting where they end, are brought
into the opposite order in two ways. -/
theorem triple_target (hn : a.2 ≠ c.2) (hd : a.1 = c.1) (hj : c.source = a.target)
    (hk : a.source ≠ c.target) (u : LadderOver FoamRelations.rel x) :
    cross a c _ ≫ (single c).map (pinch a u) ≫ cross c a _ -
      (single a).map (cross c a u) ≫ pinch a _ ≫ (single a).map (cross a c u) = -𝟙 _ := by
  by_cases h0 : ((single a).obj ((single c).obj ((single a).obj u))).top = none
  · rw [eq_zero_of_none h0 (_ - _), id_eq_zero h0, neg_zero]
  rw [top_single_eq_none, not_or, not_lt] at h0
  have hk' := a.source_ne_target
  obtain ⟨s₂, t₂⟩ := label_of_single h0.1
  obtain ⟨s₁, t₁⟩ := label_of_single s₂
  obtain ⟨s₁', t₁', j₁⟩ := label_single s₁ t₁
  obtain ⟨s₂', t₂', j₂⟩ := label_single s₂ t₂
  have c₁ := j₁ c.target hk.symm (fun e => c.source_ne_target (hj.trans e.symm))
  have k₂ := j₂ _ (hj ▸ hk') hk
  rw [hj] at s₂ s₂'
  have h' : a.reverse.reverse = a := a.reverse_reverse
  have := u.label_le_two a.source
  rcases Nat.eq_zero_or_pos (u.label a.target) with q | q
  · have hC : ((single c).obj u).top = none := top_single_eq_none.2 (Or.inl (by rwa [hj]))
    obtain ⟨s₃, t₃, j₃⟩ := label_single (a := a) (u := (single a).obj u) (by omega) (by omega)
    have c₃ := j₃ c.target hk.symm (fun e => c.source_ne_target (hj.trans e.symm))
    obtain ⟨s₄, t₄, j₄⟩ := label_single (a := c) (u := (single a).obj ((single a).obj u))
      (by rw [hj]; omega) (by omega)
    have k₄ := j₄ _ (hj ▸ hk') hk
    rw [hj] at s₄
    rw [eq_zero_of_none' (top_single_of_none hC _) (cross c a u), pass_left hn hd rfl h' (n := 1)
      (by rw [cap_cup_detour _ (by omega) (by omega), one_smul]) (by omega) (by omega)]
    simp
  · have hA : ((single a).obj ((single a).obj u)).top = none :=
      top_single_eq_none.2 (Or.inr (by omega))
    rw [eq_zero_of_none' (top_single_of_none hA _) (cross a c ((single a).obj u)),
      Limits.zero_comp, pass_right hn hd rfl h' (n := -1) (by
        rw [cap_cup_tube _ (by rw [a.source_reverse]; omega) (by rw [a.target_reverse]; omega),
          neg_one_smul]) (by omega) (by omega)]
    simp

end LadderOver

end FoamCat.Sl2
