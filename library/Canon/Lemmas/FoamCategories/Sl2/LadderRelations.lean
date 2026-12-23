/-
The listed relations of sl2 foams on top of a ladder.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderCategory
import Canon.Lemmas.FoamCategories.Sl2.LocalTerms

/-!
# The listed relations on top of a ladder

The isotopies and the local relations of `FoamCat.Sl2.listedRelations`, for elementary foams on top
of a ladder: equations in the category `FoamCat.Sl2.LadderOver FoamRelations.rel x`.
-/

open CategoryTheory PresentedBicategory

noncomputable section

namespace FoamCat.Sl2

variable {m : ℕ} {R : Option (Labels m) → List (Rung m) → List (Rung m) → Set (Cell m)}
  {x : Option (Labels m)} {a b : Step m}

/-- The ends of a composite of two elementary foams. -/
theorem foamCell_mul_mem {s t u v u' v' lo hi lo' hi' : List (Rung m)} {p : Piece m lo hi}
    {q : Piece m lo' hi'}
    (hs : u ++ p.dom ++ v = s) (h : u' ++ q.dom ++ v' = u ++ p.cod ++ v)
    (ht : u' ++ q.cod ++ v' = t) :
    foamCell x u p v * foamCell x u' q v' ∈ foamCells x s t :=
  mul_mem_cells (foamCell_mem_of_eq hs rfl) (foamCell_mem_of_eq h ht)

/-- The ends of a composite of three elementary foams. -/
theorem foamCell_mul_mul_mem {s t u v u' v' u'' v'' lo hi lo' hi' lo'' hi'' : List (Rung m)}
    {p : Piece m lo hi} {q : Piece m lo' hi'} {r : Piece m lo'' hi''}
    (hs : u ++ p.dom ++ v = s) (h : u' ++ q.dom ++ v' = u ++ p.cod ++ v)
    (h' : u'' ++ r.dom ++ v'' = u' ++ q.cod ++ v') (ht : u'' ++ r.cod ++ v'' = t) :
    foamCell x u p v * foamCell x u' q v' * foamCell x u'' r v'' ∈ foamCells x s t :=
  mul_mem_cells (foamCell_mul_mem hs h rfl) (foamCell_mem_of_eq h' ht)

/-- The first rung above a placed elementary foam. -/
theorem foamCell_cons (r : Rung m) (s : List (Rung m)) {lo hi : List (Rung m)} (p : Piece m lo hi)
    (t : List (Rung m)) :
    foamCell x (r :: s) p t = whisk ℤ [r] [] (foamCell x s p t) := by
  simpa using (whisk_foamCell (x := x) [r] [] s p t).symm

namespace LadderOver

theorem whisk_top_foamCell (u : LadderOver R x) (s : List (Rung m)) {lo hi : List (Rung m)}
    (p : Piece m lo hi) (t : List (Rung m)) :
    whisk ℤ [] u.word (foamCell u.top s p t) = foamCell x s p (t ++ u.word) :=
  whisk_foamCell _ _ _ _ _

variable [FoamRelations m]

/-- A listed relation holds on top of every ladder. -/
theorem whisk_mem (u : LadderOver FoamRelations.rel x) {s t : List (Rung m)} {ρ : Cell m}
    (h : ρ ∈ listedRelations u.top s t) (hρ : ρ ∈ foamCells u.top s t) :
    whisk ℤ [] u.word ρ ∈
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod FoamRelations.rel x (s ++ u.word) (t ++ u.word) :=
  whisk_mem_ideal [] u.word (mem_of_listed h hρ)

/-- A relation of isotopy holds on top of every ladder. -/
theorem whisk_isotopy (u : LadderOver FoamRelations.rel x) {s t : List (Rung m)} {ρ : Cell m}
    (h : wordAct Rung.act s u.top ≠ none → IsotopyRelation u.top s t ρ)
    (hρ : ρ ∈ foamCells u.top s t) :
    whisk ℤ [] u.word ρ ∈
      ideal ℤ Rung.act Gen.reg Gen.dom Gen.cod FoamRelations.rel x (s ++ u.word) (t ++ u.word) :=
  whisk_mem_ideal [] u.word (mem_of_isotopy h hρ)

/-- A cup and a cap on the left of a rung straighten. -/
@[reassoc]
theorem zigzag_left (h : a.reverse = b) (h' : b.reverse = a) (u : LadderOver FoamRelations.rel x) :
    cup h ((single a).obj u) ≫ (single a).map (cap h' u) = 𝟙 _ := by
  subst h
  have e := u.whisk_isotopy (.zigzag_left a ·) (sub_mem (foamCell_mul_mem (by simp [Piece.dom])
    (by simp [Piece.dom, Piece.cod]) (by simp [Piece.cod])) (one_mem_cells _ _))
  simp only [map_sub, map_mul, map_one, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A cup and a cap on the right of a rung straighten. -/
@[reassoc]
theorem zigzag_right (h : a.reverse = b) (h' : b.reverse = a) (u : LadderOver FoamRelations.rel x) :
    (single a).map (cup h' u) ≫ cap h ((single a).obj u) = 𝟙 _ := by
  subst h
  have e := u.whisk_isotopy (.zigzag_right a ·) (sub_mem (foamCell_mul_mem (by simp [Piece.dom])
    (by simp [Piece.dom, Piece.cod]) (by simp [Piece.cod])) (one_mem_cells _ _))
  simp only [map_sub, map_mul, map_one, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A dot slides round a creation. -/
@[reassoc]
theorem cup_dot (h : a.reverse = b) (u : LadderOver FoamRelations.rel x) :
    cup h u ≫ dot a _ = cup h u ≫ (single a).map (dot b u) := by
  subst h
  have e := u.whisk_mem (Or.inl (.rungDot_create a))
    (sub_mem (foamCell_mul_mem rfl rfl rfl) (foamCell_mul_mem rfl rfl rfl))
  simp only [map_sub, map_mul, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A dot on an upright slides past a rung that does not meet it. -/
theorem single_map_dotAt (a : Step m) {j : Fin m} (hs : j ≠ a.source) (ht : j ≠ a.target)
    (u : LadderOver FoamRelations.rel x) :
    (single a).map (dotAt j u) = dotAt j ((single a).obj u) := by
  have e := u.whisk_isotopy (.dot_past (.single a) j hs ht ·)
    (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  simp only [map_sub, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A rung that starts from an upright labelled `1` continues its facet. -/
theorem dot_of_source {u : LadderOver FoamRelations.rel x} (h : u.label a.source = 1) :
    dot a u = (single a).map (dotAt a.source u) := by
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [h]; exact one_ne_zero)
  have e := u.whisk_isotopy (.dot_source a ℓ hu (Fin.ext ((hℓ _).trans h)) ·)
    (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  simp only [map_sub, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- The identity of the zero object is zero. -/
theorem id_eq_zero {u : LadderOver FoamRelations.rel x} (h : u.top = none) : 𝟙 u = 0 := by
  have e := u.whisk_mem (Or.inr (Or.inr ⟨h, rfl, rfl, rfl⟩)) (one_mem_cells _ _)
  rw [map_one] at e
  exact Hom₂.mk_eq_zero_iff.2 e

/-- Morphisms out of the zero object are zero. -/
theorem eq_zero_of_none {u v : LadderOver FoamRelations.rel x} (h : u.top = none) (f : u ⟶ v) :
    f = 0 := by
  rw [← Category.id_comp f, id_eq_zero h, Limits.zero_comp]

/-- A rung that ends at an upright labelled `0` continues as its facet. -/
theorem dot_of_target {u : LadderOver FoamRelations.rel x} (h : u.label a.target = 0) :
    dot a u = dotAt a.target ((single a).obj u) := by
  rcases hu : u.top with _ | ℓ
  · have h0 : ((single a).obj u).top = none := congrArg (Rung.single a).act hu
    rw [eq_zero_of_none h0 (dot a u), eq_zero_of_none h0 (dotAt _ _)]
  have e := u.whisk_mem (Or.inl (.dot_target a ℓ hu (Fin.ext (by simpa [label, hu] using h))))
    (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  simp only [map_sub, whisk_top_foamCell] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- An exchange turned by a quarter is an exchange. -/
theorem cross_rotate (h : a.reverse = b) (h' : b.reverse = a) {c : Step m} (hc : a.2 ≠ c.2)
    (u : LadderOver FoamRelations.rel x) :
    cup h' _ ≫ (single b).map (cross a c _ ≫ (single c).map (cap h u)) = cross c b u := by
  subst h
  have e := u.whisk_mem (Or.inl (.exchange_rotate a c hc))
    (sub_mem (foamCell_mul_mul_mem rfl (by simp [Piece.dom, Piece.cod]) rfl rfl)
      (foamCell_mem_of_eq rfl rfl))
  simp only [map_sub, map_mul, whisk_top_foamCell, mul_assoc] at e
  simp only [foamCell_cons] at e
  rw [← map_mul] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- Rungs moved past each other and back are not moved. -/
@[reassoc]
theorem cross_cross (h : a.2 ≠ b.2) (h' : ¬Adjacent a b) (u : LadderOver FoamRelations.rel x) :
    cross a b u ≫ cross b a u = 𝟙 _ := by
  have e := u.whisk_isotopy (.exchange_inverse a b h h' ·)
    (sub_mem (foamCell_mul_mem rfl rfl rfl) (one_mem_cells _ _))
  simp only [map_sub, map_mul, map_one, whisk_top_foamCell] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A dot on the second rung slides through an exchange. -/
@[reassoc]
theorem map_dot_cross (h : a.2 ≠ b.2) (u : LadderOver FoamRelations.rel x) :
    (single a).map (dot b u) ≫ cross a b u = cross a b u ≫ dot b _ := by
  have e := u.whisk_mem (Or.inl (.dot_exchange_right a b h))
    (sub_mem (foamCell_mul_mem rfl rfl rfl) (foamCell_mul_mem rfl rfl rfl))
  simp only [map_sub, map_mul, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A facet that bulges over to an empty upright and back is straight. -/
theorem cup_cap_detour (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 0) (ht : u.label a.target = 1) : cup h u ≫ cap h u = 𝟙 _ := by
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [ht]; exact one_ne_zero)
  have e := u.whisk_mem (Or.inl (.detour a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht)))) (sub_mem (foamCell_mul_mem rfl rfl rfl) (one_mem_cells _ _))
  simp only [map_sub, map_mul, map_one, whisk_top_foamCell] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A facet along an empty upright may be straightened and bulge over again. -/
theorem cap_cup_detour (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 0) (ht : u.label a.target = 1) : cap h u ≫ cup h u = 𝟙 _ := by
  subst h
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [ht]; exact one_ne_zero)
  have e := u.whisk_mem (Or.inl (.detour_inverse a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht)))) (sub_mem (foamCell_mul_mem rfl rfl rfl) (one_mem_cells _ _))
  simp only [map_sub, map_mul, map_one, whisk_top_foamCell] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A dot changes its sign when it slides across a seam. -/
theorem dot_eq_neg {u : LadderOver FoamRelations.rel x} (h : u.label a.target = 1) :
    dot a u = -(single a).map (dotAt a.target u) := by
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [h]; exact one_ne_zero)
  have e := u.whisk_mem (Or.inr (Or.inl (.dot_slide a ℓ hu (Fin.ext ((hℓ _).trans h)))))
    (add_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl))
  simp only [map_add, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact eq_neg_of_add_eq_zero_left (Hom₂.mk_eq_zero_iff.2 e)

/-- Neck-cutting between two uprights labelled `1`. -/
theorem cup_cap_saddle (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 1) (ht : u.label a.target = 1) :
    cup h u ≫ cap h u = (a.1 : ℤ) • (dotAt a.source u - dotAt a.target u) := by
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [ht]; exact one_ne_zero)
  have e := u.whisk_mem (Or.inr (Or.inl (.saddle a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht))))) (sub_mem (foamCell_mul_mem rfl rfl rfl)
      (sub_mem (foamCell_mem_of_eq rfl rfl) (foamCell_mem_of_eq rfl rfl)))
  simp only [map_sub, map_mul, whisk_top_foamCell] at e
  have e' : cup h u ≫ cap h u = dotAt a.right u - dotAt a.left u := Hom₂.mk_eq_mk_iff.2 e
  rw [e', Step.source, Step.target]
  rcases Int.units_eq_one_or a.1 with e | e
  · simp [e]
  · rw [if_neg (by rw [e]; decide), if_neg (by rw [e]; decide), e]
    simp

/-- A bubble in a sheet labelled `1`. -/
theorem cup_cap_bubble (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 1) (ht : u.label a.target = 2) : cup h u ≫ cap h u = -𝟙 _ := by
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [hs]; exact one_ne_zero)
  have e := u.whisk_mem (Or.inr (Or.inl (.bubble a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht))))) (add_mem (foamCell_mul_mem rfl rfl rfl) (one_mem_cells _ _))
  simp only [map_add, map_mul, map_one, whisk_top_foamCell] at e
  exact eq_neg_of_add_eq_zero_left (Hom₂.mk_eq_zero_iff.2 e)

/-- A tube between sheets labelled `1` and `2`. -/
theorem cap_cup_tube (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 1) (ht : u.label a.target = 2) : cap h u ≫ cup h u = -𝟙 _ := by
  subst h
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [hs]; exact one_ne_zero)
  have e := u.whisk_mem (Or.inr (Or.inl (.tube a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht))))) (add_mem (foamCell_mul_mem rfl rfl rfl) (one_mem_cells _ _))
  simp only [map_add, map_mul, map_one, whisk_top_foamCell] at e
  exact eq_neg_of_add_eq_zero_left (Hom₂.mk_eq_zero_iff.2 e)

/-- A bubble with one dot in a sheet labelled `2`. -/
theorem cup_dot_cap (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 0) (ht : u.label a.target = 2) :
    cup h u ≫ dot a _ ≫ cap h u = (a.1 : ℤ) • 𝟙 _ := by
  subst h
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [ht]; exact two_ne_zero)
  have e := u.whisk_mem (Or.inr (Or.inl (.bubble_dot a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht))))) (sub_mem (foamCell_mul_mul_mem rfl rfl rfl rfl)
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  simp only [map_sub, map_mul, map_zsmul, map_one, whisk_top_foamCell, mul_assoc] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- Splitting a digon in a sheet labelled `2`. -/
theorem neck (h : a.reverse = b) {u : LadderOver FoamRelations.rel x}
    (hs : u.label a.source = 0) (ht : u.label a.target = 2) :
    cap h u ≫ cup h u ≫ (single a).map (dot b u) + dot a _ ≫ cap h u ≫ cup h u =
      (a.1 : ℤ) • 𝟙 _ := by
  subst h
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [ht]; exact two_ne_zero)
  have e := u.whisk_mem (Or.inr (Or.inl (.neck a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht))))) (sub_mem (add_mem (foamCell_mul_mul_mem rfl rfl rfl rfl)
      (foamCell_mul_mul_mem rfl rfl rfl rfl)) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  simp only [map_sub, map_add, map_mul, map_zsmul, map_one, whisk_top_foamCell, mul_assoc] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- A bubble with one dot in a rung labelled `2`. -/
@[reassoc]
theorem split_dot_merge (a : Step m) (u : LadderOver FoamRelations.rel x) :
    split a u ≫ (single a).map (dot a u) ≫ merge a u = (a.1 : ℤ) • 𝟙 _ := by
  have e := u.whisk_mem (Or.inr (Or.inl (.split_dot_merge a)))
    (sub_mem (foamCell_mul_mul_mem rfl rfl rfl rfl) (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  simp only [map_sub, map_mul, map_zsmul, map_one, whisk_top_foamCell, mul_assoc] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- Splitting a digon in a rung labelled `2`. -/
theorem neck_rungs (a : Step m) (u : LadderOver FoamRelations.rel x) :
    (single a).map (dot a u) ≫ pinch a u - pinch a u ≫ dot a _ = (a.1 : ℤ) • 𝟙 _ := by
  have e := u.whisk_mem (Or.inr (Or.inl (.neck_rungs a)))
    (sub_mem (sub_mem (mul_mem_cells (foamCell_mem_of_eq rfl rfl) (mergeSplit_mem_cells [] a []))
      (mul_mem_cells (mergeSplit_mem_cells [] a []) (foamCell_mem_of_eq rfl rfl)))
      (Submodule.smul_mem _ _ (one_mem_cells _ _)))
  simp only [mergeSplit, map_sub, map_mul, map_zsmul, map_one, whisk_top_foamCell] at e
  rw [foamCell_cons] at e
  exact Hom₂.mk_eq_mk_iff.2 e

/-- The isotopic squares. -/
theorem slide_slide (h : a.reverse = b) (h' : b.reverse = a)
    {u : LadderOver FoamRelations.rel x} (hs : u.label a.source = 1) (ht : u.label a.target = 1) :
    slide h h' u ≫ slide h' h u = 𝟙 _ := by
  subst h
  obtain ⟨ℓ, hu, hℓ⟩ := exists_top (by rw [ht]; exact one_ne_zero)
  have hr := sideways_mem_cells (x := u.top) a.reverse
  rw [Step.reverse_reverse] at hr
  have e := u.whisk_mem (Or.inr (Or.inl (.square a ℓ hu (Fin.ext ((hℓ _).trans hs))
    (Fin.ext ((hℓ _).trans ht)))))
    (sub_mem (mul_mem_cells (sideways_mem_cells a) hr) (one_mem_cells _ _))
  simp only [sideways, mergeSplit, map_sub, map_mul, map_one, whisk_top_foamCell,
    foamCell_create_congr a.reverse_reverse, Step.reverse_reverse, mul_assoc] at e
  simp only [foamCell_cons] at e
  simp only [slide, pinch, Functor.map_comp, Category.assoc]
  exact Hom₂.mk_eq_mk_iff.2 e

end LadderOver

end FoamCat.Sl2
