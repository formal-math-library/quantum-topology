import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionShape
import Canon.Lemmas.InfinityCat.KanExtension.ReflectivePairing
import Canon.Lemmas.InfinityCat.SectionKan.FinPtdCombinatorics
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# The pieces under a pointed set with a marked point and a level

Under an object at the level `0` the given part has as coreflective pieces the inert images, and
among the pieces the singletons have coreflective discrete parts: for each point the lowest level
at which it is given.  So the cone of restriction reduces to discrete cones (compare Lurie,
*Higher algebra*, proof of Lemma 3.4.3.3).

## Main definitions and results

* `InfinityCat.MarkedPointed.IsPiece`, `InfinityCat.MarkedPointed.hasReflections_isPiece`
* `InfinityCat.MarkedPointed.IsSingleton`, `InfinityCat.MarkedPointed.IsLowest`
-/

universe u

open CategoryTheory Opposite
open InfinityCat.KanExtension InfinityCat.Reflective

namespace InfinityCat

namespace FinPtd

variable {a b c : FinPtd.{u}}

/-- Inert maps are epimorphisms. -/
theorem IsInert.cancel {f : a ⟶ b} (hf : IsInert f) {k k' : b ⟶ c} (h : f ≫ k = f ≫ k') :
    k = k' := funext fun j ↦ by
  obtain ⟨i, hi, -⟩ := hf j
  have := congrFun h i
  simpa [comp_apply, hi] using this

/-- A map killing what an inert map kills factors through it. -/
theorem IsInert.exists_comp_eq {f : a ⟶ b} (hf : IsInert f) {g : a ⟶ c}
    (h : ∀ i, f i = none → g i = none) : ∃ k, f ≫ k = g := by
  refine ⟨fun j ↦ g (hf j).choose, funext fun i ↦ ?_⟩
  rw [comp_apply]
  cases hi : f i with
  | none => exact (h i hi).symm
  | some j => exact congrArg g ((hf j).unique (hf j).choose_spec.1 hi)

/-- The map forgetting the points sent to the base point kills just those. -/
theorem toSupport_eq_none_iff (f : a ⟶ b) (i : Fin a.card) : toSupport f i = none ↔ f i = none := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    simp [toSupport, hne] at h
  · simp [toSupport, h]

end FinPtd

namespace MarkedPointed

variable (b : WithLevel.{u}ᵒᵖ)

/-- The arrow of `b` to an object of the given part under it. -/
abbrev arrowOf (e : Below IsGivenPart.{u} b) : b.unop ⟶ e.left.obj.unop := e.hom.unop

/-- A piece: the arrow from `b` is inert. -/
def IsPiece : ObjectProperty (Below IsGivenPart.{u} b) :=
  fun e ↦ FinPtd.IsInert (arrowOf b e).1.right

variable {b}

/-- An object under `b` from its arrow. -/
abbrev mkUnder {y : WithLevel.{u}} (hy : IsGivenPart (op y)) (g : b.unop ⟶ y) :
    Below IsGivenPart.{u} b :=
  { left := ⟨op y, hy⟩, right := ⟨⟨⟩⟩, hom := g.op }

/-- An arrow between objects under `b`, from the arrow of pairs. -/
def homUnder {e e' : Below IsGivenPart.{u} b} (h : e'.left.obj.unop ⟶ e.left.obj.unop)
    (w : arrowOf b e' ≫ h = arrowOf b e) : e ⟶ e' :=
  CostructuredArrow.homMk (ObjectProperty.homMk h.op) (Quiver.Hom.unop_inj w)

/-- The compatibility of an arrow between objects under `b`. -/
theorem w_under {e e' : Below IsGivenPart.{u} b} (m : e ⟶ e') :
    arrowOf b e' ≫ m.left.hom.unop = arrowOf b e :=
  congrArg Quiver.Hom.unop (CostructuredArrow.w m)

/-- Arrows into a piece are unique. -/
theorem hom_ext_piece {e e' : Below IsGivenPart.{u} b} (he' : IsPiece b e') (m m' : e ⟶ e') :
    m = m' := by
  refine CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj ?_))
  refine Prod.ext (Under.UnderMorphism.ext (he'.cancel ?_)) (Subsingleton.elim _ _)
  exact congrArg (fun g : b.unop ⟶ _ ↦ g.1.right) ((w_under m).trans (w_under m').symm)

/-- An arrow from `b` to a piece kills only what goes to the base point. -/
theorem exists_homUnder {e e' : Below IsGivenPart.{u} b} (he' : IsPiece b e')
    (hl : e'.left.obj.unop.2 ≤ e.left.obj.unop.2)
    (hk : ∀ i, (arrowOf b e').1.right i = none → (arrowOf b e).1.right i = none) :
    Nonempty (e ⟶ e') := by
  obtain ⟨k, hk⟩ := he'.exists_comp_eq hk
  refine ⟨homUnder (Prod.mkHom (Under.homMk k ?_) (homOfLE hl))
    (Prod.ext (Under.UnderMorphism.ext hk) (Subsingleton.elim _ _))⟩
  rw [← Under.w (arrowOf b e').1, Category.assoc, hk, Under.w]

/-- **Pieces are reflective.** -/
theorem hasReflections_isPiece : HasReflections (IsPiece b) := by
  intro e _
  let g := (arrowOf b e).1.right
  let y : WithLevel.{u} := (Under.mk (b.unop.1.hom ≫ FinPtd.toSupport g), e.left.obj.unop.2)
  have hy : IsGivenPart (op y) := e.left.property.imp id fun h i ↦ by
    have hi := h i
    rw [← Under.w (arrowOf b e).1] at hi
    change Option.bind (b.unop.1.hom i) (FinPtd.toSupport g) = none
    cases hb : b.unop.1.hom i with
    | none => rfl
    | some z =>
      refine (FinPtd.toSupport_eq_none_iff g z).2 ?_
      change Option.bind (b.unop.1.hom i) g = none at hi
      rwa [hb] at hi
  let z := mkUnder (b := b) hy (Prod.mkHom (Under.homMk (FinPtd.toSupport g)) (arrowOf b e).2)
  have hz : IsPiece b z := FinPtd.isInert_toSupport g
  obtain ⟨f⟩ := exists_homUnder (e := e) hz le_rfl fun i h ↦ (FinPtd.toSupport_eq_none_iff g i).1 h
  refine ⟨z, f, hz, fun {z'} hz' m ↦ ?_⟩
  obtain ⟨k⟩ := exists_homUnder (e := z) hz' (leOfHom m.left.hom.unop.2) fun i hi ↦ by
    refine (FinPtd.toSupport_eq_none_iff g i).2 ?_
    have e' : (arrowOf b z').1.right ≫ m.left.hom.unop.1.right = g :=
      congrArg (fun h : b.unop ⟶ _ ↦ h.1.right) (w_under m)
    rw [← e', FinPtd.comp_apply, hi]
    rfl
  exact ⟨k, hom_ext_piece hz' _ _, fun k' _ ↦ hom_ext_piece hz' _ _⟩

variable (b)

/-- A piece with a single point. -/
def IsSingleton : ObjectProperty (ObjectProperty.FullSubcategory (IsPiece b)) :=
  fun p ↦ p.obj.left.obj.unop.1.right = FinPtd.of 1

/-- A piece is at the lowest level: `l` if it is marked at the base point. -/
def IsLowest (l : Fin (1 + 1)) (e : Below IsGivenPart.{u} b) : Prop :=
  FinPtd.IsNull e.left.obj.unop.1.hom → e.left.obj.unop.2 = l

variable {b}

/-- A piece moved down to the level `l` when marked at the base point. -/
theorem exists_lower (e : Below IsGivenPart.{u} b) (he : IsPiece b e) (l : Fin (1 + 1))
    (hb : b.unop.2 ≤ l) (hle : FinPtd.IsNull e.left.obj.unop.1.hom → l ≤ e.left.obj.unop.2)
    (h : ¬ IsLowest b l e) :
    ∃ z : Below IsGivenPart.{u} b, IsPiece b z ∧ IsLowest b l z ∧ z.left.obj.unop.2 = l ∧
      z.left.obj.unop.1.right = e.left.obj.unop.1.right ∧
        (∀ i, (arrowOf b z).1.right i = none ↔ (arrowOf b e).1.right i = none) ∧
          Nonempty (e ⟶ z) := by
  unfold IsLowest at h
  push Not at h
  obtain ⟨hn, -⟩ := h
  let z := mkUnder (b := b) (y := (e.left.obj.unop.1, l)) (Or.inr hn)
    (Prod.mkHom (arrowOf b e).1 (homOfLE hb))
  exact ⟨z, he, fun _ ↦ rfl, rfl, rfl, fun _ ↦ Iff.rfl,
    exists_homUnder (e' := z) he (hle hn) fun _ ↦ id⟩

/-- An object is marked at the base point when the arrow kills the marked point. -/
theorem isNull_iff (e : Below IsGivenPart.{u} b) :
    FinPtd.IsNull e.left.obj.unop.1.hom ↔
      ∀ i, (b.unop.1.hom i).bind (arrowOf b e).1.right = none := by
  rw [← Under.w (arrowOf b e).1]
  rfl

/-- An arrow leaves to be killed what was killed at its target. -/
theorem killed_of_hom {e e' : Below IsGivenPart.{u} b} (m : e ⟶ e') (t : Fin b.unop.1.right.card)
    (h : (arrowOf b e').1.right t = none) : (arrowOf b e).1.right t = none := by
  rw [← congrArg (fun g : b.unop ⟶ _ ↦ g.1.right t) (w_under m)]
  exact (congrArg (fun o ↦ Option.bind o m.left.hom.unop.1.right) h :)

/-- An arrow between singleton pieces is the identity on the targets: it changes nothing killed. -/
theorem killed_iff_of_hom {e e' : Below IsGivenPart.{u} b} (he : IsPiece b e)
    (he' : IsPiece b e') (h₁ : e.left.obj.unop.1.right = FinPtd.of 1)
    (h₁' : e'.left.obj.unop.1.right = FinPtd.of 1) (m : e ⟶ e') (t : Fin b.unop.1.right.card) :
    (arrowOf b e').1.right t = none ↔ (arrowOf b e).1.right t = none := by
  refine ⟨killed_of_hom m t, fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hne
  obtain ⟨s, hs, -⟩ := he (Fin.cast (congrArg FinPtd.card h₁.symm) (0 : Fin 1))
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1
    (fun e₀ ↦ Option.some_ne_none _ (hs.symm.trans (killed_of_hom m s e₀)))
  have hzz : z = z' := (Fin.cast_injective (congrArg FinPtd.card h₁')) (Subsingleton.elim (α := Fin 1) _ _)
  obtain rfl : t = s := (he' z).unique hz (hzz ▸ hz')
  exact Option.some_ne_none _ (hs.symm.trans h)

/-- A singleton piece with an arrow from one marked at the base point is marked there. -/
theorem isNull_of_hom_singleton {e e' : Below IsGivenPart.{u} b} (he : IsPiece b e)
    (he' : IsPiece b e') (h₁ : e.left.obj.unop.1.right = FinPtd.of 1)
    (h₁' : e'.left.obj.unop.1.right = FinPtd.of 1) (m : e ⟶ e')
    (h : FinPtd.IsNull e.left.obj.unop.1.hom) : FinPtd.IsNull e'.left.obj.unop.1.hom := by
  rw [isNull_iff] at h ⊢
  intro i
  have hi := h i
  cases hb : b.unop.1.hom i with
  | none => rfl
  | some t =>
    rw [hb] at hi
    exact (killed_iff_of_hom he he' h₁ h₁' m t).2 hi

/-- Singleton pieces at the lowest levels with an arrow between them are equal. -/
theorem eq_of_hom_of_isLowest {l : Fin (1 + 1)} {e e' : Below IsGivenPart.{u} b}
    (he : IsPiece b e) (he' : IsPiece b e') (h₁ : e.left.obj.unop.1.right = FinPtd.of 1)
    (h₁' : e'.left.obj.unop.1.right = FinPtd.of 1) (hl : IsLowest b l e)
    (hl' : IsLowest b l e') (m : e ⟶ e') : e = e' := by
  obtain ⟨⟨⟨⟨⟨wl, x, α⟩, j⟩⟩, hy⟩, ⟨_⟩, f⟩ := e
  obtain ⟨⟨⟨⟨⟨wl', x', α'⟩, j'⟩⟩, hy'⟩, ⟨_⟩, f'⟩ := e'
  obtain rfl : x = FinPtd.of 1 := h₁
  obtain rfl : x' = FinPtd.of 1 := h₁'
  obtain rfl : wl = wl' := Subsingleton.elim (α := Discrete PUnit) _ _
  let k : FinPtd.of.{u} 1 ⟶ FinPtd.of 1 := m.left.hom.unop.1.right
  have hk : f'.unop.1.right ≫ k = f.unop.1.right :=
    congrArg (fun h : b.unop ⟶ _ ↦ h.1.right) (w_under m)
  have hid : k = 𝟙 _ := by
    funext i
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨t, ht, -⟩ := he (0 : Fin 1)
    have := congrFun hk t
    rw [FinPtd.comp_apply] at this
    change _ = f.unop.1.right t at this
    rw [show f.unop.1.right t = some (0 : Fin 1) from ht] at this
    obtain ⟨z, -, hz⟩ := Option.bind_eq_some_iff.1 this
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hz
  replace hk : f'.unop.1.right = f.unop.1.right := by
    rw [hid] at hk
    exact (Category.comp_id _).symm.trans hk
  obtain rfl : α = α' := by
    have w := Under.w f.unop.1
    have w' := Under.w f'.unop.1
    change b.unop.1.hom ≫ f.unop.1.right = α at w
    change b.unop.1.hom ≫ f'.unop.1.right = α' at w'
    rw [← w, ← w', hk]
  obtain rfl : j = j' := by
    by_cases hn : FinPtd.IsNull α
    · exact (hl hn).trans (hl' hn).symm
    · exact (hy.resolve_right hn).trans (hy'.resolve_right hn).symm
  obtain rfl : f = f' :=
    Quiver.Hom.unop_inj (Prod.ext (Under.UnderMorphism.ext hk.symm) (Subsingleton.elim _ _))
  rfl

/-- The singleton piece of a point, at the lowest level. -/
theorem exists_singleton (l : Fin (1 + 1)) (hb : b.unop.2 ≤ l)
    (t : Fin b.unop.1.right.card) :
    ∃ e : Below IsGivenPart.{u} b, IsPiece b e ∧ e.left.obj.unop.1.right = FinPtd.of 1 ∧
      IsLowest b l e ∧ (arrowOf b e).1.right t ≠ none ∧ l ≤ e.left.obj.unop.2 := by
  classical
  let g : b.unop.1.right ⟶ FinPtd.of.{u} 1 := fun i ↦ if i = t then some (0 : Fin 1) else none
  let x : MarkedPointed.{u} := Under.mk (b.unop.1.hom ≫ g)
  let j : Fin (1 + 1) := if FinPtd.IsNull x.hom then l else 1
  have hj : l ≤ j := by
    dsimp only [j]
    split_ifs
    · exact le_rfl
    · exact Fin.le_last l
  have hy : IsGivenPart (op ((x, j) : WithLevel.{u})) := by
    by_cases hn : FinPtd.IsNull x.hom
    · exact Or.inr hn
    · exact Or.inl (if_neg hn)
  let e := mkUnder (b := b) (y := (x, j)) hy (Prod.mkHom (Under.homMk g) (homOfLE (hb.trans hj)))
  refine ⟨e, ?_, rfl, fun h ↦ if_pos h, ?_, hj⟩
  · intro z
    refine ⟨t, ?_, fun i hi ↦ ?_⟩
    · exact (if_pos rfl).trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    · by_contra hne
      exact nomatch (show g i = some z from hi).symm.trans (if_neg hne)
  · exact (show g t ≠ none by simp [g])

/-- Among the singleton pieces under a piece `p`, those at the lowest level given by `p` are
reflective. -/
theorem hasReflections_isLowest_below (p : ObjectProperty.FullSubcategory (IsPiece b)) :
    HasReflections (fun s : Below (IsSingleton b) p ↦
      IsLowest b p.obj.left.obj.unop.2 s.left.obj.obj) := by
  intro s hs
  have hle : ∀ e : Below IsGivenPart.{u} b, (e ⟶ p.obj) → p.obj.left.obj.unop.2 ≤
      e.left.obj.unop.2 := fun e m ↦ leOfHom m.left.hom.unop.2
  obtain ⟨z, hzp, hzl, hl, hr, hk, ⟨f⟩⟩ := exists_lower s.left.obj.obj s.left.obj.2
    p.obj.left.obj.unop.2 (leOfHom (arrowOf b p.obj).2) (fun _ ↦ hle _ s.hom.hom) hs
  obtain ⟨m⟩ := exists_homUnder (e := z) p.2 hl.ge fun i hi ↦ (hk i).2 (by
    exact killed_of_hom s.hom.hom i hi)
  let z' : Below (IsSingleton b) p := CostructuredArrow.mk
    (Y := (⟨⟨z, hzp⟩, hr.trans s.left.2⟩ : ObjectProperty.FullSubcategory (IsSingleton b)))
    (ObjectProperty.homMk m)
  have hsn : FinPtd.IsNull s.left.obj.obj.left.obj.unop.1.hom := (Classical.not_imp.1 hs).1
  refine ⟨z', CostructuredArrow.homMk (ObjectProperty.homMk (ObjectProperty.homMk f))
    (ObjectProperty.hom_ext _ (hom_ext_piece p.2 _ _)), hzl, fun {w} hw g ↦ ?_⟩
  obtain ⟨k⟩ := exists_homUnder (e := z) w.left.obj.2 (show w.left.obj.obj.left.obj.unop.2 ≤ _ by
    rw [hl]
    exact (hw (isNull_of_hom_singleton s.left.obj.2 w.left.obj.2 s.left.2 w.left.2 g.left.hom.hom
      hsn)).le) fun i hi ↦ (hk i).2 (by
    exact killed_of_hom g.left.hom.hom i hi)
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (ObjectProperty.homMk k))
    (ObjectProperty.hom_ext _ (hom_ext_piece p.2 _ _)), CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hom_ext_piece w.left.obj.2 _ _))),
    fun k' _ ↦ CostructuredArrow.hom_ext _ _
      (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hom_ext_piece w.left.obj.2 _ _)))⟩

/-- Among the singleton pieces, those at the lowest level are reflective. -/
theorem hasReflections_isLowest :
    HasReflections (fun s : ObjectProperty.FullSubcategory (IsSingleton b) ↦
      IsLowest b b.unop.2 s.obj.obj) := by
  intro s hs
  have hsn : FinPtd.IsNull s.obj.obj.left.obj.unop.1.hom := (Classical.not_imp.1 hs).1
  obtain ⟨z, hzp, hzl, hl, hr, hk, ⟨f⟩⟩ := exists_lower s.obj.obj s.obj.2 b.unop.2 le_rfl
    (fun _ ↦ leOfHom (arrowOf b s.obj.obj).2) hs
  refine ⟨⟨⟨z, hzp⟩, hr.trans s.2⟩, ObjectProperty.homMk (ObjectProperty.homMk f), hzl,
    fun {w} hw g ↦ ?_⟩
  obtain ⟨k⟩ := exists_homUnder (e := z) w.obj.2 (show w.obj.obj.left.obj.unop.2 ≤ _ by
    rw [hl]
    exact (hw (isNull_of_hom_singleton s.obj.2 w.obj.2 s.2 w.2 g.hom.hom hsn)).le)
    fun i hi ↦ (hk i).2 (killed_of_hom g.hom.hom i hi)
  exact ⟨ObjectProperty.homMk (ObjectProperty.homMk k),
    ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hom_ext_piece w.obj.2 _ _)),
    fun k' _ ↦ ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (hom_ext_piece w.obj.2 _ _))⟩

end MarkedPointed

end InfinityCat
