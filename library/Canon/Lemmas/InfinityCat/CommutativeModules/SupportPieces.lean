import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionPieces
import Canon.Lemmas.InfinityCat.CommutativeModules.SemiInertFrom
import Canon.Lemmas.InfinityCat.UnitalLifts.Basic

/-!
# The sparse semi-inert maps and the pieces under a semi-inert map

A semi-inert map is sparse if at most one point does not go to the base point.  Under a semi-inert
map the sparse ones have as a coreflective part the pieces, those reached by an inert map, and
among the pieces the points of the target form a discrete part (compare Lurie, *Higher algebra*,
proof of Proposition 3.3.3.18).

## Main definitions and results

* `InfinityCat.SemiInertFrom.IsSparse`, `InfinityCat.SemiInertFrom.Sparse`
* `InfinityCat.SemiInertFrom.IsPiece`, `InfinityCat.SemiInertFrom.hasReflections_isPiece`
* `InfinityCat.SemiInertFrom.point`, `InfinityCat.SemiInertFrom.IsPoint`
-/

universe u

open CategoryTheory Opposite
open InfinityCat.KanExtension InfinityCat.Reflective

namespace InfinityCat.SemiInertFrom

variable {n : ℕ}

/-- A semi-inert map out of the set, as a map. -/
abbrev arr (a : SemiInertFrom.{u} n) : FinPtd.of.{u} n ⟶ a.obj.right :=
  a.obj.hom

/-- An arrow composes the maps out of the set. -/
theorem arr_comp {a a' : SemiInertFrom.{u} n} (g : a ⟶ a') : arr a ≫ g.hom.right = arr a' :=
  w g

/-- A sparse semi-inert map: at most one point does not go to the base point. -/
def IsSparse (a : SemiInertFrom.{u} n) : Prop :=
  ∀ i i', arr a i ≠ none → arr a i' ≠ none → i = i'

variable (n) in
/-- The sparse semi-inert maps among the opposites. -/
abbrev Sparse : (SemiInertFrom.{u} n)ᵒᵖ → Prop :=
  fun b ↦ IsSparse b.unop

/-- What an arrow kills stays killed. -/
theorem eq_none_of_hom {a a' : SemiInertFrom.{u} n} (g : a ⟶ a') {i : Fin n}
    (h : arr a i = none) : arr a' i = none :=
  (congrFun (arr_comp g) i).symm.trans (congrArg (fun o ↦ Option.bind o g.hom.right) h)

/-- Sparse maps are closed under arrows. -/
theorem IsSparse.of_hom {a a' : SemiInertFrom.{u} n} (ha : IsSparse a) (g : a ⟶ a') :
    IsSparse a' :=
  fun i i' hi hi' ↦ ha i i' (mt (eq_none_of_hom g) hi) (mt (eq_none_of_hom g) hi')

/-- A semi-inert map to a single point is sparse. -/
theorem isSparse_of_card_le_one {a : SemiInertFrom.{u} n} (h : a.obj.right.card ≤ 1) :
    IsSparse a := fun i i' hi hi' ↦ by
  obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1 hi
  obtain ⟨z', hz'⟩ := Option.ne_none_iff_exists'.1 hi'
  have hzz : z = z' := Fin.ext <| by
    have hz₁ : (z : ℕ) < a.obj.right.card := z.isLt
    have hz₂ : (z' : ℕ) < a.obj.right.card := z'.isLt
    omega
  exact a.property i i' (hz.trans (hzz ▸ hz'.symm)) hi

section Pushed

variable (a : SemiInertFrom.{u} n) {T : FinPtd.{u}} (g : a.obj.right ⟶ T) (hg : FinPtd.IsInert g)

/-- The image of a semi-inert map under an inert map of its target. -/
abbrev pushed : SemiInertFrom.{u} n :=
  mk (a.obj.hom ≫ g) (FinPtd.semiInert.comp_mem _ _ a.property hg.semiInert)

/-- The arrow to the image. -/
abbrev pushArrow : a ⟶ pushed a g hg :=
  homMk g rfl

end Pushed

variable {b : (SemiInertFrom.{u} n)ᵒᵖ}

/-- The map of targets of a sparse object under `b`. -/
abbrev targetMap (e : Below (Sparse n) b) : b.unop.obj.right ⟶ e.left.obj.unop.obj.right :=
  e.hom.unop.hom.right

variable (b) in
/-- A piece: the map of targets is inert. -/
def IsPiece : ObjectProperty (Below (Sparse n) b) :=
  fun e ↦ FinPtd.IsInert (targetMap e)

/-- The compatibility of an arrow between objects under `b`. -/
theorem targetMap_comp {e e' : Below (Sparse n) b} (m : e ⟶ e') :
    targetMap e' ≫ m.left.hom.unop.hom.right = targetMap e :=
  congrArg (fun g : b.unop ⟶ _ ↦ g.hom.right) (congrArg Quiver.Hom.unop (CostructuredArrow.w m))

/-- Arrows into a piece are unique. -/
theorem hom_ext_piece {e e' : Below (Sparse n) b} (he' : IsPiece b e') (m m' : e ⟶ e') :
    m = m' :=
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (Quiver.Hom.unop_inj
    (hom_ext (he'.cancel ((targetMap_comp m).trans (targetMap_comp m').symm)))))

/-- An arrow from `b` to a piece kills only what goes to the base point. -/
theorem exists_hom {e e' : Below (Sparse n) b} (he' : IsPiece b e')
    (h : ∀ i, targetMap e' i = none → targetMap e i = none) : Nonempty (e ⟶ e') := by
  obtain ⟨k, hk⟩ := he'.exists_comp_eq h
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk (homMk k ?_).op)
    (Quiver.Hom.unop_inj (hom_ext hk))⟩
  calc arr e'.left.obj.unop ≫ k = (arr b.unop ≫ targetMap e') ≫ k :=
        congrArg (· ≫ k) (arr_comp e'.hom.unop).symm
    _ = arr b.unop ≫ targetMap e := (Category.assoc _ _ _).trans (congrArg (arr b.unop ≫ ·) hk)
    _ = arr e.left.obj.unop := arr_comp e.hom.unop

/-- **Pieces are reflective.** -/
theorem hasReflections_isPiece : HasReflections (IsPiece b) := by
  intro e _
  let g := targetMap e
  have hg : FinPtd.IsInert (FinPtd.toSupport g) := FinPtd.isInert_toSupport g
  have hk : ∀ i, arr (pushed b.unop (FinPtd.toSupport g) hg) i = none ↔
      arr e.left.obj.unop i = none := fun i ↦ by
    refine Iff.trans ?_ (iff_of_eq (congrArg (· = none) (congrFun (arr_comp e.hom.unop) i)))
    change Option.bind (arr b.unop i) (FinPtd.toSupport g) = none ↔
      Option.bind (arr b.unop i) g = none
    cases arr b.unop i with
    | none => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    | some z => exact FinPtd.toSupport_eq_none_iff g z
  let z : Below (Sparse n) b :=
    { left := ⟨op (pushed b.unop (FinPtd.toSupport g) hg), fun i i' hi hi' ↦
        e.left.property i i' (mt (hk i).2 hi) (mt (hk i').2 hi')⟩
      right := ⟨⟨⟩⟩
      hom := (pushArrow b.unop _ hg).op }
  have hz : IsPiece b z := hg
  obtain ⟨f⟩ := exists_hom (e := e) hz fun i h ↦ (FinPtd.toSupport_eq_none_iff g i).1 h
  refine ⟨z, f, hz, fun {z'} hz' m ↦ ?_⟩
  obtain ⟨k⟩ := exists_hom (e := z) hz' fun i hi ↦ by
    refine (FinPtd.toSupport_eq_none_iff g i).2 ?_
    rw [show g = targetMap e from rfl, ← targetMap_comp m, FinPtd.comp_apply, hi]
    rfl
  exact ⟨k, hom_ext_piece hz' _ _, fun k' _ ↦ hom_ext_piece hz' _ _⟩

variable (b) in
/-- The object of a point of the target. -/
abbrev point (t : Fin b.unop.obj.right.card) : Below (Sparse n) b :=
  { left := ⟨op (pushed b.unop (FinPtd.rho b.unop.obj.right.card t)
      (NFin.isInertEdge_rho b.unop.obj.right.card t)), isSparse_of_card_le_one le_rfl⟩
    right := ⟨⟨⟩⟩
    hom := (pushArrow b.unop _ (NFin.isInertEdge_rho b.unop.obj.right.card t)).op }

/-- A point is a piece. -/
theorem isPiece_point (t : Fin b.unop.obj.right.card) : IsPiece b (point b t) :=
  NFin.isInertEdge_rho b.unop.obj.right.card t

variable (b) in
/-- The points among the pieces. -/
def IsPoint : ObjectProperty (ObjectProperty.FullSubcategory (IsPiece b)) :=
  fun p ↦ ∃ t, p.obj = point b t

/-- The object of a point kills just the other points. -/
theorem targetMap_point_eq_none_iff (t i : Fin b.unop.obj.right.card) :
    targetMap (point b t) i = none ↔ i ≠ t := by
  change (if i = t then some (0 : Fin 1) else none) = none ↔ _
  split_ifs with h <;> simp [h]

/-- Points with an arrow between them are equal. -/
theorem eq_of_hom_point {t t' : Fin b.unop.obj.right.card} (m : point b t ⟶ point b t') :
    t = t' := by
  by_contra h
  refine (targetMap_point_eq_none_iff t t).1 ?_ rfl
  rw [← targetMap_comp m, FinPtd.comp_apply, (targetMap_point_eq_none_iff t' t).2 h]
  rfl

/-- A point that a piece keeps has an arrow to it. -/
theorem exists_hom_point {p : Below (Sparse n) b} (hp : IsPiece b p)
    {t : Fin b.unop.obj.right.card} (h : targetMap p t ≠ none) : Nonempty (point b t ⟶ p) :=
  exists_hom hp fun i hi ↦ (targetMap_point_eq_none_iff t i).2 fun e ↦ h (e ▸ hi)

/-- A point with an arrow to a piece is kept by it. -/
theorem ne_none_of_hom_point {p : Below (Sparse n) b} {t : Fin b.unop.obj.right.card}
    (m : point b t ⟶ p) : targetMap p t ≠ none := fun h ↦ by
  refine (targetMap_point_eq_none_iff t t).1 ?_ rfl
  rw [← targetMap_comp m, FinPtd.comp_apply, h]
  rfl

/-- The points form a discrete category. -/
instance : IsDiscrete (ObjectProperty.FullSubcategory (IsPoint b)) where
  subsingleton _ y := ⟨fun _ _ ↦ ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (hom_ext_piece y.obj.2 _ _))⟩
  eq_of_hom {x y} m := by
    obtain ⟨t, ht⟩ := x.property
    obtain ⟨t', ht'⟩ := y.property
    obtain rfl := eq_of_hom_point (eqToHom ht.symm ≫ m.hom.hom ≫ eqToHom ht')
    exact ObjectProperty.FullSubcategory.ext (ObjectProperty.FullSubcategory.ext (ht.trans ht'.symm))

/-- The points under a piece form a discrete category. -/
instance (p : ObjectProperty.FullSubcategory (IsPiece b)) : IsDiscrete (Below (IsPoint b) p) where
  subsingleton x y := ⟨fun _ _ ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (hom_ext_piece y.left.obj.2 _ _)))⟩
  eq_of_hom {x y} m := by
    obtain ⟨t, ht⟩ := x.left.property
    obtain ⟨t', ht'⟩ := y.left.property
    obtain rfl := eq_of_hom_point (eqToHom ht.symm ≫ m.left.hom.hom ≫ eqToHom ht')
    obtain ⟨⟨⟨x, hx⟩, hx'⟩, ⟨⟨⟩⟩, f⟩ := x
    obtain ⟨⟨⟨y, hy⟩, hy'⟩, ⟨⟨⟩⟩, g⟩ := y
    obtain rfl : x = y := ht.trans ht'.symm
    obtain rfl : f = g := ObjectProperty.hom_ext _ (hom_ext_piece p.2 _ _)
    rfl

end InfinityCat.SemiInertFrom
