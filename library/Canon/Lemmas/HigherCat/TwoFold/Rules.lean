import Canon.Lemmas.HigherCat.TwoFold.EquivalentObjects
import Canon.Lemmas.HigherCat.TwoFold.Lines
import Canon.Lemmas.HigherCat.TwoFold.Naturality

/-!
# Rules for the invertible values of a functor into a complete 2-fold Segal space

Invertibility of the value at a cell depends on the path component of the cell only, and the
cells with an invertible value contain the degenerate ones and are closed under two out of three.

## Main results

* `HigherCat.TwoFold.invHor_congr`, `HigherCat.TwoFold.invVert_congr`: invariance under paths.
* `HigherCat.TwoFold.invHor_degenerate`, `HigherCat.TwoFold.invVert_degenerate`: degenerate
  cells.
* `HigherCat.TwoFold.invHor_horFace_one`, `HigherCat.TwoFold.invVert_vertFace_one` and their
  variants, `HigherCat.TwoFold.invHor_of_triangles`, `HigherCat.TwoFold.invVert_of_triangles`:
  two out of three and two out of six.
* `HigherCat.TwoFold.exists_valueClass_eq_degenerate_of_invHor`,
  `HigherCat.TwoFold.exists_valueClass_eq_degenerate_of_invVert`: by completeness an invertible
  value is degenerate up to paths.
* `HigherCat.TwoFold.invVert_horFace_two`: 2-morphisms composed horizontally with an invertible
  one.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace HigherCat

/-- Invertibility of an object of a symmetric monoidal complete 2-fold Segal space depends only
on its path component. -/
theorem isInvertibleObj_congr {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
    (hC : IsSymmetricMonoidalComplete C) {x x' : (C.obj (1 : ℕ)).Obj}
    (h : SSet.π₀.mk x = SSet.π₀.mk x') : IsInvertibleObj C x ↔ IsInvertibleObj C x' := by
  have key : ∀ {x x' : (C.obj (1 : ℕ)).Obj}, SSet.π₀.mk x = SSet.π₀.mk x' →
      IsInvertibleObj C x → IsInvertibleObj C x' := by
    rintro x x' h ⟨y, p, e, hx, hy, he⟩
    exact ⟨y, p, e, (TwoFold.isEquivalentObj_iff_π₀_mk_eq (hC.2 _) _ _).2
      (((TwoFold.isEquivalentObj_iff_π₀_mk_eq (hC.2 _) _ _).1 hx).trans h), hy, he⟩
  exact ⟨key h, key h.symm⟩

namespace TwoFold

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}

/-- Two maps of levels applied in turn. -/
theorem Cell.reindex_reindex {m a a' a'' b b' b'' : ℕ}
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (f' : (⦋a''⦌ : SimplexCategory) ⟶ ⦋a'⦌) (g' : (⦋b''⦌ : SimplexCategory) ⟶ ⦋b'⦌)
    (p : Cell A m a b) : (p.reindex f g).reindex f' g' = p.reindex (f' ≫ f) (g' ≫ g) := by
  show ((A.obj (m : ℕ)).map _ ≫ (A.obj (m : ℕ)).map _).app (op ⦋0⦌) p = _
  rw [← (A.obj (m : ℕ)).map_comp, ← op_comp, ← (cellIndexFunctor 1 (1 + 1)).map_comp]
  rfl

/-- The identity maps of levels fix every cell. -/
theorem Cell.reindex_id {m a b : ℕ} (p : Cell A m a b) : p.reindex (𝟙 _) (𝟙 _) = p := by
  show ((A.obj (m : ℕ)).map ((cellIndexFunctor 1 (1 + 1)).map
    (𝟙 ((⦋a⦌, ⦋b⦌) : SimplexCategory × SimplexCategory))).op).app (op ⦋0⦌) p = _
  rw [(cellIndexFunctor 1 (1 + 1)).map_id, op_id, (A.obj (m : ℕ)).map_id]
  rfl

/-- Equal path components stay equal in every level. -/
theorem Cell.cls_reindex {m a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) {p q : Cell A m a b} (h : p.cls = q.cls) :
    (p.reindex f g).cls = (q.reindex f g).cls :=
  congrArg (SSet.mapπ₀ ((A.obj (m : ℕ)).map ((cellIndexFunctor 1 (1 + 1)).map
    ((f, g) : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌))).op)) h

/-- The faces of a horizontally degenerate cell. -/
theorem Cell.horFace_degenerate {m b : ℕ} (i : Fin 2) (x : Cell A m 0 b) :
    (x.reindex (SimplexCategory.σ 0) (𝟙 _)).horFace i = x := by
  refine (Cell.reindex_reindex _ _ _ _ x).trans ?_
  rw [Category.id_comp, Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 _),
    Cell.reindex_id]

/-- The faces of a vertically degenerate cell. -/
theorem Cell.vertFace_degenerate {m a : ℕ} (i : Fin 2) (x : Cell A m a 0) :
    (x.reindex (𝟙 _) (SimplexCategory.σ 0)).vertFace i = x := by
  refine (Cell.reindex_reindex _ _ _ _ x).trans ?_
  rw [Category.id_comp, Subsingleton.elim (SimplexCategory.δ i ≫ SimplexCategory.σ 0) (𝟙 _),
    Cell.reindex_id]

/-- An object, taken as a cell, gives back the object. -/
theorem Cell.toObj_ofObj {m : ℕ} (x : (A.obj (m : ℕ)).Obj) :
    (Cell.ofObj x).toObj = x := by
  show ((A.obj (m : ℕ)).map _ ≫ (A.obj (m : ℕ)).map _).app (op ⦋0⦌) x = _
  rw [← (A.obj (m : ℕ)).map_comp, ← op_comp]
  refine (congrArg (fun g : zeroIndex (1 + 1) ⟶ zeroIndex (1 + 1) =>
    ((A.obj (m : ℕ)).map g.op).app (op ⦋0⦌) x)
    ((funext fun _ => Subsingleton.elim _ _) : _ = 𝟙 (zeroIndex (1 + 1)))).trans ?_
  rw [op_id, (A.obj (m : ℕ)).map_id]
  rfl

/-- A cell of the level `(0, 0)`, taken as an object, gives back the cell. -/
theorem Cell.ofObj_toObj {m : ℕ} (p : Cell A m 0 0) : Cell.ofObj p.toObj = p := by
  show ((A.obj (m : ℕ)).map _ ≫ (A.obj (m : ℕ)).map _).app (op ⦋0⦌) p = _
  rw [← (A.obj (m : ℕ)).map_comp, ← op_comp]
  refine (congrArg (fun g : index 0 0 ⟶ index 0 0 =>
    ((A.obj (m : ℕ)).map g.op).app (op ⦋0⦌) p)
    ((funext fun i => by fin_cases i <;> exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _) :
      _ = 𝟙 (index 0 0))).trans ?_
  rw [op_id, (A.obj (m : ℕ)).map_id]
  rfl

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)} {Z : (symmMonoidalFun A C).Obj}

/-- The value at the object of a cell of the level `(0, 0)` is the object of the value, up to
paths. -/
theorem π₀_mk_evalAt_toObj (p : Cell A 1 0 0) :
    SSet.π₀.mk ((symmMonoidalFun.evalAt C (op (zeroIndex (1 + 1))) p.toObj).app (op ⦋0⦌) Z) =
      SSet.π₀.mk (value C Z p).toObj := by
  let h := (Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin (1 + 1) → SimplexCategory)ᵒᵖ).map
    (X := op (index 0 0)) (Y := op (zeroIndex (1 + 1)))
    (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (index 0 0 i) 0)
  have key : ∀ B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1),
      (Functor.uncurry.obj B).map h = (B.obj (1 : ℕ)).map (X := op (index 0 0))
        (Y := op (zeroIndex (1 + 1)))
        (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (index 0 0 i) 0) := by
    intro B
    show (B.map (@CategoryStruct.id SegalGamma _ (1 : ℕ))).app _ ≫ _ = _
    rw [B.map_id]
    exact Category.id_comp _
  exact π₀_mk_evalAt_map C Z h (key A) (key C) p

/-- The value at an object has an inverse exactly when the value at its cell has one. -/
theorem invObj_toObj_iff (hC : IsSymmetricMonoidalComplete C) (p : Cell A 1 0 0) :
    InvObj C Z p.toObj ↔ IsInvertibleObj C (value C Z p).toObj :=
  isInvertibleObj_congr hC (π₀_mk_evalAt_toObj p)

/-- The value of a cell of the level `(0, 0)` decides whether its object has an invertible
value. -/
theorem invObj_toObj_iff_of_valueClass (hC : IsSymmetricMonoidalComplete C) {p : Cell A 1 0 0}
    {c : Cell C 1 0 0} (h : valueClass C Z p = c.cls) :
    InvObj C Z p.toObj ↔ IsInvertibleObj C c.toObj :=
  (invObj_toObj_iff hC p).trans (isInvertibleObj_congr hC (congrArg (SSet.mapπ₀
    ((C.obj (1 : ℕ)).map (X := op (index 0 0)) (Y := op (zeroIndex (1 + 1)))
      (Quiver.Hom.op fun i => SimplexCategory.const ⦋0⦌ (index 0 0 i) 0))) h))

/-- Cells whose values lie in one path component have objects with invertible values together. -/
theorem invObj_toObj_congr (hC : IsSymmetricMonoidalComplete C) {p q : Cell A 1 0 0}
    (h : valueClass C Z p = valueClass C Z q) : InvObj C Z p.toObj ↔ InvObj C Z q.toObj :=
  (invObj_toObj_iff_of_valueClass hC (h.trans rfl)).trans (invObj_toObj_iff hC q).symm

/-- The value of a 1-morphism decides whether it is invertible. -/
theorem invHor_iff_of_valueClass (hC : IsSymmetricMonoidalComplete C) {b : ℕ}
    {p : Cell A 1 1 b} {c : Cell C 1 1 b} (h : valueClass C Z p = c.cls) :
    InvHor C Z p ↔ IsInvertible ((horLine b).op ⋙ C.obj (1 : ℕ)) c :=
  isInvertible_congr_of_π₀_mk_eq (isSegalSpace_horLine (hC.2 _) b).1 h

/-- The value of a 2-morphism decides whether it is invertible. -/
theorem invVert_iff_of_valueClass (hC : IsSymmetricMonoidalComplete C) {a : ℕ}
    {q : Cell A 1 a 1} {c : Cell C 1 a 1} (h : valueClass C Z q = c.cls) :
    InvVert C Z q ↔ IsInvertible ((vertLine a).op ⋙ C.obj (1 : ℕ)) c :=
  isInvertible_congr_of_π₀_mk_eq (isCompleteSegalSpace_vertLine (hC.2 _) a).1.1 h

/-- 1-morphisms in one path component are invertible together. -/
theorem invHor_congr (hC : IsSymmetricMonoidalComplete C) {b : ℕ} {p p' : Cell A 1 1 b}
    (h : p.cls = p'.cls) : InvHor C Z p ↔ InvHor C Z p' :=
  invHor_iff_of_valueClass hC (valueClass_congr C Z h)

/-- 2-morphisms in one path component are invertible together. -/
theorem invVert_congr (hC : IsSymmetricMonoidalComplete C) {a : ℕ} {q q' : Cell A 1 a 1}
    (h : q.cls = q'.cls) : InvVert C Z q ↔ InvVert C Z q' :=
  invVert_iff_of_valueClass hC (valueClass_congr C Z h)

/-- An identity 1-morphism is invertible. -/
theorem invHor_degenerate (hC : IsSymmetricMonoidalComplete C) {b : ℕ} (x : Cell A 1 0 b) :
    InvHor C Z (x.reindex (SimplexCategory.σ 0) (𝟙 _)) :=
  (invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ x)).2
    (isInvertible_degenerate ((horLine b).op ⋙ C.obj (1 : ℕ)) _)

/-- An identity 2-morphism is invertible. -/
theorem invVert_degenerate (hC : IsSymmetricMonoidalComplete C) {a : ℕ} (x : Cell A 1 a 0) :
    InvVert C Z (x.reindex (𝟙 _) (SimplexCategory.σ 0)) :=
  (invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ x)).2
    (isInvertible_degenerate ((vertLine a).op ⋙ C.obj (1 : ℕ)) _)

/-- Maps of levels in the first direction keep 2-morphisms invertible. -/
theorem invVert_reindex (hC : IsSymmetricMonoidalComplete C) {a a' : ℕ}
    (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌) {q : Cell A 1 a 1} (h : InvVert C Z q) :
    InvVert C Z (q.reindex f (𝟙 _)) := by
  let η : vertLine a' ⟶ vertLine a :=
    Functor.whiskerRight
      ({ app := fun c => ((f, 𝟙 c) : (⦋a'⦌, c) ⟶ (⦋a⦌, c))
         naturality := fun _ _ _ =>
           Prod.ext ((Category.id_comp f).trans (Category.comp_id f).symm)
             ((Category.comp_id _).trans (Category.id_comp _).symm) } :
        Prod.sectR (⦋a'⦌ : SimplexCategory) SimplexCategory ⟶
          Prod.sectR (⦋a⦌ : SimplexCategory) SimplexCategory)
      (cellIndexFunctor 1 (1 + 1))
  exact (invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ q)).2
    (IsInvertible.map (Functor.whiskerRight (NatTrans.op η) (C.obj (1 : ℕ))) h)

/-- A composite of two invertible 1-morphisms is invertible. -/
theorem invHor_horFace_one (hC : IsSymmetricMonoidalComplete C) {b : ℕ} (t : Cell A 1 2 b)
    (h₂ : InvHor C Z (t.horFace 2)) (h₀ : InvHor C Z (t.horFace 0)) :
    InvHor C Z (t.horFace 1) :=
  (invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2
    (isInvertible_δ_one_of_triangle (isSegalSpace_horLine (hC.2 _) b) (value C Z t)
      ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₂)
      ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₀))

/-- If a composite and its first factor are invertible 1-morphisms, so is the second factor. -/
theorem invHor_horFace_zero (hC : IsSymmetricMonoidalComplete C) {b : ℕ} (t : Cell A 1 2 b)
    (h₂ : InvHor C Z (t.horFace 2)) (h₁ : InvHor C Z (t.horFace 1)) :
    InvHor C Z (t.horFace 0) :=
  (invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2
    (isInvertible_δ_zero_of_triangle (isSegalSpace_horLine (hC.2 _) b) (value C Z t)
      ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₂)
      ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₁))

/-- A composite of two invertible 2-morphisms is invertible. -/
theorem invVert_vertFace_one (hC : IsSymmetricMonoidalComplete C) {a : ℕ} (t : Cell A 1 a 2)
    (h₂ : InvVert C Z (t.vertFace 2)) (h₀ : InvVert C Z (t.vertFace 0)) :
    InvVert C Z (t.vertFace 1) :=
  (invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2
    (isInvertible_δ_one_of_triangle (isCompleteSegalSpace_vertLine (hC.2 _) a).1 (value C Z t)
      ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₂)
      ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₀))

/-- If a composite and its first factor are invertible 2-morphisms, so is the second factor. -/
theorem invVert_vertFace_zero (hC : IsSymmetricMonoidalComplete C) {a : ℕ} (t : Cell A 1 a 2)
    (h₂ : InvVert C Z (t.vertFace 2)) (h₁ : InvVert C Z (t.vertFace 1)) :
    InvVert C Z (t.vertFace 0) :=
  (invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2
    (isInvertible_δ_zero_of_triangle (isCompleteSegalSpace_vertLine (hC.2 _) a).1 (value C Z t)
      ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₂)
      ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h₁))

/-- A 1-morphism that is the first factor of one invertible composite and the second factor of
another is invertible. -/
theorem invHor_of_triangles (hC : IsSymmetricMonoidalComplete C) {b : ℕ}
    (t t' : Cell A 1 2 b) (h : InvHor C Z (t.horFace 1)) (h' : InvHor C Z (t'.horFace 1))
    (he : (t.horFace 2).cls = (t'.horFace 0).cls) : InvHor C Z (t.horFace 2) :=
  (invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2
    (isInvertible_of_triangles (isSegalSpace_horLine (hC.2 _) b) (value C Z t) (value C Z t')
      ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h)
      ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t')).1 h')
      ((valueClass_reindex C Z _ _ t).symm.trans
        ((valueClass_congr C Z he).trans (valueClass_reindex C Z _ _ t'))))

/-- A 2-morphism that is the first factor of one invertible composite and the second factor of
another is invertible. -/
theorem invVert_of_triangles (hC : IsSymmetricMonoidalComplete C) {a : ℕ}
    (t t' : Cell A 1 a 2) (h : InvVert C Z (t.vertFace 1)) (h' : InvVert C Z (t'.vertFace 1))
    (he : (t.vertFace 2).cls = (t'.vertFace 0).cls) : InvVert C Z (t.vertFace 2) :=
  (invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2
    (isInvertible_of_triangles (isCompleteSegalSpace_vertLine (hC.2 _) a).1 (value C Z t)
      (value C Z t') ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h)
      ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t')).1 h')
      ((valueClass_reindex C Z _ _ t).symm.trans
        ((valueClass_congr C Z he).trans (valueClass_reindex C Z _ _ t'))))

/-- By completeness the value at an invertible 1-morphism is an identity up to paths, on a cell
whose path component contains the values at both ends. -/
theorem exists_valueClass_eq_degenerate_of_invHor (hC : IsSymmetricMonoidalComplete C)
    {p : Cell A 1 1 0} (h : InvHor C Z p) :
    ∃ x : Cell C 1 0 0, valueClass C Z p = (x.reindex (SimplexCategory.σ 0) (𝟙 _)).cls ∧
      ∀ i, valueClass C Z (p.horFace i) = x.cls := by
  obtain ⟨x, hx⟩ := exists_π₀_mk_σ_eq (isCompleteSegalSpace_horLine_zero (hC.2 _)) h
  refine ⟨x, hx.symm, fun i => (valueClass_reindex C Z _ _ p).trans
    ((Cell.cls_reindex (SimplexCategory.δ i) (𝟙 _) hx).symm.trans
      (congrArg SSet.π₀.mk (Cell.horFace_degenerate i x)))⟩

/-- By completeness the value at an invertible 2-morphism is an identity up to paths, on a cell
whose path component contains the values at both sides. -/
theorem exists_valueClass_eq_degenerate_of_invVert (hC : IsSymmetricMonoidalComplete C)
    {a : ℕ} {q : Cell A 1 a 1} (h : InvVert C Z q) :
    ∃ x : Cell C 1 a 0, valueClass C Z q = (x.reindex (𝟙 _) (SimplexCategory.σ 0)).cls ∧
      ∀ i, valueClass C Z (q.vertFace i) = x.cls := by
  obtain ⟨x, hx⟩ := exists_π₀_mk_σ_eq (isCompleteSegalSpace_vertLine (hC.2 _) a) h
  refine ⟨x, hx.symm, fun i => (valueClass_reindex C Z _ _ q).trans
    ((Cell.cls_reindex (𝟙 _) (SimplexCategory.δ i) hx).symm.trans
      (congrArg SSet.π₀.mk (Cell.vertFace_degenerate i x)))⟩

/-- The ends of an invertible 1-morphism have invertible values together. -/
theorem invObj_horFace_of_invHor (hC : IsSymmetricMonoidalComplete C) {p : Cell A 1 1 0}
    (h : InvHor C Z p) (i j : Fin 2) (hi : InvObj C Z (p.horFace i).toObj) :
    InvObj C Z (p.horFace j).toObj := by
  obtain ⟨x, -, hx⟩ := exists_valueClass_eq_degenerate_of_invHor hC h
  exact (invObj_toObj_congr hC ((hx i).trans (hx j).symm)).1 hi

/-- The two sides of an invertible 2-morphism are invertible together. -/
theorem invHor_vertFace_of_invVert (hC : IsSymmetricMonoidalComplete C) {q : Cell A 1 1 1}
    (h : InvVert C Z q) (i j : Fin 2) (hi : InvHor C Z (q.vertFace i)) :
    InvHor C Z (q.vertFace j) := by
  obtain ⟨x, -, hx⟩ := exists_valueClass_eq_degenerate_of_invVert hC h
  exact (invHor_iff_of_valueClass hC (hx j)).2 ((invHor_iff_of_valueClass hC (hx i)).1 hi)

/-- By completeness the value at an invertible 2-morphism between invertible 1-morphisms is a
horizontal identity up to paths. -/
theorem exists_valueClass_eq_degenerate_of_invVert_invHor (hC : IsSymmetricMonoidalComplete C)
    {q : Cell A 1 1 1} (h : InvVert C Z q) (i : Fin 2) (hi : InvHor C Z (q.vertFace i)) :
    ∃ y : Cell C 1 0 1, valueClass C Z q = (y.reindex (SimplexCategory.σ 0) (𝟙 _)).cls := by
  obtain ⟨x, hx, hx'⟩ := exists_valueClass_eq_degenerate_of_invVert hC h
  obtain ⟨o, ho, -⟩ := exists_valueClass_eq_degenerate_of_invHor hC hi
  refine ⟨o.reindex (𝟙 _) (SimplexCategory.σ 0), hx.trans
    ((Cell.cls_reindex (𝟙 _) (SimplexCategory.σ 0) ((hx' i).symm.trans ho)).trans ?_)⟩
  simp only [Cell.reindex_reindex, Category.id_comp, Category.comp_id]

/-- If a horizontal composite and its second factor are invertible 2-morphisms and one side of
the second factor is invertible, so is the first factor. -/
theorem invVert_horFace_two (hC : IsSymmetricMonoidalComplete C) (t : Cell A 1 2 1)
    (h₁ : InvVert C Z (t.horFace 1)) (h₀ : InvVert C Z (t.horFace 0)) (i : Fin 2)
    (hi : InvHor C Z ((t.horFace 0).vertFace i)) : InvVert C Z (t.horFace 2) := by
  obtain ⟨y, hy⟩ := exists_valueClass_eq_degenerate_of_invVert_invHor hC h₀ i hi
  have e := π₀_mk_δ_one_eq_δ_two (isSegalSpace_horLine (hC.2 _) 1) (value C Z t)
    ((valueClass_reindex C Z _ _ t).symm.trans hy)
  exact (invVert_iff_of_valueClass hC ((valueClass_reindex C Z _ _ t).trans
    (e.symm.trans (valueClass_reindex C Z _ _ t).symm))).2 h₁

end TwoFold

end HigherCat
