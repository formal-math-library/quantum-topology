import Canon.Lemmas.HigherCat.InvertibleGammaLine
import Canon.Lemmas.HigherCat.TwoFold.Tuples

/-!
# Factorisations of invertible values and invertible theories

Schommer-Pries's lemma on factorisations through invertible objects, read in the lines of a
symmetric monoidal complete 2-fold Segal space: if a composite has an invertible value and the
objects it passes through have invertible values, both factors have invertible values, one level
up as well; likewise for the two components of a pair with invertible fold.  A symmetric
monoidal functor is an invertible theory as soon as all objects, 1-morphisms and 2-morphisms have
invertible values.

## Main results

* `HigherCat.TwoFold.invHor_sides_of_invHor`, `HigherCat.TwoFold.invVert_sides_of_invVert`:
  factorisations.
* `HigherCat.TwoFold.invHor_segalMorphism_of_fold`,
  `HigherCat.TwoFold.invVert_segalMorphism_of_fold`: pairs.
* `HigherCat.TwoFold.isInvertibleTheory_of_forall`: invertible theories.
-/

open CategoryTheory Simplicial Opposite TensorCat

universe u

namespace HigherCat.TwoFold

open NUpleSimplicialSpace

variable {A C : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + 1)}
  {Z : (symmMonoidalFun A C).Obj}

/-- The horizontal lines at `0` of a symmetric monoidal complete 2-fold Segal space form a
symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_horLine (hC : IsSymmetricMonoidalComplete C) :
    IsSymmetricMonoidal
      ((C ⋙ (Functor.whiskeringLeft _ _ _).obj (horLine 0).op) ⋙ ofSimplicial) :=
  ⟨fun m => (isNFoldSegal_ofSimplicial_iff _).2 (isSegalSpace_horLine (hC.2 m) 0),
    fun m k => hC.1.2 m (op ((horLine 0).obj (k.unop 0)))⟩

/-- The vertical lines at `a` of a symmetric monoidal complete 2-fold Segal space form a
symmetric monoidal Segal space. -/
theorem isSymmetricMonoidal_vertLine (hC : IsSymmetricMonoidalComplete C) (a : ℕ) :
    IsSymmetricMonoidal
      ((C ⋙ (Functor.whiskeringLeft _ _ _).obj (vertLine a).op) ⋙ ofSimplicial) :=
  ⟨fun m => (isNFoldSegal_ofSimplicial_iff _).2 (isCompleteSegalSpace_vertLine (hC.2 m) a).1,
    fun m k => hC.1.2 m (op ((vertLine a).obj (k.unop 0)))⟩

/-- The value at an object with an invertible value is, up to paths, the first component of a
cell over the unit. -/
theorem exists_witness_of_invObj (hC : IsSymmetricMonoidalComplete C) {p : Cell A 1 0 0}
    (h : InvObj C Z p.toObj) {c : Cell C 1 0 0} (hc : valueClass C Z p = c.cls) :
    ∃ (P : Cell C 2 0 0) (e : Cell C 0 0 0),
      (P.push (SegalGamma.segalMorphism 2 0)).cls = c.cls ∧
        (P.push foldMorphism).cls = (e.push unitMorphism).cls :=
  (isInvertibleObj_toObj_iff hC c).1 ((invObj_toObj_iff_of_valueClass hC hc).1 h)

/-- The value at an invertible 1-morphism out of an object with an invertible value is, up to
paths, the first component of a cell over the unit. -/
theorem exists_witness_of_invHor (hC : IsSymmetricMonoidalComplete C) {p : Cell A 1 1 0}
    (h : InvHor C Z p) (i : Fin 2) (hi : InvObj C Z (p.horFace i).toObj) {c : Cell C 1 1 0}
    (hc : valueClass C Z p = c.cls) :
    ∃ (P : Cell C 2 1 0) (e : Cell C 0 1 0),
      (P.push (SegalGamma.segalMorphism 2 0)).cls = c.cls ∧
        (P.push foldMorphism).cls = (e.push unitMorphism).cls := by
  obtain ⟨o, ho, ho'⟩ := exists_valueClass_eq_degenerate_of_invHor hC h
  obtain ⟨P, e, hP, he⟩ := exists_witness_of_invObj hC hi (ho' i)
  refine ⟨P.reindex (SimplexCategory.σ 0) (𝟙 _), e.reindex (SimplexCategory.σ 0) (𝟙 _), ?_, ?_⟩
  · rw [Cell.push_reindex]
    exact (Cell.cls_reindex _ _ hP).trans (ho.symm.trans hc)
  · rw [Cell.push_reindex, Cell.push_reindex]
    exact Cell.cls_reindex _ _ he

/-- **Both factors of an invertible composite through invertible objects are invertible.** -/
theorem invHor_sides_of_invHor (hC : IsSymmetricMonoidalComplete C) (t : Cell A 1 2 0)
    (h : InvHor C Z (t.horFace 1)) (ho : ∀ i, InvObj C Z ((t.horFace 2).horFace i).toObj) :
    InvHor C Z (t.horFace 2) ∧ InvHor C Z (t.horFace 0) := by
  have hs := GammaLine.isInvertible_sides_of_isInvertible_δ_one
    (isSymmetricMonoidal_horLine hC) (value C Z t)
    ((invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h) fun i =>
      exists_witness_of_invObj hC (ho i.rev) (c := (value C Z t).reindex
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ i.castSucc) (𝟙 _)) (by
        have e : (t.horFace 2).horFace i.rev =
            t.reindex (SimplexCategory.const ⦋0⦌ ⦋2⦌ i.castSucc) (𝟙 _) := by
          refine (Cell.reindex_reindex _ _ _ _ t).trans (congrArg₂ (fun f g => t.reindex f g) ?_
            (Category.id_comp _))
          fin_cases i <;> (ext k; fin_cases k; rfl)
        rw [e]
        exact valueClass_reindex C Z _ _ t)
  exact ⟨(invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2 hs.1,
    (invHor_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2 hs.2⟩

/-- **Both factors of an invertible composite 2-morphism through invertible 1-morphisms between
invertible objects are invertible.** -/
theorem invVert_sides_of_invVert (hC : IsSymmetricMonoidalComplete C) (t : Cell A 1 1 2)
    (h : InvVert C Z (t.vertFace 1)) (hh : ∀ i, InvHor C Z ((t.vertFace 2).vertFace i))
    (ho : ∀ i, ∃ j, InvObj C Z (((t.vertFace 2).vertFace i).horFace j).toObj) :
    InvVert C Z (t.vertFace 2) ∧ InvVert C Z (t.vertFace 0) := by
  have hs := GammaLine.isInvertible_sides_of_isInvertible_δ_one
    (isSymmetricMonoidal_vertLine hC 1) (value C Z t)
    ((invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).1 h) fun i => by
      obtain ⟨j, hj⟩ := ho i.rev
      refine exists_witness_of_invHor hC (hh i.rev) j hj (c := (value C Z t).reindex (𝟙 _)
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ i.castSucc)) ?_
      have e : (t.vertFace 2).vertFace i.rev =
          t.reindex (𝟙 _) (SimplexCategory.const ⦋0⦌ ⦋2⦌ i.castSucc) := by
        refine (Cell.reindex_reindex _ _ _ _ t).trans (congrArg₂ (fun f g => t.reindex f g)
          (Category.id_comp _) ?_)
        fin_cases i <;> (ext k; fin_cases k; rfl)
      rw [e]
      exact valueClass_reindex C Z _ _ t
  exact ⟨(invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2 hs.1,
    (invVert_iff_of_valueClass hC (valueClass_reindex C Z _ _ t)).2 hs.2⟩

/-- The face opposite to the other end is the end. -/
theorem δ_rev (i : Fin 2) : SimplexCategory.δ i.rev = SimplexCategory.const ⦋0⦌ ⦋1⦌ i := by
  fin_cases i <;> (ext k; fin_cases k; rfl)

/-- The ends of the value of a component of a pair of 1-morphisms. -/
theorem valueClass_horFace_push {m b : ℕ} (f : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (q : Cell A m 1 b) (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    valueClass C Z ((q.push f).reindex g (𝟙 _)) =
      (((valueAt C Z q).reindex g (𝟙 _)).push f).cls := by
  rw [← Cell.push_reindex, valueClass_push]
  exact Cell.cls_push f (valueClass_reindex C Z g (𝟙 _) q)

/-- The sides of the value of a component of a pair of 2-morphisms. -/
theorem valueClass_vertFace_push {m a : ℕ} (f : @Quiver.Hom SegalGamma _ m (1 : ℕ))
    (q : Cell A m a 1) (g : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌) :
    valueClass C Z ((q.push f).reindex (𝟙 _) g) =
      (((valueAt C Z q).reindex (𝟙 _) g).push f).cls := by
  rw [← Cell.push_reindex, valueClass_push]
  exact Cell.cls_push f (valueClass_reindex C Z (𝟙 _) g q)

/-- If the product of two 1-morphisms between invertible objects is invertible, both are. -/
theorem invHor_segalMorphism_of_fold (hC : IsSymmetricMonoidalComplete C) (q : Cell A 2 1 0)
    (h : InvHor C Z (q.push foldMorphism))
    (ho : ∀ β i, InvObj C Z ((q.push (SegalGamma.segalMorphism 2 β)).horFace i).toObj)
    (β : Fin 2) : InvHor C Z (q.push (SegalGamma.segalMorphism 2 β)) :=
  (invHor_iff_of_valueClass hC (valueClass_push C Z _ q)).2
    (GammaLine.isInvertible_segalMorphism_of_fold (isSymmetricMonoidal_horLine hC)
      (valueAt C Z q) ((invHor_iff_of_valueClass hC (valueClass_push C Z _ q)).1 h)
      (fun β i => exists_witness_of_invObj hC (ho β i.rev)
        ((congrArg (fun g => valueClass C Z
          ((q.push (SegalGamma.segalMorphism 2 β)).reindex g (𝟙 _))) (δ_rev i)).trans
            (valueClass_horFace_push _ q _))) β)

/-- If the product of two 2-morphisms between invertible 1-morphisms between invertible objects
is invertible, both are. -/
theorem invVert_segalMorphism_of_fold (hC : IsSymmetricMonoidalComplete C) (q : Cell A 2 1 1)
    (h : InvVert C Z (q.push foldMorphism))
    (hh : ∀ β i, InvHor C Z ((q.push (SegalGamma.segalMorphism 2 β)).vertFace i))
    (ho : ∀ β i, ∃ j,
      InvObj C Z (((q.push (SegalGamma.segalMorphism 2 β)).vertFace i).horFace j).toObj)
    (β : Fin 2) : InvVert C Z (q.push (SegalGamma.segalMorphism 2 β)) :=
  (invVert_iff_of_valueClass hC (valueClass_push C Z _ q)).2
    (GammaLine.isInvertible_segalMorphism_of_fold (isSymmetricMonoidal_vertLine hC 1)
      (valueAt C Z q) ((invVert_iff_of_valueClass hC (valueClass_push C Z _ q)).1 h)
      (fun β i => by
        obtain ⟨j, hj⟩ := ho β i.rev
        exact exists_witness_of_invHor hC (hh β i.rev) j hj
          ((congrArg (fun g => valueClass C Z
            ((q.push (SegalGamma.segalMorphism 2 β)).reindex (𝟙 _) g)) (δ_rev i)).trans
              (valueClass_vertFace_push _ q _))) β)

/-- A symmetric monoidal functor is an invertible theory when the values at all objects, at all
1-morphisms and at all 2-morphisms are invertible. -/
theorem isInvertibleTheory_of_forall
    (hobj : ∀ p : Cell A 1 0 0, InvObj C Z p.toObj) (hhor : ∀ p : Cell A 1 1 0, InvHor C Z p)
    (hvert : ∀ q : Cell A 1 1 1, InvVert C Z q) :
    symmMonoidalFun.IsInvertibleTheory Z := by
  refine ⟨fun x => ?_, fun j hj hj' f => ?_⟩
  · have := hobj (Cell.ofObj x)
    rwa [Cell.toObj_ofObj] at this
  · obtain rfl | rfl : j = 1 ∨ j = 2 := by omega
    · exact hhor f
    · have key : ∀ (F : SimplexCategory ⥤ (Fin (1 + 1) → SimplexCategory)), F = vertLine 1 →
          ∀ g : ((F.op ⋙ A.obj (1 : ℕ)) _⦋1⦌) _⦋0⦌,
            IsInvertible (F.op ⋙ C.obj (1 : ℕ))
              ((coherentHom.evalAt
                (CategoryTheory.Prod.snd SegalGamma (Fin (1 + 1) → SimplexCategory)ᵒᵖ)
                (F := Functor.uncurry.obj A) (G := Functor.uncurry.obj C)
                (((1 : ℕ), op (F.obj ⦋1⦌)) : SegalGamma × _) g).app (op ⦋0⦌) Z) := by
        rintro F rfl g
        exact hvert g
      exact key (Prod.sectL SimplexCategory (⦋0⦌ : SimplexCategory) ⋙ cellIndexFunctor 2 (1 + 1))
        (Functor.pi_ext _ _ fun i => by fin_cases i <;> rfl) f

end HigherCat.TwoFold
