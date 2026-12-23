import Canon.Lemmas.InfinityCat.Operators.MonoidalFunctor

/-!
# Operations that exhibit a tensor product

In a category of operators a morphism `u : x ⊗ y ⟶ t` is the morphism of three operations out of
one object when it carries the combination of the first two to the third.  The three operations
determine it, families of operations that are natural give it naturally, and maps of categories
of operators carry it to the morphism of their images.

## Main results

* `InfinityCat.Operators.exists_tensorRight_iso`: natural universal operations give a natural
  isomorphism.
* `InfinityCat.Operators.combine_map_tensor`: maps of categories of operators.
* `InfinityCat.Operators.tensor_eq_of_combine`: uniqueness, up to identifications.
-/

universe w u u' u'' v v' v''

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace InfinityCat

namespace Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} (hP : IsOperatorCategory P)

/-- Two triples of operations that correspond under identifications give corresponding
morphisms. -/
theorem tensor_eq_of_combine {a a' : E} {x y t x' y' t' : Colours hP} {p : a ⟶ x.1} {q : a ⟶ y.1}
    {m : a ⟶ t.1} {H : Disjoint (selection p) (selection q)}
    (hu : IsUniversalArrow P (combine hP p q H)) {p' : a' ⟶ x'.1} {q' : a' ⟶ y'.1}
    {m' : a' ⟶ t'.1} {H' : Disjoint (selection p') (selection q')}
    {u : x ⊗ y ⟶ t} (h : combine hP p q H ≫ u.1 = m) {u' : x' ⊗ y' ⟶ t'}
    (h' : combine hP p' q' H' ≫ u'.1 = m') {g : a ⟶ a'} {i : x ⟶ x'} {j : y ⟶ y'} {k : t ⟶ t'}
    (hp : g ≫ p' = p ≫ i.1) (hq : g ≫ q' = q ≫ j.1) (hm : g ≫ m' = m ≫ k.1) :
    u ≫ k = (i ⊗ₘ j) ≫ u' := by
  refine colourHom_ext (P := P) hu ?_
  refine (congrArg (combine hP p q H ≫ ·) (colourHom_comp_val (P := P) u k)).trans ?_
  rw [← Category.assoc, h, ← hm, ← h', ← Category.assoc]
  refine (congrArg (· ≫ u'.1) (comp_combine hP g p' q' H')).trans ?_
  refine Eq.trans ?_ (congrArg (combine hP p q H ≫ ·)
    (colourHom_comp_val (P := P) (tensorMap hP i j) u')).symm
  exact ((combine_tensorMap_assoc hP p q H i j _).trans
    (congrArg (· ≫ u'.1) (combine_congr hP hp.symm hq.symm _))).symm

variable {D : Type u''} [Category.{v''} D] {U V : D ⥤ Colours hP} {y : Colours hP} {a : D → E}
  (p : ∀ z, a z ⟶ (U.obj z).1) (q : ∀ z, a z ⟶ y.1) (m : ∀ z, a z ⟶ (V.obj z).1)

/-- **Natural universal operations give a natural isomorphism of tensor products.** -/
theorem exists_tensorRight_iso (g : ∀ {z z' : D}, (z ⟶ z') → (a z ⟶ a z'))
    (hp : ∀ {z z' : D} (f : z ⟶ z'), g f ≫ p z' = p z ≫ (U.map f).1)
    (hq : ∀ {z z' : D} (f : z ⟶ z'), g f ≫ q z' = q z)
    (hm : ∀ {z z' : D} (f : z ⟶ z'), g f ≫ m z' = m z ≫ (V.map f).1)
    (hpu : ∀ z, IsUniversalArrow P (p z)) (hqu : ∀ z, IsUniversalArrow P (q z))
    (hmu : ∀ z, IsUniversalArrow P (m z))
    (H : ∀ z, Disjoint (selection (p z)) (selection (q z)))
    (hs : ∀ z, selection (m z) = union (selection (p z)) (selection (q z))) :
    ∃ β : U ⋙ tensorRight y ≅ V, ∀ z, combine hP (p z) (q z) (H z) ≫ (β.hom.app z).1 = m z := by
  let β (z : D) : U.obj z ⊗ y ≅ V.obj z :=
    descIso (P := P) (isUniversalArrow_combine hP (H z) (hpu z) (hqu z)) (hmu z)
      ((selection_combine hP (p z) (q z) (H z)).trans (hs z).symm)
  have hβ : ∀ z, combine hP (p z) (q z) (H z) ≫ (β z).hom.1 = m z := fun z => fac_descIso
  refine ⟨NatIso.ofComponents β fun {z z'} f => ?_, hβ⟩
  refine ((tensor_eq_of_combine hP (isUniversalArrow_combine hP (H z) (hpu z) (hqu z)) (hβ z)
    (hβ z') (g := g f) (i := U.map f) (j := 𝟙 y) (k := V.map f) (hp f) ?_ (hm f)).trans ?_).symm
  · exact (hq f).trans ((congrArg (q z ≫ ·) (colourHom_id_val (P := P) y)).trans
      (Category.comp_id _)).symm
  · exact congrArg (· ≫ (β z').hom) (MonoidalCategory.tensorHom_id _ _)

variable {E' : Type u'} [Category.{v'} E'] {P' : E' ⥤ FinPtd.{w}} (hP' : IsOperatorCategory P')
  (R : OperatorMap P P')

omit p q m in
/-- A map of categories of operators carries the morphism of three operations to that of their
images. -/
theorem combine_map_tensor {a : E} {x y t : Colours hP} {p : a ⟶ x.1} {q : a ⟶ y.1}
    {m : a ⟶ t.1} {H : Disjoint (selection p) (selection q)} {u : x ⊗ y ⟶ t}
    (h : combine hP p q H ≫ u.1 = m) :
    combine hP' (R.op p) (R.op q) (disjoint_op R H) ≫
      (μ (colourFunctor hP hP' R) x y ≫ (colourFunctor hP hP' R).map u).1 = R.op m := by
  refine (congrArg (_ ≫ ·) (colourHom_comp_val (P := P') _ _)).trans ?_
  refine (combine_tensorComparison_assoc hP hP' R p q H _).trans ?_
  exact (R.functor.map_comp _ _).symm.trans (congrArg R.functor.map h)

end Operators

end InfinityCat
