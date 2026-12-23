import Canon.Lemmas.InfinityCat.Operators.Diagrams
import Canon.Lemmas.InfinityCat.Operators.Monoidal

/-!
# Tensoring a map from the unit with an object

In the monoidal category of an ordinary category of operators, a map `e` from the unit to `t`,
tensored with an object `x`, is invertible exactly when one composite of operations is: the
composite of a morphism from `x` to a pair `(t, x)`, given by `e` and the identity, with a
universal operation out of that pair.

## Main results

* `InfinityCat.Operators.isIso_whiskerRight_iff`
-/

universe w u v

open CategoryTheory MonoidalCategory

namespace InfinityCat.Operators

variable {E : Type u} [Category.{v} E] {P : E ⥤ FinPtd.{w}} {hP : IsOperatorCategory P}

/-- Tensoring a map `e` from the unit to `t` with `x` is invertible exactly when `k ≫ b` is, for
`(p, q) : a ⟶ (t, x)` universal, `b` universal of the same selection and `k : x ⟶ a` with
components `e` and the identity. -/
theorem isIso_whiskerRight_iff {t x y : Colours hP} (e : 𝟙_ (Colours hP) ⟶ t) {a : E}
    {p : a ⟶ t.1} {q : a ⟶ x.1} (H : Disjoint (selection p) (selection q))
    (hp : IsUniversalArrow P p) (hq : IsUniversalArrow P q) {b : a ⟶ y.1}
    (hb : IsUniversalArrow P b) (hsel : selection b = union (selection p) (selection q))
    {k : x.1 ⟶ a} (hk₀ : k ≫ p = unitOp hP x.1 ≫ e.1) (hk₁ : k ≫ q = 𝟙 x.1) :
    IsIso (e ▷ x) ↔ IsIso (k ≫ b) := by
  let i : t ⊗ x ≅ y := descIso (f := combine hP p q H) (g := b)
    (isUniversalArrow_combine hP H hp hq) hb ((selection_combine hP p q H).trans hsel.symm)
  let c := combine hP (unitOp hP x.1) (y := x) (𝟙 x.1) (disjoint_noPoint_selection hP _)
  have : IsIso (unitLeft hP x).hom.1 :=
    (Functor.Fiber.fiberInclusion.mapIso (unitLeft hP x)).isIso_hom
  have hc : IsIso c := IsIso.of_isIso_fac_right (combine_id_unitLeft hP x)
  have key : c ≫ ((e ▷ x) ≫ i.hom).1 = k ≫ b := by
    change c ≫ (tensorMap hP e (𝟙 x)).1 ≫ i.hom.1 = _
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i.hom.1) ((combine_tensorMap hP _ _ _ e (𝟙 x)).trans
          ((combine_congr hP hk₀.symm ((Category.comp_id _).trans hk₁.symm) _).trans
            (comp_combine hP k p q H).symm))).trans
        ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) fac_descIso)))
  rw [← key, isIso_comp_left_iff]
  constructor
  · intro h
    have h' : IsIso ((e ▷ x) ≫ i.hom) := inferInstance
    exact @Functor.map_isIso _ _ _ _ _ _ Functor.Fiber.fiberInclusion ((e ▷ x) ≫ i.hom) h'
  · intro h
    have : IsIso ((e ▷ x) ≫ i.hom) := @isIso_colourHom _ _ _ _ _ _ h
    exact IsIso.of_isIso_comp_right (e ▷ x) i.hom

end InfinityCat.Operators
