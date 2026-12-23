/-
Ext of the middle of a triangle on a complex of projectives and a shifted object.
-/
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# `Ext` along a triangle

An object `X` sits in the middle of a distinguished triangle whose first object is a complex of
projectives bounded above and whose third is the shift of an object `Y` by `q`.  Then the `p`-th
`Ext` of `X` into `N` vanishes when the term of degree `-p` of the complex has no map to `N` and,
for `q ≤ p`, the `(p - q)`-th `Ext` of `Y` into `N` vanishes.

## Main results

* `FloerLinks.eq_zero_of_complex_to_single`
* `FloerLinks.subsingleton_ext_of_triangle`
-/

universe w w' v u

open CategoryTheory Limits Pretriangulated DerivedCategory

namespace FloerLinks

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w'} A]

/-- A map from a bounded-above complex of projectives to a single object vanishes when the term
in that degree has no map to the object. -/
theorem eq_zero_of_complex_to_single (R : CochainComplex A ℤ) (N : ℤ) [R.IsStrictlyLE N]
    [∀ i, Projective (R.X i)] {X : A} {i : ℤ} (h : ∀ f : R.X i ⟶ X, f = 0)
    (φ : Q.obj R ⟶ Q.obj ((CochainComplex.singleFunctor A i).obj X)) : φ = 0 := by
  have := CochainComplex.isKProjective_of_projective R N
  obtain ⟨g, hg⟩ := (CochainComplex.IsKProjective.Qh_map_bijective R
    ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj
      ((CochainComplex.singleFunctor A i).obj X))).2
    ((quotientCompQhIso A).hom.app R ≫ φ ≫ (quotientCompQhIso A).inv.app _)
  obtain ⟨g, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective g
  have hg0 : g = 0 := HomologicalComplex.to_single_hom_ext (by
    refine (cancel_mono (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i X).hom).1 ?_
    refine (h _).trans ?_
    exact zero_comp.symm)
  rw [hg0, Functor.map_zero, Functor.map_zero] at hg
  refine (cancel_mono ((quotientCompQhIso A).inv.app _)).1 ?_
  refine (cancel_epi ((quotientCompQhIso A).hom.app R)).1 (hg.symm.trans ?_)
  exact (comp_zero.symm.trans (congrArg _ zero_comp.symm))

/-- Maps between shifts of single objects in the derived category, read on `Ext`. -/
theorem eq_zero_of_subsingleton_ext [HasExt.{w} A] {Y X : A} {p q : ℕ}
    (h : q ≤ p → Subsingleton (Abelian.Ext Y X (p - q)))
    (φ : ((singleFunctor A 0).obj Y)⟦(q : ℤ)⟧ ⟶ ((singleFunctor A 0).obj X)⟦(p : ℤ)⟧) :
    φ = 0 := by
  by_cases hqp : q ≤ p
  · have := h hqp
    have hsum : ((p - q : ℕ) : ℤ) + q = p := by omega
    let e := (shiftFunctorAdd' (DerivedCategory A) _ _ _ hsum).app ((singleFunctor A 0).obj X)
    obtain ⟨g, hg⟩ := (shiftFunctor (DerivedCategory A) (q : ℤ)).map_surjective (φ ≫ e.hom)
    have hg0 : g = 0 := Abelian.Ext.homEquiv.symm.injective (Subsingleton.elim _ _)
    rw [hg0, Functor.map_zero] at hg
    rw [← cancel_mono e.hom, zero_comp]
    exact hg.symm
  · exact TStructure.t.zero_of_isLE_of_isGE φ (-q) (-p) (by omega)
      (TStructure.t.isLE_shift _ 0 q (-q) (by omega))
      (TStructure.t.isGE_shift _ 0 p (-p) (by omega))

/-- **`Ext` along a triangle.** -/
theorem subsingleton_ext_of_triangle [HasExt.{w} A] {T : Triangle (DerivedCategory A)}
    (hT : T ∈ distTriang _) {X Y N : A} {p q : ℕ} (R : CochainComplex A ℤ) (n : ℤ)
    [R.IsStrictlyLE n] [∀ i, Projective (R.X i)] (e₁ : Q.obj R ≅ T.obj₁)
    (e₂ : (singleFunctor A 0).obj X ≅ T.obj₂)
    (e₃ : ((singleFunctor A 0).obj Y)⟦(q : ℤ)⟧ ≅ T.obj₃)
    (hR : ∀ f : R.X (-p) ⟶ N, f = 0)
    (hY : q ≤ p → Subsingleton (Abelian.Ext Y N (p - q))) :
    Subsingleton (Abelian.Ext X N p) := by
  refine subsingleton_of_forall_eq 0 fun x => Abelian.Ext.homEquiv.injective ?_
  let φ : T.obj₂ ⟶ ((singleFunctor A 0).obj N)⟦(p : ℤ)⟧ := e₂.inv ≫ Abelian.Ext.homEquiv x
  let s := ((singleFunctors A).shiftIso (p : ℤ) (-p) 0 (by omega)).app N
  have h₁ : e₁.hom ≫ T.mor₁ ≫ φ = 0 := by
    rw [← cancel_mono s.hom, zero_comp]
    exact eq_zero_of_complex_to_single R n hR _
  obtain ⟨g, hg⟩ := T.yoneda_exact₂ hT φ (by
    rw [← cancel_epi e₁.hom, h₁, comp_zero])
  have hg0 : g = 0 := by
    rw [← cancel_epi e₃.hom, comp_zero]
    exact eq_zero_of_subsingleton_ext hY _
  rw [hg0, comp_zero] at hg
  refine (cancel_epi e₂.inv).1 (hg.trans ?_)
  rw [show Abelian.Ext.homEquiv (0 : Abelian.Ext X N p) = 0 from Abelian.Ext.zero_hom X N p,
    comp_zero]

end FloerLinks
