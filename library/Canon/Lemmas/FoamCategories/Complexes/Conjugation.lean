/-
Complexes conjugated by an invertible complex.
-/
import Canon.Lemmas.FoamCategories.Complexes.Columns
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Complexes.MiddleColumns
import Canon.Lemmas.FoamCategories.Complexes.Rigidity
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes

/-!
# Complexes whose terms slide past invertible complexes

Let `X` and `Y` be invertible bounded complexes of 1-morphisms.  If each term of a complex `T`
slides past them onto a term of a complex `T'`, then `T X` is homotopy equivalent to `Y C` for a
complex `C` with the terms of `T'`.  When `T` and `T'` are invertible, the identity 1-morphism has
only the idempotents `0` and `1` and neighbouring terms of `T'` have at most one morphism forwards
and none backwards, `C` is `T'` up to rescaling the differentials, so `T X` is homotopy equivalent
to `Y T'` (`FoamCat.nonempty_homotopyEquiv_of_slide`).

## Main results

* `FoamCat.nonempty_hcompComplex_inverse`: composites of invertible complexes are invertible.
* `FoamCat.nonempty_homotopyEquiv_of_slide`.
-/

open CategoryTheory Bicategory Limits HomologicalComplex

noncomputable section

universe w v u

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b c d : B}

/-- An inverse pair cancels in the middle of a composite. -/
theorem nonempty_hcompComplex_inverse {K : BoundedHomComplex a b} {K' : BoundedHomComplex b a}
    {L : BoundedHomComplex b c} {L' : BoundedHomComplex c b}
    (eK : HomotopyEquiv (hcompComplex K K').1 (identityComplex a).1)
    (eL : HomotopyEquiv (hcompComplex L L').1 (identityComplex b).1) :
    Nonempty (HomotopyEquiv (hcompComplex (hcompComplex K L) (hcompComplex L' K')).1
      (identityComplex a).1) :=
  ⟨(HomotopyEquiv.ofIso (hcompComplexAssociator K L (hcompComplex L' K'))).trans
    ((hcompComplexHomotopyEquiv (HomotopyEquiv.refl K.1)
      (((HomotopyEquiv.ofIso (hcompComplexAssociator L L' K').symm).trans
        (hcompComplexHomotopyEquiv eL (HomotopyEquiv.refl K'.1))).trans
          (.ofIso (hcompComplexLeftUnitor K')))).trans eK)⟩

/-- The composite with a complex of objects that slide is a complex of the objects they slide
to. -/
theorem exists_complex_of_slide (X : BoundedHomComplex c d) {Y : BoundedHomComplex b a}
    {Y' : BoundedHomComplex a b} (eY : HomotopyEquiv (hcompComplex Y' Y).1 (identityComplex a).1)
    (T : BoundedHomComplex b c) (Z : ℤ → (a ⟶ d))
    (slide : ∀ p, Nonempty (HomotopyEquiv (hcompComplex (singleComplex (T.1.X p)) X).1
      (hcompComplex Y (singleComplex (Z p))).1)) :
    ∃ C : CochainComplex (a ⟶ d) ℤ, (∀ p, Nonempty (C.X p ≅ Z p)) ∧
      Nonempty (HomotopyEquiv (hcompComplex Y' (hcompComplex T X)).1 C) := by
  have : HasZeroObject (a ⟶ d) := hasZeroObject_of_hasFiniteBiproducts _
  have : HasZeroObject (b ⟶ c) := hasZeroObject_of_hasFiniteBiproducts _
  have := precomposing_additive a b d
  have := precomposing_additive b c d
  have : ∀ x : a ⟶ b, ((precomposing a b d).obj x).Additive := precomposing_obj_additive a b d
  have : ∀ x : b ⟶ c, ((precomposing b c d).obj x).Additive := precomposing_obj_additive b c d
  have := hasMapBifunctor_of_isBounded (precomposing b c d) T.2 X.2
  have : HasMapBifunctor Y'.1 (mapBifunctor T.1 X.1 (precomposing b c d) (ComplexShape.up ℤ))
      (precomposing a b d) (ComplexShape.up ℤ) :=
    hasMapBifunctor_of_isBounded (precomposing a b d) Y'.2 (hcompComplex T X).2
  have := hasGoodTrifunctor₂₃Obj_of_isBounded (precomposing a b d) (precomposing b c d)
    Y'.1 T.1 X.1 T.2 X.2
  have := hasTotal_middleBicomplex (precomposing a b d) (precomposing b c d) Y'.2 X.2 T.2
  have col : ∀ p, Nonempty (HomotopyEquiv
      ((middleFunctor (precomposing a b d) (precomposing b c d) Y'.2 X.2).obj (T.1.X p))
      ((single (a ⟶ d) (ComplexShape.up ℤ) 0).obj (Z p))) := by
    intro p
    obtain ⟨e⟩ := slide p
    have : HasMapBifunctor ((single (b ⟶ c) (ComplexShape.up ℤ) 0).obj (T.1.X p)) X.1
        (precomposing b c d) (ComplexShape.up ℤ) :=
      hasMapBifunctor_of_isBounded (precomposing b c d) (singleComplex (T.1.X p)).2 X.2
    let col : BoundedHomComplex b d :=
      ⟨(((precomposing b c d).obj (T.1.X p)).mapHomologicalComplex (ComplexShape.up ℤ)).obj X.1,
        isBounded_middleColumn (precomposing b c d) (T.1.X p) X.2⟩
    exact ⟨(hcompComplexHomotopyEquiv (HomotopyEquiv.refl Y'.1)
      (K := Y') (L := col) (K' := Y') (L' := hcompComplex Y (singleComplex (Z p)))
      ((HomotopyEquiv.ofIso (mapBifunctorSingleIso (precomposing b c d) (T.1.X p) X.1)).trans e)
      ).trans (((HomotopyEquiv.ofIso
        (hcompComplexAssociator Y' Y (singleComplex (Z p))).symm).trans
          (hcompComplexHomotopyEquiv eY (HomotopyEquiv.refl _))).trans
            (.ofIso (hcompComplexLeftUnitor (singleComplex (Z p)))))⟩
  obtain ⟨lo, hi, hT⟩ : ∃ lo hi : ℤ, ∀ p, (p < lo ∨ hi < p) → IsZero (T.1.X p) := by
    obtain ⟨⟨hi, hhi⟩, lo, hlo⟩ := And.intro T.2.bddAbove T.2.bddBelow
    refine ⟨lo, hi, fun p hp => by_contra fun hz => ?_⟩
    have := hhi hz
    have := hlo hz
    omega
  obtain ⟨C, η, -, ⟨e⟩⟩ := exists_homotopyEquiv_total_map
    (middleFunctor (precomposing a b d) (precomposing b c d) Y'.2 X.2) T.1 hT
    fun p => (col p).some
  exact ⟨C, fun p => ⟨η p⟩,
    ⟨(HomotopyEquiv.ofIso (middleIso (precomposing a b d) (precomposing b c d) Y'.2 X.2)).trans e⟩⟩

/-- **Conjugation by invertible complexes**: if the terms of an invertible complex `T` slide past
invertible complexes `X` and `Y` onto those of an invertible complex `T'` with at most one
morphism between neighbouring terms forwards and none backwards, then `T X ≃ Y T'`. -/
theorem nonempty_homotopyEquiv_of_slide {k : Type*} [Field k] [Linear k (a ⟶ d)]
    {X : BoundedHomComplex c d} {X' : BoundedHomComplex d c}
    (eX : HomotopyEquiv (hcompComplex X X').1 (identityComplex c).1)
    (eX' : HomotopyEquiv (hcompComplex X' X).1 (identityComplex d).1)
    {Y : BoundedHomComplex b a} {Y' : BoundedHomComplex a b}
    (eY : HomotopyEquiv (hcompComplex Y Y').1 (identityComplex b).1)
    (eY' : HomotopyEquiv (hcompComplex Y' Y).1 (identityComplex a).1)
    {T : BoundedHomComplex b c} {Ti : BoundedHomComplex c b}
    (eT : HomotopyEquiv (hcompComplex T Ti).1 (identityComplex b).1)
    (eTi : HomotopyEquiv (hcompComplex Ti T).1 (identityComplex c).1)
    {T' : BoundedHomComplex a d} {Ti' : BoundedHomComplex d a}
    (eT' : HomotopyEquiv (hcompComplex T' Ti').1 (identityComplex a).1)
    (eTi' : HomotopyEquiv (hcompComplex Ti' T').1 (identityComplex d).1)
    (slide : ∀ p, Nonempty (HomotopyEquiv (hcompComplex (singleComplex (T.1.X p)) X).1
      (hcompComplex Y (singleComplex (T'.1.X p))).1))
    (hid : ∀ ψ : 𝟙 d ⟶ 𝟙 d, ψ ≫ ψ = ψ → ψ = 0 ∨ ψ = 𝟙 _)
    (hback : ∀ p (f : T'.1.X (p + 1) ⟶ T'.1.X p), f = 0)
    (hone : ∀ p (f g : T'.1.X p ⟶ T'.1.X (p + 1)), f ≠ 0 → ∃ r : k, g = r • f) :
    Nonempty (HomotopyEquiv (hcompComplex T X).1 (hcompComplex Y T').1) := by
  obtain ⟨C, hC, ⟨e⟩⟩ := exists_complex_of_slide X eY' T (fun p => T'.1.X p) slide
  have hCb : C.IsBounded := T'.2.subset fun p hp hz => hp (hz.of_iso (hC p).some)
  obtain ⟨eK⟩ := nonempty_hcompComplex_inverse eY'
    (nonempty_hcompComplex_inverse eT eX).some
  obtain ⟨eK'⟩ := nonempty_hcompComplex_inverse
    (nonempty_hcompComplex_inverse eX' eTi).some eY
  have eCK := (hcompComplexHomotopyEquiv (K := ⟨C, hCb⟩) e.symm (HomotopyEquiv.refl _)).trans eK
  have eKC := (hcompComplexHomotopyEquiv (L := ⟨C, hCb⟩) (HomotopyEquiv.refl _) e.symm).trans eK'
  have hbackC : ∀ q (f : C.X (q + 1) ⟶ C.X q), f = 0 := fun q f => by
    have := hback q ((hC (q + 1)).some.inv ≫ f ≫ (hC q).some.hom)
    simpa using (hC (q + 1)).some.hom ≫= this =≫ (hC q).some.inv
  have hne : ∀ p, C.d p (p + 1) = 0 → T'.1.d p (p + 1) = 0 := fun p hp => by
    rcases isZero_or_isZero_of_d_eq_zero (C := ⟨C, hCb⟩) eKC eCK hid hbackC hp with h | h
    · exact (h.of_iso (hC p).some.symm).eq_of_src _ _
    · exact (h.of_iso (hC (p + 1)).some.symm).eq_of_tgt _ _
  have hspan : ∀ p (f : T'.1.X p ⟶ T'.1.X (p + 1)), ∃ r : k, f = r • T'.1.d p (p + 1) :=
    fun p f => by
      by_cases hd : T'.1.d p (p + 1) = 0
      · refine ⟨0, ?_⟩
        rcases isZero_or_isZero_of_d_eq_zero eTi' eT' hid hback hd with h | h
        · exact h.eq_of_src _ _
        · exact h.eq_of_tgt _ _
      · exact hone p _ f hd
  obtain ⟨i⟩ := nonempty_iso_of_smul_d C T'.1 (fun p => (hC p).some) hspan hne
  exact ⟨((((HomotopyEquiv.ofIso (hcompComplexLeftUnitor (hcompComplex T X))).symm.trans
    (hcompComplexHomotopyEquiv eY.symm (HomotopyEquiv.refl _))).trans
      (.ofIso (hcompComplexAssociator Y Y' (hcompComplex T X)))).trans
        (hcompComplexHomotopyEquiv (HomotopyEquiv.refl _) (e.trans (.ofIso i))))⟩

end FoamCat

end
