import Canon.Lemmas.LanglandsSatake.Convolution.GradedClassesWindows
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalFamily

/-!
# Composites with universal maps of graded classes

In the category of graded classes let `h` be a map out of a space whose family of classes has the
degrees of some parts and is universal on each part of its source. Following `h` is a bijection
from the maps along `f` with the degrees of the parts of the source to the maps along
`h.base ≫ f` with the degrees of the parts of the target.

## Main definitions

* `LanglandsSatake.PullbackSystem.Classes.partsHoms`

## Main results

* `LanglandsSatake.PullbackSystem.Classes.bijOn_comp_partsHoms`
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

universe w t v v' u u'

namespace LanglandsSatake

section Parts

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {κ : Type} [Fintype κ]
  {N : κ → C} {bN : Bicone N} (hbN : bN.IsBilimit) (j : κ → ℤ)

include hbN in
/-- Families with even degrees of the parts are even. -/
theorem isEven_of_mem_partsClasses (hj : ∀ k, Even (j k)) {P : C}
    {x : ∀ n, Abelian.Ext P bN.pt n} (hx : x ∈ partsClasses bN j P) : IsEven x := fun n hn => by
  have h : ∀ k, (x n).comp (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0 := fun k =>
    hx n k fun e => Nat.not_even_iff_odd.2 hn (Int.even_coe_nat _ |>.1 (e ▸ hj k))
  rw [← Abelian.Ext.comp_mk₀_id (x n), ← IsBilimit.total hbN,
    show Abelian.Ext.mk₀ (∑ k, bN.π k ≫ bN.ι k) =
      ∑ k, (Abelian.Ext.mk₀ (bN.π k)).comp (Abelian.Ext.mk₀ (bN.ι k)) (add_zero 0) by
        simp only [Abelian.Ext.mk₀_comp_mk₀]
        exact map_sum Abelian.Ext.addEquiv₀.symm _ Finset.univ,
    comp_finset_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [← Abelian.Ext.comp_assoc_of_third_deg_zero, h, Abelian.Ext.zero_comp]

omit [Fintype κ] in
/-- Preceding by a map keeps the degrees of the parts. -/
theorem gradedPre_mem_partsClasses {P P' : C} (c : P' ⟶ P) {x : ∀ n, Abelian.Ext P bN.pt n}
    (hx : x ∈ partsClasses bN j P) : gradedPre c x ∈ partsClasses bN j P' := fun n k h => by
  simp only [gradedPre, Abelian.Ext.comp_assoc_of_third_deg_zero, hx n k h,
    Abelian.Ext.comp_zero]

omit [Fintype κ] in
/-- Preceding by an isomorphism is a bijection of the families with the degrees of the parts. -/
theorem bijOn_gradedPre_iso {P P' : C} (c : P' ⟶ P) [IsIso c] :
    Set.BijOn (gradedPre (D := bN.pt) c) (partsClasses bN j P) (partsClasses bN j P') := by
  refine ⟨fun x hx => gradedPre_mem_partsClasses j c hx, fun x _ y _ h => ?_, fun x hx => ?_⟩
  · simpa [gradedPre_gradedPre, gradedPre_id] using congrArg (gradedPre (inv c)) h
  · exact ⟨gradedPre (inv c) x, gradedPre_mem_partsClasses j _ hx, by
      rw [gradedPre_gradedPre, IsIso.hom_inv_id, gradedPre_id]⟩

end Parts

namespace PullbackSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)]
  {Φ : PullbackSystem M}

namespace Classes

variable {W Y P : V} (f : Y ⟶ W) {ι κ : Type} [Fintype ι] [Fintype κ] {Vi : ι → M Y}
  {bV : Bicone Vi} (d : ι → ℤ) {N : κ → M P} {bN : Bicone N} (j : κ → ℤ)

/-- The maps of graded classes along `f` with the degrees of the parts of the target. -/
def partsHoms (bV : Bicone Vi) (d : ι → ℤ) (Z : M W) :
    Set ((⟨W, Z⟩ : Φ.Classes) ⟶ ⟨Y, bV.pt⟩) :=
  {p | ∃ x, ∃ hx : IsEven x, x ∈ partsClasses bV d ((Φ.pull f).obj Z) ∧ p = classHom f x hx}

variable [∀ P, HasDerivedCategory.{t} (M P)] [DecidableEq ι]
  (h : (⟨Y, bV.pt⟩ : Φ.Classes) ⟶ ⟨P, bN.pt⟩) (over : κ → ι)
  {R₁ : DerivedCategory (M Y) ⥤ DerivedCategory (M W)}
  (adj₁ : (Φ.pull f).mapDerivedCategory ⊣ R₁) [R₁.CommShift ℤ] [R₁.IsTriangulated]
  {R : DerivedCategory (M P) ⥤ DerivedCategory (M Y)}
  (adj : (Φ.pull (Hom.base h)).mapDerivedCategory ⊣ R) [R.CommShift ℤ] [adj.CommShift ℤ]

include adj₁ in
/-- **Following a map universal on the parts is a bijection on maps with the degrees.** -/
theorem bijOn_comp_partsHoms (hbV : bV.IsBilimit) (hbN : bN.IsBilimit)
    (hd : ∀ i, Even (d i))
    (hz : Hom.cls h ∈ partsClasses bN j ((Φ.pull (Hom.base h)).obj bV.pt))
    (hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ ((Φ.pull (Hom.base h)).map (bV.ι i))).comp (Hom.cls h n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0)
    (hge : ∀ i, (R.obj (partTarget j over N i)).IsGE 0)
    (bd : ℤ) (hle : ∀ i, (R.obj (partTarget j over N i)).IsLE bd)
    (hX : ∀ i q, 1 ≤ q → (R₁.obj ((singleFunctor (M Y) 0).obj ((homologyFunctor (M Y) q).obj
      (R.obj (partTarget j over N i))))).IsGE (d i))
    (hiso : ∀ i, IsIso ((homologyFunctor (M Y) 0).map (adj.homEquiv _ _
      (((Φ.pull (Hom.base h)).mapDerivedCategorySingleFunctor 0).hom.app (Vi i) ≫ biproduct.lift
        (fun k : {k // over k = i} => familyPart bN j
          (gradedPre ((Φ.pull (Hom.base h)).map (bV.ι i)) (Hom.cls h)) k.1)))))
    (Z : M W) [IsIso ((Φ.compMap (Hom.base h) f _ rfl).app Z)] :
    Set.BijOn (fun p : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨Y, bV.pt⟩ => p ≫ h) (partsHoms f bV d Z)
      (partsHoms (Hom.base h ≫ f) bN (fun k => j k + d (over k)) Z) := by
  have hb := (bijOn_gradedPre_iso (bN := bN) (fun k => j k + d (over k))
    ((Φ.compMap (Hom.base h) f _ rfl).app Z)).comp
    (bijOn_gradedComp_partsClasses (Φ.pull f) adj₁ (Φ.pull (Hom.base h)) adj hbV d hbN j over
      (Hom.cls h) hz hoff hge bd hle hX hiso Z)
  have key : ∀ x (hx : IsEven x),
      (classHom f x hx : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨Y, bV.pt⟩) ≫ h =
        classHom (Hom.base h ≫ f) (gradedPre ((Φ.compMap (Hom.base h) f _ rfl).app Z)
          (gradedComp (gradedMap (Φ.pull (Hom.base h)) x) (Hom.cls h)))
          (((hx.gradedMap _).gradedComp (Hom.even h)).gradedPre _) := fun x hx =>
    Hom.ext' rfl (by
      change gradedComp (gradedPre _ (gradedMap _ x)) (Hom.cls h) = gradedPre (eqToHom _) _
      erw [gradedPre_gradedComp]
      exact (gradedPre_id _).symm)
  refine ⟨?_, ?_, ?_⟩
  · rintro p ⟨x, hx, hxm, rfl⟩
    exact ⟨_, _, hb.mapsTo hxm, key x hx⟩
  · rintro p ⟨x, hx, hxm, rfl⟩ q ⟨y, hy, hym, rfl⟩ hpq
    simp only [key] at hpq
    obtain rfl := hb.injOn hxm hym (eq_of_heq (Hom.mk.inj hpq).2)
    rfl
  · rintro p ⟨x, hx, hxm, rfl⟩
    obtain ⟨y, hym, hy⟩ := hb.surjOn hxm
    have hye := isEven_of_mem_partsClasses hbV d hd hym
    exact ⟨classHom f y hye, ⟨y, hye, hym, rfl⟩, (key y hye).trans (by subst hy; rfl)⟩

end Classes

end PullbackSystem

end LanglandsSatake

end
