/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Fibre.ClassAction
import Canon.Lemmas.LanglandsSatake.Fibre.PairingLinear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Families of classes from a map of shifted sums

Families of classes out of `A`, in all degrees, are families of maps `A[-a] ⟶ M[e]` in the derived
category over all `e`. So when `A₀` and `B₀` are finite sums of objects `A i` and `B q` and
composing with a map `⨁ B q[-b q] ⟶ F(⨁ A i[-a i])` is bijective, one family of classes of
`B₀` in `F A₀` composes bijectively from families out of `A₀` to families out of `B₀`, whatever the
differences of the degrees.

## Main definitions

* `LanglandsSatake.shiftedFamilyHom`: families of classes as families of maps of shifted objects.

## Main results

* `LanglandsSatake.exists_gradedComp_bijective`
-/

noncomputable section

universe w w' t t' v v' u u'

open CategoryTheory Limits Abelian DerivedCategory

namespace LanglandsSatake

section Family

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] [HasDerivedCategory.{t} C]
  {A : C} (a : ℕ) {M : C}

omit [HasExt.{w} C] in
/-- Below degree zero there are no maps between shifted objects. -/
theorem subsingleton_hom_shift_single (X Y : C) {e : ℤ} (h : e + a < 0) :
    Subsingleton (((singleFunctor C 0).obj X)⟦-(a : ℤ)⟧ ⟶ ((singleFunctor C 0).obj Y)⟦e⟧) := by
  have := (TStructure.t (C := C)).isLE_shift ((singleFunctor C 0).obj X) 0 (-(a : ℤ)) a (by omega)
  have := (TStructure.t (C := C)).isGE_shift ((singleFunctor C 0).obj Y) 0 e (-e) (by omega)
  exact subsingleton_of_forall_eq 0 fun f =>
    TStructure.t.zero_of_isLE_of_isGE f a (-e) (by omega) ‹_› ‹_›

/-- A class as a map of shifted objects. -/
def shiftedClass {l : ℕ} {e : ℤ} (h : (l : ℤ) + -(a : ℤ) = e) :
    Ext A M l →+ (((singleFunctor C 0).obj A)⟦-(a : ℤ)⟧ ⟶ ((singleFunctor C 0).obj M)⟦e⟧) where
  toFun x := ShiftedHom.comp
    (𝟙 _ : ShiftedHom (((singleFunctor C 0).obj A)⟦-(a : ℤ)⟧) _ (-(a : ℤ))) x.hom h
  map_zero' := by simp [ShiftedHom.comp_zero]
  map_add' x y := by simp [ShiftedHom.comp_add]

/-- A class is determined by its map of shifted objects, and every map is one. -/
theorem bijective_shiftedClass {l : ℕ} {e : ℤ} (h : (l : ℤ) + -(a : ℤ) = e) :
    Function.Bijective (shiftedClass (A := A) (M := M) a h) := by
  refine (congrArg Function.Bijective (funext fun x => ?_)).mpr
    (((Functor.FullyFaithful.ofFullyFaithful
      (shiftFunctor (DerivedCategory C) (-(a : ℤ)))).homEquiv.trans
      ((Iso.refl _).homCongr ((shiftFunctorAdd' (DerivedCategory C) (l : ℤ) (-(a : ℤ)) e h).symm.app
        ((singleFunctor C 0).obj M)))).bijective.comp Ext.homEquiv.bijective)
  simp [shiftedClass, ShiftedHom.comp]

/-- A family of classes as a family of maps of shifted objects. -/
def shiftedFamilyHom :
    (∀ l, Ext A M l) →+
      ∀ e : ℤ, ((singleFunctor C 0).obj A)⟦-(a : ℤ)⟧ ⟶ ((singleFunctor C 0).obj M)⟦e⟧ where
  toFun y e := if h : 0 ≤ e + a then
    shiftedClass a (show ((e + a).toNat : ℤ) + -(a : ℤ) = e by omega) (y (e + a).toNat) else 0
  map_zero' := funext fun e => by split <;> simp
  map_add' y y' := funext fun e => by
    simp only [Pi.add_apply]
    split <;> simp

/-- The map of a family in a degree where it has a class. -/
theorem shiftedFamilyHom_apply (y : ∀ l, Ext A M l) {l : ℕ} {e : ℤ}
    (h : (l : ℤ) + -(a : ℤ) = e) :
    shiftedFamilyHom a y e = shiftedClass a h (y l) := by
  obtain rfl : (e + a).toNat = l := by omega
  exact dif_pos (by omega)

/-- **Families of classes are families of maps of shifted objects.** -/
theorem bijective_shiftedFamilyHom :
    Function.Bijective (shiftedFamilyHom (A := A) (M := M) a) := by
  refine ⟨fun y y' h => funext fun l => ?_, fun f => ?_⟩
  · have he : (l : ℤ) + -(a : ℤ) = (l : ℤ) - a := by omega
    refine (bijective_shiftedClass a he).1 ?_
    rw [← shiftedFamilyHom_apply a y he, ← shiftedFamilyHom_apply a y' he, h]
  · choose y hy using fun l : ℕ =>
      (bijective_shiftedClass (A := A) (M := M) a
        (show (l : ℤ) + -(a : ℤ) = (l : ℤ) - a by omega)).2 (f _)
    refine ⟨y, funext fun e => ?_⟩
    by_cases h : 0 ≤ e + a
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, e = (l : ℤ) - a := ⟨(e + a).toNat, by omega⟩
      rw [shiftedFamilyHom_apply a y (l := l) (by omega)]
      exact hy l
    · exact (subsingleton_hom_shift_single a A M (by omega)).elim _ _

end Family

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u'} [Category.{v'} D] [Abelian D]
  [HasExt.{w} C] [HasExt.{w'} D] [HasDerivedCategory.{t} C] [HasDerivedCategory.{t'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The comparison of shifted images. -/
def shiftedImageIso (M : C) (e : ℤ) :
    F.mapDerivedCategory.obj (((singleFunctor C 0).obj M)⟦e⟧) ≅
      ((singleFunctor D 0).obj (F.obj M))⟦e⟧ :=
  (F.mapDerivedCategory.commShiftIso e).app _ ≪≫
    (shiftFunctor _ e).mapIso ((F.mapDerivedCategorySingleFunctor 0).app M)

/-- **A map of shifted objects is composition with a family of classes.** -/
theorem exists_shiftedFamilyHom_gradedComp {A : C} {B : D} (a b : ℕ)
    (γ : ((singleFunctor D 0).obj B)⟦-(b : ℤ)⟧ ⟶
      F.mapDerivedCategory.obj (((singleFunctor C 0).obj A)⟦-(a : ℤ)⟧)) :
    ∃ g : ∀ c, Ext B (F.obj A) c, (∀ c, b ≠ a + c → g c = 0) ∧
      ∀ (M : C) (y : ∀ l, Ext A M l) (e : ℤ),
      shiftedFamilyHom b (gradedComp g (gradedMap F y)) e =
        γ ≫ F.mapDerivedCategory.map (shiftedFamilyHom a y e) ≫ (shiftedImageIso F M e).hom := by
  by_cases hab : a ≤ b
  · obtain ⟨c, hbc⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
    let G := F.mapDerivedCategory
    let SA := (singleFunctor C 0).obj A
    let sA := (F.mapDerivedCategorySingleFunctor 0).app A
    let ιa : ShiftedHom (SA⟦-(a : ℤ)⟧) SA (-(a : ℤ)) := 𝟙 _
    let w : ShiftedHom (((singleFunctor D 0).obj B)⟦-(b : ℤ)⟧) (G.obj SA) (-(a : ℤ)) :=
      γ ≫ ShiftedHom.map ιa G
    have hc : (c : ℤ) + -(b : ℤ) = -(a : ℤ) := by omega
    obtain ⟨v, hv⟩ := (shiftFunctor (DerivedCategory D) (-(b : ℤ))).map_surjective
      (w ≫ (shiftFunctorAdd' (DerivedCategory D) (c : ℤ) _ _ hc).hom.app _)
    let g₀ : Ext B (F.obj A) c := Ext.homEquiv.symm (v ≫ sA.hom⟦(c : ℤ)⟧' )
    refine ⟨gradedSingle g₀, fun n hn => ?_, fun M y e => ?_⟩
    · rw [gradedSingle, dif_neg (fun h => hn (by omega))]
    by_cases he : 0 ≤ e + a
    · obtain ⟨l, hl⟩ : ∃ l : ℕ, e + a = l := ⟨(e + a).toNat, by omega⟩
      rw [shiftedFamilyHom_apply _ _ (l := c + l) (by omega),
        shiftedFamilyHom_apply a y (l := l) (by omega), gradedSingle_gradedComp]
      let sM := (F.mapDerivedCategorySingleFunctor 0).app M
      have key : (g₀.comp (gradedMap F y l) rfl).hom =
          ShiftedHom.comp v (ShiftedHom.map (y l).hom G ≫ sM.hom⟦(l : ℤ)⟧' )
            (show (l : ℤ) + c = ((c + l : ℕ) : ℤ) by omega) := by
        rw [Ext.comp_hom, gradedMap, Ext.mapExactFunctor_hom]
        change (Ext.homEquiv (Ext.homEquiv.symm _)).comp _ _ = _
        rw [Equiv.apply_symm_apply]
        have h0 : (sA.hom)⟦(c : ℤ)⟧' ≫
            ((F.mapDerivedCategorySingleFunctor 0).inv.app A)⟦(c : ℤ)⟧' = 𝟙 _ :=
          ((shiftFunctor _ (c : ℤ)).mapIso sA).hom_inv_id
        simp only [ShiftedHom.comp, Functor.map_comp, Category.assoc, reassoc_of% h0]
        rfl
      let ιb : ShiftedHom (((singleFunctor D 0).obj B)⟦-(b : ℤ)⟧) _
          (-(b : ℤ)) := 𝟙 _
      have hw : ShiftedHom.comp ιb v hc = w := by
        simp [ShiftedHom.comp, ιb, hv]
      change ShiftedHom.comp ιb _ _ =
        γ ≫ G.map (ShiftedHom.comp ιa (y l).hom (by omega)) ≫ (shiftedImageIso F M e).hom
      rw [key, ← ShiftedHom.comp_assoc ιb v _ hc _ (by omega), hw]
      have hm := congrArg (γ ≫ · ≫ sM.hom⟦e⟧' )
        (ShiftedHom.map_comp ιa (y l).hom (show (l : ℤ) + -(a : ℤ) = e by omega) G)
      refine Eq.trans ?_ (Eq.trans hm.symm ?_)
      · simp [ShiftedHom.comp, w]
        congr 3
        exact (shiftFunctorAdd' (DerivedCategory D) (l : ℤ) _ e _).inv.naturality sM.hom
      · simp [ShiftedHom.map, shiftedImageIso, G, sM]
    · have := subsingleton_hom_shift_single a A M (e := e) (by omega)
      rw [Subsingleton.elim (shiftedFamilyHom a y e) 0, Functor.map_zero, zero_comp, comp_zero]
      by_cases hb : 0 ≤ e + b
      · rw [shiftedFamilyHom_apply _ _ (l := (e + b).toNat) (by omega),
          gradedSingle_gradedComp_eq_zero _ _ (by omega), map_zero]
      · exact (subsingleton_hom_shift_single _ B (F.obj M) (by omega)).elim _ _
  · have := subsingleton_hom_shift_single b B (F.obj A) (e := -(a : ℤ)) (by omega)
    have hγ : γ = 0 := (cancel_mono (shiftedImageIso F A (-(a : ℤ))).hom).1
      (Subsingleton.elim _ _)
    refine ⟨0, fun _ _ => rfl, fun M y e => ?_⟩
    have h : gradedComp (0 : ∀ c, Ext B (F.obj A) c) (gradedMap F y) = 0 :=
      funext fun n => Finset.sum_eq_zero fun p _ => Ext.zero_comp _ _ _ _ _
    rw [hγ, zero_comp, h, map_zero]
    rfl

variable {ι κ : Type} [Fintype ι] [Fintype κ] {A₀ : C} {B₀ : D} {A : ι → C} {B : κ → D}
  (a : ι → ℕ) (b : κ → ℕ) (iA : ∀ i, A i ⟶ A₀) (rA : ∀ i, A₀ ⟶ A i)
  (hiA : ∀ i, iA i ≫ rA i = 𝟙 _) (hA₀ : ∀ i j, i ≠ j → iA i ≫ rA j = 0)
  (hA : ∑ i, rA i ≫ iA i = 𝟙 A₀)
  (iB : ∀ q, B q ⟶ B₀) (rB : ∀ q, B₀ ⟶ B q)
  (hiB : ∀ q, iB q ≫ rB q = 𝟙 _) (hB₀ : ∀ q r, q ≠ r → iB q ≫ rB r = 0)
  (hB : ∑ q, rB q ≫ iB q = 𝟙 B₀)
  [HasBiproduct fun i => ((singleFunctor C 0).obj (A i))⟦-(a i : ℤ)⟧]
  [HasBiproduct fun q => ((singleFunctor D 0).obj (B q))⟦-(b q : ℤ)⟧]
  (G : (⨁ fun q => ((singleFunctor D 0).obj (B q))⟦-(b q : ℤ)⟧) ⟶
    F.mapDerivedCategory.obj (⨁ fun i => ((singleFunctor C 0).obj (A i))⟦-(a i : ℤ)⟧))
  (hG : ∀ (M : C) (e : ℤ), Function.Bijective
    fun f : (⨁ fun i => ((singleFunctor C 0).obj (A i))⟦-(a i : ℤ)⟧) ⟶
        ((singleFunctor C 0).obj M)⟦e⟧ => G ≫ F.mapDerivedCategory.map f)

omit [HasDerivedCategory.{t} C] in
include hA₀ hiA hA in
/-- Families out of a finite sum are families out of its parts. -/
theorem bijective_gradedPre_parts (M : C) :
    Function.Bijective fun (x : ∀ l, Ext A₀ M l) i => gradedPre (iA i) x := by
  classical
  refine ⟨fun x x' h => funext fun l => ?_, fun y => ?_⟩
  · have e : ∀ z : Ext A₀ M l, ∑ i, (Ext.mk₀ (rA i)).comp
        ((Ext.mk₀ (iA i)).comp z (zero_add l)) (zero_add l) = z := fun z => by
      simp only [Ext.mk₀_comp_mk₀_assoc]
      rw [← finset_sum_comp, ← Ext.mk₀_sum, hA, Ext.mk₀_id_comp]
    rw [← e (x l), ← e (x' l)]
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun z => (Ext.mk₀ (rA i)).comp z (zero_add l)) (congrFun (congrFun h i) l)
  · refine ⟨fun l => ∑ i, (Ext.mk₀ (rA i)).comp (y i l) (zero_add l),
      funext fun i => funext fun l => ?_⟩
    simp only [gradedPre, comp_finset_sum, Ext.mk₀_comp_mk₀_assoc]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hA₀ i j hj.symm]; simp) (by simp), hiA]
    simp

omit [HasBiproduct fun i => ((singleFunctor C 0).obj (A i))⟦-(a i : ℤ)⟧] in
include hA₀ hiA hA in
/-- Families out of a sum are families of maps out of the shifted parts. -/
theorem bijective_shiftedFamilyHom_parts (M : C) :
    Function.Bijective fun (x : ∀ l, Ext A₀ M l) i =>
      ⇑(shiftedFamilyHom (a i)) (gradedPre (iA i) x) :=
  (Function.Bijective.piMap fun i => bijective_shiftedFamilyHom (a i)).comp
    (bijective_gradedPre_parts iA rA hiA hA₀ hA M)

include hiA hA₀ hA hiB hB₀ hB hG in
/-- **A family of classes composing bijectively.**  Its component at a part of `A₀` in degree
`c` comes from the parts of `B₀` whose shifts exceed that of the part by `c`. -/
theorem exists_gradedComp_bijective :
    ∃ γ : ∀ c, Ext B₀ (F.obj A₀) c,
      (∀ M : C, Function.Bijective fun x : ∀ l, Ext A₀ M l => gradedComp γ (gradedMap F x)) ∧
        ∀ i c, ∃ z : ∀ q, Ext (B q) (F.obj A₀) c, (∀ q, b q ≠ a i + c → z q = 0) ∧
          gradedPost γ (F.map (rA i ≫ iA i)) c =
            ∑ q, (Ext.mk₀ (rB q)).comp (z q) (zero_add c) := by
  classical
  let SA := fun i => ((singleFunctor C 0).obj (A i))⟦-(a i : ℤ)⟧
  let SB := fun q => ((singleFunctor D 0).obj (B q))⟦-(b q : ℤ)⟧
  choose g hg₀ hg using fun q i => exists_shiftedFamilyHom_gradedComp F (a i) (b q)
    (biproduct.ι SB q ≫ G ≫ F.mapDerivedCategory.map (biproduct.π SA i))
  let γ : ∀ c, Ext B₀ (F.obj A₀) c :=
    ∑ q, ∑ i, gradedPre (rB q) (gradedPost (g q i) (F.map (iA i)))
  refine ⟨γ, fun M => ?_, fun i c => ⟨fun q => (g q i c).comp (Ext.mk₀ (F.map (iA i)))
    (add_zero c), fun q hq => by simp [hg₀ q i c hq], ?_⟩⟩
  rotate_left
  · simp only [γ, gradedPost, gradedPre, Finset.sum_apply, finset_sum_comp]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_eq_single i (fun j _ hj => ?_) (by simp)]
    · simp [← Functor.map_comp, reassoc_of% hiA i]
    · simp [← Functor.map_comp, reassoc_of% hA₀ j i hj]
  have hpart : ∀ (x : ∀ l, Ext A₀ M l) q, gradedPre (iB q) (gradedComp γ (gradedMap F x)) =
      ∑ i, gradedComp (g q i) (gradedMap F (gradedPre (iA i) x)) := by
    intro x q
    let L : (∀ c, Ext B₀ (F.obj A₀) c) →+ ∀ l, Ext (B q) (F.obj M) l :=
      AddMonoidHom.mk' (fun z => gradedPre (iB q) (gradedComp z (gradedMap F x)))
        fun z z' => by rw [add_gradedComp, gradedPre_add]
    change L γ = _
    simp only [γ, map_sum]
    rw [Finset.sum_eq_single q ?_ (by simp)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      change gradedPre _ (gradedComp (gradedPre _ _) _) = _
      rw [gradedPre_gradedComp, gradedPre_gradedPre, hiB, gradedPre_id, gradedPost_gradedComp,
        gradedMap_gradedPre]
    · intro r _ hr
      refine Finset.sum_eq_zero fun i _ => ?_
      change gradedPre _ (gradedComp (gradedPre _ _) _) = _
      rw [gradedPre_gradedComp, gradedPre_gradedPre, hB₀ q r hr.symm]
      funext l
      simp [gradedPre]
  have hform : ∀ (x : ∀ l, Ext A₀ M l) q e,
      shiftedFamilyHom (b q) (gradedPre (iB q) (gradedComp γ (gradedMap F x))) e =
        biproduct.ι SB q ≫ (G ≫ F.mapDerivedCategory.map (biproduct.desc fun i =>
          shiftedFamilyHom (a i) (gradedPre (iA i) x) e)) ≫ (shiftedImageIso F M e).hom := by
    intro x q e
    rw [hpart, map_sum, Finset.sum_apply, biproduct.desc_eq]
    simp only [hg, Functor.map_sum, Functor.map_comp, Preadditive.comp_sum, Preadditive.sum_comp,
      Category.assoc]
    rfl
  let T : (∀ i (e : ℤ), SA i ⟶ ((singleFunctor C 0).obj M)⟦e⟧) →
      ∀ q (e : ℤ), SB q ⟶ ((singleFunctor D 0).obj (F.obj M))⟦e⟧ := fun f q e =>
    biproduct.ι SB q ≫ (G ≫ F.mapDerivedCategory.map (biproduct.desc fun i => f i e)) ≫
      (shiftedImageIso F M e).hom
  have hT : Function.Bijective T := by
    refine ⟨fun f f' h => funext fun i => funext fun e => ?_, fun z => ?_⟩
    · have h₁ : G ≫ F.mapDerivedCategory.map (biproduct.desc fun i => f i e) =
          G ≫ F.mapDerivedCategory.map (biproduct.desc fun i => f' i e) :=
        (cancel_mono (shiftedImageIso F M e).hom).1
          (biproduct.hom_ext' _ _ fun q => congrFun (congrFun h q) e)
      simpa using congrArg (biproduct.ι SA i ≫ ·) ((hG M e).1 h₁)
    · choose f hf using fun e => (hG M e).2
        (biproduct.desc (fun q => z q e) ≫ (shiftedImageIso F M e).inv)
      refine ⟨fun i e => biproduct.ι SA i ≫ f e, funext fun q => funext fun e => ?_⟩
      have hd : (biproduct.desc fun i => biproduct.ι SA i ≫ f e) = f e :=
        biproduct.hom_ext' _ _ fun i => biproduct.ι_desc _ _
      simp only at hf
      change biproduct.ι SB q ≫ (G ≫ F.mapDerivedCategory.map _) ≫ _ = _
      rw [hd, hf e]
      simp
  refine (Function.Bijective.of_comp_iff'
    (bijective_shiftedFamilyHom_parts b iB rB hiB hB₀ hB (F.obj M)) _).1 ?_
  exact (congrArg Function.Bijective (funext fun x => funext fun q => funext fun e =>
    hform x q e)).mpr (hT.comp (bijective_shiftedFamilyHom_parts a iA rA hiA hA₀ hA M))

end LanglandsSatake

end
