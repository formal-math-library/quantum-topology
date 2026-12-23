import Canon.Lemmas.LanglandsSatake.Convolution.PartsFamilies

/-!
# From a universal family to its parts

Let a family of classes `z : F V ⟶ N` with degrees on the parts of `N` have no component between
parts over different parts of `V`. Then the parts over one part `V i` make a summand of the target
`⨁ (N k)[j k]` compatible with that of `V`: so bounds pass to it, and if the adjunct of the whole
family is invertible on cohomology in degree zero, so is that of the restriction to `V i`.

## Main definitions

* `LanglandsSatake.partTargetRetract`

## Main results

* `LanglandsSatake.isGE_obj_partTarget`, `LanglandsSatake.isLE_obj_partTarget`
* `LanglandsSatake.isIso_homology_partTarget`
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

universe e'' w' w'' v' v'' u' u''

namespace LanglandsSatake

section Target

variable {C : Type u''} [Category.{v''} C] [Abelian C] [HasDerivedCategory.{w''} C]
  {ι κ : Type} [Fintype κ] [DecidableEq ι] (N : κ → C) (j : κ → ℤ) (over : κ → ι) (i : ι)

/-- The sum of the parts over one index is a summand of the sum of all parts. -/
def partTargetRetract :
    Retract (partTarget j over N i) (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧) where
  i := biproduct.desc fun k => biproduct.ι (fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧) k.1
  r := biproduct.lift fun k => biproduct.π (fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧) k.1
  retract := by
    classical
    refine biproduct.hom_ext' _ _ fun k => biproduct.hom_ext _ _ fun l => ?_
    by_cases h : k = l
    · subst h; simp
    · have : k.1 ≠ l.1 := fun e => h (Subtype.ext e)
      simp [biproduct.ι_π_ne _ this, biproduct.ι_π_ne _ h]

/-- The idempotent of that summand keeps the parts over the index and kills the others. -/
theorem partTargetRetract_r_i_π (k : κ) :
    (partTargetRetract N j over i).r ≫ (partTargetRetract N j over i).i ≫ biproduct.π _ k =
      if over k = i then biproduct.π (fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧) k else 0 := by
  classical
  refine biproduct.hom_ext' _ _ fun l => ?_
  by_cases h : over l = i
  · have e : biproduct.ι (fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧) l ≫
        (partTargetRetract N j over i).r =
        biproduct.ι (fun k : {k // over k = i} => ((singleFunctor C 0).obj (N k.1))⟦j k.1⟧)
          ⟨l, h⟩ := by
      refine biproduct.hom_ext _ _ fun q => ?_
      by_cases hq : (⟨l, h⟩ : {k // over k = i}) = q
      · subst hq; simp [partTargetRetract]
      · have : l ≠ q.1 := fun e => hq (Subtype.ext e)
        simp [partTargetRetract, biproduct.ι_π_ne _ this, biproduct.ι_π_ne _ hq]
    rw [← Category.assoc, e]
    simp only [partTargetRetract, biproduct.ι_desc_assoc]
    by_cases hlk : l = k
    · subst hlk; simp [h]
    · split <;> simp [biproduct.ι_π_ne _ hlk]
  · have e : biproduct.ι (fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧) l ≫
        (partTargetRetract N j over i).r = 0 := by
      refine biproduct.hom_ext _ _ fun q => ?_
      have : l ≠ q.1 := fun e => h (e ▸ q.2)
      simp [partTargetRetract, biproduct.ι_π_ne _ this]
    rw [← Category.assoc, e, zero_comp]
    by_cases hlk : l = k
    · subst hlk; simp [h]
    · split <;> simp [biproduct.ι_π_ne _ hlk]

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  (R : DerivedCategory C ⥤ DerivedCategory B) (a : ℤ)

omit [DecidableEq ι] in
/-- A lower bound for the whole holds for the summand. -/
theorem isGE_obj_partTarget
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsGE a] :
    (R.obj (partTarget j over N i)).IsGE a :=
  (isGE_iff _ a).2 fun q hq =>
    ((isZero_of_isGE (R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)) a q hq).eq_of_src
      ((((partTargetRetract N j over i).map R).map (homologyFunctor B q)).r) 0) |>
      fun e => (IsZero.iff_id_eq_zero _).2 (by
        rw [← (((partTargetRetract N j over i).map R).map (homologyFunctor B q)).retract, e,
          comp_zero])

omit [DecidableEq ι] in
/-- An upper bound for the whole holds for the summand. -/
theorem isLE_obj_partTarget
    [(R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)).IsLE a] :
    (R.obj (partTarget j over N i)).IsLE a :=
  (isLE_iff _ a).2 fun q hq =>
    ((isZero_of_isLE (R.obj (⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)) a q hq).eq_of_src
      ((((partTargetRetract N j over i).map R).map (homologyFunctor B q)).r) 0) |>
      fun e => (IsZero.iff_id_eq_zero _).2 (by
        rw [← (((partTargetRetract N j over i).map R).map (homologyFunctor B q)).retract, e,
          comp_zero])

end Target

section Family

variable {B : Type u'} [Category.{v'} B] [Abelian B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C] [HasDerivedCategory.{w''} C]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C ⥤ DerivedCategory B} (adj : F.mapDerivedCategory ⊣ R)
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {V : ι → B} {bV : Bicone V}
  (hbV : bV.IsBilimit) {N : κ → C} {bN : Bicone N} (j : κ → ℤ) (over : κ → ι)
  (z : ∀ n, Abelian.Ext (F.obj bV.pt) bN.pt n)

omit [Fintype κ] [HasDerivedCategory.{w'} B] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
include hbV in
/-- A component of a family is its restriction to the part it lies over. -/
theorem familyPart_gradedPre_part
    (hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ (F.map (bV.ι i))).comp (z n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0) (i : ι) (k : κ) :
    familyPart bN j (gradedPre (F.map (bV.π i ≫ bV.ι i)) z) k =
      if over k = i then familyPart bN j z k else 0 := by
  classical
  by_cases hk : 0 ≤ j k
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hk
    have h : ∀ i' : ι, over k ≠ i' →
        ((Abelian.Ext.mk₀ (F.map (bV.π i' ≫ bV.ι i'))).comp (z n) (zero_add n)).comp
          (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0 := fun i' hi => by
      rw [Functor.map_comp, ← Abelian.Ext.mk₀_comp_mk₀_assoc,
        Abelian.Ext.comp_assoc_of_third_deg_zero, hoff i' k hi n, Abelian.Ext.comp_zero]
    simp only [familyPart_eq_of_eq bN j hn, gradedPre]
    split_ifs with hi
    · subst hi
      congr 2
      conv_rhs =>
        rw [← Abelian.Ext.mk₀_id_comp (z n), ← F.map_id, ← IsBilimit.total hbV, Functor.map_sum,
          show Abelian.Ext.mk₀ (∑ i', F.map (bV.π i' ≫ bV.ι i')) =
            ∑ i', Abelian.Ext.mk₀ (F.map (bV.π i' ≫ bV.ι i')) from
              map_sum Abelian.Ext.addEquiv₀.symm _ Finset.univ,
          finset_sum_comp, finset_sum_comp,
          Finset.sum_eq_single (over k) (fun i' _ hi' => h i' (Ne.symm hi')) (by simp)]
    · rw [h i hi, Abelian.Ext.zero_hom, ShiftedHom.zero_comp]
  · simp [familyPart, hk]

include hbV in
/-- **The restriction of a universal family to a part is universal there.** -/
theorem isIso_homology_partTarget
    (hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ (F.map (bV.ι i))).comp (z n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0)
    (hiso : IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app bV.pt ≫
        biproduct.lift (familyPart bN j z))))) (i : ι) :
    IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app (V i) ≫ biproduct.lift
        (fun k : {k // over k = i} => familyPart bN j (gradedPre (F.map (bV.ι i)) z) k.1)))) := by
  classical
  let rV : Retract (V i) bV.pt := { i := bV.ι i, r := bV.π i, retract := by simp }
  have hpre : ∀ {P : B} (g : P ⟶ bV.pt) (k : κ),
      familyPart bN j (gradedPre (F.map g) z) k =
        (singleFunctor C 0).map (F.map g) ≫ familyPart bN j z k := fun g k => by
    unfold familyPart
    split
    · simp only [gradedPre, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom]
      rw [ShiftedHom.mk₀_comp ((0 : ℕ) : ℤ) Nat.cast_zero]
      simp [ShiftedHom.comp]
    · rw [comp_zero]
  have key := isIso_homology_homEquiv_of_retract adj (homologyFunctor B 0)
    ((F.mapDerivedCategorySingleFunctor 0).hom.app bV.pt ≫ biproduct.lift (familyPart bN j z) :
      _ ⟶ ⨁ fun k => ((singleFunctor C 0).obj (N k))⟦j k⟧)
    (rV.map (singleFunctor B 0)) (partTargetRetract N j over i) ?_
  · rw [show (F.mapDerivedCategorySingleFunctor 0).hom.app (V i) ≫ biproduct.lift
        (fun k : {k // over k = i} => familyPart bN j (gradedPre (F.map (bV.ι i)) z) k.1) =
        F.mapDerivedCategory.map (rV.map (singleFunctor B 0)).i ≫
          ((F.mapDerivedCategorySingleFunctor 0).hom.app bV.pt ≫
            biproduct.lift (familyPart bN j z)) ≫ (partTargetRetract N j over i).r from ?_]
    · exact key
    refine biproduct.hom_ext _ _ fun k => ?_
    have hn := (F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc (bV.ι i)
      (familyPart bN j z k.1)
    simp only [Functor.comp_map] at hn
    simp [partTargetRetract, rV, hpre, hn]
  · refine biproduct.hom_ext _ _ fun k => ?_
    have hn := (F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc (bV.π i ≫ bV.ι i)
      (familyPart bN j z k)
    simp only [Functor.comp_map] at hn
    simp only [Category.assoc, partTargetRetract_r_i_π, Retract.map_r, Retract.map_i, rV,
      ← Functor.map_comp (singleFunctor B 0)]
    rw [biproduct.lift_π, hn, ← hpre, familyPart_gradedPre_part F hbV j over z hoff]
    split_ifs <;> simp

end Family

end LanglandsSatake

end
