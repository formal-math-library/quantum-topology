import Canon.Lemmas.LanglandsSatake.Convolution.CompositeOfParts
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp

/-!
# Families of classes into parts with degrees

Let an object `V` be a finite sum of parts `V i` and give each part a degree `d i : ℤ`. A family
of classes with values in `V` has the degrees of the parts when its class of degree `n` has no
component in a part of another degree. Such families are the families of shifted maps into the
parts. If `V` maps to parts `N k` of a further object by a universal family of classes, then the
product with it is a bijection between the families with the degrees of the parts.

## Main definitions

* `LanglandsSatake.partsClasses`, `LanglandsSatake.familyPart`.

## Main results

* `LanglandsSatake.bijOn_familyPart`
* `LanglandsSatake.bijOn_gradedComp_partsClasses`
-/

noncomputable section

open CategoryTheory Limits DerivedCategory

universe e e' e'' w w' w'' v v' v'' u u' u''

namespace LanglandsSatake

section Families

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{e} C] {ι : Type} {V : ι → C}
  (b : Bicone V) (d : ι → ℤ) {P : C}

/-- The families of classes whose class of degree `n` lives on the parts of degree `n`. -/
def partsClasses (P : C) : AddSubgroup (∀ n, Abelian.Ext P b.pt n) where
  carrier := {x | ∀ (n : ℕ) i, d i ≠ n → (x n).comp (Abelian.Ext.mk₀ (b.π i)) (add_zero n) = 0}
  zero_mem' n i _ := Abelian.Ext.zero_comp _ _ _ _ _
  add_mem' hx hy n i h := by
    rw [Pi.add_apply, Abelian.Ext.add_comp, hx n i h, hy n i h, add_zero]
  neg_mem' hx n i h := by rw [Pi.neg_apply, Abelian.Ext.neg_comp, hx n i h, neg_zero]

variable [HasDerivedCategory.{w} C]

/-- The component of a family of classes in a part, as a shifted map of the degree of the part. -/
def familyPart (x : ∀ n, Abelian.Ext P b.pt n) (i : ι) :
    ShiftedHom ((singleFunctor C 0).obj P) ((singleFunctor C 0).obj (V i)) (d i) :=
  if h : 0 ≤ d i then
    ((x (d i).toNat).comp (Abelian.Ext.mk₀ (b.π i)) (add_zero _)).hom.comp
      (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (by omega : (0 : ℤ) + ((d i).toNat : ℤ) = d i)
  else 0

omit [HasExt.{e} C] in
/-- There are no maps of negative degree between objects in degree zero. -/
theorem shiftedHom_eq_zero_of_neg {P Q : C} {m : ℤ} (hm : m < 0)
    (f : ShiftedHom ((singleFunctor C 0).obj P) ((singleFunctor C 0).obj Q) m) : f = 0 := by
  have : (((singleFunctor C 0).obj Q)⟦m⟧).IsGE (-m) :=
    TStructure.t.isGE_shift _ 0 m (-m) (by omega)
  exact TStructure.t.zero f 0 (-m) (by omega)

theorem familyPart_eq_of_eq {x : ∀ n, Abelian.Ext P b.pt n} {i : ι} {n : ℕ} (h : d i = n) :
    familyPart b d x i = ((x n).comp (Abelian.Ext.mk₀ (b.π i)) (add_zero n)).hom.comp
      (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (by omega : (0 : ℤ) + (n : ℤ) = d i) := by
  obtain rfl : n = (d i).toNat := by omega
  rw [familyPart, dif_pos (by omega)]

variable [Fintype ι] {b}

/-- **Families with the degrees of the parts are the families of maps into the shifted parts.** -/
theorem bijOn_familyPart (hb : b.IsBilimit) :
    Set.BijOn (fun x : ∀ n, Abelian.Ext P b.pt n => familyPart b d x) (partsClasses b d P) Set.univ
    := by
  classical
  refine ⟨Set.mapsTo_univ _ _, fun x hx y hy h => funext fun n => ?_, fun w _ => ?_⟩
  · have key : ∀ i, (x n).comp (Abelian.Ext.mk₀ (b.π i)) (add_zero n) =
        (y n).comp (Abelian.Ext.mk₀ (b.π i)) (add_zero n) := fun i => by
      by_cases hi : d i = n
      · have e := congr_fun h i
        simp only [familyPart_eq_of_eq b d hi] at e
        refine Abelian.Ext.ext ?_
        have e' := congrArg (fun t => t.comp (ShiftedHom.mk₀ 0 rfl (𝟙 _))
          (by omega : (0 : ℤ) + d i = n)) e
        rw [ShiftedHom.comp_assoc _ _ _ _ (add_zero (0 : ℤ)) (by omega),
          ShiftedHom.comp_assoc _ _ _ _ (add_zero (0 : ℤ)) (by omega)] at e'
        simpa using e'
      · rw [hx n i hi, hy n i hi]
    have e : ∀ z : Abelian.Ext P b.pt n,
        z = ∑ i, (z.comp (Abelian.Ext.mk₀ (b.π i)) (add_zero n)).comp
          (Abelian.Ext.mk₀ (b.ι i)) (add_zero n) := fun z => by
      simp only [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀]
      rw [← comp_finset_sum]
      conv_lhs => rw [← Abelian.Ext.comp_mk₀_id z, ← IsBilimit.total hb]
      congr 1
      exact map_sum Abelian.Ext.addEquiv₀.symm (fun i => b.π i ≫ b.ι i) Finset.univ
    rw [e (x n), e (y n)]
    simp only [key]
  · let x : ∀ n, Abelian.Ext P b.pt n := fun n => ∑ i, if h : d i = n then
      (Abelian.Ext.homEquiv.symm ((w i).comp (ShiftedHom.mk₀ 0 rfl (𝟙 _))
        (by omega : (0 : ℤ) + d i = n))).comp (Abelian.Ext.mk₀ (b.ι i)) (add_zero n) else 0
    have hx : ∀ n i, (x n).comp (Abelian.Ext.mk₀ (b.π i)) (add_zero n) =
        if h : d i = n then Abelian.Ext.homEquiv.symm
          ((w i).comp (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (by omega : (0 : ℤ) + d i = n)) else 0 := by
      intro n i
      simp only [x, finset_sum_comp]
      rw [Finset.sum_eq_single i (fun i' _ hi => ?_) (by simp)]
      · split
        · simp
        · simp
      · split
        · rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀,
            b.ι_π, dif_neg hi, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]
        · simp
    refine ⟨x, fun n i h => by rw [hx, dif_neg h], funext fun i => ?_⟩
    by_cases hi : 0 ≤ d i
    · have hn : d i = ((d i).toNat : ℤ) := (Int.toNat_of_nonneg hi).symm
      simp only [familyPart_eq_of_eq b d hn, hx, dif_pos hn]
      simp only [Abelian.Ext.hom, Equiv.apply_symm_apply]
      rw [ShiftedHom.comp_assoc _ _ _ _ (add_zero (0 : ℤ)) (by omega)]
      simp
    · simp only [familyPart, dif_neg hi]
      exact (shiftedHom_eq_zero_of_neg (not_le.1 hi) _).symm

end Families

section Composite

/-- Composites of shifted maps whose degrees are renamed by equalities. -/
theorem comp_rename_degree {D E : Type*} [Category D] [Category E] [HasShift D ℤ] [HasShift E ℤ]
    {G : D ⥤ E} [G.CommShift ℤ] {X Y : D} {X' Y' Z : E} {a c s p q r : ℤ}
    (u : X' ⟶ G.obj X) (f : ShiftedHom X Y a) (t : G.obj Y ⟶ Y') (g : ShiftedHom Y' Z c)
    (hp : 0 + a = p) (hq : 0 + c = q) (hs : c + a = s) (hr : q + p = r) (h : 0 + s = r) :
    ShiftedHom.comp (u ≫ (f.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Y)) hp).map G ≫ t⟦p⟧' :
        ShiftedHom X' Y' p) (g.comp (ShiftedHom.mk₀ 0 rfl (𝟙 Z)) hq) hr =
      (ShiftedHom.comp (u ≫ f.map G ≫ t⟦a⟧' : ShiftedHom X' Y' a) g hs).comp
        (ShiftedHom.mk₀ 0 rfl (𝟙 Z)) h := by
  obtain rfl : a = p := by omega
  obtain rfl : c = q := by omega
  obtain rfl : s = r := by omega
  simp only [ShiftedHom.comp_mk₀_id]

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {B : Type u'} [Category.{v'} B] [Abelian B] [HasExt.{e'} B] [HasDerivedCategory.{w'} B]
  {C : Type u''} [Category.{v''} C] [Abelian C] [HasExt.{e''} C] [HasDerivedCategory.{w''} C]
  (F₁ : A ⥤ B) [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  {R₁ : DerivedCategory B ⥤ DerivedCategory A} (adj₁ : F₁.mapDerivedCategory ⊣ R₁)
  [R₁.CommShift ℤ] [R₁.IsTriangulated]
  (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {R : DerivedCategory C ⥤ DerivedCategory B} (adj : F.mapDerivedCategory ⊣ R) [R.CommShift ℤ]
  [adj.CommShift ℤ]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {V : ι → B} {bV : Bicone V}
  (hbV : bV.IsBilimit) (d : ι → ℤ) {N : κ → C} {bN : Bicone N} (hbN : bN.IsBilimit) (j : κ → ℤ)
  (over : κ → ι) (z : ∀ n, Abelian.Ext (F.obj bV.pt) bN.pt n)

/-- The object that the components over the part `i` map to. -/
abbrev partTarget (N : κ → C) (i : ι) : DerivedCategory C :=
  ⨁ fun k : {k // over k = i} => ((singleFunctor C 0).obj (N k.1))⟦j k.1⟧

include adj₁ hbV hbN in
/-- **The product with a universal family between parts is bijective.** Let the family `z` have
the degrees `j` and no component between parts of different indices, and let its restriction to
each part `V i` be universal there, the higher cohomology of `R` of the target being sent by `R₁`
to degrees at least `d i`. Then `y ↦ F y · z` is a bijection from the families with the degrees
`d` to those with the degrees `j k + d (over k)`. -/
theorem bijOn_gradedComp_partsClasses
    (hz : z ∈ partsClasses bN j (F.obj bV.pt))
    (hoff : ∀ i k, over k ≠ i → ∀ n,
      ((Abelian.Ext.mk₀ (F.map (bV.ι i))).comp (z n) (zero_add n)).comp
        (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0)
    (hge : ∀ i, (R.obj (partTarget j over N i)).IsGE 0)
    (bd : ℤ) (hle : ∀ i, (R.obj (partTarget j over N i)).IsLE bd)
    (hX : ∀ i q, 1 ≤ q → (R₁.obj ((singleFunctor B 0).obj ((homologyFunctor B q).obj
      (R.obj (partTarget j over N i))))).IsGE (d i))
    (hiso : ∀ i, IsIso ((homologyFunctor B 0).map (adj.homEquiv _ _
      ((F.mapDerivedCategorySingleFunctor 0).hom.app (V i) ≫ biproduct.lift
        (fun k : {k // over k = i} => familyPart bN j (gradedPre (F.map (bV.ι i)) z) k.1)))))
    (W : A) :
    Set.BijOn (fun y : ∀ n, Abelian.Ext (F₁.obj W) bV.pt n => gradedComp (gradedMap F y) z)
      (partsClasses bV d (F₁.obj W))
      (partsClasses bN (fun k => j k + d (over k)) (F.obj (F₁.obj W))) := by
  let deg : κ → ℤ := fun k => j k + d (over k)
  let G : (∀ i, ShiftedHom ((singleFunctor B 0).obj (F₁.obj W)) ((singleFunctor B 0).obj (V i))
      (d i)) → ∀ k, ShiftedHom ((singleFunctor C 0).obj (F.obj (F₁.obj W)))
      ((singleFunctor C 0).obj (N k)) (deg k) := fun y k =>
    ShiftedHom.comp (((F.mapDerivedCategorySingleFunctor 0).inv.app (F₁.obj W) ≫
        (y (over k)).map F.mapDerivedCategory ≫
          ((F.mapDerivedCategorySingleFunctor 0).hom.app (V (over k)))⟦d (over k)⟧' :
          ShiftedHom _ _ (d (over k))))
      (familyPart bN j (gradedPre (F.map (bV.ι (over k))) z) k) rfl
  have hG : Function.Bijective G := by
    have hi := fun i =>
      @bijective_shiftedHom_comp_parts _ _ _ _ _ _ _ _ _ _ _ _ F₁ _ _ _ _ adj₁ _ _ F _ _ _ _ adj
        _ _ {k // over k = i} _ (V i) (d i) (fun k => N k.1) (fun k => j k.1) _
        (fun k => familyPart bN j (gradedPre (F.map (bV.ι i)) z) k.1) (hge i) bd (hle i) (hX i)
        (hiso i) W
    refine ⟨fun y y' h => funext fun i => (hi i).1 (funext fun k => ?_), fun x => ?_⟩
    · obtain ⟨k, rfl⟩ := k
      exact congr_fun h k
    · choose y hy using fun i => (hi i).2 fun k => (x k.1).comp
        (ShiftedHom.mk₀ 0 rfl (𝟙 _)) (by rw [zero_add]; exact congrArg (fun t => j k.1 + d t) k.2)
      exact ⟨y, funext fun k => (congr_fun (hy (over k)) ⟨k, rfl⟩).trans
        (ShiftedHom.comp_mk₀_id _ _ _)⟩
  have hterm : ∀ (y : ∀ n, Abelian.Ext (F₁.obj W) bV.pt n) k a c,
      ((gradedMap F y a).comp (z c) (rfl : a + c = a + c)).comp
          (Abelian.Ext.mk₀ (bN.π k)) (add_zero _) =
        (((y a).comp (Abelian.Ext.mk₀ (bV.π (over k))) (add_zero a)).mapExactFunctor F).comp
          (((Abelian.Ext.mk₀ (F.map (bV.ι (over k)))).comp (z c) (zero_add c)).comp
            (Abelian.Ext.mk₀ (bN.π k)) (add_zero c)) rfl := fun y k a c => by
    have hF : Abelian.Ext.mk₀ (𝟙 (F.obj bV.pt)) =
        ∑ i, Abelian.Ext.mk₀ (F.map (bV.π i) ≫ F.map (bV.ι i)) := by
      rw [← F.map_id, ← IsBilimit.total hbV, Functor.map_sum]
      simp only [Functor.map_comp]
      exact map_sum Abelian.Ext.addEquiv₀.symm _ Finset.univ
    rw [Abelian.Ext.comp_assoc_of_third_deg_zero, gradedMap,
      ← Abelian.Ext.mk₀_id_comp ((z c).comp _ _), hF, finset_sum_comp, comp_finset_sum,
      Finset.sum_eq_single (over k) (fun i _ hi => ?_) (by simp)]
    · simp [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
        ← Abelian.Ext.mk₀_comp_mk₀_assoc]
    · have h0 := hoff i k (Ne.symm hi) c
      rw [Abelian.Ext.comp_assoc_of_third_deg_zero] at h0
      rw [← Abelian.Ext.mk₀_comp_mk₀_assoc, h0, Abelian.Ext.comp_zero, Abelian.Ext.comp_zero]
  have hsum : ∀ (y : ∀ n, Abelian.Ext (F₁.obj W) bV.pt n) k (a c : ℕ), j k = c →
      (gradedComp (gradedMap F y) z (a + c)).comp (Abelian.Ext.mk₀ (bN.π k)) (add_zero _) =
        (((y a).comp (Abelian.Ext.mk₀ (bV.π (over k))) (add_zero a)).mapExactFunctor F).comp
          (((Abelian.Ext.mk₀ (F.map (bV.ι (over k)))).comp (z c) (zero_add c)).comp
            (Abelian.Ext.mk₀ (bN.π k)) (add_zero c)) rfl := fun y k a c hc => by
    rw [gradedComp_eq, finset_sum_comp, Finset.sum_eq_single (a, c) (fun p hp hne => ?_)
      (fun h => absurd (Finset.mem_antidiagonal.2 rfl) h), compIn, dif_pos rfl]
    · exact hterm y k a c
    · have hp' := Finset.mem_antidiagonal.1 hp
      rw [compIn, dif_pos hp', Abelian.Ext.comp_assoc_of_third_deg_zero,
        hz p.2 k (fun h => hne (Prod.ext (by omega) (by omega))), Abelian.Ext.comp_zero]
  have hzero : ∀ (y : ∀ n, Abelian.Ext (F₁.obj W) bV.pt n) k n,
      (∀ c : ℕ, j k = c → ¬ c ≤ n) →
      (gradedComp (gradedMap F y) z n).comp (Abelian.Ext.mk₀ (bN.π k)) (add_zero n) = 0 :=
    fun y k n h => by
    rw [gradedComp_eq, finset_sum_comp]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp' := Finset.mem_antidiagonal.1 hp
    rw [compIn, dif_pos hp', Abelian.Ext.comp_assoc_of_third_deg_zero,
      hz p.2 k (fun hk => h p.2 hk (by omega)), Abelian.Ext.comp_zero]
  have hmaps : ∀ y ∈ partsClasses bV d (F₁.obj W),
      gradedComp (gradedMap F y) z ∈ partsClasses bN deg (F.obj (F₁.obj W)) := by
    intro y hy n k hn
    by_cases hc : ∃ c : ℕ, j k = c ∧ c ≤ n
    · obtain ⟨c, hc, hcn⟩ := hc
      obtain ⟨a, rfl⟩ : ∃ a, n = a + c := ⟨n - c, by omega⟩
      rw [hsum y k a c hc, hy a (over k) (fun h => hn (by simp only [deg]; omega)),
        Abelian.Ext.mapExactFunctor_zero, Abelian.Ext.zero_comp]
    · exact hzero y k n fun c hc' hcn => hc ⟨c, hc', hcn⟩
  have hkey : ∀ y : ∀ n, Abelian.Ext (F₁.obj W) bV.pt n,
      familyPart bN deg (gradedComp (gradedMap F y) z) = G (familyPart bV d y) := fun y => by
    funext k
    by_cases hj : 0 ≤ j k
    · by_cases hd : 0 ≤ d (over k)
      · obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hj
        obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hd
        rw [familyPart_eq_of_eq bN deg (n := a + c) (by simp only [deg]; omega), hsum y k a c hc]
        simp only [G, familyPart_eq_of_eq bV d ha, familyPart_eq_of_eq bN j hc]
        simp only [Abelian.Ext.comp_hom, Abelian.Ext.mapExactFunctor_hom, gradedPre]
        exact (comp_rename_degree (G := F.mapDerivedCategory) _ _ _ _ _ _ _ _ _).symm
      · have h0 : familyPart bV d y (over k) = 0 := shiftedHom_eq_zero_of_neg (not_le.1 hd) _
        simp only [G, h0, ShiftedHom.map_zero, zero_comp, comp_zero, ShiftedHom.zero_comp]
        unfold familyPart
        split
        · next h =>
          rw [hzero y k (deg k).toNat fun c hc hcn => by
              have : deg k = j k + d (over k) := rfl; omega, Abelian.Ext.zero_hom,
            ShiftedHom.zero_comp]
        · rfl
    · have h0 : familyPart bN j (gradedPre (F.map (bV.ι (over k))) z) k = 0 := by
        rw [familyPart, dif_neg hj]
      simp only [G, h0, ShiftedHom.comp_zero]
      unfold familyPart
      split
      · next h =>
        rw [hzero y k (deg k).toNat fun c hc => by omega, Abelian.Ext.zero_hom,
          ShiftedHom.zero_comp]
      · rfl
  refine ⟨hmaps, fun y hy y' hy' h => ?_, fun x hx => ?_⟩
  · refine (bijOn_familyPart d hbV).injOn hy hy' (hG.1 ?_)
    rw [← hkey, ← hkey]
    exact congrArg _ h
  · obtain ⟨w, hw⟩ := hG.2 (familyPart bN deg x)
    obtain ⟨y, hy, rfl⟩ := (bijOn_familyPart d hbV).surjOn (Set.mem_univ w)
    exact ⟨y, hy, (bijOn_familyPart deg hbN).injOn (hmaps y hy) hx ((hkey y).trans hw)⟩

end Composite

end LanglandsSatake

end
