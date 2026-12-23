import Canon.Lemmas.LanglandsSatake.Convolution.PartClasses
import Canon.Lemmas.LanglandsSatake.Convolution.PartsFamilies

/-!
# The decomposition of a module over open and closed parts

Finitely many disjoint open and closed parts covering the space make every module the sum of its
extensions from them. A family of classes has the degrees given to the parts when in each degree
the projection onto the union of the parts of that degree fixes it; for the parts of constant
relative dimension of a map these are the families of the codimensions.

## Main definitions

* `LanglandsSatake.partBicone`, with `LanglandsSatake.isBilimitPartBicone`.

## Main results

* `LanglandsSatake.mem_partsClasses_partBicone_iff`
* `LanglandsSatake.mem_codimensionClasses_iff_partsClasses`
* `LanglandsSatake.map_partBicone_projection`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

section Abstract

variable {C : Type*} [Category C] [Abelian C] [HasExt.{w} C] {ι : Type} [Fintype ι] {V : ι → C}
  {b : Bicone V}

/-- The families with the degrees of the parts are those fixed in each degree by the projection
onto the parts of that degree. -/
theorem mem_partsClasses_iff_sum (hb : b.IsBilimit) (d : ι → ℤ) {P : C}
    {x : ∀ n, Ext P b.pt n} :
    x ∈ partsClasses b d P ↔ ∀ n : ℕ, (x n).comp (Ext.mk₀
      (∑ i ∈ Finset.univ.filter (fun i => d i = n), b.π i ≫ b.ι i)) (add_zero n) = x n := by
  classical
  have hsum : ∀ (n : ℕ) (s : Finset ι), (x n).comp (Ext.mk₀ (∑ i ∈ s, b.π i ≫ b.ι i)) (add_zero n) =
      ∑ i ∈ s, ((x n).comp (Ext.mk₀ (b.π i)) (add_zero n)).comp (Ext.mk₀ (b.ι i))
        (add_zero n) := fun n s => by
    simp only [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← comp_finset_sum]
    exact congrArg (fun z => (x n).comp z (add_zero n))
      (map_sum Ext.addEquiv₀.symm (fun i => b.π i ≫ b.ι i) s)
  constructor
  · intro hx n
    have htot := hsum n Finset.univ
    rw [IsBilimit.total hb, Ext.comp_mk₀_id] at htot
    refine Eq.trans ?_ htot.symm
    rw [hsum]
    refine Finset.sum_filter_of_ne fun i _ hi => ?_
    by_contra hdi
    exact hi (by rw [hx n i hdi, Ext.zero_comp])
  · intro hx n i hdi
    rw [← hx n, Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, Preadditive.sum_comp]
    rw [Finset.sum_eq_zero fun j hj => by
      rw [Category.assoc, b.ι_π,
        dif_neg fun e : j = i => hdi (e ▸ (Finset.mem_filter.1 hj).2), comp_zero]]
    rw [Ext.mk₀_zero, Ext.comp_zero]

end Abstract

section Bicone

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {ι : Type}
  {W : ι → Opens T} (hW : ∀ i, IsClosed (W i : Set T))
  (hd : Pairwise fun i j => W i ⊓ W j = ⊥)

include hd in
/-- Distinct parts have orthogonal inclusions and projections. -/
theorem extendFromClopenSection_unit_of_ne (M : SheafOfModules.{u} R) {i j : ι} (h : i ≠ j) :
    extendFromClopenSection R (hW i) M ≫ (extendFromOpenUnit (W j) R).app M = 0 := by
  have hi : extendFromClopenSection R (hW i) M ≫ (clopenProjection R (hW i)).app M =
      extendFromClopenSection R (hW i) M := by
    change extendFromClopenSection R (hW i) M ≫ (extendFromOpenUnit (W i) R).app M ≫ _ = _
    rw [← Category.assoc, extendFromClopenSection_unit]
    exact Category.id_comp _
  have h0 : (clopenProjection R (hW i)).app M ≫ (clopenProjection R (hW j)).app M = 0 := by
    rw [← NatTrans.comp_app, clopenProjection_comp,
      clopenProjection_congr (hd h) _ (by rw [Opens.coe_bot]; exact isClosed_empty),
      clopenProjection_bot]
    rfl
  calc extendFromClopenSection R (hW i) M ≫ (extendFromOpenUnit (W j) R).app M
      = (extendFromClopenSection R (hW i) M ≫ (clopenProjection R (hW i)).app M) ≫
          (clopenProjection R (hW j)).app M ≫ (extendFromOpenUnit (W j) R).app M :=
        congrArg₂ (· ≫ ·) hi.symm (clopenProjection_unit (hW j) M).symm
    _ = 0 := by
        rw [Category.assoc, ← Category.assoc ((clopenProjection R (hW i)).app M), h0, zero_comp,
          comp_zero]

/-- A module with its extensions from the parts. -/
def partBicone (M : SheafOfModules.{u} R) :
    Bicone fun i => (extendFromOpen (W i) R).obj M where
  pt := M
  π i := (extendFromOpenUnit (W i) R).app M
  ι i := extendFromClopenSection R (hW i) M
  ι_π i j := by
    split_ifs with h
    · subst h
      exact extendFromClopenSection_unit R (hW i) M
    · exact extendFromClopenSection_unit_of_ne hW hd M h

/-- The projection onto a part followed by its inclusion is the clopen projection. -/
theorem partBicone_π_ι (M : SheafOfModules.{u} R) (i : ι) :
    (partBicone hW hd M).π i ≫ (partBicone hW hd M).ι i = (clopenProjection R (hW i)).app M :=
  rfl

/-- A finite union of closed parts is closed. -/
theorem isClosed_finset_sup_opens (hW : ∀ i, IsClosed (W i : Set T)) (s : Finset ι) :
    IsClosed ((s.sup W : Opens T) : Set T) := by
  rw [Opens.coe_finset_sup, Finset.sup_set_eq_biUnion]
  exact isClosed_biUnion_finset fun j _ => hW j

variable [Fintype ι]

/-- **The parts of a cover make a module their sum.** -/
def isBilimitPartBicone (hc : ⨆ i, W i = ⊤) (M : SheafOfModules.{u} R) :
    (partBicone hW hd M).IsBilimit :=
  isBilimitOfTotal _ <| by
    have h := congrArg (fun p => NatTrans.app p M)
      (sum_clopenProjection (R := R) Finset.univ hW hd (isClosed_finset_sup_opens hW _))
    have htop : Finset.univ.sup W = ⊤ := by rw [Finset.sup_univ_eq_iSup, hc]
    rw [clopenProjection_congr htop _ (by rw [Opens.coe_top]; exact isClosed_univ),
      clopenProjection_top, NatTrans.app_sum] at h
    exact h

variable [HasExt.{w} (SheafOfModules.{u} R)]

/-- **The families with the degrees of the parts are those fixed by the projection onto the union
of the parts of their degree.** -/
theorem mem_partsClasses_partBicone_iff (hc : ⨆ i, W i = ⊤) (d : ι → ℤ)
    {M P : SheafOfModules.{u} R} {x : ∀ n, Ext P M n} :
    x ∈ partsClasses (partBicone hW hd M) d P ↔ ∀ n : ℕ, (x n).comp (Ext.mk₀ ((clopenProjection R
      (isClosed_finset_sup_opens hW (Finset.univ.filter fun i => d i = n))).app M))
        (add_zero n) = x n := by
  refine (mem_partsClasses_iff_sum (isBilimitPartBicone hW hd hc M) d).trans
    (forall_congr' fun n => ?_)
  have e : (clopenProjection R (isClosed_finset_sup_opens hW
      (Finset.univ.filter fun i => d i = n))).app M =
      ∑ i ∈ Finset.univ.filter (fun i => d i = n),
        (partBicone hW hd M).π i ≫ (partBicone hW hd M).ι i := by
    rw [← sum_clopenProjection (R := R) _ hW hd, NatTrans.app_sum]
    rfl
  rw [e]
  rfl

variable {S : TopCat.{u}} {f : S ⟶ T} {R' : Sheaf (Opens.grothendieckTopology S) RingCat.{u}}
  (B : RelativeBimodule f R'.obj R.obj)

omit [Fintype ι] [HasExt.{w} (SheafOfModules.{u} R)] in
/-- A tensor product along a map carries the projections of the parts to those of their
preimages. -/
theorem map_partBicone_projection (hW' : ∀ i, IsClosed ((Opens.map f).obj (W i) : Set S))
    (hd' : Pairwise fun i j => (Opens.map f).obj (W i) ⊓ (Opens.map f).obj (W j) = ⊥)
    (M : SheafOfModules.{u} R) (i : ι) :
    B.sheafTensorOnSheaves.map ((partBicone hW hd M).π i ≫ (partBicone hW hd M).ι i) =
      (partBicone (W := fun i => (Opens.map f).obj (W i)) hW' hd'
          (B.sheafTensorOnSheaves.obj M)).π i ≫
        (partBicone (W := fun i => (Opens.map f).obj (W i)) hW' hd'
          (B.sheafTensorOnSheaves.obj M)).ι i :=
  sheafTensorOnSheaves_map_clopenProjection B (hW i) (hW' i) M

end Bicone

section Codimension

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {f : X ⟶ Y} {δ : ℕ} {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

omit [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The non-empty parts of relative dimension are open and closed. -/
theorem isClosed_relativeDimensionIndex (f : X ⟶ Y)
    (r : {r : ℤ // relativeDimensionPart f r ≠ ⊥}) :
    IsClosed (relativeDimensionPart f r.1 : Set X.left) :=
  isClosed_relativeDimensionPart f r.1

omit [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- The non-empty parts of relative dimension are disjoint. -/
theorem pairwise_disjoint_relativeDimensionIndex (f : X ⟶ Y) :
    Pairwise fun r s : {r : ℤ // relativeDimensionPart f r ≠ ⊥} =>
      relativeDimensionPart f r.1 ⊓ relativeDimensionPart f s.1 = ⊥ := fun _ _ h =>
  pairwise_disjoint_relativeDimensionPart f fun e => h (Subtype.ext e)

/-- **The families of the codimensions are those with the degrees `r - δ` on the parts of relative
dimension `r`.** -/
theorem mem_codimensionClasses_iff_partsClasses
    [Fintype {r : ℤ // relativeDimensionPart f r ≠ ⊥}]
    {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n} :
    x ∈ codimensionClasses f δ M N ↔ x ∈ partsClasses
      (partBicone (isClosed_relativeDimensionIndex f) (pairwise_disjoint_relativeDimensionIndex f)
        N) (fun r => r.1 - δ) ((transferBimodule f).sheafTensorOnSheaves.obj M) := by
  have hc : ⨆ r : {r : ℤ // relativeDimensionPart f r ≠ ⊥}, relativeDimensionPart f r.1 = ⊤ :=
    eq_top_iff.2 fun y hy => by
      obtain ⟨r, hr⟩ := Opens.mem_iSup.1 ((iSup_relativeDimensionPart f).ge hy)
      exact Opens.mem_iSup.2
        ⟨⟨r, fun e => Set.notMem_empty y ((Opens.coe_bot (α := X.left)) ▸ e ▸ hr)⟩, hr⟩
  refine mem_codimensionClasses_iff_post.trans (Iff.trans (forall_congr' fun n => ?_)
    (mem_partsClasses_partBicone_iff _ _ hc _).symm)
  have e : codimensionLocus f δ n = ((Finset.univ : Finset {r : ℤ // relativeDimensionPart f r ≠ ⊥}
      ).filter fun r => r.1 - (δ : ℤ) = (n : ℤ)).sup fun r => relativeDimensionPart f r.1 := by
    rw [codimensionLocus_eq_relativeDimensionPart]
    refine le_antisymm ?_ (Finset.sup_le fun r hr => le_of_eq ?_)
    · by_cases h : relativeDimensionPart f ((δ : ℤ) + n) = ⊥
      · rw [h]; exact bot_le
      · refine Finset.le_sup (f := fun r : {r : ℤ // relativeDimensionPart f r ≠ ⊥} =>
          relativeDimensionPart f r.1) (b := ⟨_, h⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        show ((δ : ℤ) + n) - δ = n
        omega
    · have h := (Finset.mem_filter.1 hr).2
      rw [show r.1 = (δ : ℤ) + n by omega]
  rw [clopenProjection_congr e (isClosed_codimensionLocus f δ n)
    (isClosed_finset_sup_opens (isClosed_relativeDimensionIndex f) _)]

end Codimension

end LanglandsSatake

end
