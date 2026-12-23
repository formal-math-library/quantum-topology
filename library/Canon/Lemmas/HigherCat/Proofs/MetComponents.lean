import Canon.HigherCat.DwyerKan.Witnesses.LevelwiseEquivalence
import Canon.Lemmas.HigherCat.LiftablePart

/-!
# Equivalences onto the path components that are met

A map of simplicial sets is an equivalence onto a union of path components when it is one onto the
path components that it meets.  This depends only on the homotopy class of the map, and weak
equivalences and inclusions of path components after it may be left out.

## Main definition

* `HigherCat.toMetComponents f`: the map `f` to the path components that it meets.

## Main results

* `HigherCat.isWeakEquivalence_toMetComponents_of_mk_eq`
* `HigherCat.isWeakEquivalence_toMetComponents_comp_iff`
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace HigherCat

variable {X Y Z : SSet.{u}}

/-- Inclusions of unions of path components compose. -/
theorem IsComponentwiseMono.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsComponentwiseMono f)
    (hg : IsComponentwiseMono g) : IsComponentwiseMono (f ≫ g) := by
  refine ⟨fun L x y h => hf.1 L (hg.1 L h), fun L z v ⟨x, hx⟩ => ?_⟩
  obtain ⟨y, rfl⟩ := hg.2 L z v ⟨f.app _ x, hx⟩
  obtain ⟨x', rfl⟩ := hf.2 L y v ⟨x, hg.1 _ (hx.trans (NatTrans.naturality_apply g v.op y).symm)⟩
  exact ⟨x', rfl⟩

/-- Maps into a union of path components are homotopic when they are so in the whole space. -/
theorem IsComponentwiseMono.mk_eq_of_comp {i : Y ⟶ Z} (hi : IsComponentwiseMono i) {f g : X ⟶ Y}
    (h : HomotopyClass.mk (f ≫ i) = HomotopyClass.mk (g ≫ i)) :
    HomotopyClass.mk f = HomotopyClass.mk g := by
  rcases isEmpty_or_nonempty (X _⦋0⦌) with hX | ⟨⟨x⟩⟩
  · refine congrArg _ (SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact hX.elim (vertex (n := L.unop) x 0)
  · obtain ⟨r, hr, -⟩ := hi.exists_retraction (f.app _ x)
    have := HomotopyClass.mk_comp_congr_left h r
    rwa [Category.assoc, Category.assoc, hr, Category.comp_id, Category.comp_id] at this

/-- A map to the path components that it meets. -/
def toMetComponents (f : X ⟶ Y) :
    X ⟶ (componentsSubcomplex Y (Set.range (SSet.mapπ₀ f)) : SSet.{u}) :=
  SSet.Subcomplex.lift f (by
    rintro L - ⟨x, rfl⟩ i
    refine ⟨SSet.π₀.mk (vertex (n := L.unop) x i), (SSet.mapπ₀_mk _ _).trans ?_⟩
    exact congrArg SSet.π₀.mk (NatTrans.naturality_apply f _ x))

/-- In the whole space it is the given map. -/
theorem toMetComponents_ι (f : X ⟶ Y) : toMetComponents f ≫ (componentsSubcomplex Y _).ι = f :=
  SSet.Subcomplex.lift_ι _ _

/-- It meets all of them. -/
theorem surjective_mapπ₀_toMetComponents (f : X ⟶ Y) :
    Function.Surjective (SSet.mapπ₀ (toMetComponents f)) := by
  intro c
  obtain ⟨⟨y, hy⟩, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨c, hc⟩ := mem_componentsSubcomplex_zero.1 hy
  obtain ⟨r, hr, -⟩ := (isComponentwiseMono_componentsSubcomplex _).exists_retraction ⟨y, hy⟩
  have hr (x) : SSet.mapπ₀ r (SSet.mapπ₀ (componentsSubcomplex Y _).ι x) = x := by
    rw [← SSet.mapπ₀_comp_apply, hr, SSet.mapπ₀_id_apply]
  refine ⟨c, (hr _).symm.trans (Eq.trans (congrArg _ ?_) (hr _))⟩
  exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans hc

/-- A map that meets every path component of a union of these is a weak equivalence to the union
when it is one to the path components that it meets in the whole space. -/
theorem isWeakEquivalence_toMetComponents_comp_mono_iff {w : X ⟶ Y}
    (hw : Function.Surjective (SSet.mapπ₀ w)) {j : Y ⟶ Z} (hj : IsComponentwiseMono j) :
    IsWeakEquivalence (toMetComponents (w ≫ j)) ↔ IsWeakEquivalence w := by
  let S := Set.range (SSet.mapπ₀ (w ≫ j))
  have hS := isComponentwiseMono_componentsSubcomplex S
  obtain ⟨l, hl⟩ := hS.exists_lift j fun y => by
    obtain ⟨c, hc⟩ := hw (SSet.π₀.mk y)
    refine ⟨⟨j.app _ y, mem_componentsSubcomplex_zero.2 ⟨c, ?_⟩⟩, rfl⟩
    rw [SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk]
  obtain ⟨l', hl'⟩ := hj.exists_lift (componentsSubcomplex Z S).ι fun z => by
    obtain ⟨z, hz⟩ := z
    obtain ⟨c, hc⟩ := mem_componentsSubcomplex_zero.1 hz
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    rw [SSet.mapπ₀_mk] at hc
    exact (hj.mem_range_of_π₀_mk_eq hc).1 ⟨w.app _ x, rfl⟩
  have : IsIso l := ⟨l', hj.eq_of_comp (by rw [Category.assoc, hl', hl, Category.id_comp]),
    hS.eq_of_comp (by rw [Category.assoc, hl, hl', Category.id_comp])⟩
  have e : toMetComponents (w ≫ j) = w ≫ l := hS.eq_of_comp (by rw [Category.assoc, hl]; rfl)
  exact ⟨fun h => (isWeakEquivalence_of_isIso l).of_comp_right (e ▸ h),
    fun h => e ▸ h.comp (isWeakEquivalence_of_isIso l)⟩

/-- A weak equivalence to a union of path components. -/
theorem isWeakEquivalence_toMetComponents {w : X ⟶ Y} (hw : IsWeakEquivalence w) {j : Y ⟶ Z}
    (hj : IsComponentwiseMono j) : IsWeakEquivalence (toMetComponents (w ≫ j)) :=
  (isWeakEquivalence_toMetComponents_comp_mono_iff hw.bijective_mapπ₀.2 hj).2 hw

/-- The identity includes all path components. -/
theorem isComponentwiseMono_id (X : SSet.{u}) : IsComponentwiseMono (𝟙 X) :=
  ⟨fun _ _ _ h => h, fun _ x _ _ => ⟨x, rfl⟩⟩

/-- A weak equivalence is one to the path components that it meets. -/
theorem IsWeakEquivalence.toMetComponents {f : X ⟶ Y} (hf : IsWeakEquivalence f) :
    IsWeakEquivalence (HigherCat.toMetComponents f) := by
  have := isWeakEquivalence_toMetComponents hf (isComponentwiseMono_id Y)
  rwa [Category.comp_id] at this

/-- An inclusion of path components is an equivalence to the path components that it meets. -/
theorem IsComponentwiseMono.isWeakEquivalence_toMetComponents {i : X ⟶ Y}
    (hi : IsComponentwiseMono i) : IsWeakEquivalence (toMetComponents i) := by
  have := HigherCat.isWeakEquivalence_toMetComponents (isWeakEquivalence_id X) hi
  rwa [Category.id_comp] at this

/-- A map out of an equivalent space meets the path components that are met from there. -/
theorem range_le_of_mk_eq {s : X ⟶ Y} (hs : IsWeakEquivalence s) {f : Y ⟶ Z} {g : X ⟶ Z}
    (h : HomotopyClass.mk (s ≫ f) = HomotopyClass.mk g) :
    SSet.Subcomplex.range f ≤ componentsSubcomplex Z (Set.range (SSet.mapπ₀ g)) := by
  rintro L - ⟨y, rfl⟩ i
  obtain ⟨c, hc⟩ := hs.bijective_mapπ₀.2 (SSet.π₀.mk (vertex (n := L.unop) y i))
  refine ⟨c, ?_⟩
  rw [← mapπ₀_eq_of_homotopyClass_mk_eq h, SSet.mapπ₀_comp_apply, hc, SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk (NatTrans.naturality_apply f _ y)

/-- Homotopic maps are equivalences onto the path components that they meet together. -/
theorem isWeakEquivalence_toMetComponents_of_mk_eq {f g : X ⟶ Y}
    (h : HomotopyClass.mk f = HomotopyClass.mk g) (hg : IsWeakEquivalence (toMetComponents g)) :
    IsWeakEquivalence (toMetComponents f) := by
  have hS := isComponentwiseMono_componentsSubcomplex (Set.range (SSet.mapπ₀ g))
  let f' := SSet.Subcomplex.lift f (range_le_of_mk_eq (isWeakEquivalence_id X) h)
  have hf' : IsWeakEquivalence f' := hg.of_homotopyClass_eq (hS.mk_eq_of_comp h.symm)
  exact (congrArg (fun f => IsWeakEquivalence (toMetComponents f))
    (SSet.Subcomplex.lift_ι f (range_le_of_mk_eq (isWeakEquivalence_id X) h))).mp
      (isWeakEquivalence_toMetComponents hf' hS)

/-- An equivalence onto a union of path components of the target may be left out. -/
theorem isWeakEquivalence_toMetComponents_comp_iff {f : X ⟶ Y} {g : Y ⟶ Z}
    (hg : IsWeakEquivalence (toMetComponents g)) :
    IsWeakEquivalence (toMetComponents (f ≫ g)) ↔ IsWeakEquivalence (toMetComponents f) := by
  let f' := f ≫ toMetComponents g
  have hS := isComponentwiseMono_componentsSubcomplex (Set.range (SSet.mapπ₀ g))
  have e (c) : c ∈ Set.range (SSet.mapπ₀ f) ↔
      SSet.mapπ₀ (toMetComponents g) c ∈ Set.range (SSet.mapπ₀ f') := by
    refine exists_congr fun x => ?_
    rw [SSet.mapπ₀_comp_apply]
    exact hg.bijective_mapπ₀.1.eq_iff.symm
  have h₁ : toMetComponents f' ≫ (componentsSubcomplex _ _).ι ≫ (componentsSubcomplex Z _).ι =
      f ≫ g := by
    rw [← Category.assoc, toMetComponents_ι, Category.assoc, toMetComponents_ι]
  have h₂ := isWeakEquivalence_toMetComponents_comp_mono_iff (surjective_mapπ₀_toMetComponents f')
    ((isComponentwiseMono_componentsSubcomplex _).comp hS)
  rw [h₁] at h₂
  have hw := isWeakEquivalence_componentsMap hg _ _ e
  exact h₂.trans ⟨fun h => hw.of_comp_right h, fun h => h.comp hw⟩

end HigherCat
