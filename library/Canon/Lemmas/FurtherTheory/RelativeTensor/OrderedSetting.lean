import Canon.InfinityFoundations.SmallColimits
import Canon.Lemmas.FurtherTheory.RelativeTensor.OrderedRightAction
import Canon.Lemmas.FoundationalLemmas.GoodDelta.OrdinalProduct
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.SSet.NerveZeroVertex

/-!
# Ordered monoids whose products preserve least upper bounds

In a partial order with least upper bounds of all small sets, small diagrams have colimits.  When
the product of an ordered monoid, or its action on a partial order, preserves the least upper
bounds in each variable, the tensor product and the action of the infinity-categories preserve
small colimits in each variable.

## Main results

* `FurtherTheory.OrderedSetting.left_setting`: an ordered monoid acting on a partial order.
* `FurtherTheory.OrderedSetting.right_setting`: an ordered monoid acting on itself from the right.
* `FurtherTheory.OrderedSetting.isBot_mul`, `FurtherTheory.OrderedSetting.isBot_smul`: when the
  tensor products or the actions preserve small colimits, products with the least element are the
  least element.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace FurtherTheory.OrderedSetting

open InfinityCat InfinityCat.MonoidBar FurtherTheory.StableRelativeTensor.OrderedBar
open InfinityCat.OrderedAction (proj scalar scalarIso elementPt elementIso exists_scalar
  exists_elementPt smulMap isActionFunctor_iff lift_const_elementPt_smulMap
  lift_const_scalar_smulMap preservesSmallColimits_conj_iff monotone_smul_left monotone_smul_right
  scalarIso_inv_app smulMap_app elementIso_inv_app)

/-- A partial order with least upper bounds of all small sets has small colimits. -/
theorem hasSmallColimits_nerve {P : Type u} [PartialOrder P]
    (hP : ∀ S : Set P, Small.{w} S → ∃ b, IsLUB S b) : HasSmallColimits.{w} (nerve P) := by
  intro K hK p
  have := hK (op ⦋0⦌)
  obtain ⟨b, hb⟩ := hP (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) inferInstance
  obtain ⟨c, hc⟩ := exists_coconeApex_eq_of_upperBound p b fun k => hb.1 ⟨k, rfl⟩
  exact ⟨c, (isColimitCocone_nerve_iff_isLUB p c).2 (hc ▸ hb)⟩

/-- A monotone map of partial orders that preserves all least upper bounds preserves small
colimits. -/
theorem preservesSmallColimits_nerveMap {P Q : Type u} [PartialOrder P] [PartialOrder Q]
    {f : P → Q} (hf : Monotone f) (h : ∀ S b, IsLUB S b → IsLUB (f '' S) (f b)) :
    SSet.PreservesSmallColimits.{w} (nerveMap hf.functor) := by
  intro K _ p c hc
  rw [mapsToColimit_nerve_iff_isLUB]
  have h' := h _ _ ((isColimitCocone_nerve_iff_isLUB p c).1 hc)
  rw [← Set.range_comp] at h'
  exact h'

/-- The initial objects of the infinity-category of a partial order are its least elements. -/
theorem isHomInitial_iff_isBot {P : Type u} [PartialOrder P] {C : SSet.{u}} (e : C ≅ nerve P)
    (v : C _⦋0⦌) : IsHomInitial C v ↔ IsBot (nerveEquiv (e.hom.app _ v)) := by
  refine (isHomInitial_iff_of_iso e v).symm.trans ?_
  obtain ⟨x, hx⟩ := nerveEquiv.symm.surjective (e.hom.app _ v)
  rw [← hx]
  exact (isHomInitial_nerve_iff_isInitial x).trans ⟨fun ⟨h⟩ y => leOfHom (h.to y), fun h =>
    ⟨IsInitial.ofUniqueHom (fun y => homOfLE (h y)) fun _ _ => Subsingleton.elim _ _⟩⟩

section Left

variable (G X : Type u) [Monoid G] [PartialOrder G] [MulLeftMono G] [MulRightMono G]
  [PartialOrder X] [MulAction G X] [IsOrderedSMul G X]

variable {G} in
/-- The tensor products of an ordered monoid preserve small colimits in each variable when its
product preserves least upper bounds in each. -/
theorem preservesColimits_product
    (h₁ : ∀ (y : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((· * y) '' S) (b * y))
    (h₂ : ∀ (x : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((x * ·) '' S) (x * b))
    {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⟶ deltaUnderlying 1 (orderedBarProj G)}
    (hT : IsMonoidalProduct (orderedBarProj G) T) : PreservesColimitsInEachVariable.{w} T := by
  open FoundationalLemmas.GoodDelta in
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have hm : Monotone (· * elementVal y) := fun _ _ h => mul_le_mul_left h _
    rw [eq_of_elementVal_app hm (F := lift (𝟙 _) (SSet.const y) ≫ T) fun v =>
      (elementVal_tensor_app hT _).trans
        (congrArg (elementVal v * elementVal ·) (SSet.const_app_vertex y v))]
    exact (preservesSmallColimits_conj_iff (underlyingIso G).symm (underlyingIso G).symm _).2
      (preservesSmallColimits_nerveMap hm (h₁ _))
  · have hm : Monotone (elementVal x * ·) := fun _ _ h => mul_le_mul_right h _
    rw [eq_of_elementVal_app hm (F := lift (SSet.const x) (𝟙 _) ≫ T) fun v =>
      (elementVal_tensor_app hT _).trans
        (congrArg (elementVal · * elementVal v) (SSet.const_app_vertex x v))]
    exact (preservesSmallColimits_conj_iff (underlyingIso G).symm (underlyingIso G).symm _).2
      (preservesSmallColimits_nerveMap hm (h₂ _))

variable {G} in
/-- If the tensor products preserve small colimits, products with the least element from the right
are the least element. -/
theorem isBot_mul
    {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⟶ deltaUnderlying 1 (orderedBarProj G)}
    (hT : IsMonoidalProduct (orderedBarProj G) T) (hc : PreservesColimitsInEachVariable.{w} T)
    {x : G} (hx : IsBot x) (y : G) : IsBot (x * y) := by
  open FoundationalLemmas.GoodDelta in
  have hv (z : G) : elementVal ((underlyingIso G).inv.app _ (nerveEquiv.symm z)) = z :=
    congrArg nerveEquiv ((underlyingIso G).inv_hom_id_app_apply (op ⦋0⦌) (nerveEquiv.symm z))
  have hx' := (isHomInitial_iff_isBot (underlyingIso G)
    ((underlyingIso G).inv.app _ (nerveEquiv.symm x))).2 (by rwa [← hv x] at hx)
  have h := (isHomInitial_iff_isBot (underlyingIso G) _).1
    (InfinityCat.isHomInitial_app_of_preservesSmallColimits
      (hc.1 ((underlyingIso G).inv.app _ (nerveEquiv.symm y))) hx')
  have e := elementVal_tensor_app hT ((underlyingIso G).inv.app _ (nerveEquiv.symm x),
    (underlyingIso G).inv.app _ (nerveEquiv.symm y))
  rw [hv, hv] at e
  rw [← e]
  exact h

variable {G X} in
/-- If the actions preserve small colimits, the least element acts by the constant map to the least
element. -/
theorem isBot_smul
    {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (proj G X)}
    (hT : IsActionFunctor (orderedBarProj G) (proj G X) T)
    (hc : PreservesColimitsInEachVariable.{w} T) {g : G} (hg : IsBot g) (x : X) :
    IsBot (g • x) := by
  rw [(isActionFunctor_iff G X T).1 hT] at hc
  have h := (isHomInitial_iff_isBot (elementIso G X).symm _).1
    (InfinityCat.isHomInitial_app_of_preservesSmallColimits (hc.1 (elementPt G X x))
      ((isHomInitial_iff_isBot (scalarIso G).symm (scalar G g)).2 (by
        exact (congrArg nerveEquiv (scalarIso_inv_app G g)).symm ▸ hg)))
  have e := (congrArg ((elementIso G X).inv.app (op ⦋0⦌)) (smulMap_app G X g x)).trans
    (elementIso_inv_app G X (g • x))
  exact (congrArg (fun z => IsBot (nerveEquiv z)) e).mp h

/-- The action functors of an ordered monoid on a partial order preserve small colimits in each
variable when the action preserves least upper bounds in each. -/
theorem preservesColimits_action
    (h₁ : ∀ (x : X) (S : Set G) (b : G), IsLUB S b → IsLUB ((· • x) '' S) (b • x))
    (h₂ : ∀ (g : G) (S : Set X) (b : X), IsLUB S b → IsLUB ((g • ·) '' S) (g • b))
    {T : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (proj G X)}
    (hT : IsActionFunctor (orderedBarProj G) (proj G X) T) :
    PreservesColimitsInEachVariable.{w} T := by
  rw [(isActionFunctor_iff G X T).1 hT]
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_elementPt G X v
    rw [lift_const_elementPt_smulMap]
    exact (preservesSmallColimits_conj_iff (scalarIso G) (elementIso G X) _).2
      (preservesSmallColimits_nerveMap (monotone_smul_left G X x) (h₁ x))
  · obtain ⟨g, rfl⟩ := exists_scalar G v
    rw [lift_const_scalar_smulMap]
    exact (preservesSmallColimits_conj_iff (elementIso G X) (elementIso G X) _).2
      (preservesSmallColimits_nerveMap (monotone_smul_right G X g) (h₂ g))

/-- **The left action.**  An ordered monoid acts on a partial order in infinity-categories with
small colimits when both have least upper bounds of small sets, which the product and the action
preserve in each variable. -/
theorem left_setting
    (hG : ∀ S : Set G, Small.{w} S → ∃ b, IsLUB S b)
    (hX : ∀ S : Set X, Small.{w} S → ∃ b, IsLUB S b)
    (h₁ : ∀ (y : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((· * y) '' S) (b * y))
    (h₂ : ∀ (x : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((x * ·) '' S) (x * b))
    (k₁ : ∀ (x : X) (S : Set G) (b : G), IsLUB S b → IsLUB ((· • x) '' S) (b • x))
    (k₂ : ∀ (g : G) (S : Set X) (b : X), IsLUB S b → IsLUB ((g • ·) '' S) (g • b)) :
    IsLeftTensored (orderedBarProj G) (proj G X) ∧
      HasSmallColimits.{w} (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ∧
      HasSmallColimits.{w} (tensoredUnderlying (orderedBarProj G) (proj G X) : SSet.{u}) ∧
      (∀ T, IsMonoidalProduct (orderedBarProj G) T → PreservesColimitsInEachVariable.{w} T) ∧
      ∀ T, IsActionFunctor (orderedBarProj G) (proj G X) T →
        PreservesColimitsInEachVariable.{w} T :=
  ⟨InfinityCat.OrderedAction.isLeftTensored G X,
    exists_isColimitCocone_of_iso (scalarIso G) (hasSmallColimits_nerve hG),
    exists_isColimitCocone_of_iso (elementIso G X) (hasSmallColimits_nerve hX),
    fun _ => preservesColimits_product h₁ h₂, fun _ => preservesColimits_action G X k₁ k₂⟩

end Left

variable (G : Type u) [Monoid G] [LinearOrder G] [MulLeftMono G] [MulRightMono G]

variable {G} in
/-- A functor of two variables that multiplies from the right preserves small colimits in each
variable when the product preserves least upper bounds in each. -/
theorem preservesColimits_of_app_eq
    (h₁ : ∀ (y : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((· * y) '' S) (b * y))
    (h₂ : ∀ (x : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((x * ·) '' S) (x * b))
    {F : (deltaUnderlying 1 (orderedBarProj G) : SSet.{u}) ⊗
      (tensoredUnderlying (orderedBarProj G) (rightProj G) : SSet.{u}) ⟶
        tensoredUnderlying (orderedBarProj G) (rightProj G)}
    (h : ∀ g x : G, F.app _ (scalar G g, firstPt G x) = firstPt G (x * g)) :
    PreservesColimitsInEachVariable.{w} F := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · obtain ⟨x, rfl⟩ := exists_firstPt G v
    have hm : Monotone (x * ·) := fun _ _ h => mul_le_mul_right h _
    have e : lift (𝟙 _) (SSet.const (firstPt G x)) ≫ F =
        (scalarIso G).inv ≫ nerveMap hm.functor ≫ (firstIso G).hom := by
      rw [← Category.assoc (scalarIso G).inv, ← Iso.comp_inv_eq]
      refine nerve_hom_ext_of_isThin fun s => ?_
      obtain ⟨g, rfl⟩ := exists_scalar G s
      refine Eq.trans (congrArg (fun z => (firstIso G).inv.app (op ⦋0⦌)
        (F.app (op ⦋0⦌) (scalar G g, z))) (SSet.const_app_vertex (firstPt G x) (scalar G g))) ?_
      refine (congrArg ((firstIso G).inv.app (op ⦋0⦌)) (h g x)).trans
        ((firstIso_inv_app G _).trans ?_)
      refine Eq.trans ?_ (congrArg ((nerveMap hm.functor).app (op ⦋0⦌))
        (scalarIso_inv_app G g)).symm
      exact ComposableArrows.ext₀ rfl
    rw [e]
    exact (preservesSmallColimits_conj_iff (scalarIso G) (firstIso G) _).2
      (preservesSmallColimits_nerveMap hm (h₂ x))
  · obtain ⟨g, rfl⟩ := exists_scalar G v
    have hm : Monotone (· * g) := fun _ _ h => mul_le_mul_left h _
    have e : lift (SSet.const (scalar G g)) (𝟙 _) ≫ F =
        (firstIso G).inv ≫ nerveMap hm.functor ≫ (firstIso G).hom := by
      rw [← Category.assoc (firstIso G).inv, ← Iso.comp_inv_eq]
      refine nerve_hom_ext_of_isThin fun s => ?_
      obtain ⟨x, rfl⟩ := exists_firstPt G s
      refine Eq.trans (congrArg (fun z => (firstIso G).inv.app (op ⦋0⦌)
        (F.app (op ⦋0⦌) (z, firstPt G x))) (SSet.const_app_vertex (scalar G g) (firstPt G x))) ?_
      refine (congrArg ((firstIso G).inv.app (op ⦋0⦌)) (h g x)).trans
        ((firstIso_inv_app G _).trans ?_)
      refine Eq.trans ?_ (congrArg ((nerveMap hm.functor).app (op ⦋0⦌))
        (firstIso_inv_app G x)).symm
      exact ComposableArrows.ext₀ rfl
    rw [e]
    exact (preservesSmallColimits_conj_iff (firstIso G) (firstIso G) _).2
      (preservesSmallColimits_nerveMap hm (h₁ g))

/-- The action functors of an ordered monoid on itself from the right preserve small colimits in
each variable when its product preserves least upper bounds in each. -/
theorem preservesColimits_rightAction
    (h₁ : ∀ (y : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((· * y) '' S) (b * y))
    (h₂ : ∀ (x : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((x * ·) '' S) (x * b))
    {T : (deltaUnderlying 1 (reversedMonoidal (orderedBarProj G)) : SSet.{u}) ⊗
      (tensoredUnderlying (reversedMonoidal (orderedBarProj G)) (rightProj G) : SSet.{u}) ⟶
        tensoredUnderlying (reversedMonoidal (orderedBarProj G)) (rightProj G)}
    (hT : IsActionFunctor (reversedMonoidal (orderedBarProj G)) (rightProj G) T) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨a, e, h⟩ := OrderedRightAction.app_of_isActionFunctor hT
  convert (preservesColimits_of_app_eq h₁ h₂ h).conj a e e.symm using 1
  simp

/-- **The right action.**  An ordered monoid with least upper bounds of small sets, which its
product preserves in each variable, acts on itself from the right in infinity-categories with
small colimits. -/
theorem right_setting (hG : ∀ S : Set G, Small.{w} S → ∃ b, IsLUB S b)
    (h₁ : ∀ (y : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((· * y) '' S) (b * y))
    (h₂ : ∀ (x : G) (S : Set G) (b : G), IsLUB S b → IsLUB ((x * ·) '' S) (x * b)) :
    IsLeftTensored (reversedMonoidal (orderedBarProj G)) (rightProj G) ∧
      HasSmallColimits.{w} (deltaUnderlying 1 (reversedMonoidal (orderedBarProj G)) : SSet.{u}) ∧
      HasSmallColimits.{w}
        (tensoredUnderlying (reversedMonoidal (orderedBarProj G)) (rightProj G) : SSet.{u}) ∧
      (∀ T, IsMonoidalProduct (reversedMonoidal (orderedBarProj G)) T →
        PreservesColimitsInEachVariable.{w} T) ∧
      ∀ T, IsActionFunctor (reversedMonoidal (orderedBarProj G)) (rightProj G) T →
        PreservesColimitsInEachVariable.{w} T := by
  have h := RightTensored.hasSmallColimits_reversedMonoidal (isDeltaMonoidal_orderedBarProj G)
    (exists_isColimitCocone_of_iso (scalarIso G) (hasSmallColimits_nerve hG))
    fun _ => preservesColimits_product.{w} h₁ h₂
  obtain ⟨e, -⟩ := exists_fibre_iso_of_isPullback
    (RightTensored.isPullback_comp_reversedMonoidal (orderedBarProj G) (rightProj G))
    (NDelta.reverse_app_pt fun _ => ⦋0⦌)
  exact ⟨OrderedRightAction.isLeftTensored G, h.1,
    exists_isColimitCocone_of_iso (firstIso G ≪≫ e.symm) (hasSmallColimits_nerve hG), h.2,
    fun _ => preservesColimits_rightAction G h₁ h₂⟩

end FurtherTheory.OrderedSetting
