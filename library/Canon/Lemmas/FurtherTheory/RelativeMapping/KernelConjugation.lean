import Canon.Lemmas.FurtherTheory.RelativeMapping.NerveFibreProduct
import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.NerveEquivalence
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group

/-!
# Loops of a classifying space over another

For a homomorphism `φ : G →* H` the self-intersection of the diagonal of `BG` in its homotopy
fibre square over `BH` is the nerve of the groupoid of the action of `G` on the kernel of `φ` by
conjugation, up to weak homotopy equivalence: two loops with one image in `H` differ by an element
of the kernel, up to conjugation.

## Main results

* `FurtherTheory.RelativeMapping.kernelLoop φ`: the equivalence of groupoids.
* `FurtherTheory.RelativeMapping.exists_isWeakEquivalence_selfIntersection`.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial HigherCat

noncomputable section

namespace FurtherTheory.RelativeMapping

attribute [local instance] CategoryTheory.uliftCategory

variable {G H : Type w} [Group G] [Group H] (φ : G →* H)

/-- The one-object groupoid of a group, with its objects in the universe of the group. -/
abbrev LiftedSingleObj (G : Type w) [Group G] : Type w := ULift.{w} (SingleObj G)

/-- The one-object groupoid of a group is a groupoid. -/
theorem isGroupoid_liftedSingleObj (G : Type w) [Group G] : IsGroupoid (LiftedSingleObj G) :=
  ⟨fun f => ⟨((f : G)⁻¹ : G), show ((f : G)⁻¹ : G) * (f : G) = 1 from inv_mul_cancel _,
    show (f : G) * ((f : G)⁻¹ : G) = 1 from mul_inv_cancel _⟩⟩

/-- The nerve does not depend on the universe of the objects of the category. -/
def nerveLiftIso (C : Type) [Category.{w} C] : nerve (ULift.{w} C) ≅ nerve C :=
  NatIso.ofComponents fun n => Equiv.toIso
    { toFun := fun x => (x : ComposableArrows (ULift.{w} C) n.unop.len) ⋙ ULift.downFunctor
      invFun := fun x => (x : ComposableArrows C n.unop.len) ⋙ ULift.upFunctor
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The functor of classifying groupoids of a homomorphism. -/
abbrev singleObjMap : LiftedSingleObj G ⥤ LiftedSingleObj H :=
  ULift.downFunctor ⋙ SingleObj.mapHom G H φ ⋙ ULift.upFunctor

/-- The diagonal of a groupoid in its categorical fibre square. -/
abbrev diagonalFunctor :
    LiftedSingleObj G ⥤ CategoricalPullback (singleObjMap φ) (singleObjMap φ) :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    ⟨𝟭 _, 𝟭 _, eqToIso rfl⟩

/-- The categorical fibre square of groupoids is a groupoid. -/
theorem isGroupoid_square {C Z : Type w} [Category.{w} C] [Category.{w} Z] [IsGroupoid C]
    (F : C ⥤ Z) : IsGroupoid (CategoricalPullback F F) :=
  ⟨fun f =>
    (CategoricalPullback.isIso_iff F F f).2 ⟨IsGroupoid.all_isIso _, IsGroupoid.all_isIso _⟩⟩

/-- The two elements of a loop of groupoids, as elements of the group. -/
abbrev loopFst (x : CategoricalPullback (diagonalFunctor φ) (diagonalFunctor φ)) : G :=
  (x.iso.hom.fst :)

/-- The second element of a loop. -/
abbrev loopSnd (x : CategoricalPullback (diagonalFunctor φ) (diagonalFunctor φ)) : G :=
  (x.iso.hom.snd :)

/-- The two elements of a loop have one image. -/
theorem map_loopFst (x : CategoricalPullback (diagonalFunctor φ) (diagonalFunctor φ)) :
    φ (loopFst φ x) = φ (loopSnd φ x) := by
  have h := x.iso.hom.w
  change (1 : H) * φ (loopFst φ x) = φ (loopSnd φ x) * 1 at h
  simpa using h

/-- The quotient of the two elements of a loop lies in the kernel. -/
theorem quotient_mem_ker (x : CategoricalPullback (diagonalFunctor φ) (diagonalFunctor φ)) :
    (loopSnd φ x)⁻¹ * loopFst φ x ∈ φ.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_loopFst, inv_mul_cancel]

/-- A map of loops conjugates their elements. -/
theorem map_loop {x y : CategoricalPullback (diagonalFunctor φ) (diagonalFunctor φ)} (f : x ⟶ y) :
    loopFst φ y * (f.fst : G) = (f.snd : G) * loopFst φ x ∧
      loopSnd φ y * (f.fst : G) = (f.snd : G) * loopSnd φ x :=
  ⟨congrArg CategoricalPullback.Hom.fst f.w, congrArg CategoricalPullback.Hom.snd f.w⟩

/-- The loops of `BG` over `BH` to the action groupoid of `G` on the kernel: a loop goes to the
quotient of its two elements. -/
def kernelLoop :
    CategoricalPullback (diagonalFunctor φ) (diagonalFunctor φ) ⥤
      ActionCategory (ConjAct G) φ.ker where
  obj x := ((⟨_, quotient_mem_ker φ x⟩ : φ.ker) : ActionCategory (ConjAct G) φ.ker)
  map {x y} f := ⟨ConjAct.toConjAct (f.fst : G), by
    obtain ⟨h₁, h₂⟩ := map_loop φ f
    refine Subtype.ext ?_
    change (f.fst : G) * ((loopSnd φ x)⁻¹ * loopFst φ x) * (f.fst : G)⁻¹ =
      (loopSnd φ y)⁻¹ * loopFst φ y
    rw [eq_mul_inv_of_mul_eq h₁, eq_mul_inv_of_mul_eq h₂]
    group⟩
  map_id x := Subtype.ext rfl
  map_comp f g := Subtype.ext rfl

/-- The loops of `BG` over `BH` are the action groupoid of `G` on the kernel. -/
theorem isEquivalence_kernelLoop : (kernelLoop φ).IsEquivalence := by
  have : (kernelLoop φ).Faithful := ⟨fun {x y} f g h => by
    have e : (f.fst : G) = g.fst := congrArg (fun t => ConjAct.ofConjAct t) (congrArg Subtype.val h)
    have e' : (f.snd : G) * loopFst φ x = (g.snd : G) * loopFst φ x := by
      rw [← (map_loop φ f).1, ← (map_loop φ g).1, e]
    exact CategoricalPullback.hom_ext e (mul_right_cancel e')⟩
  have : (kernelLoop φ).Full := ⟨fun {x y} ⟨t, ht⟩ => by
    have ht' : ConjAct.ofConjAct t * ((loopSnd φ x)⁻¹ * loopFst φ x) * (ConjAct.ofConjAct t)⁻¹ =
        (loopSnd φ y)⁻¹ * loopFst φ y := congrArg Subtype.val ht
    let u : G := ConjAct.ofConjAct t
    refine ⟨{ fst := u, snd := loopFst φ y * u * (loopFst φ x)⁻¹, w := ?_ }, Subtype.ext rfl⟩
    refine CategoricalPullback.hom_ext ?_ ?_
    · change loopFst φ y * u = loopFst φ y * u * (loopFst φ x)⁻¹ * loopFst φ x
      group
    · change loopSnd φ y * u = loopFst φ y * u * (loopFst φ x)⁻¹ * loopSnd φ x
      have h : loopFst φ y = loopSnd φ y * (u * ((loopSnd φ x)⁻¹ * loopFst φ x) * u⁻¹) := by
        rw [ht', mul_inv_cancel_left]
      rw [h]
      group⟩
  have : (kernelLoop φ).EssSurj := ⟨fun t => by
    let k : φ.ker := t.back
    have := isGroupoid_liftedSingleObj G
    have := isGroupoid_square (singleObjMap φ)
    let o : LiftedSingleObj G := ⟨SingleObj.star G⟩
    let e : (diagonalFunctor φ).obj o ⟶ (diagonalFunctor φ).obj o :=
      { fst := (k : G), snd := (1 : G), w := by
          change (1 : H) * φ (k : G) = φ 1 * 1
          rw [MonoidHom.mem_ker.1 k.2, map_one] }
    have : IsIso e := IsGroupoid.all_isIso e
    refine ⟨⟨o, o, asIso e⟩, ⟨eqToIso ?_⟩⟩
    refine (congrArg _ (Subtype.ext ?_)).trans (ActionCategory.back_coe t)
    change (1 : G)⁻¹ * (k : G) = k
    simp⟩
  exact {}

/-- **Loops of `BG` over `BH`.** For simplicial sets identified with the two classifying spaces
compatibly with `φ`, the self-intersection of the diagonal in the homotopy fibre square maps by a
weak homotopy equivalence to the nerve of the action groupoid of `G` on the kernel of `φ`. -/
theorem exists_isWeakEquivalence_selfIntersection {X S : SSet.{w}} (f : X ⟶ S)
    (a : X ≅ nerve (SingleObj G)) (b : S ≅ nerve (SingleObj H))
    (hf : f ≫ b.hom = a.hom ≫ nerveMap (SingleObj.mapHom G H φ)) :
    ∃ r : hoPullback (hoPullback.lift (a := 𝟙 X) (b := 𝟙 X) (f := f) (g := f) rfl)
        (hoPullback.lift (a := 𝟙 X) (b := 𝟙 X) (f := f) (g := f) rfl) ⟶
      nerve (ActionCategory (ConjAct G) φ.ker), IsWeakEquivalence r := by
  have := isGroupoid_liftedSingleObj G
  have := isGroupoid_liftedSingleObj H
  have := isGroupoid_square (singleObjMap φ)
  let a' := a ≪≫ (nerveLiftIso (SingleObj G)).symm
  let b' := b ≪≫ (nerveLiftIso (SingleObj H)).symm
  have hf' : f ≫ b'.hom = a'.hom ≫ nerveMap (singleObjMap φ) := by
    refine (reassoc_of% hf) _ |>.trans ((whisker_eq a.hom ?_).trans (Category.assoc _ _ _).symm)
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
    rfl
  let Θ := nerveToHoPullback (singleObjMap φ) (singleObjMap φ)
  have : IsIso Θ := isIso_nerveToHoPullback _ _
  let Θ' := nerveToHoPullback (diagonalFunctor φ) (diagonalFunctor φ)
  have : IsIso Θ' := isIso_nerveToHoPullback _ _
  have hΔ : nerveMap (diagonalFunctor φ) ≫ Θ =
      hoPullback.lift (a := 𝟙 (nerve (LiftedSingleObj G))) (b := 𝟙 _)
        (f := nerveMap (singleObjMap φ)) (g := nerveMap (singleObjMap φ)) rfl :=
    nerveMap_comp_nerveToHoPullback _ _ (𝟭 _) (𝟭 _) rfl
  let M := hoPullback.map (f := f) (g := f) a'.hom a'.hom b'.hom hf' hf'
  have : IsIso M := hoPullback.isIso_map _ _ _ _ _
  have hM : hoPullback.lift (a := 𝟙 X) (b := 𝟙 X) (f := f) (g := f) rfl ≫ M =
      a'.hom ≫ nerveMap (diagonalFunctor φ) ≫ Θ := by
    rw [hΔ, hoPullback.comp_lift]
    refine (hoPullback.lift_map _ _ _ _ _ _).trans (hoPullback.lift_congr _ ?_ ?_) <;> simp
  let T := hoPullback.map (f' := nerveMap (diagonalFunctor φ)) (g' := nerveMap (diagonalFunctor φ))
    (f := hoPullback.lift (a := 𝟙 X) (b := 𝟙 X) (f := f) (g := f) rfl)
    (g := hoPullback.lift (a := 𝟙 X) (b := 𝟙 X) (f := f) (g := f) rfl)
    a'.hom a'.hom (M ≫ inv Θ)
    (by rw [reassoc_of% hM, IsIso.hom_inv_id, Category.comp_id])
    (by rw [reassoc_of% hM, IsIso.hom_inv_id, Category.comp_id])
  have : IsIso T := hoPullback.isIso_map _ _ _ _ _
  have := isEquivalence_kernelLoop φ
  exact ⟨T ≫ inv Θ' ≫ nerveMap (kernelLoop φ), (isWeakEquivalence_of_isIso T).comp
    ((isWeakEquivalence_of_isIso _).comp
      (HigherCat.isWeakEquivalence_nerveMap_of_isEquivalence _))⟩

end FurtherTheory.RelativeMapping

end
