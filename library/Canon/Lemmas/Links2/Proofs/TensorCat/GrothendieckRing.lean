import Canon.Lemmas.Grothendieck.SimpleSpan
import Canon.Other.Proofs.Category.Fusion.GrothendieckRing
import Canon.TensorCat.BasedGrothendieckEquivalence

/-!
# Grothendieck rings and Grothendieck equivalence

For an abelian monoidal category whose objects have finite length and whose tensor product is
additive and exact in each variable, `TensorCat.GrothendieckRing C`, the quotient of the monoid ring
of the isomorphism classes by the relations of short exact sequences, is isomorphic to
`Canon.GrothendieckRing k C`, the free abelian group on the classes of simple objects, by an
isomorphism that keeps the class of every object. It carries the set of classes of simple objects
to the distinguished basis. So two semisimple monoidal categories have isomorphic based rings in
the one sense exactly when they have in the other.

## Main results

* `Published2.Links.GrothendieckRing.ringEquiv`, `Published2.Links.GrothendieckRing.ringEquiv_mk`:
  the isomorphism of the two rings.
* `Published2.Links.GrothendieckRing.image_simpleClasses`: simple classes and the basis.
* `Published2.Links.GrothendieckRing.grothendieckEquivalent_iff`: the two notions of Grothendieck
  equivalence agree.
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory

noncomputable section

namespace Published2.Links.GrothendieckRing

/-- An isomorphism of based rings exists exactly when some ring isomorphism carries the one basis
bijectively onto the other. -/
theorem nonempty_basedRingEquiv_iff {ι ι' A A' : Type*} [Ring A] [Ring A']
    (b : Module.Basis ι ℤ A) (b' : Module.Basis ι' ℤ A') :
    Nonempty (Canon.BasedRingEquiv b b') ↔
      ∃ e : A ≃+* A', Set.BijOn e (Set.range b) (Set.range b') := by
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toRingEquiv, ?_, e.toRingEquiv.injective.injOn, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨e.indexEquiv i, (e.map_basis i).symm⟩
    · rintro _ ⟨j, rfl⟩
      exact ⟨b (e.indexEquiv.symm j), ⟨_, rfl⟩, by rw [e.map_basis, Equiv.apply_symm_apply]⟩
  · rintro ⟨e, he⟩
    exact ⟨{
      toRingEquiv := e
      indexEquiv := (Equiv.ofInjective b b.injective).trans
        ((he.equiv e).trans (Equiv.ofInjective b' b'.injective).symm)
      map_basis := fun i => (Equiv.apply_ofInjective_symm b'.injective
        (he.equiv e (Equiv.ofInjective b b.injective i))).symm }⟩

section Ring

variable (k : Type w) (C : Type u) [Category.{v} C] [Abelian C]
  [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)] [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The class in `Canon.GrothendieckRing` as a multiplicative function of isomorphism classes. -/
def classHom : Skeleton C →* Canon.GrothendieckRing k C where
  toFun s := Canon.GrothendieckRing.classOf k ((fromSkeleton C).obj s)
  map_one' := Canon.GrothendieckRing.classOf_congr k (fromSkeletonToSkeletonIso (𝟙_ C))
  map_mul' _ _ := (Canon.GrothendieckRing.classOf_congr k (fromSkeletonToSkeletonIso _)).trans
    (Canon.GrothendieckRing.classOf_tensor k _ _)

/-- The value of `classHom` at the isomorphism class of an object is the class of the object. -/
theorem classHom_toSkeleton (X : C) :
    classHom k C (toSkeleton X) = Canon.GrothendieckRing.classOf k X :=
  Canon.GrothendieckRing.classOf_congr k (fromSkeletonToSkeletonIso X)

/-- The ring homomorphism from `TensorCat.GrothendieckRing` to `Canon.GrothendieckRing` that keeps
the class of every object. -/
def toOther : TensorCat.GrothendieckRing C →+* Canon.GrothendieckRing k C :=
  TensorCat.GrothendieckRing.liftRingHom (classHom k C) fun S hS => by
    simp only [classHom_toSkeleton]
    exact Canon.GrothendieckRing.classOf_shortExact k hS

/-- The homomorphism `toOther` keeps the class of every object. -/
theorem toOther_mk (X : C) :
    toOther k C (TensorCat.GrothendieckRing.mk X) = Canon.GrothendieckRing.classOf k X :=
  (TensorCat.GrothendieckRing.liftRingHom_mk _ _ X).trans (classHom_toSkeleton k C X)

/-- The additive map from `Canon.GrothendieckRing` to `TensorCat.GrothendieckRing` that sends the
basis element of a simple object to its class. -/
def ofOther : Canon.GrothendieckRing k C →ₗ[ℤ] TensorCat.GrothendieckRing C :=
  (Canon.GrothendieckRing.basis k C).constr ℤ fun s => TensorCat.GrothendieckRing.mk s.rep

/-- The map `ofOther` keeps the class of every object. -/
theorem ofOther_classOf (X : C) :
    ofOther k C (Canon.GrothendieckRing.classOf k X) = TensorCat.GrothendieckRing.mk X := by
  induction X using Canon.induction_simple_quotient with
  | zero hX =>
    rw [Canon.GrothendieckRing.classOf_of_isZero k hX, map_zero,
      TensorCat.GrothendieckRing.mk_eq_zero_of_isZero hX]
  | @step X S _ p _ ih =>
    obtain ⟨e⟩ := Canon.SimpleClass.rep_mk S
    have hS : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    rw [Canon.GrothendieckRing.classOf_of_epi k p, map_add, ih,
      Canon.GrothendieckRing.classOf_simple, ofOther, Module.Basis.constr_basis,
      TensorCat.GrothendieckRing.mk_eq_of_iso e, add_comm]
    exact (TensorCat.GrothendieckRing.mk_shortExact hS).symm

/-- **The two Grothendieck rings** of an abelian monoidal category with objects of finite length
and exact tensor product are isomorphic. -/
def ringEquiv : TensorCat.GrothendieckRing C ≃+* Canon.GrothendieckRing k C where
  toFun := toOther k C
  invFun := ofOther k C
  left_inv x := by
    have h : (ofOther k C).toAddMonoidHom.comp (toOther k C).toAddMonoidHom = AddMonoidHom.id _ :=
      TensorCat.GrothendieckRing.addMonoidHom_ext fun X => by
        simp [toOther_mk, ofOther_classOf]
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : (toOther k C).toAddMonoidHom.toIntLinearMap.comp (ofOther k C) = LinearMap.id :=
      (Canon.GrothendieckRing.basis k C).ext fun s => by
        simp [ofOther, toOther_mk]
    exact LinearMap.congr_fun h x
  map_mul' := map_mul _
  map_add' := map_add _

/-- The isomorphism of the two Grothendieck rings keeps the class of every object. -/
@[simp]
theorem ringEquiv_mk (X : C) :
    ringEquiv k C (TensorCat.GrothendieckRing.mk X) = Canon.GrothendieckRing.classOf k X :=
  toOther_mk k C X

/-- The isomorphism of the two Grothendieck rings carries the set of classes of simple objects onto
the distinguished basis. -/
theorem image_simpleClasses :
    ringEquiv k C '' TensorCat.GrothendieckRing.simpleClasses C =
      Set.range (Canon.GrothendieckRing.basis k C) := by
  ext x
  constructor
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨Canon.SimpleClass.mk X, by rw [ringEquiv_mk, Canon.GrothendieckRing.classOf_simple]⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨s.rep, inferInstance, rfl⟩, by rw [ringEquiv_mk, Canon.GrothendieckRing.classOf_rep]⟩

end Ring

section Equivalence

variable (k : Type w) [Field k] [IsAlgClosed k]
  (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [Canon.IsSemisimpleCategory C]
  [∀ X Y : C, Module.Finite k (X ⟶ Y)] [MonoidalCategory C] [MonoidalPreadditive C]
  (D : Type u') [Category.{v'} D] [Abelian D] [Linear k D] [Canon.IsSemisimpleCategory D]
  [∀ X Y : D, Module.Finite k (X ⟶ Y)] [MonoidalCategory D] [MonoidalPreadditive D]

/-- Two semisimple linear monoidal categories are Grothendieck equivalent in the sense of
`Canon.GrothendieckEquivalent` exactly when they are in the sense of
`TensorCat.IsBasedGrothendieckEquivalent`. -/
theorem grothendieckEquivalent_iff :
    Canon.GrothendieckEquivalent k C D ↔ TensorCat.IsBasedGrothendieckEquivalent C D := by
  have hC : Set.BijOn (ringEquiv k C) (TensorCat.GrothendieckRing.simpleClasses C)
      (Set.range (Canon.GrothendieckRing.basis k C)) :=
    image_simpleClasses k C ▸ (ringEquiv k C).injective.injOn.bijOn_image
  have hD : Set.BijOn (ringEquiv k D) (TensorCat.GrothendieckRing.simpleClasses D)
      (Set.range (Canon.GrothendieckRing.basis k D)) :=
    image_simpleClasses k D ▸ (ringEquiv k D).injective.injOn.bijOn_image
  have hC' := hC.symm (g := (ringEquiv k C).symm)
    ⟨fun x _ => (ringEquiv k C).apply_symm_apply x, fun x _ => (ringEquiv k C).symm_apply_apply x⟩
  have hD' := hD.symm (g := (ringEquiv k D).symm)
    ⟨fun x _ => (ringEquiv k D).apply_symm_apply x, fun x _ => (ringEquiv k D).symm_apply_apply x⟩
  refine (nonempty_basedRingEquiv_iff _ _).trans ⟨fun ⟨e, he⟩ => ?_, fun ⟨e, he⟩ => ?_⟩
  · exact ⟨((ringEquiv k C).trans e).trans (ringEquiv k D).symm, hD'.comp (he.comp hC)⟩
  · exact ⟨((ringEquiv k C).symm.trans e).trans (ringEquiv k D), hD.comp (he.comp hC')⟩

end Equivalence

end Published2.Links.GrothendieckRing
