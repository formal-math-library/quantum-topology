/-
The cellular category and the chains on moduli spaces of surfaces without incoming circles.
-/
import Canon.ChainFactorization.OpenCategory.Proofs.ModuliChains
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Proofs.Extension

/-!
# Surfaces without incoming circles

Costello's cellular chains of surfaces without incoming circles are quasi-isomorphic to the chains
on the moduli spaces of these surfaces, as modules over the categories of open surfaces, which are
quasi-isomorphic too.  This is Lemma 6.1.7 of Costello's paper on topological conformal field
theories and Calabi–Yau categories, for any set of branes, except that disjoint unions of surfaces
with circles are not compared.

## Main definitions

* `FurtherNotions.OpenClosedModuli.DGCatModules`: categories with modules over them.
* `FurtherNotions.OpenClosedModuli.HasQuasiIsomorphism`: quasi-isomorphisms between them.
* `FurtherNotions.OpenClosedModuli.homModules`: modules that are zero or the morphisms to one object.

## Main results

* `FurtherNotions.OpenClosedModuli.quasiIsomorphic_outgoing`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open StatementNotions.OpenModuli
open StatementNotions.OpenModuli.OrientedCategory

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open CircleCapping OpenCategory
open SurfaceFamily (detOrientationTheory orientationTheory isSmooth_orientationTheory)

variable {K : Type u} [Field K] {ι : Type u}

/-- A differential graded symmetric monoidal category with modules over it, which are contravariant
functors to complexes. -/
structure DGCatModules (K : Type u) [Field K] (ι : Type u) : Type (u + 1) where
  /-- The category. -/
  category : DGCat K
  /-- The modules. -/
  module : ι → ContravariantFunctor.{u, u, u, u} K category.carrier

/-- The category `A` with the complexes of morphisms from its objects to the objects `b i` of `B`,
for a differential graded structure `C` of `B`. -/
abbrev morphismsTo {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A] [ChainDGCategory K A]
    [DGSymmetricMonoidalCategory K A] {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
    (C : ChainDGCategory K B) [DGSymmetricMonoidalCategory K B]
    (f : DGSymmetricMonoidalFunctor K A B) (b : ι → B) : DGCatModules K ι :=
  ⟨⟨A⟩, fun i => homFunctor f (b i)⟩

/-- There is a quasi-isomorphism between the categories, and the modules of the first are
quasi-isomorphic to the restrictions of the modules of the second. -/
def HasQuasiIsomorphism (A B : DGCatModules K ι) : Prop :=
  ∃ f : DGSymmetricMonoidalFunctor K A.category.carrier B.category.carrier,
    IsQuasiIsomorphism f ∧
      ∀ i, ∃ r : ContravariantFunctor.Hom (A.module i) (precomp f (B.module i)),
        ∀ a, IsHomologyIso ((A.module i).d a) ((B.module i).d (f.obj a)) (r.app a)

/-- The chains on sieves that a map of categories respects. -/
theorem hasQuasiIsomorphism_map {L : Type u} {S T : StatementNotions.OpenModuli.OrientedCategory L}
    (F : S.Hom T) {d : ℤ} (hF : IsQuasiFullyFaithful (F.chainFunctor K d)) {β : ι → OpenBoundary L}
    {I : ∀ i, S.Sieve (β i)} {J : ∀ i, T.Sieve (β i)}
    (h : ∀ i {α : OpenBoundary L} {n : ℕ} σ,
      ((J i).part α).mem ((F.map α (β i)).toFun n σ) ↔ ((I i).part α).mem σ) (k : ι → ℤ) :
    HasQuasiIsomorphism
      (⟨⟨S.ChainCategory K d⟩, fun i => shiftFunctor ((I i).chains K d) (k i)⟩ : DGCatModules K ι)
      ⟨⟨T.ChainCategory K d⟩, fun i => shiftFunctor ((J i).chains K d) (k i)⟩ :=
  ⟨F.chainFunctor K d, isQuasiIsomorphism_chainFunctor F hF, fun i =>
    ⟨shiftOver (Sieve.map F (h i)) (k i), fun a =>
      isHomologyIso_smul (Sieve.isHomologyIso_map F hF (h i) a) (k i)⟩⟩

open Classical in
/-- All morphisms to `a` at the indices in `p`, and none at the others. -/
def homSummand (A : DGCat K) (a : A.carrier) (p : ι → Prop) (i : ι) :
    Summand (homFunctor (DGSymmetricMonoidalFunctor.id K A.carrier) a) where
  proj _ := if p i then .id else 0
  proj_proj x := by split_ifs <;> rfl
  proj_mem hx := by
    split_ifs
    · exact hx
    · exact zero_mem _
  d_proj x := by split_ifs <;> simp
  proj_act φ x := by split_ifs <;> simp

/-- A category with all morphisms to `a` at the indices in `p`, and none at the others. -/
abbrev homModules (A : DGCat K) (a : A.carrier) (p : ι → Prop) : DGCatModules K ι :=
  ⟨A, fun i => (homSummand A a p i).functor⟩

/-- A quasi-isomorphism of categories respects the modules of morphisms to an object. -/
theorem hasQuasiIsomorphism_homModules {A B : DGCat K}
    {f : DGSymmetricMonoidalFunctor K A.carrier B.carrier} (hf : IsQuasiIsomorphism f)
    (a : A.carrier) (p : ι → Prop) :
    HasQuasiIsomorphism (homModules A a p) (homModules B (f.obj a) p) := by
  refine ⟨f, hf, fun i => ⟨Summand.map _ _ (homTransformation f a) fun a' x => ?_, fun a' =>
    Summand.isHomologyIso_map _ _ _ (hf.2.1 a' a)⟩⟩
  by_cases hp : p i <;> simp [homSummand, hp]

/-- A chain of quasi-isomorphisms of categories respects the modules of morphisms to an object. -/
theorem eqvGen_homModules {A B : DGCat K} (h : QuasiIsomorphic A B) (p : ι → Prop) :
    (∀ a, ∃ b, Relation.EqvGen HasQuasiIsomorphism (homModules A a p) (homModules B b p)) ∧
      ∀ b, ∃ a, Relation.EqvGen HasQuasiIsomorphism (homModules A a p) (homModules B b p) := by
  induction h with
  | rel A B h =>
    obtain ⟨f, hf⟩ := h
    refine ⟨fun a => ⟨_, .rel _ _ (hasQuasiIsomorphism_homModules hf a p)⟩, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := hf.1.2 b
    exact ⟨a, .rel _ _ (hasQuasiIsomorphism_homModules hf a p)⟩
  | refl A => exact ⟨fun a => ⟨a, .refl _⟩, fun a => ⟨a, .refl _⟩⟩
  | symm A B _ h => exact ⟨fun b => (h.2 b).imp fun _ => .symm _ _, fun a => (h.1 a).imp fun _ =>
      .symm _ _⟩
  | trans A B C _ _ h h' =>
    refine ⟨fun a => ?_, fun c => ?_⟩
    · obtain ⟨b, hb⟩ := h.1 a
      exact (h'.1 b).imp fun _ => .trans _ _ _ hb
    · obtain ⟨b, hb⟩ := h'.2 c
      exact (h.2 b).imp fun _ h => .trans _ _ _ h hb

section Ends

variable {A : Type u} [Category.{u} A] [Preadditive A] [Linear K A] [ChainDGCategory K A]
  [DGSymmetricMonoidalCategory K A] {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
  [C : ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]

/-- The module at an index is that of the morphisms to `c`. -/
theorem exists_hom_homSummand {f : DGSymmetricMonoidalFunctor K A B}
    (hf : ∀ a a', Function.Bijective (f.map : (a ⟶ a') → _)) {a : A} {p : ι → Prop} {i : ι} {c : B}
    (h : p i → f.obj a = c) (h' : ¬ p i → ∀ a', Subsingleton (f.obj a' ⟶ c)) :
    ∃ r : ContravariantFunctor.Hom (homSummand (K := K) ⟨A⟩ a p i).functor
        (precomp (.id K A) (homFunctor f c)),
      ∀ a', IsHomologyIso ((homSummand (K := K) ⟨A⟩ a p i).functor.d a')
        ((homFunctor f c).d a') (r.app a') := by
  let S := homSummand (K := K) ⟨A⟩ a p i
  by_cases hp : p i
  · obtain rfl := h hp
    have hS (a' : A) (x : (homFunctor (.id K A) a).obj a') : S.proj a' x = x := by
      simp [S, homSummand, hp]
    refine ⟨⟨fun a' => (homTransformation f a).app a' ∘ₗ S.incl.app a', fun h =>
      (homTransformation f a).app_mem (S.incl.app_mem h), fun x => (homTransformation f a).d_app _,
        fun φ x => (homTransformation f a).app_act φ _⟩, fun a' => .of_bijective ?_ ?_⟩
    · exact LinearMap.ext fun x => (homTransformation f a).d_app _
    · exact (hf a' a).comp ⟨Subtype.val_injective, fun x => ⟨⟨x, S.mem_range.2 (hS a' x)⟩, rfl⟩⟩
  · have hS (a' : A) : Subsingleton (S.functor.obj a') := by
      refine subsingleton_of_forall_eq 0 fun x => Subtype.ext ?_
      rw [← S.mem_range.1 x.2]
      simp [S, homSummand, hp]
    have hc (a' : A) : Subsingleton ((homFunctor f c).obj a') := h' hp a'
    refine ⟨⟨fun _ => 0, fun _ => zero_mem _, fun x => Subsingleton.elim _ _, fun φ x =>
      Subsingleton.elim _ _⟩, fun a' => .of_bijective (LinearMap.ext fun x => Subsingleton.elim _ _)
        ⟨fun x y _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩⟩

/-- The modules of morphisms along a fully faithful functor, if each is zero or that of `a`. -/
theorem hasQuasiIsomorphism_morphismsTo {f : DGSymmetricMonoidalFunctor K A B}
    (hf : ∀ a a', Function.Bijective (f.map : (a ⟶ a') → _)) {a : A} {p : ι → Prop} {b : ι → B}
    (hb : ∀ i, p i → f.obj a = b i) (hb' : ∀ i, ¬ p i → ∀ a', Subsingleton (f.obj a' ⟶ b i)) :
    HasQuasiIsomorphism (homModules ⟨A⟩ a p) (morphismsTo C f b) :=
  ⟨.id K A, ⟨Function.bijective_id, fun _ _ => .of_bijective rfl Function.bijective_id,
    ⟨idSplitting K A⟩⟩, fun i => exists_hom_homSummand hf (hb i) (hb' i)⟩

end Ends

/-- **Without branes** both sides consist of the empty surface. -/
theorem quasiIsomorphic_outgoing_of_isEmpty (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)
    [IsEmpty L] : Relation.EqvGen HasQuasiIsomorphism
    (morphismsTo OpenClosed.chainDGCategory (ChainFactorization.openInclusion K d L) .mk)
    (morphismsTo OpenClosedChains.chainDGCategory (OpenClosedChains.openInclusion K d L) .mk) := by
  have hL (b c : OpenClosedBoundary L) (hb : b.numClosed = 0) (hc : c.numClosed = 0) : b = c := by
    obtain ⟨m, n, s, t⟩ := b
    obtain ⟨m', n', s', t'⟩ := c
    obtain rfl : m = 0 := hb
    obtain rfl : m' = 0 := hc
    obtain rfl : n = 0 := by
      by_contra hn
      exact isEmptyElim (s ⟨0, Nat.pos_of_ne_zero hn⟩)
    obtain rfl : n' = 0 := by
      by_contra hn
      exact isEmptyElim (s' ⟨0, Nat.pos_of_ne_zero hn⟩)
    congr 1 <;> exact Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := (eqvGen_homModules (quasiIsomorphic_moduliChains K d L)
    fun b : OpenClosedBoundary L => b.numClosed = 0).1 (openObj K d (.empty L))
  refine .trans _ _ _ (.symm _ _ (.rel _ _ (hasQuasiIsomorphism_morphismsTo
    (bijective_map_openInclusion K d L) (fun i hi => ?_) fun i hi a =>
      subsingleton_cellChains a.property hi)))
    (.trans _ _ _ hb (.rel _ _ (hasQuasiIsomorphism_morphismsTo
      (OpenClosedChains.bijective_map_openInclusion K d L) (fun i hi => ?_) fun i hi a =>
        OpenClosedChains.subsingleton_hom hi a)))
  · exact congrArg OpenClosed.mk (hL _ _ rfl hi)
  · exact congrArg OpenClosedChains.mk (hL _ _ b.boundary.2 hi)

/-- **The cellular chains of surfaces without incoming circles**, with any outgoing boundaries, are
joined to the chains on the moduli spaces of these surfaces by a finite chain of quasi-isomorphisms
of differential graded symmetric monoidal categories, those of open surfaces, with modules. -/
theorem quasiIsomorphic_outgoing (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u) :
    Relation.EqvGen HasQuasiIsomorphism
    (morphismsTo OpenClosed.chainDGCategory (ChainFactorization.openInclusion K d L) .mk)
    (morphismsTo OpenClosedChains.chainDGCategory (OpenClosedChains.openInclusion K d L) .mk) := by
  obtain hL | ⟨⟨l⟩⟩ := isEmpty_or_nonempty L
  · exact quasiIsomorphic_outgoing_of_isEmpty K d L
  choose β J x y hx hy using fun b => exists_isCapChain_isCaps K d b l
  let T := orientationTheory L
  let D := (Universal.contraction L K d).discSystem
  let k (b : OpenClosedBoundary L) : ℤ := b.numClosed * d
  have hD : Function.Injective D.functor.obj := fun X Y h =>
    ObjectProperty.FullSubcategory.ext (congrArg OpenClosed.mk
      (congrArg Subtype.val (congrArg OrientedCategory.ChainCategory.boundary h)))
  have h₁ : HasQuasiIsomorphism
      (morphismsTo OpenClosed.chainDGCategory (ChainFactorization.openInclusion K d L) .mk)
      ⟨⟨(fillingFlags T).ChainCategory K d⟩, fun b =>
        shiftFunctor ((fillingRims T (J b)).chains K d) (k b)⟩ :=
    ⟨D.functor, ⟨⟨hD, D.surjective_functor_obj⟩, isQuasiFullyFaithful_discSystem, ⟨D.splitting⟩⟩,
      fun b =>
        let ⟨r, _, hr⟩ := (isCellCap_of_isCaps (e := ⟨b⟩) (hy b)).exists_hom
          (bijective_map_openInclusion K d L) (ChainDGCategory.id_mem _)
        ⟨r, hr⟩⟩
  have h₂ : HasQuasiIsomorphism
      (morphismsTo OpenClosedChains.chainDGCategory (OpenClosedChains.openInclusion K d L) .mk)
      ⟨⟨(StatementNotions.OpenModuli.surfaceCategory L).ChainCategory K d⟩, fun b =>
        shiftFunctor ((surfaceRims (detOrientationTheory L) (J b)).classes.chains K d) (k b)⟩ :=
    ⟨ModuliChains.toClasses K d L, ⟨⟨fun ⟨_⟩ ⟨_⟩ h => congrArg _
      (congrArg OrientedCategory.ChainCategory.boundary h),
        ModuliChains.surjective_toClasses_obj K d L⟩,
          ModuliChains.isQuasiFullyFaithful_toClasses K d L,
            ⟨ModuliChains.toClassesSplitting K d L⟩⟩, fun b =>
        let ⟨r, _, hr⟩ := (hx b).isModuliCap.exists_hom
          (OpenClosedChains.bijective_map_openInclusion K d L) (ChainDGCategory.id_mem _)
        ⟨r, hr⟩⟩
  exact .trans _ _ _ (.rel _ _ h₁) (.trans _ _ _ (.symm _ _ (.rel _ _
    (hasQuasiIsomorphism_map (flaggedSurfacesToFlags T)
      (isQuasiFullyFaithful_flaggedSurfacesToFlags d)
        (fun b => flaggedSurfacesToFlags_mem_iff T (J b)) k)))
    (.trans _ _ _ (.rel _ _ (hasQuasiIsomorphism_map (flaggedSurfacesToSurfaces T)
      (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
        (fun b => flaggedSurfacesToSurfaces_mem_iff T (J b)) k))
      (.trans _ _ _ (.rel _ _ (hasQuasiIsomorphism_map (orientedFamilyMap L).functor
        ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
          bijective_classMap_orientedFamilyMap) (fun b => orientedFamilyMap_mem_iff (J b)) k))
        (.symm _ _ (.rel _ _ h₂)))))

end FurtherNotions.OpenClosedModuli

end
