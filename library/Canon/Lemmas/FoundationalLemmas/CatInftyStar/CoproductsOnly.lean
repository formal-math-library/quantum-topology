import Canon.AlgebraicTopology.Quasicategory.ExactFunctor
import Canon.Lemmas.CategoryTheory.IdempotentColimit
import Canon.Lemmas.InfinityCat.DiscreteCoproductCriterion
import Canon.Lemmas.InfinityCat.FiniteColimitsNerve
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.SSet.ColimitCoconeNerveCat
import Mathlib.CategoryTheory.Limits.FintypeCat

/-!
# Finite coproducts do not give finite colimits

Let `FinSetOp` be the opposite of a skeleton of the category of finite sets.  It is idempotent
complete with finite colimits.  Its full subcategory on the non-empty sets is idempotent complete
with finite coproducts, the products of non-empty sets, and has no coequalizer of the two points
of the two-element set, as they agree nowhere.  Whether a set is empty is a functor to the truth
values that preserves finite coproducts, since a product is empty when a factor is, and does not
preserve that coequalizer.  So neither for objects nor for morphisms of `Cat_∞^⋆` do finite
coproducts suffice.

## Main results

* `FoundationalLemmas.CoproductsOnly.isIdempotentComplete_nerve_nonempty`,
  `FoundationalLemmas.CoproductsOnly.exists_isColimitCocone_nerve_nonempty`,
  `FoundationalLemmas.CoproductsOnly.not_hasFiniteColimits_nerve_nonempty`.
* `FoundationalLemmas.CoproductsOnly.mapsToColimit_isEmptyFunctor`,
  `FoundationalLemmas.CoproductsOnly.not_isRightExact_isEmptyFunctor`.
-/

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.CoproductsOnly

/-- The opposite of a skeleton of the category of finite sets. -/
abbrev FinSetOp : Type := FintypeCat.Skeleton.{0}ᵒᵖ

/-- The one-point set. -/
abbrev point : FinSetOp := op (FintypeCat.Skeleton.mk 1)

/-- The two-point set. -/
abbrev pair : FinSetOp := op (FintypeCat.Skeleton.mk 2)

/-- The opposite of a point of the two-point set. -/
def pick (b : Fin 2) : pair ⟶ point := Quiver.Hom.op fun _ ↦ ⟨b⟩

/-- The non-empty sets. -/
abbrev NonemptyFinSetOp : Type :=
  ObjectProperty.FullSubcategory fun X : FinSetOp ↦ Nonempty (X ⟶ point)

/-- Finite sets, in their skeleton, have finite limits. -/
instance : Limits.HasFiniteLimits FintypeCat.Skeleton.{0} :=
  ⟨fun _ _ _ ↦ Adjunction.hasLimitsOfShape_of_equivalence FintypeCat.Skeleton.equivalence.functor⟩

/-- Finite sets, in their skeleton, have finite colimits. -/
instance : Limits.HasFiniteColimits FintypeCat.Skeleton.{0} :=
  ⟨fun _ _ _ ↦
    Adjunction.hasColimitsOfShape_of_equivalence FintypeCat.Skeleton.equivalence.functor⟩

/-- Idempotents split in the category of finite sets, hence in its opposite. -/
theorem isIdempotentComplete : CategoryTheory.IsIdempotentComplete FinSetOp :=
  (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).2
    fun _ _ _ ↦ inferInstance

/-- Idempotents split among the non-empty sets: an image of a non-empty set is non-empty. -/
theorem isIdempotentComplete_nonempty : CategoryTheory.IsIdempotentComplete NonemptyFinSetOp := by
  refine ⟨fun X p hp ↦ ?_⟩
  have := isIdempotentComplete
  obtain ⟨Y, i, e, h₁, h₂⟩ := CategoryTheory.IsIdempotentComplete.idempotents_split X.obj p.hom
    (congrArg (·.hom) hp)
  obtain ⟨t⟩ := X.property
  exact ⟨⟨Y, ⟨i ≫ t⟩⟩, ObjectProperty.homMk i, ObjectProperty.homMk e,
    ObjectProperty.hom_ext _ h₁, ObjectProperty.hom_ext _ h₂⟩

/-- The two points of the two-point set agree nowhere. -/
theorem pick_comp_ne (h : point ⟶ point) : pick 0 ≫ h ≠ pick 1 ≫ h := fun e ↦
  absurd (congrArg ULift.down (congrFun (congrArg Quiver.Hom.unop e) ⟨(0 : Fin 1)⟩))
    (by decide : ¬(0 : Fin 2) = 1)

/-- The non-empty sets do not have the coequalizer of the two points. -/
theorem not_hasFiniteColimits_nonempty : ¬ Limits.HasFiniteColimits NonemptyFinSetOp := fun _ ↦ by
  let B : NonemptyFinSetOp := ⟨point, ⟨𝟙 _⟩⟩
  let A : NonemptyFinSetOp := ⟨pair, ⟨pick 0⟩⟩
  let f : A ⟶ B := ObjectProperty.homMk (pick 0)
  let g : A ⟶ B := ObjectProperty.homMk (pick 1)
  obtain ⟨t⟩ := (coequalizer f g).property
  have h := congrArg (fun φ ↦ φ.hom ≫ t) (coequalizer.condition f g)
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc] at h
  exact pick_comp_ne _ h

/-- Legs out of a diagram of dimension `0` are compatible with its edges, which are degenerate. -/
theorem legs_compatible {D : Type} [SmallCategory D] {K : SSet.{0}} [K.HasDimensionLT 1]
    (q : K ⟶ nerve D) {b : D} (β : ∀ k : K _⦋0⦌, nerveEquiv (q.app _ k) ⟶ b) {k k' : K _⦋0⦌}
    (e : SSet.Edge k k') : nerve.homEquiv (e.map q) ≫ β k' = β k := by
  obtain ⟨v, hv⟩ := InfinityCat.DiscreteDiagram.exists_eq_map_const 1 e.edge
  replace hv : K.σ 0 v = e.edge := by
    rw [← hv]
    exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ K.map φ.op v)
      (Subsingleton.elim _ _)
  have hk : k = v :=
    e.src_eq.symm.trans ((congrArg (K.δ 1) hv.symm).trans (SSet.Edge.id v).src_eq)
  have hk' : k' = v :=
    e.tgt_eq.symm.trans ((congrArg (K.δ 0) hv.symm).trans (SSet.Edge.id v).tgt_eq)
  subst hk hk'
  obtain rfl : e = SSet.Edge.id _ := SSet.Edge.ext hv.symm
  rw [SSet.Edge.map_id]
  exact (congrArg (· ≫ β _) (nerve.homEquiv_id _)).trans (Category.id_comp _)

/-- The nerve of the non-empty sets is idempotent complete. -/
theorem isIdempotentComplete_nerve_nonempty :
    SSet.IsIdempotentComplete (nerve NonemptyFinSetOp) := fun p ↦
  (SSet.exists_isColimitCocone_nerve_iff_exists_infinityCat p).2
    ((InfinityCat.hasColimitsOfShape_nerve_nerve_iff.2
      (hasColimitsOfShape_singleObj_zmod_two_iff.{0}.2 isIdempotentComplete_nonempty)) p)

/-- The nerve of the non-empty sets has the colimit of every finite diagram of dimension `0`. -/
theorem exists_isColimitCocone_nerve_nonempty {K : SSet.{0}} [K.Finite] [K.HasDimensionLT 1]
    (p : K ⟶ nerve NonemptyFinSetOp) :
    ∃ c : (SSet.coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := by
  refine (SSet.exists_isColimitCocone_nerve_iff_exists_infinityCat p).2
    (InfinityCat.hasColimitsOfShape_nerve_of_exists_legs (fun q ↦ ?_) p)
  let X : K _⦋0⦌ → FinSetOp := fun k ↦ (nerveEquiv (q.app _ k)).obj
  refine ⟨⟨∐ X, ⟨Sigma.desc fun k ↦ Classical.choice (nerveEquiv (q.app _ k)).property⟩⟩,
    fun k ↦ ObjectProperty.homMk (Sigma.ι X k), fun {k k'} e ↦ ?_, fun b β _ ↦ ?_⟩
  · exact legs_compatible q
      (fun k ↦ (ObjectProperty.homMk (Sigma.ι X k) : nerveEquiv (q.app _ k) ⟶ ⟨∐ X, _⟩)) e
  · refine ⟨ObjectProperty.homMk (Sigma.desc fun k ↦ (β k).hom), fun k ↦ ?_, fun g hg ↦ ?_⟩
    · exact ObjectProperty.hom_ext _ (Sigma.ι_desc _ k)
    · exact ObjectProperty.hom_ext _ (Sigma.hom_ext _ _ fun k ↦
        (congrArg (·.hom) (hg k)).trans (Sigma.ι_desc (fun k ↦ (β k).hom) k).symm)

/-- The nerve of the non-empty sets does not have finite colimits. -/
theorem not_hasFiniteColimits_nerve_nonempty :
    ¬ SSet.HasFiniteColimits (nerve NonemptyFinSetOp) := fun h ↦
  not_hasFiniteColimits_nonempty (InfinityCat.forall_finite_hasColimitsOfShape_nerve_iff.{0, 0}.1
    fun K _ p ↦ (SSet.exists_isColimitCocone_nerve_iff_exists_infinityCat p).1 (h K p))

/-- The nerve of the opposite of finite sets is idempotent complete with finite colimits. -/
theorem isIdempotentComplete_and_hasFiniteColimits_nerve :
    SSet.IsIdempotentComplete (nerve FinSetOp) ∧ SSet.HasFiniteColimits (nerve FinSetOp) :=
  ⟨fun p ↦ (SSet.exists_isColimitCocone_nerve_iff_exists_infinityCat p).2
    ((InfinityCat.hasColimitsOfShape_nerve_nerve_iff.2
      (hasColimitsOfShape_singleObj_zmod_two_iff.{0}.2 isIdempotentComplete)) p),
    fun K _ p ↦ (SSet.exists_isColimitCocone_nerve_iff_exists_infinityCat p).2
      (InfinityCat.hasColimitsOfShape_nerve_of_hasFiniteColimits.{0, 0} K p)⟩

/-- The truth value that a set is empty, that is, that it has no point. -/
def isEmptyFunctor : FinSetOp ⥤ Prop where
  obj X := IsEmpty (X ⟶ point)
  map f := homOfLE fun h ↦ ⟨fun g ↦ h.false (f ≫ g)⟩

/-- Emptiness carries the colimit of every finite diagram of dimension `0` to a colimit. -/
theorem mapsToColimit_isEmptyFunctor {K : SSet.{0}} [K.Finite] [K.HasDimensionLT 1]
    {p : K ⟶ nerve FinSetOp} {c : (SSet.coconeSpace p) _⦋0⦌} (hc : SSet.IsColimitCocone c) :
    SSet.MapsToColimit (nerveMap isEmptyFunctor) c := by
  rw [SSet.mapsToColimit_iff, SSet.isColimitCocone_nerve_iff_infinityCat,
    SSet.coconeCylinder_coconeSpaceMap, SSet.coconeApex_coconeSpaceMap]
  refine InfinityCat.preservesColimitsOfShape_nerveMap_of_legs isEmptyFunctor
    (fun q a α _ hu b β _ ↦ ⟨homOfLE fun ha ↦ ?_, fun _ ↦ Subsingleton.elim _ _,
      fun _ _ ↦ Subsingleton.elim _ _⟩)
    (SSet.coconeCylinder c) (SSet.coconeApex c)
    ((SSet.isColimitCocone_nerve_iff_infinityCat c).1 hc)
  by_contra hb
  have hk : ∀ k : K _⦋0⦌, Nonempty (nerveEquiv (q.app _ k) ⟶ point) := fun k ↦
    not_isEmpty_iff.1 fun hk ↦ hb (leOfHom (β k) hk)
  let γ : ∀ k : K _⦋0⦌, nerveEquiv (q.app _ k) ⟶ point := fun k ↦ Classical.choice (hk k)
  obtain ⟨f, -, -⟩ := hu point γ fun e ↦ legs_compatible q γ e
  exact ha.false f

/-- Emptiness does not preserve finite colimits: the coequalizer of the two points is empty. -/
theorem not_isRightExact_isEmptyFunctor : ¬ SSet.IsRightExact (nerveMap isEmptyFunctor) := fun h ↦
  by
  have : Limits.PreservesFiniteColimits isEmptyFunctor :=
    InfinityCat.preservesFiniteColimits_of_forall_finite_preservesColimitsOfShape_nerveMap
      isEmptyFunctor fun K _ ↦
        (SSet.forall_mapsToColimit_nerve_iff_infinityCat.{0, 0} (nerveMap isEmptyFunctor)).1 h K
  let hQ := isColimitCoforkMapOfIsColimit isEmptyFunctor _
    (coequalizerIsCoequalizer (pick 0) (pick 1))
  have hle : isEmptyFunctor.obj (coequalizer (pick 0) (pick 1)) → isEmptyFunctor.obj point :=
    leOfHom (hQ.desc (Cofork.ofπ (𝟙 (isEmptyFunctor.obj point)) (Subsingleton.elim _ _)))
  refine (hle ⟨fun t ↦ pick_comp_ne (coequalizer.π _ _ ≫ t) ?_⟩).false (𝟙 point)
  rw [← Category.assoc, coequalizer.condition, Category.assoc]

end FoundationalLemmas.CoproductsOnly
