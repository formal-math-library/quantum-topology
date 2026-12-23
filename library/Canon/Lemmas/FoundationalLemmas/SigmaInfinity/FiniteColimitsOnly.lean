import Canon.InfinityCat.RightExact
import Canon.Lemmas.FoundationalLemmas.SpacesBinaryCoproduct
import Canon.Lemmas.InfinityCat.DiscreteDiagram
import Canon.Lemmas.InfinityCat.FiniteColimit
import Canon.Lemmas.InfinityCat.RightAdjointLimits
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Basic

/-!
# Preserving finite colimits is not preserving small colimits

Take the components of a space, the free module on them and then the maps out of a free module of
countable rank.  Each step preserves finite colimits, the last one as a free module is projective.
The composite does not preserve the coproduct of countably many points: the identity of the free
module is no sum of finitely many maps that land in one summand each.

## Main results

* `FoundationalLemmas.SigmaInfinity.exists_isRightExact_not_preservesSmallColimits`: a functor out
  of spaces that is right exact and does not preserve small colimits.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet Limits
  InfinityCat

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

variable (R : Type u) [CommRing R]

/-- The free module of countable rank. -/
abbrev countableFree : ModuleCat.{u} R :=
  (ModuleCat.free R).obj (ULift.{u} ℕ)

/-- The maps out of the free module of countable rank into the free module on a set. -/
def mapsFromCountableFree : Type u ⥤ ModuleCat.{u} (End (countableFree R))ᵐᵒᵖ :=
  ModuleCat.free R ⋙ preadditiveCoyonedaObj (countableFree R)

/-- A free module is projective, so maps out of it preserve finite colimits. -/
theorem preservesFiniteColimits_mapsFromCountableFree :
    PreservesFiniteColimits (mapsFromCountableFree R) := by
  have := (ModuleCat.adj.{u} R).isLeftAdjoint
  have : Projective (countableFree R) :=
    ModuleCat.projective_of_free Finsupp.basisSingleOne
  have : PreservesFiniteColimits (ModuleCat.free.{u} R) :=
    PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _
  have := preservesFiniteColimits_preadditiveCoyonedaObj_of_projective (countableFree R)
  exact comp_preservesFiniteColimits _ _

variable {R} in
/-- The maps into a free module whose images stay, after a map of the bases, in finitely many
summands. -/
def finitelySupported {T : Type u} (φ : T ⟶ ULift.{u} ℕ) :
    Submodule (End (countableFree R))ᵐᵒᵖ ((mapsFromCountableFree R).obj T) where
  carrier := {h | ∃ t : Finset (ULift.{u} ℕ), ∀ x,
    (((show countableFree R ⟶ (ModuleCat.free R).obj T from h) ≫
      (ModuleCat.free R).map φ).hom x).support ⊆ t}
  zero_mem' := ⟨∅, fun x ↦ by
    change (((0 : countableFree R ⟶ (ModuleCat.free R).obj T) ≫
      (ModuleCat.free R).map φ).hom x).support ⊆ (∅ : Finset (ULift.{u} ℕ))
    rw [zero_comp]
    exact Finset.empty_subset _⟩
  add_mem' := by
    rintro a b ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨s ∪ t, fun x ↦ ?_⟩
    change ((((show countableFree R ⟶ (ModuleCat.free R).obj T from a) +
      (show countableFree R ⟶ (ModuleCat.free R).obj T from b)) ≫
        (ModuleCat.free R).map φ).hom x).support ⊆ s ∪ t
    rw [Preadditive.add_comp]
    exact Finsupp.support_add.trans (Finset.union_subset_union (hs x) (ht x))
  smul_mem' := by
    rintro a h ⟨t, ht⟩
    exact ⟨t, fun x ↦ ht (a.unop.hom x)⟩

/-- The nerve of `mapsFromCountableFree` takes no colimit cocone on countably many one-point
sets to a colimit cocone. -/
theorem not_isColimitCocone_comp_mapsFromCountableFree [Nontrivial R]
    {q : InfinityCat.DiscreteDiagram.sset (ULift.{u + 1} (ULift.{u} ℕ)) ⟶ nerve (Type u)}
    (hq : ∀ k, Nonempty (Unique (nerveEquiv (q.app (op ⦋0⦌) k))))
    {h : InfinityCat.DiscreteDiagram.sset (ULift.{u + 1} (ULift.{u} ℕ)) ⊗ Δ[1] ⟶ nerve (Type u)}
    {x : (nerve (Type u)) _⦋0⦌} (hp : ι₀ ≫ h = q) (hc : InfinityCat.IsColimitCocone h x) :
    ¬ InfinityCat.IsColimitCocone (h ≫ nerveMap (mapsFromCountableFree R))
      ((nerveMap (mapsFromCountableFree R)).app _ x) := by
  intro hc'
  classical
  subst hp
  let Γ := mapsFromCountableFree R
  obtain ⟨T, α, rfl, hl, -⟩ := exists_legs_of_cocone.{u, u + 1} h rfl x hc.1
  have hu := (isColimitCocone_nerve_iff_of_legs.{u, u + 1} h rfl hc.1 hl).1 hc
  have hv : (nerveMap Γ).app (op ⦋0⦌) (nerveEquiv.symm T) = nerveEquiv.symm (Γ.obj T) :=
    nerveEquiv.injective rfl
  rw [hv] at hc'
  have hu' := (isColimitCocone_nerve_iff_of_legs.{u, u + 1} (p := (ι₀ ≫ h) ≫ nerveMap Γ) (h ≫ nerveMap Γ)
    (Category.assoc _ _ _).symm hc'.1 (α := fun k ↦ Γ.map (α k))
    (fun k ↦ (congrArg ((nerveMap Γ).app _) (hl k)).trans (nerveMap_app_mk₁ Γ (α k)))).1 hc'
  obtain ⟨φ, hφ, -⟩ := hu (ULift.{u} ℕ) (fun k ↦ ↾fun _ ↦ k.down) (fun {k k'} e ↦ by
    obtain rfl : k = k' := e.src_eq.symm.trans e.tgt_eq
    rfl)
  let ψ : ULift.{u} ℕ ⟶ T := ↾fun n ↦ α ⟨n⟩ (hq ⟨n⟩).some.default
  have hψ : ψ ≫ φ = 𝟙 _ := ConcreteCategory.hom_ext _ _ fun n ↦
    ConcreteCategory.congr_hom (hφ ⟨n⟩) _
  let W := finitelySupported (R := R) φ
  let π : Γ.obj T ⟶ ModuleCat.of _ (Γ.obj T ⧸ W) := ModuleCat.ofHom W.mkQ
  obtain ⟨f, -, hf⟩ := hu' (ModuleCat.of _ (Γ.obj T ⧸ W)) (fun _ ↦ 0)
    (fun e ↦ comp_zero)
  have hπ : ∀ k, Γ.map (α k) ≫ π = 0 := fun k ↦ by
    ext g
    refine (Submodule.Quotient.mk_eq_zero W).2 ⟨{k.down}, fun y ↦ ?_⟩
    change (((ModuleCat.free R).map φ).hom (((ModuleCat.free R).map (α k)).hom
      ((show countableFree R ⟶ _ from g).hom y))).support ⊆ _
    change (Finsupp.mapDomain φ (Finsupp.mapDomain (α k) _)).support ⊆ _
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hn)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
    exact Finset.mem_singleton.2 (ConcreteCategory.congr_hom (hφ k) w)
  have h0 : π = 0 := (hf π hπ).trans (hf 0 fun _ ↦ comp_zero).symm
  obtain ⟨t, ht⟩ := (Submodule.Quotient.mk_eq_zero W).1
    (congrArg (fun m : Γ.obj T ⟶ _ ↦ m.hom ((ModuleCat.free R).map ψ)) h0)
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset t
  refine hn (ht (Finsupp.single n 1) ?_)
  change n ∈ (((ModuleCat.free R).map ψ ≫ (ModuleCat.free R).map φ).hom
    (Finsupp.single n 1)).support
  rw [← Functor.map_comp, hψ, CategoryTheory.Functor.map_id]
  change n ∈ (Finsupp.single n (1 : R)).support
  exact Finsupp.mem_support_iff.2 (Finsupp.single_eq_same.trans_ne one_ne_zero)

/-- Some functor out of spaces is right exact and does not preserve small colimits. -/
theorem exists_isRightExact_not_preservesSmallColimits :
    ∃ (C : SSet.{u + 1}) (_ : Quasicategory C) (_ : Quasicategory infinityCategoryOfSpaces.{u})
      (F : infinityCategoryOfSpaces.{u} ⟶ C),
        InfinityCat.IsRightExact F ∧ ¬ PreservesSmallColimits.{u} F := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let R : Type u := ULift.{u} ℤ
  let Γ := mapsFromCountableFree R
  have hπ : PreservesSmallColimits.{u} componentsMap.{u} :=
    fun K _ p c hc ↦ componentsAdjunction.{u}.mapsToColimit hc
  refine ⟨nerve (ModuleCat.{u} (End (countableFree R))ᵐᵒᵖ), inferInstance, inferInstance,
    componentsMap.{u} ≫ nerveMap Γ, ?_, fun hF ↦ ?_⟩
  · intro K _ h x hc
    have := preservesFiniteColimits_mapsFromCountableFree R
    have h₁ := (preservesSmallColimits_iff componentsMap).1 hπ K (fun _ ↦ inferInstance) h x hc
    have h₂ := preservesColimitsOfShape_nerveMap_of_preservesFiniteColimits.{u, u + 1} Γ K _ _ h₁
    rw [← Category.assoc]
    exact h₂
  · let S := InfinityCat.DiscreteDiagram.sset (ULift.{u + 1} (ULift.{u} ℕ))
    have hS : ∀ n, Small.{u} (S.obj n) := fun _ ↦
      inferInstanceAs (Small.{u} (ULift.{u + 1} (ULift.{u} ℕ)))
    let p : S ⟶ infinityCategoryOfSpaces.{u} := InfinityCat.DiscreteDiagram.hom fun _ ↦
      discreteMap.app _ (nerveEquiv.symm PUnit.{u + 1})
    obtain ⟨h, x, hp, hc⟩ := hasColimitsOfShape_discrete_spaces.{u} (ULift.{u} ℕ) p
    refine not_isColimitCocone_comp_mapsFromCountableFree R (q := p ≫ componentsMap)
      (fun k ↦ ?_) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ componentsMap) hp))
      ((preservesSmallColimits_iff componentsMap).1 hπ S hS h x hc) ?_
    · have e : (p ≫ componentsMap).app (op ⦋0⦌) k = (discreteMap ≫ componentsMap).app (op ⦋0⦌)
          (nerveEquiv.symm PUnit.{u + 1}) :=
        congrArg (componentsMap.app (op ⦋0⦌)) (InfinityCat.DiscreteDiagram.hom_app_zero _ k)
      rw [e, discreteMap_comp_componentsMap]
      exact ⟨Equiv.unique (β := PUnit.{u + 1}) (componentsConstantIso.app PUnit.{u + 1}).toEquiv⟩
    · rw [Category.assoc]
      exact (preservesSmallColimits_iff _).1 hF S hS h x hc

end FoundationalLemmas.SigmaInfinity
