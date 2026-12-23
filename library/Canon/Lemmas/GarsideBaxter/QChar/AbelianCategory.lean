/-
Category O of a Borel algebra as an abelian category.
-/
import Canon.Lemmas.Categorification.ClassGroup
import Canon.Lemmas.GarsideBaxter.QChar.Subquotient
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Category `O` as an abelian category

The objects of category `O` of a Borel algebra are closed under submodules, quotients and finite
direct sums, so they form an abelian category, in which a sequence is exact when it is an exact
sequence of modules.  A direct sum of infinitely many objects lies in `O` when their weights lie
below finitely many weights and each weight occurs in finitely many of them.

## Main definitions

* `GarsideBaxter.QChar.borelCategoryO`: the objects of category `O`.
* `GarsideBaxter.QChar.classO`: the class of an object in the Grothendieck group of this abelian
  category.
-/

open Module QuantumGroup CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open QuantumGroup.QuantumAffine.Borel GarsideBaxter.Borel
open QuantumGroup.QuantumAffine (borel)
open scoped ModuleCat

namespace GarsideBaxter.QChar

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The image of a module spanned by its weight spaces is in the span of the weight spaces. -/
theorem apply_mem_iSup_weightSpace {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W] (hV : (⨆ ω, weightSpace C q V ω) = ⊤)
    (f : V →ₗ[borel C q] W) (v : V) : f v ∈ ⨆ ω, weightSpace C q W ω := by
  obtain ⟨s, w, hw, rfl⟩ := exists_sum_eq hV v
  rw [map_sum]
  exact sum_mem fun ω hω => Submodule.mem_iSup_of_mem ω (apply_mem_weightSpace f (hw ω hω))

/-- The direct sum of two objects of category `O` lies in `O`. -/
theorem isCategoryO_prod {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (borel C q) V] [IsScalarTower ℂ (borel C q) V] [AddCommGroup W] [Module ℂ W]
    [Module (borel C q) W] [IsScalarTower ℂ (borel C q) W] (hV : IsCategoryO C q V)
    (hW : IsCategoryO C q W) : IsCategoryO C q (V × W) := by
  classical
  obtain ⟨S, hS⟩ := hV.2.2
  obtain ⟨T, hT⟩ := hW.2.2
  refine ⟨eq_top_iff.2 fun x _ => ?_, fun ω => ?_, S ∪ T, fun ω hω => ?_⟩
  · rw [← Prod.fst_add_snd x]
    exact add_mem (apply_mem_iSup_weightSpace hV.1 (LinearMap.inl (borel C q) V W) x.1)
      (apply_mem_iSup_weightSpace hW.1 (LinearMap.inr (borel C q) V W) x.2)
  · have := hV.2.1 ω
    have := hW.2.1 ω
    exact Module.Finite.of_injective
      (((LinearMap.fst ℂ V W).restrict fun v hv =>
        apply_mem_weightSpace (LinearMap.fst (borel C q) V W) hv).prod
      ((LinearMap.snd ℂ V W).restrict fun v hv =>
        apply_mem_weightSpace (LinearMap.snd (borel C q) V W) hv))
      fun x y h => Subtype.ext (Prod.ext (congrArg (fun z => (z.1 : V)) h)
        (congrArg (fun z => (z.2 : W)) h))
  · by_cases h : weightSpace C q V ω = ⊥
    · obtain ⟨top, ht, h⟩ := hT ω fun h' => hω ((Submodule.eq_bot_iff _).2 fun x hx => Prod.ext
        ((Submodule.eq_bot_iff _).1 h _
          (apply_mem_weightSpace (LinearMap.fst (borel C q) V W) hx))
        ((Submodule.eq_bot_iff _).1 h' _
          (apply_mem_weightSpace (LinearMap.snd (borel C q) V W) hx)))
      exact ⟨top, Finset.mem_union_right _ ht, h⟩
    · obtain ⟨top, ht, h⟩ := hS ω h
      exact ⟨top, Finset.mem_union_left _ ht, h⟩

/-- The same for modules with the scalars of the Borel algebra. -/
theorem isCategoryO_of_prod {N P : ModuleCat.{0} (borel C q)} (hN : IsCategoryO C q N)
    (hP : IsCategoryO C q P) : IsCategoryO C q (ModuleCat.of (borel C q) (N × P)) :=
  isCategoryO_of_injective (isCategoryO_prod hN hP)
    (f := (LinearMap.id : (N × P) →ₗ[borel C q] N × P)) Function.injective_id

/-- A direct sum of objects of category `O` lies in `O` when their weights lie below finitely many
weights and each weight occurs in finitely many of them. -/
theorem isCategoryO_dfinsupp {κ : Type} {M : κ → ModuleCat.{0} (borel C q)}
    (hO : ∀ k, IsCategoryO C q (M k)) (S : Finset (I → ℂˣ))
    (hS : ∀ k ω, weightSpace C q (M k) ω ≠ ⊥ → ∃ top ∈ S, Below C q ω top)
    (hfin : ∀ ω, {k | weightSpace C q (M k) ω ≠ ⊥}.Finite) :
    IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ k, M k)) := by
  classical
  set V := ModuleCat.of (borel C q) (Π₀ k, M k)
  let incl : ∀ k, M k →ₗ[borel C q] V := fun k => DFinsupp.lsingle (M := fun k => M k) k
  let comp : ∀ k, V →ₗ[borel C q] M k := fun k => DFinsupp.lapply k
  have hcomp : ∀ {ω : I → ℂˣ} {v : V}, v ∈ weightSpace C q V ω → ∀ k, comp k v ≠ 0 →
      weightSpace C q (M k) ω ≠ ⊥ := fun {ω v} hv k hk h =>
    hk ((Submodule.eq_bot_iff _).1 h _ (apply_mem_weightSpace (comp k) hv))
  refine ⟨eq_top_iff.2 fun v _ => ?_, fun ω => ?_, S, fun ω hω => ?_⟩
  · induction v using DFinsupp.induction with
    | h0 => exact Submodule.zero_mem _
    | ha k b f _ _ ih =>
      refine add_mem (?_ : incl k b ∈ _) (ih Submodule.mem_top)
      have hmap : (⨆ ω, weightSpace C q (M k) ω).map ((incl k).restrictScalars ℂ) ≤
          ⨆ ω, weightSpace C q V ω := by
        rw [Submodule.map_iSup]
        exact iSup_mono fun ω => Submodule.map_le_iff_le_comap.2 fun v hv =>
          apply_mem_weightSpace (incl k) hv
      exact hmap ⟨b, (hO k).1 ▸ Submodule.mem_top, rfl⟩
  · let F := (hfin ω).toFinset
    have := fun k : F => (hO k).2.1 ω
    exact Module.Finite.of_injective (R := ℂ) (LinearMap.pi fun k : F =>
      ((comp k).restrictScalars ℂ).restrict
        (fun v (hv : v ∈ weightSpace C q V ω) => apply_mem_weightSpace (comp k) hv))
      fun v w h => Subtype.ext <| DFinsupp.ext fun k => by
        by_cases hk : k ∈ F
        · exact congrArg Subtype.val (congrFun h ⟨k, hk⟩)
        · have hz : ∀ u ∈ weightSpace C q V ω, comp k u = 0 := fun u hu => by_contra fun h0 =>
            hk ((hfin ω).mem_toFinset.2 (hcomp hu k h0))
          exact (hz _ v.2).trans (hz _ w.2).symm
  · obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hω
    obtain ⟨k, hk⟩ : ∃ k, comp k v ≠ 0 := by
      by_contra h
      push Not at h
      exact hv0 (DFinsupp.ext h)
    obtain ⟨top, htop, n, rfl⟩ := hS k ω (hcomp hv k hk)
    exact ⟨_, htop, n, by
      rw [Finset.prod_inv_distrib, rootWeight_natCast, mul_inv_cancel_right]⟩

/-- A finite direct sum of objects of category `O` lies in `O`. -/
theorem isCategoryO_dfinsupp_of_finite {κ : Type} [Finite κ] {M : κ → ModuleCat.{0} (borel C q)}
    (hO : ∀ k, IsCategoryO C q (M k)) : IsCategoryO C q (ModuleCat.of (borel C q) (Π₀ k, M k)) := by
  classical
  have := Fintype.ofFinite κ
  choose S hS using fun k => exists_tops (hO k)
  refine isCategoryO_dfinsupp hO (Finset.univ.biUnion S) (fun k ω hω => ?_) fun ω => Set.toFinite _
  obtain ⟨top, htop, h⟩ := hS k ω hω
  exact ⟨top, Finset.mem_biUnion.2 ⟨k, Finset.mem_univ k, htop⟩, h⟩

variable (C q) in
/-- The objects of category `O` among the modules over the Borel algebra. -/
def borelCategoryO : ObjectProperty (ModuleCat.{0} (borel C q)) := fun V => IsCategoryO C q V

instance : (borelCategoryO C q).IsClosedUnderSubobjects where
  prop_of_mono f _ hY :=
    isCategoryO_of_injective hY ((ModuleCat.mono_iff_injective f).1 inferInstance)

instance : (borelCategoryO C q).IsClosedUnderQuotients where
  prop_of_epi f _ hX :=
    isCategoryO_of_surjective hX ((ModuleCat.epi_iff_surjective f).1 inferInstance)

instance : (borelCategoryO C q).ContainsZero where
  exists_zero := ⟨_, ModuleCat.isZero_of_subsingleton _, isCategoryO_dfinsupp_of_finite
    (M := fun _ : PEmpty => ModuleCat.of (borel C q) PUnit) fun k => k.elim⟩

instance : (borelCategoryO C q).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    classical
    have := Fintype.ofFinite J
    rintro X ⟨p⟩
    let f : X →ₗ[borel C q] ModuleCat.of (borel C q) (Π₀ j : J, p.diag.obj ⟨j⟩) :=
      (DFinsupp.linearEquivFunOnFintype (R := borel C q)
        (M := fun j : J => p.diag.obj ⟨j⟩)).symm.toLinearMap ∘ₗ
        LinearMap.pi fun j : J => (p.π.app ⟨j⟩).hom
    refine isCategoryO_of_injective
      (isCategoryO_dfinsupp_of_finite fun j : J => p.prop_diag_obj ⟨j⟩) (f := f) fun x y h => ?_
    refine Concrete.isLimit_ext p.diag p.isLimit _ _ fun j => ?_
    exact congrFun ((DFinsupp.linearEquivFunOnFintype (R := borel C q)
        (M := fun j : J => p.diag.obj ⟨j⟩)).symm.injective h) j.as⟩

/-- Kernels in category `O` are those of modules. -/
instance : PreservesFiniteLimits (borelCategoryO C q).ι :=
  ((borelCategoryO C q).ι.preservesFiniteLimits_tfae.out 2 3).1 fun _ _ f =>
    (borelCategoryO C q).preservesKernels_ι f

/-- Cokernels in category `O` are those of modules. -/
instance : PreservesFiniteColimits (borelCategoryO C q).ι :=
  ((borelCategoryO C q).ι.preservesFiniteColimits_tfae.out 2 3).1 fun _ _ f =>
    (borelCategoryO C q).preservesCokernels_ι f

/-- The class of an object of category `O` in its Grothendieck group. -/
noncomputable def classO {V : ModuleCat.{0} (borel C q)} (hV : IsCategoryO C q V) :
    GrothendieckClassGroup (borelCategoryO C q).FullSubcategory :=
  grothendieckClass (⟨V, hV⟩ : (borelCategoryO C q).FullSubcategory)

/-- The class is additive on exact sequences of modules. -/
theorem classO_add_of_exact {N V P : ModuleCat.{0} (borel C q)} (hN : IsCategoryO C q N)
    (hV : IsCategoryO C q V) (hP : IsCategoryO C q P) (f : N →ₗ[borel C q] V)
    (g : V →ₗ[borel C q] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : Function.Exact f g) : classO hV = classO hN + classO hP := by
  let S : ShortComplex (borelCategoryO C q).FullSubcategory :=
    .mk (X₁ := ⟨N, hN⟩) (X₂ := ⟨V, hV⟩) (X₃ := ⟨P, hP⟩)
      ((borelCategoryO C q).homMk (ModuleCat.ofHom f))
      ((borelCategoryO C q).homMk (ModuleCat.ofHom g))
      (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext hex.apply_apply_eq_zero)))
  have hS : S.ShortExact := by
    refine .mk' ((S.exact_map_iff_of_faithful (borelCategoryO C q).ι).1
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hex)) ?_ ?_
    · exact (borelCategoryO C q).ι.mono_of_mono_map ((ModuleCat.mono_iff_injective _).2 hf)
    · exact (borelCategoryO C q).ι.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 hg)
  exact grothendieckClass_of_shortExact hS

end GarsideBaxter.QChar
