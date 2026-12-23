import Canon.Lemmas.Checks.IdealPointModel
import Canon.Lemmas.ClassicalLanglands.CurveBridge.QuasiCompact
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.Centres
import Mathlib.AlgebraicGeometry.Birational.RationalMap

/-!
# Isomorphisms of nodal curves and of their function fields

An isomorphism of the function fields of two curves comes from an isomorphism of the curves if it
takes the places at each point to the places at a point.

## Main definitions

* `FurtherNotions.StableMap.IsFunctionPullback`: the pullback of rational functions.

## Main results

* `FurtherNotions.StableMap.IsFunctionPullback.placeMap_image`: the places at a point are pulled back
  along isomorphisms.
* `FurtherNotions.StableMap.exists_isFunctionPullback_of_le`: morphisms from homomorphisms of function
  fields.
* `FurtherNotions.StableMap.IsNodalCurve.exists_iso`: isomorphisms from isomorphisms of function fields.
-/

open CategoryTheory AlgebraicGeometry AlgebraicSet Checks.IdealPointModel
open ClassicalLanglands.CurveBridge

noncomputable section

namespace FurtherNotions.StableMap

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y] {f : X ⟶ Spec (.of ℂ)}
  {g : Y ⟶ Spec (.of ℂ)}

/-- A homomorphism of function fields is the pullback of rational functions along a morphism. -/
def IsFunctionPullback (e : X ⟶ Y) (σ : Y.functionField →+* X.functionField) : Prop :=
  X.fromSpecStalk (genericPoint X) ≫ e =
    Spec.map (CommRingCat.ofHom σ) ≫ Y.fromSpecStalk (genericPoint Y)

/-- The generic point of an integral scheme is dense. -/
theorem isDominant_fromSpecStalk_genericPoint :
    IsDominant (X.fromSpecStalk (genericPoint X)) := ⟨by
  refine Dense.mono (s₁ := {genericPoint X}) ?_ (dense_iff_closure_eq.2 (genericPoint_spec X))
  rw [Scheme.range_fromSpecStalk]
  exact Set.singleton_subset_iff.2 (specializes_refl _)⟩

/-- A morphism of integral separated schemes is determined by the pullback of rational functions. -/
theorem IsFunctionPullback.unique [Y.IsSeparated] {σ : Y.functionField →+* X.functionField}
    {d e : X ⟶ Y} (hd : IsFunctionPullback d σ) (he : IsFunctionPullback e σ) : d = e :=
  have := isDominant_fromSpecStalk_genericPoint (X := X)
  ext_of_isDominant (X.fromSpecStalk (genericPoint X)) (hd.trans he.symm)

/-- Regular functions are pulled back as rational functions. -/
theorem IsFunctionPullback.apply_algebraMap {e : X ⟶ Y} {σ : Y.functionField →+* X.functionField}
    (h : IsFunctionPullback e σ) (x : X) (a : Y.presheaf.stalk (e x)) :
    σ (algebraMap _ Y.functionField a) = algebraMap _ X.functionField (e.stalkMap x a) := by
  let φ : Y.functionField ⟶ X.functionField := CommRingCat.ofHom σ
  have : Y.presheaf.stalkSpecializes (genericPoint_specializes (e x)) ≫ φ =
      e.stalkMap x ≫ X.presheaf.stalkSpecializes (genericPoint_specializes x) := by
    apply Spec.map_injective
    rw [← cancel_mono (Y.fromSpecStalk (e x)), Spec.map_comp, Spec.map_comp, Category.assoc,
      Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk, ← Category.assoc,
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact h.symm
  exact congr($this a)

/-- Constants are pulled back to constants. -/
theorem IsFunctionPullback.apply_constant {e : X ⟶ Y} (he : e ≫ g = f)
    {σ : Y.functionField →+* X.functionField} (h : IsFunctionPullback e σ) (c : ℂ) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra g
    σ (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  let φ : Y.functionField ⟶ X.functionField := CommRingCat.ofHom σ
  have : CommRingCat.ofHom (algebraMap ℂ Y.functionField) ≫ φ =
      CommRingCat.ofHom (algebraMap ℂ X.functionField) := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← fromSpecStalk_genericPoint_comp f, ← fromSpecStalk_genericPoint_comp g,
      ← he, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ g) h.symm
  exact congr($this c)

/-- Rational functions are pulled back along isomorphisms. -/
theorem exists_isFunctionPullback (e : X ≅ Y) (he : e.hom ≫ g = f) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra g
    ∃ σ : Y.functionField ≃ₐ[ℂ] X.functionField, IsFunctionPullback e.hom (σ : _ →+* _) := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  have hgen : e.hom (genericPoint X) = genericPoint Y := genericPoint_eq_of_isOpenImmersion e.hom
  let ψ : Y.functionField ≅ X.functionField :=
    Y.presheaf.stalkCongr (.of_eq hgen.symm) ≪≫ asIso (e.hom.stalkMap (genericPoint X))
  have hψ' : ψ.hom = Y.presheaf.stalkSpecializes (specializes_of_eq hgen) ≫
    e.hom.stalkMap (genericPoint X) := rfl
  have hψ : IsFunctionPullback e.hom ψ.hom.hom := by
    change _ = Spec.map ψ.hom ≫ _
    rw [hψ', Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  exact ⟨AlgEquiv.ofRingEquiv (f := ψ.commRingCatIsoToRingEquiv) (hψ.apply_constant he), hψ⟩

/-- The maximal ideal of the image of a place. -/
theorem apply_mem_placeMap_nonunits_iff {K L : Type} [Field K] [Field L] [Algebra ℂ K]
    [Algebra ℂ L] (e : K ≃ₐ[ℂ] L) (P : Place ℂ K) (z : K) :
    e z ∈ (placeMap e P).ring.nonunits ↔ z ∈ P.ring.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, ← map_inv₀,
    apply_mem_placeMap_ring_iff, map_eq_zero]

/-- The places at a point are pulled back along isomorphisms. -/
theorem IsFunctionPullback.placeMap_image (e : X ≅ Y) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra g
    ∀ σ : Y.functionField ≃ₐ[ℂ] X.functionField, IsFunctionPullback e.hom (σ : _ →+* _) → ∀ x,
      placeMap σ '' placesAt g (e.hom x) = placesAt f x := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  intro σ hσ x
  have key (w : Place ℂ Y.functionField) :
      placeMap σ w ∈ placesAt f x ↔ w ∈ placesAt g (e.hom x) := by
    have h (a) : σ (algebraMap _ Y.functionField a) = algebraMap _ X.functionField _ :=
      hσ.apply_algebraMap x a
    refine ⟨fun hw a => ?_, fun hw b => ?_⟩
    · rw [← apply_mem_placeMap_ring_iff σ, ← apply_mem_placeMap_nonunits_iff σ, h]
      exact ⟨(hw _).1, fun ha => (hw _).2 (map_mem_nonunits_iff _ _ |>.2 ha)⟩
    · obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.stalkMap x)).2 b
      rw [← h, apply_mem_placeMap_ring_iff, apply_mem_placeMap_nonunits_iff]
      exact ⟨(hw _).1, fun ha => (hw _).2 (map_mem_nonunits_iff _ _ |>.1 ha)⟩
  ext v
  obtain ⟨w, rfl⟩ := (placeMap_bijective σ).2 v
  rw [key, (placeMap_bijective σ).1.mem_set_image]

/-- A homomorphism of function fields comes from a morphism if it takes the functions that are
regular at some point to functions that are regular at a given point. -/
theorem exists_isFunctionPullback_of_le [Y.IsSeparated] [LocallyOfFiniteType g]
    {σ : Y.functionField →+* X.functionField}
    (hσ : letI := functionFieldAlgebra f
      letI := functionFieldAlgebra g
      ∀ c : ℂ, σ (algebraMap ℂ Y.functionField c) = algebraMap ℂ X.functionField c)
    (h : ∀ x : X, ∃ y : Y, ∀ a : Y.presheaf.stalk y, σ (algebraMap _ Y.functionField a) ∈
      (algebraMap (X.presheaf.stalk x) X.functionField).range) :
    ∃ e : X ⟶ Y, e ≫ g = f ∧ IsFunctionPullback e σ := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  let φ : Y.functionField ⟶ X.functionField := CommRingCat.ofHom σ
  let l : Spec X.functionField ⟶ Y := Spec.map φ ≫ Y.fromSpecStalk (genericPoint Y)
  have hl : l ≫ g = X.fromSpecStalk (genericPoint X) ≫ f := by
    rw [Category.assoc, fromSpecStalk_genericPoint_comp g, fromSpecStalk_genericPoint_comp f,
      ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hσ))
  let r : X.RationalMap Y := .ofFunctionField f g l hl
  have hι {U : X.Opens} {x : X} (hx : x ∈ U) (hg : genericPoint X ∈ U) :
      U.fromSpecStalkOfMem _ hg =
        Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫
          U.fromSpecStalkOfMem x hx := by
    rw [← cancel_mono U.ι, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
  have hr : r.domain = ⊤ := top_unique fun x _ => by
    obtain ⟨y, hy⟩ := h x
    obtain ⟨ψ, hψ⟩ := exists_comp_stalkSpecializes_eq (x := x)
      (Y.presheaf.stalkSpecializes (genericPoint_specializes y) ≫ φ) (by
        rintro _ ⟨a, rfl⟩
        exact hy a)
    let m : Spec (X.presheaf.stalk x) ⟶ Y := Spec.map ψ ≫ Y.fromSpecStalk y
    have hm : Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x)) ≫ m = l := by
      rw [← Category.assoc, ← Spec.map_comp, hψ, Spec.map_comp, Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    have hmf : m ≫ g = X.fromSpecStalk x ≫ f := by
      have : IsDominant (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) :=
        ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
          (((RingHom.injective_iff_ker_eq_bot _).1
            (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)).le.trans bot_le)⟩
      refine ext_of_isDominant
        (Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))) ?_
      rw [← Category.assoc, hm, hl, ← Category.assoc,
        Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    refine Scheme.RationalMap.mem_domain.2 ⟨.ofFromSpecStalk f g m hmf,
      Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _,
      Scheme.RationalMap.eq_of_fromFunctionField_eq _ _ ?_⟩
    rw [Scheme.RationalMap.fromFunctionField_ofFunctionField, ← hm]
    refine (congrArg (· ≫ _)
      (hι (Scheme.PartialMap.mem_domain_ofFromSpecStalk f g m hmf) _)).trans ?_
    rw [Category.assoc]
    exact congrArg _ (Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk f g m hmf)
  have hd : ⊤ = r.toPartialMap.domain := hr.symm
  let e : X ⟶ Y := (X.topIso.inv ≫ (X.isoOfEq hd).hom) ≫ r.toPartialMap.hom
  have he : X.fromSpecStalk (genericPoint X) ≫ e = l := by
    have hl' : r.toPartialMap.toRationalMap.fromFunctionField = l := by
      rw [Scheme.RationalMap.toRationalMap_toPartialMap]
      exact Scheme.RationalMap.fromFunctionField_ofFunctionField f g l hl
    rw [← hl', ← Category.assoc]
    refine congrArg (· ≫ r.toPartialMap.hom) ?_
    rw [← cancel_mono r.toPartialMap.domain.ι, Category.assoc, Category.assoc,
      Scheme.isoOfEq_hom_ι, Scheme.Opens.fromSpecStalkOfMem_ι]
    exact (congrArg _ X.topIso.inv_hom_id).trans (Category.comp_id _)
  have := isDominant_fromSpecStalk_genericPoint (X := X)
  refine ⟨e, ext_of_isDominant (X.fromSpecStalk (genericPoint X)) ?_, he⟩
  rw [← Category.assoc, he, hl]

/-- Morphisms whose pullbacks of rational functions are inverse to each other are inverse. -/
theorem IsFunctionPullback.comp_eq_id [X.IsSeparated] {d : Y ⟶ X} {e : X ⟶ Y}
    {σ : Y.functionField →+* X.functionField} {τ : X.functionField →+* Y.functionField}
    (he : IsFunctionPullback e σ) (hd : IsFunctionPullback d τ) (h : ∀ z, σ (τ z) = z) :
    e ≫ d = 𝟙 X := by
  let φ : Y.functionField ⟶ X.functionField := CommRingCat.ofHom σ
  let ψ : X.functionField ⟶ Y.functionField := CommRingCat.ofHom τ
  have hψ : ψ ≫ φ = 𝟙 _ := CommRingCat.hom_ext (RingHom.ext h)
  have he : X.fromSpecStalk (genericPoint X) ≫ e =
    Spec.map φ ≫ Y.fromSpecStalk (genericPoint Y) := he
  have hd : Y.fromSpecStalk (genericPoint Y) ≫ d =
    Spec.map ψ ≫ X.fromSpecStalk (genericPoint X) := hd
  have := isDominant_fromSpecStalk_genericPoint (X := X)
  refine ext_of_isDominant (X.fromSpecStalk (genericPoint X)) ?_
  rw [← Category.assoc, he, Category.assoc, hd, ← Category.assoc, ← Spec.map_comp, hψ,
    Spec.map_id, Category.id_comp, Category.comp_id]

/-- **Isomorphisms of nodal curves are isomorphisms of their function fields** that take the places
at each point to the places at a point. -/
theorem IsNodalCurve.exists_iso (hf : IsNodalCurve f) (hg : IsNodalCurve g) :
    letI := functionFieldAlgebra f
    letI := functionFieldAlgebra g
    ∀ σ : Y.functionField ≃ₐ[ℂ] X.functionField,
      (∀ y, IsClosed {y} → ∃ x, placeMap σ '' placesAt g y = placesAt f x) →
      ∃ e : X ≅ Y, e.hom ≫ g = f ∧ IsFunctionPullback e.hom (σ : _ →+* _) := by
  let _ := functionFieldAlgebra f
  let _ := functionFieldAlgebra g
  intro σ hσ
  have := hf.isProper
  have := hg.isProper
  have : X.IsSeparated := ⟨by rw [← Limits.terminal.comp_from f]; infer_instance⟩
  have : Y.IsSeparated := ⟨by rw [← Limits.terminal.comp_from g]; infer_instance⟩
  -- the local rings at points whose places correspond
  have key {x : X} {y : Y} (hy : IsClosed {y}) (h : placeMap σ '' placesAt g y = placesAt f x)
      (z : Y.functionField) : z ∈ (algebraMap (Y.presheaf.stalk y) Y.functionField).range ↔
        σ z ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range := by
    obtain ⟨w, hw⟩ := hg.nonempty_placesAt hy
    have hx : IsClosed {x} := hf.isClosed_singleton_of_mem _ (h.le ⟨w, hw, rfl⟩)
    rw [hg.mem_range_iff hy, hf.mem_range_iff hx, ← h]
    refine exists_congr fun c => ?_
    rw [Set.forall_mem_image]
    refine forall₂_congr fun v _ => ?_
    rw [← apply_mem_placeMap_nonunits_iff σ, map_sub, AlgEquiv.commutes]
  have hx (x : X) (hx : IsClosed {x}) :
      ∃ y, IsClosed {y} ∧ placeMap σ '' placesAt g y = placesAt f x := by
    obtain ⟨v, hv⟩ := hf.nonempty_placesAt hx
    obtain ⟨w, rfl⟩ := (placeMap_bijective σ).2 v
    obtain ⟨y, hy, -⟩ := hg.existsUnique_mem_placesAt w
    have hyc := hg.isClosed_singleton_of_mem w hy
    obtain ⟨x', h'⟩ := hσ y hyc
    obtain rfl := (hf.existsUnique_mem_placesAt (placeMap σ w)).unique hv (h'.le ⟨w, hy, rfl⟩)
    exact ⟨y, hyc, h'⟩
  obtain ⟨e, he, hσe⟩ := exists_isFunctionPullback_of_le (f := f) (g := g) (σ := σ) σ.commutes
    fun x => by
      by_cases hxc : IsClosed {x}
      · obtain ⟨y, hy, h⟩ := hx x hxc
        exact ⟨y, fun a => (key hy h _).1 ⟨a, rfl⟩⟩
      · exact ⟨genericPoint Y, fun a => surjective_algebraMap_stalk_iff.2
          (not_not.1 fun hne => hxc ((hf.isClosed_singleton_iff x).2 hne)) _⟩
  obtain ⟨d, hd, hσd⟩ := exists_isFunctionPullback_of_le (f := g) (g := f) (σ := σ.symm)
    σ.symm.commutes fun y => by
      by_cases hyc : IsClosed {y}
      · obtain ⟨x, h⟩ := hσ y hyc
        exact ⟨x, fun a => (key hyc h _).2 ⟨a, (σ.apply_symm_apply _).symm⟩⟩
      · exact ⟨genericPoint X, fun a => surjective_algebraMap_stalk_iff.2
          (not_not.1 fun hne => hyc ((hg.isClosed_singleton_iff y).2 hne)) _⟩
  exact ⟨⟨e, d, hσe.comp_eq_id hσd σ.apply_symm_apply, hσd.comp_eq_id hσe σ.symm_apply_apply⟩,
    he, hσe⟩

end FurtherNotions.StableMap
