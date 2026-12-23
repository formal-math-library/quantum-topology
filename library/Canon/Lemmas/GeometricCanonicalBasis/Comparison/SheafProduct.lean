import Canon.Lemmas.GeometricCanonicalBasis.Comparison.FunctionPresheaf
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.WeaklyEtaleColimit
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic

/-!
# Products of sheaves on the pro-étale site

Products of sheaves on the pro-étale site of a scheme are exact, because any family of covers of an
affine object has a common refinement.

## Main results

* `exists_affine_forall_hom`: common refinements of covers.
* `ab4StarOfSize_sheafOfModules`: products of sheaves of modules are exact.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {X : Scheme.{u}}

/-- A sieve on an object of the pro-étale site is covering if it is so on all affine objects. -/
lemma mem_topology_of_forall_affine {U : X.ProEt} {S : Sieve U}
    (h : ∀ (V : X.ProEt) (f : V ⟶ U), IsAffine V.left → S.pullback f ∈ Scheme.ProEt.topology X V) :
    S ∈ Scheme.ProEt.topology X U := by
  choose V hV hx _ using fun x : U.left ↦
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  refine (Scheme.ProEt.topology X).transitive (mem_topology_of_opens V (fun x ↦ ⟨x, hx x⟩)
    (.ofArrows _ fun x ↦ proEtOpenι U (V x)) fun x ↦ Sieve.ofArrows_mk _ _ x) S ?_
  rintro Y _ ⟨_, a, _, ⟨x⟩, rfl⟩
  rw [Sieve.pullback_comp]
  exact (Scheme.ProEt.topology X).pullback_stable a (h _ _ (hV x))

/-- Any family of weakly étale covers of an affine scheme by affine schemes has a common
refinement. -/
lemma exists_weaklyEtale_forall_hom {U : Scheme.{u}} [IsAffine U] {ι : Type u} {V : ι → Scheme.{u}}
    [∀ i, IsAffine (V i)] (p : ∀ i, V i ⟶ U) [∀ i, WeaklyEtale (p i)] [∀ i, Surjective (p i)] :
    ∃ (W : Scheme.{u}) (_ : IsAffine W) (q : W ⟶ U), WeaklyEtale q ∧ Surjective q ∧
      ∀ i, ∃ r, r ≫ p i = q := by
  let (i : ι) : Algebra Γ(U, ⊤) Γ(V i, ⊤) := (p i).appTop.hom.toAlgebra
  have h (i : ι) : Spec.map (p i).appTop = (V i).isoSpec.inv ≫ p i ≫ U.isoSpec.hom := by
    rw [Iso.eq_inv_comp]
    exact Scheme.isoSpec_hom_naturality (p i)
  have (i : ι) : Algebra.WeaklyEtale Γ(U, ⊤) Γ(V i, ⊤) := by
    refine (weaklyEtale_SpecMap_iff _ _).1 ?_
    change WeaklyEtale (Spec.map (p i).appTop)
    rw [h]
    infer_instance
  have (i : ι) : Module.FaithfullyFlat Γ(U, ⊤) Γ(V i, ⊤) := by
    have : Surjective (Spec.map (p i).appTop) := by
      rw [h]
      infer_instance
    exact .of_comap_surjective this.surj
  obtain ⟨C, _, _, _, _, hC⟩ := exists_weaklyEtale_forall_algHom
    (R := Γ(U, ⊤)) fun i ↦ Γ(V i, ⊤)
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(U, ⊤) C))
  have : WeaklyEtale f := (weaklyEtale_SpecMap_iff _ _).2 inferInstance
  have : Surjective f := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  refine ⟨Spec (.of C), inferInstance, f ≫ U.isoSpec.inv, inferInstance, inferInstance, fun i ↦ ?_⟩
  obtain ⟨r⟩ := hC i
  have h1 : Spec.map (CommRingCat.ofHom r.toRingHom) ≫ Spec.map (p i).appTop = f := by
    rw [← Spec.map_comp]
    congr 1
    ext x
    exact r.commutes x
  exact ⟨Spec.map (CommRingCat.ofHom r.toRingHom) ≫ (V i).isoSpec.inv, by simp [← h1, h]⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- Any family of covers of an affine object by affine objects has a common refinement. -/
theorem exists_affine_forall_hom {U : X.ProEt} (hU : IsAffine U.left) {ι : Type u}
    {V : ι → X.ProEt} (hV : ∀ i, IsAffine (V i).left) (p : ∀ i, V i ⟶ U)
    (hp : ∀ i, Sieve.generate (Presieve.singleton (p i)) ∈ Scheme.ProEt.topology X U) :
    ∃ (W : X.ProEt) (_ : IsAffine W.left) (q : W ⟶ U),
      Sieve.generate (Presieve.singleton q) ∈ Scheme.ProEt.topology X U ∧
        ∀ i, ∃ r, r ≫ p i = q := by
  have (i : ι) := surjective_of_generate_singleton_mem (p i) hU (hp i)
  obtain ⟨W, hW, f, _, _, hf⟩ := exists_weaklyEtale_forall_hom fun i ↦ (p i).left
  choose r hr using hf
  let q : Scheme.ProEt.mk (f ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk f rfl
  have : Surjective q.left := ‹Surjective f›
  refine ⟨_, hW, q, generate_singleton_mem q hU hW, fun i ↦ ⟨MorphismProperty.Over.homMk (r i) ?_,
    MorphismProperty.Over.Hom.ext (hr i)⟩⟩
  have h2 : (p i).left ≫ U.hom = (V i).hom := Over.w (p i).hom
  exact (congr_arg (r i ≫ ·) h2.symm).trans ((Category.assoc _ _ _).symm.trans
    (congr_arg (· ≫ U.hom) (hr i)))

/-- Elements of a product are families of elements. -/
lemma existsUnique_π_app_eq {ι : Type*} {F : Discrete ι ⥤ Type*} {c : Cone F} (hc : IsLimit c)
    (x : ∀ i, F.obj i) : ∃! y, ∀ i, c.π.app i y = x i := by
  let e := Types.isLimitEquivSections hc
  refine ⟨e.symm ⟨x, ?_⟩, fun i ↦ ?_, fun y hy ↦ ?_⟩
  · rintro ⟨i⟩ ⟨j⟩ ⟨⟨⟨⟩⟩⟩
    exact ConcreteCategory.congr_hom (F.map_id _) _
  · exact Types.isLimitEquivSections_symm_apply hc _ i
  · exact e.eq_symm_apply.2 (Subtype.ext (funext hy))

section Exact

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
  (Φ : 𝒜 ⥤ Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) [Φ.PreservesEpimorphisms]
  [Φ.ReflectsEpimorphisms] {ι : Type u} [HasLimitsOfShape (Discrete ι) 𝒜]
  [PreservesLimitsOfShape (Discrete ι) Φ]

/-- The sections over an object of the pro-étale site. -/
abbrev sectionsFunctor (U : X.ProEt) :
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⥤ Type (u + 1) :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op U) ⋙ forget _

include Φ in
/-- Products are exact in a category with a suitable functor to sheaves on the pro-étale site. -/
theorem hasExactLimitsOfShape_discrete : HasExactLimitsOfShape (Discrete ι) 𝒜 := by
  have : (lim (J := Discrete ι) (C := 𝒜)).PreservesEpimorphisms := ⟨fun {F F'} α _ ↦ by
    refine Φ.epi_of_epi_map ((Sheaf.isLocallySurjective_iff_epi' _ _).1
      ⟨fun {U} s ↦ mem_topology_of_forall_affine fun V f hV ↦ ?_⟩)
    have (i : Discrete ι) : Sheaf.IsLocallySurjective (Φ.map (α.app i)) :=
      (Sheaf.isLocallySurjective_iff_epi' _ _).2 inferInstance
    choose V' hV' p hp t ht using fun i : Discrete ι ↦
      hasEnoughCovers_affineObjects.exists_lift (Φ.map (α.app i)) hV
        ((Φ.map (limit.π F' i)).hom.app (op V) ((Φ.obj (limit F')).obj.map f.op s))
    obtain ⟨W, hW, q, hq, hr⟩ := exists_affine_forall_hom hV (fun i ↦ hV' ⟨i⟩) (fun i ↦ p ⟨i⟩)
      fun i ↦ hp ⟨i⟩
    choose r hr using hr
    refine (Scheme.ProEt.topology X).superset_covering ?_ hq
    rw [Sieve.generate_le_iff]
    rintro _ _ ⟨⟩
    obtain ⟨x, hx, -⟩ := existsUnique_π_app_eq (isLimitOfPreserves (Φ ⋙ sectionsFunctor W)
      (limit.isLimit F)) fun i ↦ (Φ.obj (F.obj i)).obj.map (r i.as).op (t i)
    refine ⟨x, (existsUnique_π_app_eq (isLimitOfPreserves (Φ ⋙ sectionsFunctor W)
      (limit.isLimit F')) fun i ↦ (Φ.map (α.app i)).hom.app (op W)
        ((Φ.obj (F.obj i)).obj.map (r i.as).op (t i))).unique (fun i ↦ ?_) fun i ↦ ?_⟩
    · let P := Φ ⋙ sectionsFunctor W
      rw [← hx]
      exact ConcreteCategory.congr_hom ((P.map_comp _ _).symm.trans
        ((congr_arg P.map (limMap_π α i)).trans (P.map_comp _ _))) x
    · let s' := (Φ.obj (limit F')).obj.map f.op s
      have h1 : (Φ.obj (limit F')).obj.map (q ≫ f).op s = (Φ.obj (limit F')).obj.map q.op s' :=
        ConcreteCategory.congr_hom ((Φ.obj (limit F')).obj.map_comp f.op q.op) s
      have h2 := ConcreteCategory.congr_hom ((Φ.obj (F'.obj i)).obj.map_comp (p i).op (r i.as).op)
        ((Φ.map (limit.π F' i)).hom.app (op V) s')
      rw [← op_comp, hr i.as] at h2
      refine (congr_arg ((Φ.map (limit.π F' i)).hom.app (op W)) h1).trans ?_
      refine (NatTrans.naturality_apply _ _ _).trans (h2.trans ?_)
      exact (congr_arg ((Φ.obj (F'.obj i)).obj.map (r i.as).op) (ht i).symm).trans
        (NatTrans.naturality_apply (Φ.map (α.app i)).hom _ _).symm⟩
  exact hasExactLimitsOfShape_of_preservesEpi (C := 𝒜) (J := Discrete ι)

end Exact

/-- Products of sheaves of modules on the pro-étale site are exact. -/
instance ab4StarOfSize_sheafOfModules (R : Sheaf (Scheme.ProEt.topology X) RingCat.{u + 1}) :
    AB4StarOfSize.{u} (SheafOfModules.{u + 1} R) where
  ofShape ι :=
    have : (SheafOfModules.toSheaf.{u + 1} R).PreservesEpimorphisms := ⟨fun g _ ↦ epi_toSheaf_map g⟩
    have : PreservesLimitsOfShape (Discrete ι)
        (SheafOfModules.toSheaf.{u + 1} R ⋙ sheafToPresheaf _ _) :=
      comp_preservesLimitsOfShape (SheafOfModules.forget R) (PresheafOfModules.toPresheaf R.obj)
    have := preservesLimitsOfShape_of_reflects_of_preserves (J := Discrete ι)
      (SheafOfModules.toSheaf.{u + 1} R) (sheafToPresheaf _ _)
    hasExactLimitsOfShape_discrete (SheafOfModules.toSheaf R)

end ComparisonTheorems.GeometricCanonicalBasis
