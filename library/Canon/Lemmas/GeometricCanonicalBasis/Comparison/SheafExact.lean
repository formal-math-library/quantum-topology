import Canon.Lemmas.GeometricCanonicalBasis.Comparison.ProetaleSheaf
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafProduct
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Sheaf

/-!
# Exact sequences of sheaves on the pro-étale site

Every affine object of the pro-étale site has a cover by an affine object over which all étale
covers split. So exactness of sequences of sheaves can be checked on these objects.

## Main results

* `exists_affine_hasEtaleSections`: covers over which all étale covers split.
* `isIso_sheafifyLift`: a sheaf is determined by its sections over affine objects.
* `exact_algebraSheaf`, `exact_functionSheaf`: exact sequences of sheaves that functors on algebras
  and on rings give.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry StatementNotions

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The condition on étale covers is invariant under isomorphisms of rings. -/
theorem hasEtaleSections_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B] [HasEtaleSections A]
    (e : A ≃+* B) : HasEtaleSections B where
  nonempty_algHom E _ _ _ _ := by
    let : Algebra A B := e.toRingHom.toAlgebra
    let : Algebra A E := ((algebraMap B E).comp e.toRingHom).toAlgebra
    have : IsScalarTower A B E := .of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.Etale A B := .of_equiv (A := A) (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)
    have : Algebra.Etale A E := .comp A B E
    have : Module.FaithfullyFlat A B :=
      .of_linearEquiv _ _ (AlgEquiv.ofRingEquiv (R := A) (f := e) fun _ ↦ rfl).symm.toLinearEquiv
    have : Module.FaithfullyFlat A E := .trans A B E
    obtain ⟨s⟩ := HasEtaleSections.nonempty_algHom (C := A) E
    exact ⟨⟨e.toRingHom.comp s.toRingHom, fun b ↦ by
      obtain ⟨a, rfl⟩ := e.surjective b
      exact congr_arg e (s.commutes a)⟩⟩

/-- A sequence of abelian sheaves is exact if it is exact locally. -/
theorem exact_of_forall_imageSieve_mem {C : Type (u + 1)} [Category.{u} C]
    {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u + 1}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {S : ShortComplex (Sheaf J AddCommGrpCat.{u + 1})}
    (h : ∀ (U : C) (y : S.X₂.obj.obj (op U)), S.g.hom.app _ y = 0 →
      Presheaf.imageSieve S.f.hom y ∈ J U) : S.Exact := by
  refine S.exact_iff_epi_toCycles.2 ((Sheaf.isLocallySurjective_iff_epi' _ _).1 ⟨fun {U} z ↦ ?_⟩)
  have h1 : S.iCycles.hom ≫ S.g.hom = 0 := Sheaf.hom_ext_iff.1 S.iCycles_g
  have h2 : S.toCycles.hom ≫ S.iCycles.hom = S.f.hom := Sheaf.hom_ext_iff.1 S.toCycles_i
  refine J.superset_covering ?_ (h U (S.iCycles.hom.app _ z)
    (ConcreteCategory.congr_hom (congr_arg (fun f ↦ f.app (op U)) h1) z))
  rintro V i ⟨t, ht⟩
  refine ⟨t, EtaleCohomology.hom_app_injective S.iCycles V ?_⟩
  rw [NatTrans.naturality_apply, ← ht, ← h2]
  rfl

variable {X : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
/-- Every affine object of the pro-étale site has a cover by an affine object over which all étale
covers split. -/
theorem exists_affine_hasEtaleSections {U : X.ProEt} (hU : IsAffine U.left) :
    ∃ (W : X.ProEt) (_ : IsAffine W.left) (q : W ⟶ U),
      Sieve.generate (Presieve.singleton q) ∈ Scheme.ProEt.topology X U ∧
        HasEtaleSections Γ(W.left, ⊤) := by
  obtain ⟨C, _, _, _, _, hC⟩ := exists_hasEtaleSections Γ(U.left, ⊤)
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(U.left, ⊤) C))
  have : WeaklyEtale f := (weaklyEtale_SpecMap_iff _ _).2 (weaklyEtale_of_ind_etaleAlgebras hC)
  have : Surjective f := ⟨PrimeSpectrum.comap_surjective_of_faithfullyFlat⟩
  let q : Scheme.ProEt.mk ((f ≫ U.left.isoSpec.inv) ≫ U.hom) ⟶ U :=
    MorphismProperty.Over.homMk (f ≫ U.left.isoSpec.inv) rfl
  have hW : IsAffine (Scheme.ProEt.mk ((f ≫ U.left.isoSpec.inv) ≫ U.hom)).left :=
    inferInstanceAs (IsAffine (Spec _))
  have : Surjective q.left := inferInstanceAs (Surjective (f ≫ U.left.isoSpec.inv))
  exact ⟨_, hW, q, generate_singleton_mem q hU hW,
    hasEtaleSections_of_ringEquiv (Scheme.ΓSpecIso (.of C)).symm.commRingCatIsoToRingEquiv⟩

/-- A sheaf is the associated sheaf of a presheaf with the same sections over affine objects. -/
theorem isIso_sheafifyLift {P : X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    {F : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}} {φ : P ⟶ F.obj}
    (h : ∀ U : X.ProEt, IsAffine U.left → Function.Bijective (φ.app (op U))) :
    IsIso (((sheafificationAdjunction _ _).homEquiv P F).symm φ) := by
  have hφ : (Scheme.ProEt.topology X).W φ := by
    refine ((Scheme.ProEt.topology X).W_iff_isLocallyBijective _).2 ⟨⟨fun {U} t t' h' ↦ ?_⟩,
      ⟨fun {U} s ↦ ?_⟩⟩ <;> refine mem_topology_of_forall_affine fun V f hV ↦ ?_
    · rw [Sieve.pullback_eq_top_of_mem]
      · exact GrothendieckTopology.top_mem _ _
      · refine (h V hV).1 ?_
        rw [NatTrans.naturality_apply, h', NatTrans.naturality_apply]
    · rw [Sieve.pullback_eq_top_of_mem]
      · exact GrothendieckTopology.top_mem _ _
      · exact (h V hV).2 _
  refine ((Scheme.ProEt.topology X).W_sheafToPresheaf_map_iff_isIso _).1 ?_
  rw [← toSheafify_sheafifyLift _ φ F.property] at hφ
  exact MorphismProperty.of_precomp (W' := (Scheme.ProEt.topology X).W) _
    (toSheafify _ P) _ ((Scheme.ProEt.topology X).W_toSheafify _) hφ

section Algebra

variable {k : Type u} [CommRing k] {Φ : X.ProEtᵒᵖ ⥤ CommAlgCat.{u} k}

instance : (algebraSheaf Φ).Additive := by
  unfold algebraSheaf
  infer_instance

instance : (algebraSheaf Φ).PreservesMonomorphisms := by
  unfold algebraSheaf
  infer_instance

variable {F G H : CommAlgCat.{u} k ⥤ AddCommGrpCat.{u + 1}} {f : F ⟶ G} {g : G ⟶ H}

/-- Functors on algebras give an exact sequence of sheaves if they are exact on the rings of
functions over which all étale covers split. -/
theorem exact_algebraSheaf (e : Φ ⋙ forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ≅
      (Scheme.ProEt.forget X ⋙ Over.forget X).op ⋙ Scheme.Γ) (hfg : f ≫ g = 0)
    (hG : HasWeaklyEtaleDescent G) (hH : HasWeaklyEtaleDescent H)
    (h : ∀ U : X.ProEt, IsAffine U.left → HasEtaleSections Γ(U.left, ⊤) →
      Function.Exact (f.app (Φ.obj (op U))) (g.app (Φ.obj (op U)))) :
    (ShortComplex.mk ((algebraSheaf Φ).map f) ((algebraSheaf Φ).map g)
      (by rw [← Functor.map_comp, hfg, Functor.map_zero])).Exact := by
  refine exact_of_forall_imageSieve_mem fun U y hy ↦ ?_
  refine mem_topology_of_forall_affine fun V i hV ↦ ?_
  obtain ⟨W, hW, q, hq, hW'⟩ := exists_affine_hasEtaleSections hV
  refine (Scheme.ProEt.topology X).superset_covering ?_ hq
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨⟩
  obtain ⟨z, hz⟩ := (bijective_toAlgebraSheaf_app hG e hW).2
    (((algebraSheaf Φ).obj G).obj.map (q ≫ i).op y)
  have h1 : g.app _ z = 0 := (bijective_toAlgebraSheaf_app hH e hW).1 <| by
    refine (toAlgebraSheaf_naturality Φ g (op W) z).trans (Eq.trans ?_ (map_zero _).symm)
    rw [hz, NatTrans.naturality_apply]
    exact (congr_arg _ hy).trans (map_zero _)
  obtain ⟨x, rfl⟩ := (h W hW hW' z).1 h1
  exact ⟨(toAlgebraSheaf Φ F).app (op W) x, (toAlgebraSheaf_naturality Φ f (op W) x).symm.trans hz⟩

end Algebra

variable (X) in
instance : (functionSheaf X).Additive := by
  unfold functionSheaf
  infer_instance

variable {F G H : CommAlgCat.{u} (ULift.{u} ℤ) ⥤ AddCommGrpCat.{u + 1}} {f : F ⟶ G} {g : G ⟶ H}

/-- Functors on rings give an exact sequence of sheaves if they are exact on the rings over which
all étale covers split. -/
theorem exact_functionSheaf (hfg : f ≫ g = 0) (hG : HasWeaklyEtaleDescent G)
    (hH : HasWeaklyEtaleDescent H) (h : ∀ U : X.ProEt, IsAffine U.left →
      HasEtaleSections Γ(U.left, ⊤) → Function.Exact (f.app (intAlgebra.obj Γ(U.left, ⊤)))
        (g.app (intAlgebra.obj Γ(U.left, ⊤)))) :
    (ShortComplex.mk ((functionSheaf X).map f) ((functionSheaf X).map g)
      (by rw [← Functor.map_comp, hfg, Functor.map_zero])).Exact :=
  exact_algebraSheaf (Φ := intFunctions X) (Iso.refl _) hfg hG hH h

end ComparisonTheorems.GeometricCanonicalBasis
