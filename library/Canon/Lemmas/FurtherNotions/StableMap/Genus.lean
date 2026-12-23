import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.PerfectCech
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.Rank

/-!
# The first cohomology of a scheme with two affine charts

## Main definitions

* `FurtherNotions.StableMap.chartSections`: the functions on the range of an affine chart.

## Main results

* `FurtherNotions.StableMap.finrank_cohomology_of_iso`: isomorphic schemes have the same cohomology.
* `FurtherNotions.StableMap.finrank_cohomology_one`: the first cohomology of the structure sheaf counts
  the functions on the common part of the charts that are not differences of functions on them.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits AlgebraicGeometry.Scheme.Modules

universe w w' u

namespace FurtherNotions.StableMap

/-- **Isomorphic schemes have the same cohomology.** -/
theorem finrank_cohomology_of_iso {k : Type u} [Field k] {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [IsSeparated f] [QuasiCompact f] (e : X' ≅ X)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w} X'.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] (i : ℤ) :
    Module.finrank k (cohomologyModule (e.hom ≫ f) (SheafOfModules.unit X'.ringCatSheaf) i) =
      Module.finrank k (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) i) := by
  have : X.IsSeparated := isSeparated_of_spec f
  have : X'.IsSeparated := isSeparated_of_spec (e.hom ≫ f)
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨c, U, haff, hU⟩ := X.exists_finite_affine_cover
  have hU' : ⨆ i, e.hom ⁻¹ᵁ U i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  have hid : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _ := Spec.map_id _
  have hsq : IsPullback e.hom (e.hom ≫ f) f (Spec.map (CommRingCat.ofHom (RingHom.id k))) := by
    rw [hid]
    exact .of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have : O.IsQuasicoherent := isQuasicoherent_unit X
  have := isQuasicoherent_pullback_obj e.hom O
  let K := cechModuleComplex f U O
  let K' := cechModuleComplex (e.hom ≫ f) (fun i ↦ e.hom ⁻¹ᵁ U i)
    ((Scheme.Modules.pullback e.hom).obj O)
  let a : K ≅ K' := (NatIso.mapHomologicalComplex (ModuleCat.extendScalarsId k) _).symm.app K ≪≫
    extendScalarsCechIso f hsq O haff
  let b : cohomologyModule f O i ≅ cohomologyModule (e.hom ≫ f) _ i :=
    (cohomologyIsoOfIso f (derivedSectionsObjCechIso f O hU haff) i).symm ≪≫
      HomologicalComplex.homologyMapIso a i ≪≫
        cohomologyIsoOfIso _
          (derivedSectionsObjCechIso _ _ hU' fun i ↦ (haff i).preimage e.hom) i ≪≫
            (cohomologyFunctor _ i).mapIso (pullbackUnitIso e.hom)
  exact b.toLinearEquiv.finrank_eq.symm

variable {X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']

/-- An affine chart contains the functions on its range. -/
theorem top_le_preimage (c : Spec (.of B) ⟶ X) [IsOpenImmersion c] {U : X.Opens}
    (hU : c.opensRange = U) : ⊤ ≤ c ⁻¹ᵁ U := by
  subst hU
  exact fun z _ ↦ ⟨z, rfl⟩

/-- The functions on the range of an affine chart. -/
def chartSections (c : Spec (.of B) ⟶ X) [IsOpenImmersion c] {U : X.Opens}
    (hU : c.opensRange = U) : Γ(X, U) ≃+* B :=
  have := isIso_appLE_opensRange c hU (top_le_preimage c hU)
  (asIso (c.appLE U ⊤ (top_le_preimage c hU)) ≪≫
    Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv

/-- Restriction to a smaller chart. -/
theorem chartSections_res (c : Spec (.of B) ⟶ X) [IsOpenImmersion c] (c' : Spec (.of B') ⟶ X)
    [IsOpenImmersion c'] {r : B →+* B'} (h : Spec.map (CommRingCat.ofHom r) ≫ c = c')
    {U V : X.Opens} (hU : c.opensRange = U) (hV : c'.opensRange = V) (hVU : V ≤ U) (x : Γ(X, U)) :
    chartSections c' hV (X.presheaf.map (homOfLE hVU).op x) = r (chartSections c hU x) := by
  subst h
  have e := Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom r)) c U ⊤ ⊤
    (top_le_preimage c hU) le_rfl
  have e' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom r)
  have key : X.presheaf.map (homOfLE hVU).op ≫
      (Spec.map (CommRingCat.ofHom r) ≫ c).appLE V ⊤ (top_le_preimage _ hV) ≫
        (Scheme.ΓSpecIso (.of B')).hom =
      (c.appLE U ⊤ (top_le_preimage c hU) ≫ (Scheme.ΓSpecIso (.of B)).hom) ≫
        CommRingCat.ofHom r := by
    rw [Scheme.Hom.map_appLE_assoc, Category.assoc, ← e', ← e, Category.assoc,
      Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  exact ConcreteCategory.congr_hom key x

/-- The constants in a chart. -/
theorem chartSections_base {A : Type u} [CommRing A] (f : X ⟶ Spec (.of A)) (c : Spec (.of B) ⟶ X)
    [IsOpenImmersion c] {s : A →+* B} (h : c ≫ f = Spec.map (CommRingCat.ofHom s)) {U : X.Opens}
    (hU : c.opensRange = U) (a : A) : chartSections c hU (baseToSections f U a) = s a := by
  have e := Scheme.Hom.appLE_comp_appLE c f ⊤ ⊤ ⊤ le_rfl le_rfl
  have e' := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom s)
  have e'' : f.appTop = f.appLE ⊤ ⊤ le_rfl := Scheme.Hom.app_eq_appLE f
  have key : baseToSections f U ≫ c.appLE U ⊤ (top_le_preimage c hU) ≫
      (Scheme.ΓSpecIso (.of B)).hom = CommRingCat.ofHom s := by
    rw [baseToSections, Category.assoc, Category.assoc, Scheme.Hom.map_appLE_assoc, e'',
      reassoc_of% e, Iso.inv_comp_eq, ← e']
    simp only [h]
    rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  exact ConcreteCategory.congr_hom key a

/-- **The first cohomology through two affine charts.** -/
theorem finrank_cohomology_one [X.IsSeparated] {k L : Type u} [CommRing k] [CommRing L]
    [Algebra k L] {A : Fin 2 → Type u} [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)]
    (f : X ⟶ Spec (.of k)) (c : ∀ i, Spec (.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (c i)]
    (hc : ∀ i, c i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (A i))))
    (r : ∀ i, A i →ₐ[k] L) (cL : Spec (.of L) ⟶ X) [IsOpenImmersion cL]
    (hr : ∀ i, Spec.map (CommRingCat.ofHom (r i).toRingHom) ≫ c i = cL)
    (hcov : (c 0).opensRange ⊔ (c 1).opensRange = ⊤)
    (hL : cL.opensRange = (c 0).opensRange ⊓ (c 1).opensRange)
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    Module.finrank k (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) =
      Module.finrank k (L ⧸ (LinearMap.range (r 0).toLinearMap ⊔
        LinearMap.range (r 1).toLinearMap)) := by
  let O : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let := sectionsModuleOver f O
  let U (i : Fin 2) : X.Opens := (c i).opensRange
  have hf : cL ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
    rw [← hr 0, Category.assoc, hc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun s => Spec.map (CommRingCat.ofHom s)) (r 0).comp_algebraMap
  let e : Γ(O, U 0 ⊓ U 1) ≃ₗ[k] L :=
    { (chartSections cL hL).toAddEquiv with
      map_smul' := fun a x => by
        refine (map_mul (chartSections cL hL) (baseToSections f _ a) x).trans ?_
        rw [chartSections_base f cL hf, ← Algebra.smul_def]
        rfl }
  have he (p : Γ(O, U 0) × Γ(O, U 1)) : e (twoCechDiff f O (U 0) (U 1) p) =
      r 0 (chartSections (c 0) rfl p.1) - r 1 (chartSections (c 1) rfl p.2) :=
    (map_sub (chartSections cL hL) _ _).trans (congrArg₂ _
      (chartSections_res (c 0) cL (hr 0) rfl hL inf_le_left p.1)
      (chartSections_res (c 1) cL (hr 1) rfl hL inf_le_right p.2))
  have hrange : (LinearMap.range (twoCechDiff f O (U 0) (U 1))).map e.toLinearMap =
      LinearMap.range (r 0).toLinearMap ⊔ LinearMap.range (r 1).toLinearMap := by
    ext z
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
      exact ⟨_, ⟨chartSections (c 0) rfl p.1, rfl⟩, _, ⟨-chartSections (c 1) rfl p.2, rfl⟩, by
        change r 0 _ + r 1 _ = e _
        rw [he, map_neg, sub_eq_add_neg]⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      refine ⟨_, ⟨((chartSections (c 0) rfl).symm a, (chartSections (c 1) rfl).symm (-b)), rfl⟩, ?_⟩
      change e _ = r 0 a + r 1 b
      rw [he, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, map_neg, sub_neg_eq_add]
  exact ((Submodule.Quotient.equiv _ _ e hrange).symm.trans (cohomologyOneEquivTwoCechUnit f
    (isAffineOpen_opensRange (c 0)) (isAffineOpen_opensRange (c 1)) hcov)).finrank_eq.symm

/-- The first cohomology of an affine scheme vanishes. -/
theorem finrank_cohomology_one_of_isAffine {k : Type u} [CommRing k] [Nontrivial k] [IsAffine X]
    (f : X ⟶ Spec (.of k)) [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} k)] :
    Module.finrank k (cohomologyModule f (SheafOfModules.unit X.ringCatSheaf) 1) = 0 := by
  let c : Spec Γ(X, ⊤) ⟶ X := X.isoSpec.inv
  obtain ⟨s, hs⟩ := Spec.map_surjective (c ≫ f)
  let := s.hom.toAlgebra
  have hc : c.opensRange = ⊤ := Scheme.Hom.opensRange_of_isIso _
  rw [finrank_cohomology_one (L := Γ(X, ⊤)) (A := fun _ => Γ(X, ⊤)) f (fun _ => c)
    (fun _ => hs.symm) (fun _ => AlgHom.id _ _) c (fun _ => (congrArg (· ≫ c) (Spec.map_id _)).trans
      (Category.id_comp c)) (by rw [hc, sup_idem]) (by rw [inf_idem])]
  have h : LinearMap.range (AlgHom.id k Γ(X, ⊤)).toLinearMap = ⊤ := LinearMap.range_id
  have : Subsingleton (Γ(X, ⊤) ⧸ (LinearMap.range (AlgHom.id k Γ(X, ⊤)).toLinearMap ⊔
    LinearMap.range (AlgHom.id k Γ(X, ⊤)).toLinearMap)) := by
    rw [h, sup_idem]
    exact Submodule.Quotient.subsingleton_iff.2 rfl
  exact Module.finrank_zero_of_subsingleton

end FurtherNotions.StableMap
