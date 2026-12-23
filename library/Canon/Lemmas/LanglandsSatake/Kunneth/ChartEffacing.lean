import Canon.Lemmas.LanglandsSatake.Kunneth.AdaptedExtension
import Canon.Lemmas.LanglandsSatake.Kunneth.ChartSurjective
import Canon.Lemmas.LanglandsSatake.Kunneth.PushforwardDivisible

/-!
# Effacing objects for the direct image along a smooth morphism

For a morphism with charts around every point, as smooth morphisms have, every quasi-coherent
D-module on a quasi-compact source embeds in a finite sum of quasi-coherent modules, each extended from a chart and with sections over it on
which the derivations along the fibres are each surjective on the common kernel of those before
it. Such modules have injective resolutions that `Hom` out of the transfer bimodule keeps exact in
positive degrees.

## Main results

* `LanglandsSatake.exists_adapted_resolution_chart`
* `LanglandsSatake.exists_mono_chartExtended`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

namespace LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
  {d : ℕ} [IsSeparated X.hom] [IsSeparated Y.hom]

/-- A quasi-coherent module extended from a chart, with divisible sections over it, has an
injective resolution that `Hom` out of the transfer bimodule keeps exact in positive degrees. -/
theorem exists_adapted_resolution_chart (c : FibreChart f d)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : isQuasicoherentDModule X M)
    [IsIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)]
    (hsurj : SurjectiveBelow c.ops (M.val.obj (op c.source))) :
    ∃ R : InjectiveResolution M, ∀ n,
      (((transferBimodule f).sheafHom.mapHomologicalComplex (ComplexShape.up ℕ)).obj
        R.cocomplex).ExactAt (n + 1) := by
  have : X.left.IsSeparated := ⟨by rw [← terminal.comp_from X.hom]; infer_instance⟩
  obtain ⟨R, hR⟩ := exists_adapted_resolution_extendFromOpen c.source (transferBimodule f)
    (functionSetting_isSheaf f) (d := d) (fun W hW => c.isAffineOpen_source.inf hW) hM
    fun V y hy => by
      obtain ⟨V', hV', hyV', hle⟩ := exists_isAffineOpen_mem_and_subset hy
      exact ⟨V', hle, hyV', isAffineOpen_source_inf_preimage c hV', c.source,
        pullbackOperator f c.source, c.ops, inf_le_left, c.isPresentedBy, c.commute_ops,
        c.isLocallyRightRegular_ops, surjectiveBelow_source_inf_preimage c hM hV' hsurj⟩
  exact exists_injectiveResolution_of_iso
    (p := fun J => ∀ n, (((transferBimodule f).sheafHom.mapHomologicalComplex
      (ComplexShape.up ℕ)).obj J).ExactAt (n + 1))
    (asIso ((extendFromOpenUnit c.source (differentialOperatorSheaf X)).app M)) ⟨R, hR⟩

variable [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom]
  (hf : ∀ x : X.left, ∃ (d : ℕ) (c : FibreChart f d), x ∈ c.source)

attribute [local instance] isNoetherian_left_of_smooth

include hf in
omit [IsSeparated Y.hom] [Smooth Y.hom] in
/-- A quasi-coherent module maps to finitely many modules extended from charts with divisible
sections over them by maps that are jointly injective. -/
theorem exists_family_chartExtended (K : DModule X) :
    ∃ (ι : Type u) (_ : Fintype ι) (d : ι → ℕ) (c : ∀ i, FibreChart f (d i)) (P : ι → DModule X)
      (m : ∀ i, K ⟶ P i),
      (∀ {Z : DModule X} (z : Z ⟶ K), (∀ i, z ≫ m i = 0) → z = 0) ∧
      ∀ i, IsIso ((extendFromOpenUnit (c i).source (differentialOperatorSheaf X)).app (P i).obj) ∧
        SurjectiveBelow (c i).ops ((P i).obj.val.obj (op (c i).source)) := by
  classical
  choose d c hc using hf
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => ((c x).source : Set X.left))
    (fun x => (c x).source.isOpen) fun x _ => Set.mem_iUnion.2 ⟨x, hc x⟩
  let V (x : t) : Over (Spec (CommRingCat.of k)) := Over.mk ((c x).source.ι ≫ X.hom)
  let j (x : t) : V x ⟶ X := Over.homMk (c x).source.ι
  have (x : t) : IsAffine (V x).left := (c x).isAffineOpen_source
  have (x : t) : IsOpenImmersion (j x).left := inferInstanceAs (IsOpenImmersion (c x).source.ι)
  have (x : t) : Smooth (V x).hom := inferInstanceAs (Smooth ((c x).source.ι ≫ X.hom))
  have (x : t) : IsAffineHom (j x).left := by
    have : IsAffine ((c x.1).source : Scheme) := (c x.1).isAffineOpen_source
    have : IsAffineHom ((c x.1).source.ι ≫ X.hom) := inferInstance
    exact IsAffineHom.of_comp (c x.1).source.ι X.hom
  have (x : t) : IsNoetherian (V x).left := by
    have : QuasiCompact (V x).hom := inferInstanceAs (QuasiCompact ((c x.1).source.ι ≫ X.hom))
    have : IsSeparated (V x).hom := inferInstanceAs (IsSeparated ((c x.1).source.ι ≫ X.hom))
    exact isNoetherian_left_of_smooth
  have hj : ∀ y : X.left, ∃ x : t, y ∈ (j x).left.opensRange := fun y => by
    obtain ⟨x, hx, hy⟩ : ∃ x ∈ t, y ∈ ((c x).source : Set X.left) := by
      simpa using ht (Set.mem_univ y)
    exact ⟨⟨x, hx⟩, (c x).source.opensRange_ι.symm ▸ hy⟩
  let R (x : t) := restrictQuasicoherentDModules (j x)
  let m (x : t) : K ⟶ (pushforwardQuasicoherentDModules (j x)).obj
      (Injective.under ((R x).obj K)) :=
    (restrictQuasicoherentDModulesAdjunction (j x)).homEquiv _ _ (Injective.ι _)
  refine ⟨t, inferInstance, fun x => d x, fun x => c x, fun x => (pushforwardQuasicoherentDModules (j x)).obj
    (Injective.under ((R x).obj K)), m, fun {Z} z hz => ?_, fun x => ⟨?_, ?_⟩⟩
  · let κ := Abelian.image.ι z
    have hκ : ∀ x, κ ≫ m x = 0 := fun x => by
      rw [← cancel_epi (Abelian.factorThruImage z), comp_zero, ← Category.assoc,
        Abelian.image.fac, hz x]
    have h0 : IsZero (Abelian.image z) := isZero_of_restrict_cover j hj fun x => by
      have h : (R x).map κ ≫ Injective.ι ((R x).obj K) = 0 := by
        refine ((restrictQuasicoherentDModulesAdjunction (j x)).homEquiv _ _).injective ?_
        rw [Adjunction.homEquiv_naturality_left]
        exact (hκ x).trans ((restrictQuasicoherentDModulesAdjunction (j x)).homEquiv_unit _ _ 0
          |>.trans (by rw [Functor.map_zero, comp_zero])).symm
      exact IsZero.of_mono_eq_zero ((R x).map κ) (zero_of_comp_mono _ h)
    rw [← Abelian.image.fac z, h0.eq_of_tgt (Abelian.factorThruImage z) 0, zero_comp]
  · let J := (pushforwardDModules (j x)).obj (Injective.under ((R x).obj K)).obj
    have : ∀ W, IsIso (((extendFromOpenUnit (c x).source (differentialOperatorSheaf X)).app
        J).val.app W) := fun W => by
      have e : (j x).left ⁻¹ᵁ ((c x).source ⊓ W.unop) = (j x).left ⁻¹ᵁ W.unop := by
        rw [Scheme.Hom.preimage_inf]
        exact inf_eq_right.2 (le_top.trans_eq (c x).source.ι_preimage_self.symm)
      have : IsIso (homOfLE e.le) :=
        ⟨homOfLE e.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
      rw [ConcreteCategory.isIso_iff_bijective]
      exact ConcreteCategory.bijective_of_isIso
        ((Injective.under ((R x).obj K)).obj.val.presheaf.map (homOfLE e.le).op)
    change IsIso ((extendFromOpenUnit (c x).source (differentialOperatorSheaf X)).app J)
    have : IsIso ((SheafOfModules.forget _).map
        ((extendFromOpenUnit (c x).source (differentialOperatorSheaf X)).app J)) :=
      (PresheafOfModules.isoMk
        (fun W => asIso (((extendFromOpenUnit (c x).source _).app J).val.app W))
        fun {_ _} i => ((extendFromOpenUnit (c x).source _).app J).val.naturality i).isIso_hom
    exact isIso_of_reflects_iso _ (SheafOfModules.forget _)
  · exact surjectiveBelow_pushforward (j x) (c x).source.ι_preimage_self (c x).commute_ops
      (c x).isLocallyRightRegular_ops _

attribute [local instance] Abelian.hasFiniteBiproducts

include hf in
omit [IsSeparated Y.hom] [Smooth Y.hom] in
/-- **Effacing objects.** A quasi-coherent module embeds, with quasi-coherent quotient, in a finite
sum of quasi-coherent modules extended from charts with divisible sections over them. -/
theorem exists_mono_chartExtended (K : DModule X) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (c : ∀ i, FibreChart f (d i)) (P : Fin n → DModule X)
      (m : K.obj ⟶ ⨁ fun i => (P i).obj), Mono m ∧ isQuasicoherentDModule X (cokernel m) ∧
      ∀ i, IsIso ((extendFromOpenUnit (c i).source (differentialOperatorSheaf X)).app (P i).obj) ∧
        SurjectiveBelow (c i).ops ((P i).obj.val.obj (op (c i).source)) := by
  classical
  obtain ⟨ι, _, d, c, P, m, hm, hP⟩ := exists_family_chartExtended f hf K
  let e := (Fintype.equivFin ι).symm
  let l : K ⟶ ⨁ fun i => P (e i) := biproduct.lift fun i => m (e i)
  have : Mono l := Preadditive.mono_of_cancel_zero _ fun z hz => hm z fun x => by
    have h := hz =≫ biproduct.π (fun i => P (e i)) (e.symm x)
    rw [zero_comp, Category.assoc, biproduct.lift_π] at h
    rwa [e.apply_symm_apply] at h
  have : Mono ((isQuasicoherentDModule X).ι.map l) := Functor.map_mono _ l
  let φ := Functor.mapBiproduct (isQuasicoherentDModule X).ι fun i => P (e i)
  refine ⟨_, fun i => d (e i), fun i => c (e i), fun i => P (e i), (isQuasicoherentDModule X).ι.map l ≫ φ.hom,
    inferInstance, isQuasicoherentDModule_cokernel _ K.property ?_, fun i => hP (e i)⟩
  exact (isQuasicoherentDModule X).prop_of_iso φ (⨁ fun i => P (e i)).property

end LanglandsSatake

end
