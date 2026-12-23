/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.InverseImageExact
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback
import Canon.Lemmas.LanglandsSatake.Weight.ClosedExtension
import Canon.Lemmas.LanglandsSatake.Weight.DeterminedPullback
import Canon.Lemmas.LanglandsSatake.Weight.OpenExtension

/-!
# Extensions from open subsets of invariant modules

Along a flat morphism the inverse image of the extension of a quasi-coherent D-module from a
retrocompact open `D` is determined on the preimage of `D`, where it is the inverse image of the
module. So when two flat maps pull `D` back to the same open, the extension from `D` of a module
invariant along them is invariant along them.

## Main results

* `LanglandsSatake.isInvariantAlong_extendFromOpen`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands Opposite TopologicalSpace

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Two sheaves determined on an open are isomorphic when a sheaf maps to both invertibly over
it. -/
theorem nonempty_iso_of_isIso_over {X : Scheme.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W W' : X.Opens}
    {L A B : SheafOfModules.{u} R}
    (a : L ⟶ A) (b : L ⟶ B) (ha : IsIso ((SheafOfModules.overFunctor R W).map a))
    (hb : IsIso ((SheafOfModules.overFunctor R W').map b)) (hW : W = W')
    (hA : ∀ V : X.Opens, Function.Bijective
      (A.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    (hB : ∀ V : X.Opens, Function.Bijective
      (B.val.map (homOfLE (inf_le_left : V ⊓ W' ≤ V)).op)) : Nonempty (A ≅ B) := by
  subst hW
  let F := SheafOfModules.overFunctor R W
  have : IsIso (F.map a) := ha
  have : IsIso (F.map b) := hb
  obtain ⟨u, hu⟩ := SheafOfModules.exists_over_map_eq hB (inv (F.map a) ≫ F.map b)
  obtain ⟨v, hv⟩ := SheafOfModules.exists_over_map_eq hA (inv (F.map b) ≫ F.map a)
  have hu' : F.map u = inv (F.map a) ≫ F.map b := hu
  have hv' : F.map v = inv (F.map b) ≫ F.map a := hv
  refine ⟨⟨u, v, eq_of_over_eq hA ?_, eq_of_over_eq hB ?_⟩⟩
  · change F.map (u ≫ v) = F.map (𝟙 _)
    simp [F.map_comp, hu', hv']
  · change F.map (v ≫ u) = F.map (𝟙 _)
    simp [F.map_comp, hu', hv']

omit [CharZero k] [Smooth X.hom] in
/-- A map bijective on sections near each point of an open is bijective on the sections over
every smaller open. -/
theorem bijective_app_of_forall_nhds {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (η : M ⟶ N) {O : X.left.Opens}
    (h : ∀ x ∈ O, ∀ T : X.left.Opens, x ∈ T →
      ∃ A, x ∈ A ∧ A ≤ T ∧ Function.Bijective (η.val.app (op A)))
    {V : X.left.Opens} (hV : V ≤ O) : Function.Bijective (η.val.app (op V)) := by
  have hnat : ∀ {U W : X.left.Opens} (i : U ≤ W) (s : DSections M W),
      restrictDSection N i (η.val.app (op W) s) = η.val.app (op U) (restrictDSection M i s) :=
    fun i s => (PresheafOfModules.naturality_apply η.val (homOfLE i).op s).symm
  have hinj : ∀ T : X.left.Opens, T ≤ O → Function.Injective (η.val.app (op T)) :=
    fun T hT s t hst => dSections_ext_nhds fun x hx => by
      obtain ⟨A, hxA, hAT, hA⟩ := h x (hT hx) T hx
      exact ⟨A, hAT, hxA, hA.1 ((hnat hAT s).symm.trans
        ((congrArg (restrictDSection N hAT) hst).trans (hnat hAT t)))⟩
  refine ⟨hinj V hV, fun s => ?_⟩
  choose A hxA hAV hA using fun x : V => h x.1 (hV x.2) V x.2
  choose t ht using fun x => (hA x).2 (restrictDSection N (hAV x) s)
  let M₀ := (forgetAction X).obj M
  obtain ⟨u, hu, -⟩ := TopCat.Sheaf.existsUnique_gluing' ⟨_, M₀.isSheaf⟩ A V
    (fun x => homOfLE (hAV x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxA _⟩) t fun x y => by
      change restrictDSection M inf_le_left (t x) = restrictDSection M inf_le_right (t y)
      refine hinj _ (inf_le_left.trans ((hAV x).trans hV)) ?_
      refine (hnat inf_le_left (t x)).symm.trans (Eq.trans ?_ (hnat inf_le_right (t y)))
      rw [ht x, ht y, restrictDSection_restrictDSection, restrictDSection_restrictDSection]
  refine ⟨u, dSections_ext_nhds fun x hx => ⟨A ⟨x, hx⟩, hAV _, hxA _, ?_⟩⟩
  exact (hnat (hAV ⟨x, hx⟩) u).trans
    ((congrArg (η.val.app (op (A ⟨x, hx⟩))) (hu ⟨x, hx⟩)).trans (ht ⟨x, hx⟩))

variable [Smooth Z.hom] (f : Z ⟶ X) [Flat f.left]
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}

omit [Flat f.left] in
/-- An inverse image of `M` maps to that of its extension from `D` isomorphically over the preimage
of `D`. -/
theorem exists_map_transferPullback_extendFromOpen (hM : isQuasicoherentDModule X M)
    {D : X.left.Opens} [QuasiCompact D.ι] {φ : DModuleMap f M N} (hφ : φ.IsUniversal) :
    ∃ g : N ⟶ transferPullback f ((extendFromOpen D (differentialOperatorSheaf X)).obj M),
      IsIso ((SheafOfModules.overFunctor (differentialOperatorSheaf Z) (f.left ⁻¹ᵁ D)).map g) := by
  let R := differentialOperatorSheaf X
  let B := (extendFromOpen D R).obj M
  let η : M ⟶ B := (extendFromOpenUnit D R).app M
  have hB : isQuasicoherentDModule X B := isQuasicoherentDModule_extendFromOpen_of_quasiCompact D hM
  have : ((forgetAction X).obj M).IsQuasicoherent := hM
  have : ((forgetAction X).obj B).IsQuasicoherent := hB
  have hu : (transferUnit f B).IsUniversal := isUniversal_transferUnit f hB
  obtain ⟨g, hg, -⟩ := hφ _ (DModuleMap.preHom η (transferUnit f B))
  have hiso : ∀ U ≤ D, Function.Bijective (η.val.app (op U)) := fun U hU => by
    have h : U ≤ D ⊓ U := le_inf hU le_rfl
    refine Function.bijective_iff_has_inverse.2
      ⟨fun x : DSections M (D ⊓ U) => resHom M h x, fun x => ?_, fun x => ?_⟩
    · refine (resHom_resHom M h (inf_le_right : D ⊓ U ≤ U) x).trans ?_
      exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op U)) x
    · refine (resHom_resHom M (inf_le_right : D ⊓ U ≤ U) h x).trans ?_
      exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op (D ⊓ U))) x
  have hloc : ∀ z ∈ f.left ⁻¹ᵁ D, ∀ T : Z.left.Opens, z ∈ T →
      ∃ A, z ∈ A ∧ A ≤ T ∧ Function.Bijective (g.val.app (op A)) := fun z hz T hzT => by
    obtain ⟨U, hU, hzU, hUD⟩ := exists_isAffineOpen_mem_and_subset (show f.left z ∈ D from hz)
    obtain ⟨A, hA, hzA, hAT⟩ :=
      exists_isAffineOpen_mem_and_subset (show z ∈ T ⊓ f.left ⁻¹ᵁ U from ⟨hzT, hzU⟩)
    have hAU : A ≤ f.left ⁻¹ᵁ U := fun _ h => (hAT h).2
    refine ⟨A, hzA, fun _ h => (hAT h).1, ?_⟩
    let gA : Γ((forgetAction Z).obj N, A) →ₗ[Γ(Z.left, A)]
        Γ((forgetAction Z).obj (transferPullback f B), A) :=
      { toFun := g.val.app (op A)
        map_add' := map_add _
        map_smul' := fun b y => Scheme.Modules.Hom.app_smul ((forgetAction Z).map g) b y }
    let ηU : Γ((forgetAction X).obj M, U) ≃+ Γ((forgetAction X).obj B, U) :=
      AddEquiv.ofBijective (η.val.app (op U)).hom.toAddMonoidHom (hiso U hUD)
    let u : Γ((forgetAction X).obj B, U) →+ Γ((forgetAction Z).obj (transferPullback f B), A) :=
      (restrictDSection (transferPullback f B) hAU).comp ((transferUnit f B).app U)
    have hbc₀ : (f.left.appLE U A hAU).hom.IsBaseChangeMap u := hu.isBaseChangeMap hU hA hAU
    refine (hφ.isBaseChangeMap hU hA hAU).bijective_of_comp
      (hbc₀.of_addEquiv (u' := u.comp ηU.toAddMonoidHom) (RingEquiv.refl _) (RingEquiv.refl _)
        (fun _ => rfl) ηU.symm (AddEquiv.refl _) (fun r x => ηU.injective ?_) (fun _ _ => rfl)
        fun x => congrArg u (ηU.apply_symm_apply x)) gA fun x => ?_
    · rw [ηU.apply_symm_apply]
      exact ((Scheme.Modules.Hom.app_smul ((forgetAction X).map η) r _).trans
        (congrArg (r • ·) (ηU.apply_symm_apply x))).symm
    · exact DModuleMap.IsUniversal.app_restrict_app (φT := φ)
        (φM := DModuleMap.preHom η (transferUnit f B)) (ι := 𝟙 M) hg hAU x
  exact ⟨g, SheafOfModules.isIso_over_of_bijective _ fun V hV =>
    bijective_app_of_forall_nhds g hloc hV⟩

/-- **The extension from an open of an invariant module is invariant.** -/
theorem isInvariantAlong_extendFromOpen {a p : Z ⟶ X} [Flat a.left] [Flat p.left]
    (hM : isQuasicoherentDModule X M) (D : X.left.Opens) [QuasiCompact D.ι]
    (hpre : a.left ⁻¹ᵁ D = p.left ⁻¹ᵁ D) (hinv : IsInvariantAlong a p M) :
    IsInvariantAlong a p ((extendFromOpen D (differentialOperatorSheaf X)).obj M) := by
  obtain ⟨N, φ, ψ, hφ, hψ⟩ := hinv
  let B := (extendFromOpen D (differentialOperatorSheaf X)).obj M
  have hB : isQuasicoherentDModule X B := isQuasicoherentDModule_extendFromOpen_of_quasiCompact D hM
  have hD : ∀ V : X.left.Opens, IsAffineOpen V →
      IsCompact ((V ⊓ D : X.left.Opens) : Set X.left) := fun V hV => by
    rw [inf_comm, ← Scheme.Modules.image_preimage_ι, Scheme.Hom.coe_image]
    exact (D.ι.isCompact_preimage hV.isCompact).image D.ι.continuous
  obtain ⟨gₐ, hgₐ⟩ := exists_map_transferPullback_extendFromOpen a hM (D := D) hφ
  obtain ⟨gₚ, hgₚ⟩ := exists_map_transferPullback_extendFromOpen p hM (D := D) hψ
  obtain ⟨e⟩ := nonempty_iso_of_isIso_over gₐ gₚ hgₐ hgₚ hpre
    (bijective_restriction_transferPullback a hB hD (bijective_restriction_extendFromOpen D))
    (bijective_restriction_transferPullback p hB hD (bijective_restriction_extendFromOpen D))
  exact ⟨transferPullback a B, transferUnit a B, DModuleMap.postHom (transferUnit p B) e.inv,
    isUniversal_transferUnit a hB, (isUniversal_transferUnit p hB).postHom_iso e.symm⟩

end LanglandsSatake

end
