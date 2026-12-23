import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.ClassicalLanglands.CanonicalBundle.Rank
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction
import Canon.Lemmas.LanglandsStatement.Whittaker.LineFunctions
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.LanglandsStatement.Whittaker.SimpleRootCoordinate
import Canon.Lemmas.FurtherNotions.LineBundleFactors
import Canon.Lemmas.SatakeTheory.TorusTorsors.Unique
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Identifications with the torus bundle `ρ(ω)`

A torus bundle that is the push-out of a square root of `ω` along the cocharacter `2ρ` can be
identified with `ρ(ω)`. An identification gives exactly one isomorphism of the line of a simple
root with `ω`: the line is that of the character `2` of the bundle of the square root, so it is the
tensor square of the root.

## Main results

* `LanglandsStatement.exists_iso_lineFunction_mul`: the product of sections of two lines.
* `LanglandsStatement.exists_iso_lineFunction_pullback`: lines along an equivariant map.
* `LanglandsStatement.IsRhoTorsor.nonempty_rhoIdentification`: an identification exists.
* `LanglandsStatement.RhoIdentification.existsUnique_isRootIso`: the isomorphism of a simple root.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.Scheme.Modules hiding tensorObj
open AlgebraicGeometry.Scheme.Modules (tensorObj)
open LanglandsTheory.BunPicard LanglandsSpectral SatakeTheory
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver
  HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace LanglandsStatement

section Torus

variable {k : Type u} [Field k] {X : Type u} [AddCommGroup X] {C : Over (Spec (CommRingCat.of k))}
  {F : SchemeTorsor (SplitTorus.scheme k X) C}

variable (F) in
/-- **The product of sections of the lines of two characters** identifies the tensor product of the
lines with the line of the sum. -/
theorem exists_iso_lineFunction_mul [Module.Free ℤ X] [IsLocallyNoetherian C.left] (χ χ' : X) :
    ∃ μ : tensorObj (F.associatedBundle (FDComod.character k χ))
        (F.associatedBundle (FDComod.character k χ')) ≅
          F.associatedBundle (FDComod.character k (χ + χ')),
      ∀ (U : C.left.Opens) (s : Γ(F.associatedBundle (FDComod.character k χ), U))
        (t : Γ(F.associatedBundle (FDComod.character k χ'), U)),
        lineFunction (μ.hom.app U (tmul s t)) = lineFunction s * lineFunction t := by
  let L (ξ : X) := F.associatedBundle (FDComod.character k ξ)
  have hmem (ξ : X) {U : C.left.Opens} (s : Γ(L ξ, U)) :=
    (SplitTorus.mem_equivariantSections_lineVector_iff F U ξ (lineFunction s)).1
      (tmul_lineFunction s ▸ (show equivariantSections C.hom F.proj.left F.schemeAct
        F.schemeAct_proj (FDComod.character k ξ) U from s).2)
  let p {U : C.left.Opens} (s : Γ(L χ, U)) (t : Γ(L χ', U)) : Γ(L (χ + χ'), U) :=
    ⟨(lineFunction s * lineFunction t) ⊗ₜ[k] SplitTorus.lineVector (k := k) (χ + χ'),
      (SplitTorus.mem_equivariantSections_lineVector_iff F U (χ + χ') _).2 (by
        rw [map_mul, map_mul, hmem χ s, hmem χ' t, mul_mul_mul_comm, ← map_mul (groupMap _ _ _),
          AddMonoidAlgebra.single_mul_single, one_mul])⟩
  have hp {U : C.left.Opens} (s : Γ(L χ, U)) (t : Γ(L χ', U)) :
      lineFunction (p s t) = lineFunction s * lineFunction t := lineFunction_eq rfl
  let φ : tensorObj (L χ) (L χ') ⟶ L (χ + χ') := tensorDesc
    (fun U => LinearMap.mk₂ Γ(C.left, U) p
      (fun s s' t => lineFunction_injective (by
        rw [hp, lineFunction_add, lineFunction_add, hp, hp, add_mul]))
      (fun r s t => lineFunction_injective (by
        rw [hp, lineFunction_smul, lineFunction_smul, hp, mul_assoc]))
      (fun s t t' => lineFunction_injective (by
        rw [hp, lineFunction_add, lineFunction_add, hp, hp, mul_add]))
      (fun r s t => lineFunction_injective (by
        rw [hp, lineFunction_smul, lineFunction_smul, hp, mul_left_comm])))
    (fun U V h s t => lineFunction_injective (by
      change lineFunction (sectionRes _ h (p s t)) = lineFunction (p _ _)
      rw [hp, lineFunction_res, lineFunction_res, lineFunction_res, hp, map_mul]))
  have hφ {U : C.left.Opens} (s : Γ(L χ, U)) (t : Γ(L χ', U)) : φ.app U (tmul s t) = p s t :=
    CurveBridge.tensorDesc_app_tmul _ _ s t
  have : IsIso φ := isIso_of_locally_bijective φ fun x => by
    obtain ⟨U, hU, σ, hσ⟩ := SplitTorus.exists_local_sections F x
    let e (ξ : X) : Γ(L ξ, U) := SplitTorus.sectionFrame F hσ ξ
    have he (ξ : X) : (L ξ).IsTrivializingSection (e ξ) :=
      SplitTorus.isTrivializingSection_sectionFrame F hσ ξ
    have hf (ξ : X) : lineFunction (e ξ) =
        SplitTorus.frameFun F (SplitTorus.sectionDifference F hσ) (-ξ) :=
      lineFunction_eq rfl
    have hp' : φ.app U (tmul (e χ) (e χ')) = e (χ + χ') :=
      (hφ _ _).trans (lineFunction_injective ((hp _ _).trans (by
        rw [hf, hf, hf, neg_add]
        exact (map_mul (SplitTorus.charFun _ (SplitTorus.sectionDifference F hσ))
          (Multiplicative.ofAdd (-χ)) (Multiplicative.ofAdd (-χ'))).symm)))
    refine ⟨U, hU, fun V hV => (Function.Bijective.of_comp_iff _
      (isTrivializingSection_tmul (he χ) (he χ') V hV)).1 ?_⟩
    convert! he (χ + χ') V hV using 1
    funext a
    refine (Hom.app_smul φ a _).trans (congrArg (a • ·) ?_)
    exact (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hV).op) _).trans
      (congrArg (sectionRes _ hV) hp')
  exact ⟨asIso φ, fun U s t => (congrArg lineFunction (hφ s t)).trans (hp s t)⟩

/-- An equivariant map of torus bundles along a map of characters identifies the line of a character
with that of its image. The functions are pulled back. -/
theorem exists_iso_lineFunction_pullback {Z : Type u} [AddCommGroup Z] {f : X →+ Z}
    {M : SchemeTorsor (SplitTorus.scheme k Z) C}
    (w : TorsorMapAlong (AddMonoidAlgebra.mapDomainBialgHom k f) M F) {α : X} {n : Z}
    (h : f α = n) :
    ∃ b : F.associatedBundle (FDComod.character k α) ≅
        M.associatedBundle (FDComod.character k n),
      ∀ U s, lineFunction (b.hom.app U s) = totalPullback C.hom C.hom F.proj.left M.proj.left
        (𝟙 C.left) (Category.id_comp _) w.hom.left w.left_proj U (lineFunction s) := by
  let π : AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k Z := AddMonoidAlgebra.mapDomainBialgHom k f
  have hπ : π (AddMonoidAlgebra.single α 1) = AddMonoidAlgebra.single n 1 :=
    (AddMonoidAlgebra.mapDomainBialgHom_single _ _ _).trans
      (congrArg (AddMonoidAlgebra.single · 1) h)
  have he (v : FDComod.character k α) :
      (AlgHom.id k (AddMonoidAlgebra k Z)).toLinearMap.lTensor
        (FDComod.character k n) ((FDComod.character k n).coact v) =
      (LinearEquiv.refl k k).toLinearMap.rTensor (AddMonoidAlgebra k Z)
        (π.toLinearMap.lTensor (FDComod.character k α) ((FDComod.character k α).coact v)) := by
    rw [AlgHom.toLinearMap_id, LinearEquiv.refl_toLinearMap, LinearMap.lTensor_id]
    refine Eq.trans ?_ (LinearMap.congr_fun (LinearMap.rTensor_id _ _) _).symm
    exact congrArg ((show k from v) ⊗ₜ[k] ·) hπ.symm
  let b : F.associatedBundle (FDComod.character k α) ⟶ M.associatedBundle (FDComod.character k n) :=
    inducedHom C.hom F.proj.left M.proj.left F.schemeAct F.schemeAct_proj M.schemeAct
      M.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k _) π w.changeFactor_comp
      (V := FDComod.character k α) (V' := FDComod.character k n) (LinearEquiv.refl k k) he
      Function.injective_id
  have : IsIso b := isIso_inducedHom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F.isTorsorAction
    M.isTorsorAction
  exact ⟨asIso b, fun U s => lineFunction_eq
    ((inducedHom_app C.hom F.proj.left M.proj.left F.schemeAct F.schemeAct_proj
      M.schemeAct M.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k _) π w.changeFactor_comp
      (V := FDComod.character k α) (V' := FDComod.character k n) (LinearEquiv.refl k k) he
      Function.injective_id U s).trans (congrArg _ (tmul_lineFunction s)))⟩

end Torus

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}
  [CharZero k] [IsSmoothProjectiveCurve C.hom]

namespace RhoIdentification

variable {θ : CanonicalSquareRoot C.hom} (i : RhoIdentification P θ F) {α : X}

/-- The map to the torus bundle is equivariant along `2ρ`. -/
theorem act_map :
    (squareRootBundle θ).act ≫ i.map = lift (fst _ _ ≫ i.map) (snd _ _ ≫ twoRho P) ≫ F.act := by
  have h : toInducedAlong (twoRho P) (squareRootBundle θ) ≫ (rhoBundle P θ).proj =
      (squareRootBundle θ).proj ≫ 𝟙 C :=
    (toInducedAlong_proj _ _).trans (Category.comp_id _).symm
  let q := ((rhoBundle P θ).isPullback_pullbackFst (𝟙 C)).lift _ _ h
  have h₁ :
      q ≫ (rhoBundle P θ).pullbackFst (𝟙 C) = toInducedAlong (twoRho P) (squareRootBundle θ) :=
    IsPullback.lift_fst _ _ _ _
  have h₂ : q ≫ ((rhoBundle P θ).pullback (𝟙 C)).proj = (squareRootBundle θ).proj :=
    IsPullback.lift_snd _ _ _ _
  have hq : (squareRootBundle θ).act ≫ q =
      lift (fst _ _ ≫ q) (snd _ _ ≫ twoRho P) ≫ ((rhoBundle P θ).pullback (𝟙 C)).act := by
    apply ((rhoBundle P θ).isPullback_pullbackFst (𝟙 C)).hom_ext
    · rw [Category.assoc, h₁, Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc,
        lift_fst_assoc, lift_snd, Category.assoc, h₁]
      exact act_toInducedAlong _ _
    · rw [Category.assoc, h₂, SchemeTorsor.act_proj, Category.assoc, SchemeTorsor.act_proj,
        lift_fst_assoc, Category.assoc, h₂]
  change (squareRootBundle θ).act ≫ q ≫ i.iso.inv.hom = lift (fst _ _ ≫ q ≫ i.iso.inv.hom) _ ≫ F.act
  rw [reassoc_of% hq, i.iso.inv.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]

/-- An identification takes the line of a character to a power of the square root. -/
theorem exists_iso_pull {n : ULift.{u} ℤ} (h : (∑ᶠ l ∈ P.positiveCoroots, l) α = n.down) :
    ∃ b : F.associatedBundle (FDComod.character k α) ≅
        (squareRootBundle θ).associatedBundle (FDComod.character k n),
      ∀ U s, lineFunction (b.hom.app U s) = i.pull U (lineFunction s) := by
  let f : X →+ ULift.{u} ℤ := AddEquiv.ulift.symm.toAddMonoidHom.comp (∑ᶠ l ∈ P.positiveCoroots, l)
  let w : TorsorMapAlong (AddMonoidAlgebra.mapDomainBialgHom k f) (squareRootBundle θ) F :=
    ⟨i.map, i.map_proj, i.act_map⟩
  obtain ⟨b, hb⟩ := exists_iso_lineFunction_pullback w (show f α = n from ULift.ext _ _ h)
  exact ⟨b, hb⟩

/-- An identification gives one isomorphism of the line of a character with the value two at `2ρ`
with the canonical bundle. -/
theorem existsUnique_isRootIso_of_eq_two (h : (∑ᶠ l ∈ P.positiveCoroots, l) α = 2) :
    ∃! κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom,
      i.IsRootIso κ := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨b, hb⟩ := i.exists_iso_pull (n := ⟨1⟩ + ⟨1⟩) h
  obtain ⟨μ, hμ⟩ := exists_iso_lineFunction_mul (squareRootBundle θ) ⟨1⟩ ⟨1⟩
  let σ := tensorMapIso (squareRootBundleLine θ) (squareRootBundleLine θ) ≪≫ θ.iso
  have hσ {U : C.left.Opens} (u v : Γ(bundleLine (squareRootBundle θ), U)) :
      σ.hom.app U (tmul u v) =
        θ.iso.hom.app U (tmul ((squareRootBundleLine θ).hom.app U u)
          ((squareRootBundleLine θ).hom.app U v)) :=
    congrArg (θ.iso.hom.app U)
      ((congrArg _ (CurveBridge.tensorMap_app_tmul (squareRootBundleLine θ).hom (𝟙 _) u v)).trans
        (CurveBridge.tensorMap_app_tmul (𝟙 _) (squareRootBundleLine θ).hom _ _))
  have key (κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom) :
      i.IsRootIso κ ↔ σ.hom ≫ κ.inv ≫ b.hom = μ.hom := by
    refine ⟨fun hκ => tensorObj_hom_ext fun U u v => lineFunction_injective
      ((hb U _).trans (Eq.trans ?_ ((hκ U u v).trans (hμ U u v).symm))), fun hκ U u v => ?_⟩
    · exact congrArg (fun s => i.pull U (lineFunction (κ.inv.app U s))) (hσ u v)
    · rw [← hσ]
      refine (hb U _).symm.trans (Eq.trans (congrArg lineFunction ?_) (hμ U u v))
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.app U) hκ) (tmul u v)
  refine ⟨b ≪≫ μ.symm ≪≫ σ, (key _).2 (by simp), fun κ hκ => Iso.symm_eq_iff.1 (Iso.ext ?_)⟩
  have e := (key κ).1 hκ
  rw [← Iso.eq_inv_comp, ← Iso.eq_comp_inv] at e
  simpa using e

end RhoIdentification

variable [Algebra.FiniteType k H]

variable (P) in
/-- The value of the sum of the positive coroots is the sum of their values. -/
theorem finsum_positiveCoroots_apply (χ : X) :
    (∑ᶠ l ∈ P.positiveCoroots, l) χ = ∑ᶠ l ∈ P.positiveCoroots, l χ := by
  have h := finite_positiveCoroots P
  rw [finsum_mem_eq_finite_toFinset_sum _ h, finsum_mem_eq_finite_toFinset_sum _ h,
    AddMonoidHom.finsetSum_apply]

/-- **An identification gives one isomorphism** of the line of a simple root with the canonical
bundle. -/
theorem RhoIdentification.existsUnique_isRootIso [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {P : Pinning k H X} {F : SchemeTorsor P.toBorelTorus.torusGroup C}
    {θ : CanonicalSquareRoot C.hom} (i : RhoIdentification P.toBorelTorus θ F) {α : X}
    (hα : α ∈ P.simpleRoots) :
    ∃! κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom,
      i.IsRootIso κ :=
  i.existsUnique_isRootIso_of_eq_two
    ((finsum_positiveCoroots_apply _ α).trans (finsum_positiveCoroots_eq_two P hG hα))

/-- The constructed bundle `ρ(ω)` is the push-out of the square root along `2ρ`. -/
theorem isRhoTorsor_rhoBundle (θ : CanonicalSquareRoot C.hom) :
    IsRhoTorsor P θ.lineBundle.obj (rhoBundle P θ) := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  let f : X →+ ULift.{u} ℤ := AddEquiv.ulift.symm.toAddMonoidHom.comp (∑ᶠ l ∈ P.positiveCoroots, l)
  let b : Module.Basis Unit ℤ (ULift.{u} ℤ) :=
    (Module.Basis.singleton Unit ℤ).map ULift.moduleEquiv.symm
  have hb (x : Unit) : b x = ULift.up 1 := by simp [b]
  obtain ⟨M, hM⟩ := SplitTorus.exists_pushoutTorsor (k := k)
    (AddEquiv.ulift : ULift.{u} ℤ ≃+ ℤ).toAddMonoidHom
    (StatementNotions.isLocallyFreeOfRank_one θ.lineBundle.property)
  obtain ⟨e⟩ : Nonempty (M ≅ squareRootBundle θ) := SplitTorus.nonempty_iso_of_lines b fun x ↦
    eqToIso (by rw [hb]) ≪≫ (hM ⟨1⟩).some ≪≫ tensorUnitIso _ ≪≫ (squareRootBundleLine θ).symm ≪≫
      eqToIso (by rw [hb])
  let w : TorsorMapAlong (AddMonoidAlgebra.mapDomainBialgHom k f) M (rhoBundle P θ) :=
    ⟨e.hom.hom ≫ toInducedAlong (twoRho P) (squareRootBundle θ), (Category.assoc _ _ _).trans
      ((congrArg (e.hom.hom ≫ ·) (toInducedAlong_proj _ _)).trans e.hom.hom_proj), by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ toInducedAlong (twoRho P)
        (squareRootBundle θ)) e.hom.act_hom).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (act_toInducedAlong (twoRho P) (squareRootBundle θ))).trans ?_)))
      rw [comp_lift_assoc, lift_fst_assoc, lift_snd_assoc, Category.assoc]
      rfl⟩
  exact fun χ => ⟨(exists_iso_lineFunction_pullback w (α := χ) rfl).choose ≪≫ (hM (f χ)).some ≪≫
    eqToIso (congrArg _ (finsum_positiveCoroots_apply P χ))⟩

/-- **The torus bundle `ρ(ω)` has an identification.** -/
theorem IsRhoTorsor.nonempty_rhoIdentification {θ : CanonicalSquareRoot C.hom}
    (hF : IsRhoTorsor P θ.lineBundle.obj F) : Nonempty (RhoIdentification P θ F) := by
  have : IsLocallyNoetherian C.left := LocallyOfFiniteType.isLocallyNoetherian C.hom
  obtain ⟨e⟩ := hF.nonempty_iso (isRhoTorsor_rhoBundle θ)
  exact ⟨⟨e ≪≫ SchemeTorsor.isoPullback (𝟙 _) (.of_horiz_isIso ⟨by simp⟩) (by simp)⟩⟩

/-- The torus bundle `ρ(ω)` of a square root of the canonical bundle has an identification. -/
theorem IsRhoTorsor.nonempty_sigma_rhoIdentification {L : C.left.Modules} (hF : IsRhoTorsor P L F)
    (h : Nonempty (tensorObj L L ≅ Scheme.canonicalBundle C.hom)) :
    Nonempty (Σ θ, RhoIdentification P θ F) := by
  obtain ⟨ε⟩ := h
  let θ : CanonicalSquareRoot C.hom := ⟨⟨L, IsInvertible.of_tensorObj
    ((StatementNotions.isInvertible_of_rank_one
      (isLocallyFreeOfRank_one_canonicalBundle C.hom)).of_iso ε.symm)⟩, ε⟩
  exact (nonempty_rhoIdentification (θ := θ) hF).map (Sigma.mk θ)

end LanglandsStatement
