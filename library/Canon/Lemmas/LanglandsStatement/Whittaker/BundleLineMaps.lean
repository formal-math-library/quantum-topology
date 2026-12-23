import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoIdentification

/-!
# Isomorphisms of bundles of the multiplicative group

Isomorphisms of two bundles of the multiplicative group are the isomorphisms of their lines: the
functions of sections are pulled back.

## Main definitions

* `LanglandsStatement.BundleLine.pull`: functions pulled back along an isomorphism of bundles.

## Main results

* `LanglandsStatement.BundleLine.existsUnique_iso`: an isomorphism of the lines comes from exactly
  one isomorphism of the bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace AlgebraicGeometry
  AlgebraicGeometry.SplitTorus ClassicalLanglands HopfAlgebra
open AlgebraicGeometry.Scheme.Modules (app_sectionRes sectionRes)
open scoped MonObj

namespace AlgebraicGeometry

open Scheme.Modules in
/-- Two isomorphisms of invertible modules differ by an invertible function. -/
theorem Scheme.Modules.IsInvertible.exists_units_smul {X : Scheme.{u}} {L N : X.Modules}
    (hL : L.IsInvertible) (φ ψ : L ≅ N) :
    ∃ c : Γ(X, ⊤)ˣ, ∀ (V : X.Opens) (s : Γ(L, V)),
      φ.hom.app V s = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c.1 • ψ.hom.app V s := by
  have key (φ ψ : L ≅ N) : ∃ c : Γ(X, ⊤), ∀ (V : X.Opens) (s : Γ(L, V)),
      φ.hom.app V s = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c • ψ.hom.app V s := by
    obtain ⟨c, hc⟩ := exists_eq_smul_of_linear (M := L)
      (a := fun W ↦ ((φ ≪≫ ψ.symm).hom.app W).hom) hL
      (fun h s ↦ (app_sectionRes (φ ≪≫ ψ.symm).hom h s).symm) fun W r s ↦ Hom.app_smul _ _ _
    refine ⟨c, fun V s ↦ ?_⟩
    have h := congrArg (ψ.hom.app V) (hc V s)
    rw [Hom.app_smul] at h
    exact (congrArg (fun f : N ⟶ N ↦ f.app V (φ.hom.app V s)) ψ.inv_hom_id).symm.trans h
  obtain ⟨c, hc⟩ := key φ ψ
  obtain ⟨d, hd⟩ := key ψ φ
  have h : c * d = 1 := by
    choose U hU e he using hL.exists_isGenerator
    refine TopCat.Sheaf.eq_of_locally_eq' ⟨X.presheaf, X.IsSheaf⟩ U ⊤ (fun x ↦ homOfLE le_top)
      (fun x _ ↦ Opens.mem_iSup.2 ⟨x, hU x⟩) _ _ fun x ↦ ?_
    refine (he x (U x) le_rfl).1 ((ConcreteCategory.bijective_of_isIso (φ.hom.app (U x))).1 ?_)
    dsimp only
    rw [Hom.app_smul, Hom.app_smul, map_mul, map_one, one_smul, mul_smul, ← hd, ← hc]
  exact ⟨⟨c, d, h, (mul_comm d c).trans h⟩, hc⟩

/-- Maps of torsors that agree on sections over an open cover are equal. -/
theorem SchemeTorsor.hom_ext_of_sections {B : Scheme.{u}} {G Y : Over B} [GrpObj G]
    {M M' : SchemeTorsor G Y} {I : Type*} {U : I → Y.left.Opens} (hU : IsOpenCover U)
    {σ : ∀ i, openOver (U i) ⟶ M.tot} (hσ : ∀ i, σ i ≫ M.proj = openι (U i)) {f f' : M ⟶ M'}
    (h : ∀ i, σ i ≫ f.hom = σ i ≫ f'.hom) : f = f' := by
  let _ : RightActObj G M.tot :=
    { act := M.act, act_one := M.action.act_one_point, act_mul := M.action.act_mul }
  let _ : RightActObj G M'.tot :=
    { act := M'.act, act_one := M'.action.act_one_point, act_mul := M'.action.act_mul }
  exact hom_ext (hom_ext_of_frames M.isPullback hU hσ f.act_hom f'.act_hom h)

end AlgebraicGeometry

namespace LanglandsStatement.BundleLine

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))}
  {M M' : SchemeTorsor (multiplicativeGroupScheme k) Y}

/-- A function on a bundle pulled back along an isomorphism of bundles. -/
def pull (r : M ≅ M') (V : Y.left.Opens) :
    totalSections Y.hom M'.proj.left V →ₐ[k] totalSections Y.hom M.proj.left V :=
  overMap r.hom.hom.left
    (by rw [Over.w M'.proj, Over.w r.hom.hom]; exact (Over.w M.proj).symm)
    (by rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, r.hom.hom_proj])

/-- An isomorphism of bundles gives one of their lines. -/
theorem exists_iso_pull (r : M ≅ M') : ∃ b : bundleLine M' ≅ bundleLine M,
    ∀ (V : Y.left.Opens) s, lineFunction (b.hom.app V s) = pull r V (lineFunction s) := by
  let w : LanglandsSpectral.TorsorMapAlong
      (AddMonoidAlgebra.mapDomainBialgHom k (AddMonoidHom.id (ULift.{u} ℤ))) M M' :=
    ⟨r.hom.hom, r.hom.hom_proj, r.hom.act_hom.trans (by
      rw [AddMonoidAlgebra.mapDomainBialgHom_id]
      exact congrArg (fun x ↦ lift _ x ≫ M'.act)
        ((Category.comp_id _).symm.trans (congrArg (snd _ _ ≫ ·) algHomEquivSpec_id.symm)))⟩
  obtain ⟨b, hb⟩ := exists_iso_lineFunction_pullback w (α := ULift.up 1) rfl
  exact ⟨b, hb⟩

/-- The frame of a section is pulled back to the frame of its inverse image. -/
theorem pull_sectionFrame (r : M ≅ M') {V : Y.left.Opens} {σ : openOver V ⟶ M.tot}
    (hσ : σ ≫ M.proj = openι V) (hσ' : (σ ≫ r.hom.hom) ≫ M'.proj = openι V) (χ : ULift.{u} ℤ) :
    pull r V (lineFunction (sectionFrame M' hσ' χ)) = lineFunction (sectionFrame M hσ χ) := by
  have e : M.proj.left ⁻¹ᵁ V ≤ r.hom.hom.left ⁻¹ᵁ (M'.proj.left ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, r.hom.hom_proj]
  have hr : sectionDifference M hσ = openRestrict r.hom.hom e ≫ sectionDifference M' hσ' := by
    refine (existsUnique_translation_section M σ hσ).unique (lift_sectionDifference M hσ) ?_
    have : IsIso r.hom.hom := ⟨r.inv.hom, by rw [← SchemeTorsor.comp_hom, r.hom_inv_id]; rfl,
      by rw [← SchemeTorsor.comp_hom, r.inv_hom_id]; rfl⟩
    have hp : openRestrict r.hom.hom e ≫ openRestrict M'.proj (le_refl (M'.proj.left ⁻¹ᵁ V)) =
        openRestrict M.proj le_rfl :=
      (openRestrict_comp _ _ _ _).trans (openRestrict_congr r.hom.hom_proj _ _)
    rw [← cancel_mono r.hom.hom, Category.assoc, r.hom.act_hom, comp_lift_assoc, lift_fst_assoc,
      lift_snd, ← openRestrict_openι r.hom.hom e, ← lift_sectionDifference M' hσ', comp_lift_assoc,
      reassoc_of% hp, Category.assoc]
  rw [lineFunction_eq (a := frameFun M' (sectionDifference M' hσ') (-χ)) rfl,
    lineFunction_eq (a := frameFun M (sectionDifference M hσ) (-χ)) rfl, hr]
  exact (charFun_openRestrict r.hom.hom e _ _).symm

/-- The frame of a translated section. -/
theorem sectionFrame_translate {V : Y.left.Opens} {σ : openOver V ⟶ M.tot}
    {τ : openOver V ⟶ scheme k (ULift.{u} ℤ)} (hσ : σ ≫ M.proj = openι V)
    (hσ' : (lift σ τ ≫ M.act) ≫ M.proj = openι V) (χ : ULift.{u} ℤ) :
    sectionFrame M hσ χ = charFun V τ (Multiplicative.ofAdd (-χ)) • sectionFrame M hσ' χ := by
  have h : sectionDifference M hσ =
      (openRestrict M.proj le_rfl ≫ τ) * sectionDifference M hσ' := by
    refine (existsUnique_translation_section M σ hσ).unique (lift_sectionDifference M hσ) ?_
    rw [M.action.act_mul, ← lift_sectionDifference M hσ', comp_lift_assoc]
  refine lineFunction_injective ((lineFunction_eq (a := frameFun M _ (-χ)) rfl).trans ?_)
  rw [lineFunction_smul, h, lineFunction_eq (a := frameFun M (sectionDifference M hσ') (-χ)) rfl]
  refine (congrArg (fun f : Multiplicative (ULift.{u} ℤ) →* _ ↦ f (Multiplicative.ofAdd (-χ)))
    (map_mul (charFun _) (openRestrict M.proj le_rfl ≫ τ) _)).trans
      (congrArg (· * _) ((charFun_openRestrict M.proj le_rfl τ _).trans ?_))
  rw [← Scheme.Hom.app_eq_appLE]
  rfl

/-- Sections of a bundle with one frame are equal. -/
theorem eq_of_sectionFrame_eq {V : Y.left.Opens} {σ σ' : openOver V ⟶ M.tot}
    (hσ : σ ≫ M.proj = openι V) (hσ' : σ' ≫ M.proj = openι V)
    (h : sectionFrame M hσ (ULift.up 1) = sectionFrame M hσ' (ULift.up 1)) : σ = σ' := by
  obtain ⟨τ, rfl, -⟩ := M.existsUnique_translation σ σ' (hσ.trans hσ'.symm)
  let b : Module.Basis Unit ℤ (ULift.{u} ℤ) :=
    (Module.Basis.singleton Unit ℤ).map (ULift.moduleEquiv.symm.trans (LinearEquiv.neg ℤ))
  have hb (i : Unit) : b i = -ULift.up 1 := by simp [b]
  have hτ : charFun V τ (Multiplicative.ofAdd (-ULift.up 1)) = 1 := by
    refine (isTrivializingSection_sectionFrame M hσ' (ULift.up 1) V le_rfl).1 ?_
    change _ • sectionRes _ le_rfl _ = _ • sectionRes _ le_rfl _
    rw [Scheme.Modules.sectionRes_self, one_smul, ← sectionFrame_translate hσ hσ', h]
  have : τ = 1 := eq_of_charFun_eq b fun i ↦ by
    rw [hb, hτ]
    exact (congrArg (fun f : Multiplicative (ULift.{u} ℤ) →* _ ↦ f _) (map_one (charFun V))).symm
  rw [this]
  exact (M.action.act_one_point σ).symm

variable [IsLocallyNoetherian Y.left]

/-- Isomorphisms of bundles with one isomorphism of lines are equal. -/
theorem eq_of_pull_eq {r r' : M ≅ M'} (h : ∀ (V : Y.left.Opens) (s : Γ(bundleLine M', V)),
    pull r V (lineFunction s) = pull r' V (lineFunction s)) : r = r' := by
  obtain ⟨b, hb⟩ := exists_iso_pull r
  choose U hU σ hσ using exists_local_sections M
  refine Iso.ext (SchemeTorsor.hom_ext_of_sections
    (IsOpenCover.mk (eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hU y⟩)) hσ fun y ↦ ?_)
  have ha (r : M ≅ M') : (σ y ≫ r.hom.hom) ≫ M'.proj = openι (U y) := by
    rw [Category.assoc, r.hom.hom_proj, hσ]
  refine eq_of_sectionFrame_eq (ha r) (ha r')
    ((ConcreteCategory.bijective_of_isIso (b.hom.app (U y))).1 (lineFunction_injective ?_))
  rw [hb, hb, pull_sectionFrame r (hσ y), h, pull_sectionFrame r' (hσ y)]

/-- **An isomorphism of the lines comes from exactly one isomorphism of the bundles.** -/
theorem existsUnique_iso (φ : bundleLine M' ≅ bundleLine M) :
    ∃! r : M ≅ M', ∀ (V : Y.left.Opens) s,
      pull r V (lineFunction s) = lineFunction (φ.hom.app V s) := by
  refine existsUnique_of_exists_of_unique ?_ fun r r' h h' ↦
    eq_of_pull_eq fun V s ↦ (h V s).trans (h' V s).symm
  let b : Module.Basis Unit ℤ (ULift.{u} ℤ) :=
    (Module.Basis.singleton Unit ℤ).map ULift.moduleEquiv.symm
  have hb (x : Unit) : b x = ULift.up 1 := by simp [b]
  obtain ⟨e⟩ : Nonempty (M ≅ M') := nonempty_iso_of_lines b fun x ↦
    eqToIso (by rw [hb]) ≪≫ φ.symm ≪≫ eqToIso (by rw [hb])
  obtain ⟨β, hβ⟩ := exists_iso_pull e
  choose U hU σ hσ using exists_local_sections M
  have hσ' (f : M ≅ M') (y : Y.left) : (σ y ≫ f.hom.hom) ≫ M'.proj = openι (U y) := by
    rw [Category.assoc, f.hom.hom_proj, hσ]
  have hL : (bundleLine M').IsInvertible := Scheme.Modules.isInvertible_of_isGenerator fun y ↦
    ⟨U y, hU y, _, isTrivializingSection_sectionFrame M' (hσ' e y) (ULift.up 1)⟩
  obtain ⟨c, hc⟩ := hL.exists_units_smul φ β
  -- the translation of `e` by the invertible function
  obtain ⟨ρ, hρ⟩ := exists_charFun_eq (b.map (LinearEquiv.neg ℤ)) (U := ⊤) (r := fun _ ↦ c.1)
    fun _ ↦ c.isUnit
  obtain ⟨w, hw, -⟩ := openOver_lift ⊤ (𝟙 Y) (Set.subset_univ _)
  let g : Y ⟶ scheme k (ULift.{u} ℤ) := w ≫ ρ
  have hg (V : Y.left.Opens) : charFun V (openι V ≫ g) (Multiplicative.ofAdd (-ULift.up 1)) =
      Y.left.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op c.1 := by
    have h : openι V ≫ w = openRes le_top := openι_cancel (by
      rw [Category.assoc, hw, openRes_openι, Category.comp_id])
    rw [← hρ (), reassoc_of% h, charFun_openRes]
    simp [b]
  let h : M.tot ⟶ M'.tot := lift e.hom.hom (M.proj ≫ g) ≫ M'.act
  have hh : h ≫ M'.proj = M.proj := by simp [h, M'.act_proj]
  have ha : M.act ≫ h = lift (fst _ _ ≫ h) (snd _ _) ≫ M'.act := by
    have hc (a b : M.tot ⊗ scheme k (ULift.{u} ℤ) ⟶ scheme k (ULift.{u} ℤ)) : a * b = b * a :=
      (charactersEquiv _ _).injective (by
        rw [map_mul, map_mul]
        exact MonoidHom.ext fun _ ↦ mul_comm _ _)
    simp only [h]
    rw [comp_lift_assoc, e.hom.act_hom, reassoc_of% M.act_proj, ← M'.action.act_mul, hc,
      M'.action.act_mul, comp_lift_assoc]
  let r : M ≅ M' := SchemeTorsor.MapOver.toIso (f := 𝟙 Y)
    ⟨h, SchemeTorsor.isPullback_of_equivariant h (hh.trans (Category.comp_id _).symm) ha, ha⟩ rfl
  obtain ⟨κ, hκ⟩ := exists_iso_pull r
  have key : κ.hom = φ.hom := by
    refine Scheme.Modules.hom_ext_of_generators (V := U)
      (eq_top_iff.2 fun y _ ↦ Opens.mem_iSup.2 ⟨y, hU y⟩)
      (fun y ↦ isTrivializingSection_sectionFrame M' (hσ' e y) (ULift.up 1)) fun y ↦ ?_
    have h₁ {f : M ≅ M'} {α : bundleLine M' ≅ bundleLine M} (h : ∀ (V : Y.left.Opens) s,
        lineFunction (α.hom.app V s) = pull f V (lineFunction s)) :
          α.hom.app (U y) (sectionFrame M' (hσ' f y) (ULift.up 1)) =
            sectionFrame M (hσ y) (ULift.up 1) :=
      lineFunction_injective ((h _ _).trans (pull_sectionFrame f (hσ y) (hσ' f y) _))
    have h₂ {a : openOver (U y) ⟶ M'.tot} (ha : a ≫ M'.proj = openι (U y))
        (h : lift (σ y ≫ e.hom.hom) (openι (U y) ≫ g) ≫ M'.act = a) :
          sectionFrame M' (hσ' e y) (ULift.up 1) =
            Y.left.presheaf.map (homOfLE (le_top : U y ≤ ⊤)).op c.1 •
              sectionFrame M' ha (ULift.up 1) := by
      subst h
      rw [← hg]
      exact sectionFrame_translate _ _ _
    rw [hc, h₁ hβ, h₂ (hσ' r y) (by
      change _ = σ y ≫ h
      simp only [h]
      rw [comp_lift_assoc, reassoc_of% hσ y]), Scheme.Modules.Hom.app_smul, h₁ hκ]
  exact ⟨r, fun V s ↦ by rw [← hκ, key]⟩

end LanglandsStatement.BundleLine

end
