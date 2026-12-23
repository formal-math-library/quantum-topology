import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsSpectral.HK.CompletionSections

/-!
# Sections of associated bundles on a disc over an affine open

Let a map `i : D ⟶ Y` have, over an affine open `W` with a regular function `f`, affine inverse
image whose functions are a completion of those of `W` along `f`.  For a torsor on `Y` and its
inverse image on `D`, the sections of an associated bundle over `W` and over `i⁻¹ W` have the same
quotients by the powers of `f`, and a section where `f` is invertible extends to `W` as soon as
its inverse image extends to `i⁻¹ W`.

## Main results

* `LanglandsSpectral.comparisonHom_sub_mem_iff`, `LanglandsSpectral.exists_comparisonHom_sub_mem`
* `LanglandsSpectral.exists_extension_of_disc`
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (IsPowerCompletion)
open ClassicalLanglands hiding associatedBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y D : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) D}
  {i : D ⟶ Y} (m : MapOver i Q P) (V : FDComod.{u, u} k H) {W : Y.left.Opens}
  (hW : IsAffineOpen W) (hD : IsAffineOpen (i.left ⁻¹ᵁ W)) {f : Γ(Y.left, W)}
  (hreg : IsSMulRegular Γ(Y.left, W) f)
  (hT : @IsPowerCompletion _ _ f Γ(D.left, i.left ⁻¹ᵁ W) _ (i.left.app W).hom.toAlgebra)

include hW hD in
/-- The comparison over the inverse image is a change of base along the map of functions. -/
theorem isBaseChangeMap_comparisonHom_app :
    (i.left.app W).hom.IsBaseChangeMap (comparisonHom m V (le_refl (i.left ⁻¹ᵁ W))) := by
  rw [Scheme.Hom.app_eq_appLE]
  exact isBaseChangeMap_comparisonHom m V hW hD le_rfl

include hW hreg in
/-- A regular function is regular on the sections of an associated bundle. -/
theorem isSMulRegular_sections : IsSMulRegular Γ(P.associatedBundle V, W) f := by
  have hbundle := (P.isTorsorAction.isLocallyFreeOfRank_associatedBundle V).isVectorBundle
  have hproj : Module.Projective Γ(Y.left, W) Γ(P.associatedBundle V, W) := hbundle.projective hW
  obtain ⟨σ, hσ⟩ := Module.projective_def.1 hproj
  exact fun a b hab => hσ.injective (Finsupp.ext fun j => hreg
    (congrArg (fun z => z j) ((map_smul σ f a).symm.trans
      ((congrArg σ hab).trans (map_smul σ f b)))))

include hW hD hT in
/-- **The quotients by the powers of the equation agree: injectivity.** -/
theorem comparisonHom_sub_mem_iff (e : ℕ) (s : Γ(P.associatedBundle V, W)) :
    (∃ n, comparisonHom m V (le_refl (i.left ⁻¹ᵁ W)) s = i.left.app W f ^ e • n) ↔
      ∃ s', f ^ e • s' = s := by
  let := (i.left.app W).hom.toAlgebra
  refine ⟨fun ⟨n, hn⟩ => mem_smul_of_isPowerCompletion hT
    (isBaseChangeMap_comparisonHom_app m V hW hD) hn, ?_⟩
  rintro ⟨s', rfl⟩
  exact ⟨_, ((isBaseChangeMap_comparisonHom_app m V hW hD).map_smul _ s').trans
    (congrArg (· • _) (map_pow (i.left.app W).hom f e))⟩

include hW hD hT in
/-- **The quotients by the powers of the equation agree: surjectivity.** -/
theorem exists_comparisonHom_sub_mem (e : ℕ) (n : Γ(Q.associatedBundle V, i.left ⁻¹ᵁ W)) :
    ∃ s y, n = comparisonHom m V (le_refl (i.left ⁻¹ᵁ W)) s + i.left.app W f ^ e • y := by
  let := (i.left.app W).hom.toAlgebra
  exact exists_add_smul_of_isPowerCompletion hT (isBaseChangeMap_comparisonHom_app m V hW hD) e n

include hW hD hreg hT in
/-- **A section where the equation is invertible extends over `W` as soon as its inverse image
extends over the disc.** -/
theorem exists_extension_of_disc (hle : i.left ⁻¹ᵁ Y.left.basicOpen f ≤ i.left ⁻¹ᵁ W)
    {a : Γ(P.associatedBundle V, Y.left.basicOpen f)}
    {n : Γ(Q.associatedBundle V, i.left ⁻¹ᵁ W)}
    (h : comparisonHom m V (le_refl (i.left ⁻¹ᵁ Y.left.basicOpen f)) a =
      (Q.associatedBundle V).res hle n) :
    ∃ s, (P.associatedBundle V).res (Y.left.basicOpen_le f) s = a ∧
      comparisonHom m V (le_refl (i.left ⁻¹ᵁ W)) s = n := by
  let := (i.left.app W).hom.toAlgebra
  have hbc := isBaseChangeMap_comparisonHom_app m V hW hD
  have := P.isQuasicoherent_associatedBundle V
  have := Q.isQuasicoherent_associatedBundle V
  let := Module.compHom Γ(P.associatedBundle V, Y.left.basicOpen f)
    (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le f)).op).hom
  let iM : Γ(P.associatedBundle V, W) →ₗ[Γ(Y.left, W)]
      Γ(P.associatedBundle V, Y.left.basicOpen f) :=
    { ((P.associatedBundle V).presheaf.map (homOfLE (Y.left.basicOpen_le f)).op).hom with
      map_smul' := fun r x => (P.associatedBundle V).map_smul _ r x }
  have : IsLocalizedModule (Submonoid.powers f) iM := by
    let := (Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le f)).op).hom.toAlgebra
    have : IsLocalization.Away f Γ(Y.left, Y.left.basicOpen f) := hW.isLocalization_basicOpen f
    have : IsScalarTower Γ(Y.left, W) Γ(Y.left, Y.left.basicOpen f)
        Γ(P.associatedBundle V, Y.left.basicOpen f) := .of_algebraMap_smul fun _ _ => rfl
    exact (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) Γ(Y.left, Y.left.basicOpen f)
      iM).2 ((Scheme.Modules.isBaseChangeMap_res_basicOpen (P.associatedBundle V) hW f).isBaseChange
        rfl iM fun _ => rfl)
  let := Module.compHom Γ(Q.associatedBundle V, i.left ⁻¹ᵁ Y.left.basicOpen f)
    (D.left.presheaf.map (homOfLE hle).op).hom
  let iN : Γ(Q.associatedBundle V, i.left ⁻¹ᵁ W) →ₗ[Γ(D.left, i.left ⁻¹ᵁ W)]
      Γ(Q.associatedBundle V, i.left ⁻¹ᵁ Y.left.basicOpen f) :=
    { ((Q.associatedBundle V).presheaf.map (homOfLE hle).op).hom with
      map_smul' := fun r x => (Q.associatedBundle V).map_smul _ r x }
  have hN := isSMulRegular_of_isPowerCompletion hT hbc (isSMulRegular_sections V hW hreg)
  have hinj : Function.Injective iN := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hb : i.left ⁻¹ᵁ Y.left.basicOpen f = D.left.basicOpen (i.left.app W f) :=
      i.left.preimage_basicOpen f
    have h0 : (Q.associatedBundle V).res (D.left.basicOpen_le (i.left.app W f)) x = 0 := by
      rw [← Scheme.Modules.res_res hle hb.ge x]
      exact (congrArg ((Q.associatedBundle V).res hb.ge) hx).trans
        (map_zero ((Q.associatedBundle V).presheaf.map (homOfLE hb.ge).op).hom)
    obtain ⟨e, he⟩ :=
      (Scheme.Modules.isLocalizingOn_of_isAffineOpen hD).exists_torsion _ x h0
    exact (hN.pow e) (he.trans (smul_zero _).symm)
  exact exists_extension_of_isPowerCompletion hT hbc iM iN
    (comparisonHom m V (le_refl (i.left ⁻¹ᵁ Y.left.basicOpen f))) hinj
    (fun x => (comparisonHom_smul m V _ _ x).trans (congrArg (· • _) (ConcreteCategory.congr_hom
      (by simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_map] :
        Y.left.presheaf.map (homOfLE (Y.left.basicOpen_le f)).op ≫
            i.left.appLE (Y.left.basicOpen f) (i.left ⁻¹ᵁ Y.left.basicOpen f) le_rfl =
          i.left.app W ≫ D.left.presheaf.map (homOfLE hle).op) f)))
    (fun s => by
      have e := ConcreteCategory.congr_hom
        ((bundleComparison m V).mapPresheaf.naturality (homOfLE (Y.left.basicOpen_le f)).op) s
      refine (congrArg ((Q.associatedBundle V).presheaf.map (homOfLE (le_refl _)).op) e).trans ?_
      exact (Scheme.Modules.res_res (M := Q.associatedBundle V) hle le_rfl _).trans
        (Scheme.Modules.res_res (M := Q.associatedBundle V) le_rfl hle _).symm)
    h

end LanglandsSpectral

end
