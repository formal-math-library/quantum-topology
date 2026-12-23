/-
Lemmas only: extensions of sheaves on a closed stratum.
-/
import Canon.Lemmas.GroupRing.FixedVectors
import Canon.Lemmas.Knot.ConormalSheaf.ClosedExtension
import Canon.Lemmas.Knot.ConormalSheaf.FixedPart
import Canon.Lemmas.MicrolocalSheaf.Strata.Sheaves

/-!
# Extensions of sheaves on a closed stratum

Let `Z` be closed, for instance a knot.  The sheaves on `Z` have extensions by sheaves on the
complement of `Z`, if the latter are the representations of a group, the former are those of `ℤ`,
and the boundary parts of the latter are the invariants of a meridian, on which a longitude acts
that is independent of the meridian.

## Main definition

* `Knot.ConormalSheaf.boundaryPart`: the boundary part of a sheaf.

## Main results

* `Knot.ConormalSheaf.exists_hom_fixedPart_ne_zero`
* `Knot.ConormalSheaf.exists_shift_hom_ne_zero`
-/

universe w

open CategoryTheory Limits TopologicalSpace DerivedCategory TopCat.Sheaf.Microlocal MicrolocalSheaf

noncomputable section

namespace Knot.ConormalSheaf

/-- **Every representation of `ℤ` has maps to invariants** of the meridian, if the longitude is
independent of the meridian. -/
theorem exists_hom_fixedPart_ne_zero {k : Type} [CommRing k] {G : Type} [Group G] {μ l : G}
    (h : Commute μ l) (hinj : ∀ a b : ℤ, μ ^ a * l ^ b = 1 → b = 0)
    {W : Rep.{0} k (Multiplicative ℤ)} (hW : ¬ IsZero W) :
    ∃ (V : Rep.{0} k G) (f : W ⟶ (fixedPart k h).obj V), f ≠ 0 := by
  have hρ (n m : ℤ) (w : W) : W.ρ (.ofAdd n) (W.ρ (.ofAdd m) w) = W.ρ (.ofAdd (n + m)) w := by
    rw [ofAdd_add, map_mul, Module.End.mul_apply]
  let t : W ≃ₗ[k] W :=
    { W.ρ (.ofAdd 1) with
      invFun := W.ρ (.ofAdd (-1))
      left_inv := fun w => (hρ (-1) 1 w).trans (by simp)
      right_inv := fun w => (hρ 1 (-1) w).trans (by simp) }
  obtain ⟨V, ρ, f, hf, hμ, hl⟩ := Representation.exists_injective_fixed h hinj t
  have hn (n : ℤ) (w : W) : ρ (l ^ n) (f w) = f (W.ρ (.ofAdd n) w) := by
    induction n using Int.induction_on generalizing w with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, map_mul, Module.End.mul_apply, hl, ih]
      exact congrArg f (hρ n 1 w)
    | pred n ih =>
      obtain ⟨w, rfl⟩ := t.surjective w
      rw [← hl, ← Module.End.mul_apply, ← map_mul, ← zpow_add_one, sub_add_cancel, ih]
      exact congrArg f ((hρ _ 1 w).trans (by simp)).symm
  refine ⟨Rep.of ρ, Rep.ofHom ⟨f.codRestrict _ hμ, fun n => ?_⟩, fun h0 => hW ?_⟩
  · exact LinearMap.ext fun w => Subtype.ext (hn n.toAdd w).symm
  · refine (Rep.isZero_iff _ _ W).2 ⟨fun w w' => hf ?_⟩
    have h1 (w : W) : f w = 0 := congrArg Subtype.val (congrArg (fun q => q.hom w) h0)
    rw [h1, h1]

section Boundary

variable (k : Type) [Field k] {X : TopCat.{0}}

/-- The **boundary part** of a sheaf along `Z`: the cokernel of the map to the direct image of its
restriction to the complement of `Z`. -/
abbrev boundaryPart (Z : Set X) :
    TopCat.Sheaf (ModuleCat.{0} k) X ⥤ TopCat.Sheaf (ModuleCat.{0} k) X :=
  (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (subspaceInclusion Zᶜ)).unitCokernel

variable {k} [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} k) X)]

/-- If the longitude is independent of the meridian, then every nonzero sheaf on the closed stratum
has a nonzero **extension by a sheaf on the open one**. -/
theorem exists_shift_hom_ne_zero {Z : Set X} {G : Type} [Group G] {μ l : G} (h : Commute μ l)
    (hinj : ∀ a b : ℤ, μ ^ a * l ^ b = 1 → b = 0)
    (hQ : ∀ A : (stratumSheaves k Zᶜ).FullSubcategory,
      stratumSheaves k Z ((boundaryPart k Z).obj A.obj))
    (M : (stratumSheaves k Z).FullSubcategory ≌ Rep.{0} k (Multiplicative ℤ))
    (M' : (stratumSheaves k Zᶜ).FullSubcategory ⥤ Rep.{0} k G) [M'.EssSurj]
    (e : ObjectProperty.lift _ ((stratumSheaves k Zᶜ).ι ⋙ boundaryPart k Z) hQ ⋙ M.functor ≅
      M' ⋙ fixedPart k h)
    {N : TopCat.Sheaf (ModuleCat.{0} k) X} (hN : stratumSheaves k Z N) (hN₀ : ¬ IsZero N) :
    ∃ A, stratumSheaves k Zᶜ A ∧
      ∃ f : (singleFunctor _ 0).obj N ⟶ ((singleFunctor _ 0).obj A)⟦(1 : ℤ)⟧, f ≠ 0 := by
  have hr : Set.range (subspaceInclusion Zᶜ) = Zᶜ := Subtype.range_coe
  have hW : ¬ IsZero (M.functor.obj ⟨N, hN⟩) := fun h0 => hN₀ <| (IsZero.iff_id_eq_zero N).2 <|
    congrArg InducedCategory.Hom.hom (M.functor.map_injective
      (h0.eq_of_src (M.functor.map (𝟙 _)) (M.functor.map ⟨0⟩)))
  obtain ⟨V, φ, hφ⟩ := exists_hom_fixedPart_ne_zero h hinj hW
  let A := M'.objPreimage V
  obtain ⟨g, hg⟩ := M.functor.map_surjective
    (φ ≫ (fixedPart k h).map (M'.objObjPreimageIso V).inv ≫ e.inv.app A)
  have hg₀ : g.hom ≠ 0 := fun h0 => hφ <| by
    rw [show g = 0 from ObjectProperty.hom_ext _ h0, Functor.map_zero] at hg
    exact zero_of_comp_mono _ hg.symm
  have hA : IsSupportedIn (Set.range (subspaceInclusion Zᶜ)) A.obj := by
    rw [hr]
    exact A.property.1
  have hN' : IsSupportedIn (Set.range (subspaceInclusion Zᶜ))ᶜ N := by
    rw [hr, compl_compl]
    exact hN.1
  have := hA.mono_unit
  exact ⟨A.obj, A.property, _, fun h0 =>
    hg₀ ((hN'.comp_unitδ_bijective A.obj).1 (h0.trans (by simp)))⟩

end Boundary

end Knot.ConormalSheaf
