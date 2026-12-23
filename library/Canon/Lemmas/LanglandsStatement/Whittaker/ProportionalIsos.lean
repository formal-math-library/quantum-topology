import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.PointTranslate
import Canon.Lemmas.ClassicalLanglands.Connection.DerivativeAlong
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalFunctions
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Scheme
import Canon.LanglandsStatement.ExtensionCharacter

/-!
# Isomorphisms of line bundles on a curve

Two isomorphisms of line bundles on a smooth projective curve over an algebraically closed field
differ by a constant.

## Main results

* `AlgebraicGeometry.exists_units_app_eq_smul`: the constant.
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  [IsSmoothProjectiveCurve f] {M N : X.Modules}

/-- **Two isomorphisms of line bundles on a curve differ by a constant.** -/
theorem exists_units_app_eq_smul (hM : M.IsInvertible) (i j : M ≅ N) :
    ∃ u : kˣ, ∀ (W : X.Opens) (s : Γ(M, W)),
      j.hom.app W s = (show Γ(X, W) from algebraMap k (overSections f W) u.1) • i.hom.app W s := by
  have : IsIntegral X := CurveBridge.isIntegral f
  have hi (W : X.Opens) (s : Γ(N, W)) : i.hom.app W (i.inv.app W s) = s :=
    congrArg (fun φ : N ⟶ N => φ.app W s) i.inv_hom_id
  obtain ⟨g, hg⟩ := exists_eq_smul_of_linear (M := M)
    (a := fun W => ((j ≪≫ i.symm).hom.app W).hom) hM
    (fun h s => (app_sectionRes (j ≪≫ i.symm).hom h s).symm)
    fun W r s => Hom.app_smul _ _ _
  obtain ⟨c, hc⟩ := (bijective_appTop_of_universallyClosed f).2 g
  let u : k := (Scheme.ΓSpecIso (.of k)).hom c
  have hu (W : X.Opens) : (show Γ(X, W) from algebraMap k (overSections f W) u) =
      X.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op g := by
    have h : (Scheme.ΓSpecIso (.of k)).inv u = c :=
      congrArg (fun φ : Γ(Spec (.of k), ⊤) ⟶ _ => φ.hom c) (Scheme.ΓSpecIso (.of k)).hom_inv_id
    change (f.appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of k)).inv u) = _
    rw [h, ← hc]
    rfl
  have h0 : u ≠ 0 := fun h => by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    obtain ⟨U, hx, e, he⟩ := hM.exists_isGenerator x
    have h1 : e = 0 := by
      have h2 : (j ≪≫ i.symm).hom.app U e = 0 := by
        refine (hg U e).trans ?_
        rw [← hu U, h, map_zero]
        exact zero_smul _ e
      have h3 := congrArg ((j ≪≫ i.symm).inv.app U) h2
      rw [map_zero] at h3
      exact (congrArg (fun φ : M ⟶ M => φ.app U e) (j ≪≫ i.symm).hom_inv_id).symm.trans h3
    have : Nonempty U := ⟨⟨x, hx⟩⟩
    refine one_ne_zero (α := Γ(X, U)) ((he U le_rfl).1 ?_)
    simp [h1]
  refine ⟨Units.mk0 u h0, fun W s => ?_⟩
  rw [Units.val_mk0, hu]
  refine (hi W _).symm.trans ((congrArg (i.hom.app W) (hg W s)).trans (Hom.app_smul _ _ _))

end AlgebraicGeometry

end
