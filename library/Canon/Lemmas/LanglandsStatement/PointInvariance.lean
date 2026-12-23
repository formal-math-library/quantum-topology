import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.InvariantAlong.TransferPullback

/-!
# D-modules on a point

On a scheme over a field that maps isomorphically to the base every D-module is quasi-coherent,
so it has an inverse image along any map from a smooth scheme and is invariant along such a map
and itself.

## Main results

* `LanglandsStatement.isQuasicoherentDModule_of_isIso`.
* `LanglandsStatement.isInvariantAlong_self_of_isIso`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands TopologicalSpace
  Opposite

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) [IsIso X.hom]

/-- A D-module on a point is quasi-coherent. -/
theorem isQuasicoherentDModule_of_isIso
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) : isQuasicoherentDModule X M := by
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Subsingleton X.left := (Scheme.homeoOfIso (asIso X.hom)).injective.subsingleton
  have : IsAffine X.left := IsAffine.of_isIso X.hom
  let F : X.left.Modules := (forgetAction X).obj M
  refine Scheme.Modules.isQuasicoherent_of_isLocalizingOn F (fun _ : PUnit.{u + 1} => ⊤)
    (fun _ => isAffineOpen_top X.left) iSup_const fun _ => ?_
  have hcase : ∀ f : Γ(X.left, ⊤), ⊤ ≤ X.left.basicOpen f ∨ f = 0 := by
    intro f
    have : IsIso X.hom.appTop := inferInstanceAs (IsIso (X.hom.app ⊤))
    let e : CommRingCat.of k ≅ Γ(X.left, ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm ≪≫ asIso X.hom.appTop
    obtain ⟨c, rfl⟩ := (ConcreteCategory.bijective_of_isIso e.hom).2 f
    rcases eq_or_ne c 0 with rfl | hc
    · exact Or.inr (map_zero _)
    · exact Or.inl (Scheme.basicOpen_of_isUnit _ ((IsUnit.mk0 c hc).map e.hom.hom)).ge
  constructor
  · intro f s
    rcases hcase f with h | rfl
    · refine ⟨0, F.res h s, ?_⟩
      rw [pow_zero, one_smul, Scheme.Modules.res_res, Scheme.Modules.res_self]
    · have : Subsingleton Γ(F, X.left.basicOpen (0 : Γ(X.left, ⊤))) := by
        refine ⟨fun a b => ?_⟩
        refine TopCat.Sheaf.eq_of_locally_eq'
          (⟨F.presheaf, Scheme.Modules.isSheaf F⟩ : TopCat.Sheaf Ab.{u} X.left.toTopCat)
          (fun i : PEmpty.{u + 1} => i.elim) _ (fun i => i.elim) ?_ a b fun i => i.elim
        simp
      exact ⟨0, 0, Subsingleton.elim _ _⟩
  · intro f t ht
    rcases hcase f with h | rfl
    · exact ⟨0, by
        rw [pow_zero, one_smul]
        exact Scheme.Modules.res_injective_of_le (X.left.basicOpen_le f) h
          (ht.trans (map_zero _).symm)⟩
    · exact ⟨1, by rw [pow_one, zero_smul]⟩

variable [CharZero k] [Smooth X.hom]

/-- A D-module on a point is invariant along any map from a smooth scheme and itself. -/
theorem isInvariantAlong_self_of_isIso {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
    (f : Z ⟶ X) (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    IsInvariantAlong f f M :=
  ⟨_, transferUnit f M, transferUnit f M,
    isUniversal_transferUnit f (isQuasicoherentDModule_of_isIso X M),
    isUniversal_transferUnit f (isQuasicoherentDModule_of_isIso X M)⟩

end LanglandsStatement

end
