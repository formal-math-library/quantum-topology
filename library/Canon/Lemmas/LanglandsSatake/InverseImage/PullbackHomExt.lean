import Canon.Lemmas.ClassicalLanglands.InvariantAlong.Translation
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionStalk

/-!
# Maps out of an inverse image are fixed by the pulled back sections

The stalks of `D_{X→Y} ⊗ f⁻¹M` are generated over the functions by the germs of the sections
`1 ⊗ m`, for every D-module `M`. So two maps out of it that agree on these sections are equal.

## Main results

* `LanglandsSatake.transferPullback_hom_ext`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
  (f : X ⟶ Y) {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- **Two maps out of an inverse image that agree on the sections `1 ⊗ m` are equal.** -/
theorem transferPullback_hom_ext {g g' : transferPullback f M ⟶ N}
    (h : ∀ (U : Y.left.Opens) (m : DSections M U),
      g.val.app (op (f.left ⁻¹ᵁ U)) (transferUnitOn f M le_rfl m) =
        g'.val.app (op (f.left ⁻¹ᵁ U)) (transferUnitOn f M le_rfl m)) : g = g' := by
  refine SheafOfModules.hom_ext (PresheafOfModules.Hom.ext (funext fun W => ModuleCat.hom_ext
    (LinearMap.ext fun s => ?_)))
  refine TopCat.Presheaf.section_ext (C := AddCommGrpCat.{u})
    ⟨N.val.presheaf, N.isSheaf⟩ W.unop _ _ fun x hx => ?_
  let σ (a : transferPullback f M ⟶ N) :=
    ((DerivedTensor.moduleStalk (differentialOperatorSheaf X).obj x).map a.val).hom
  have hσ : ∀ (a : transferPullback f M ⟶ N) (V : X.left.Opens) (hV : x ∈ V)
      (t : DSections (transferPullback f M) V),
      σ a (TopCat.Presheaf.germ (transferPullback f M).val.presheaf V x hV t) =
        TopCat.Presheaf.germ N.val.presheaf V x hV (a.val.app (op V) t) := fun a V hV t =>
    TopCat.Presheaf.stalkFunctor_map_germ_apply V x hV
      ((PresheafOfModules.toPresheaf (differentialOperatorSheaf X).obj).map a.val) t
  refine (hσ g W.unop hx s).symm.trans (Eq.trans ?_ (hσ g' W.unop hx s))
  let := (f.left.stalkMap x).hom.toAlgebra
  let := stalkFunctionModule M (f.left x)
  obtain ⟨z, hz⟩ := (bijective_stalkBaseChange_transferUnit f M x).2
    (TopCat.Presheaf.germ (transferPullback f M).val.presheaf W.unop x hx s)
  rw [← hz]
  clear hz
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ((congrArg (σ g) (map_zero _)).trans (map_zero _)).trans
      ((congrArg (σ g') (map_zero _)).trans (map_zero _)).symm
  | add a b ha hb =>
    exact ((congrArg (σ g) (map_add _ a b)).trans (map_add _ _ _)).trans
      (((congrArg (σ g') (map_add _ a b)).trans (map_add _ _ _)).trans
        (congrArg₂ (· + ·) ha hb).symm).symm
  | tmul b y =>
    obtain ⟨U, hU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf y
    refine (map_smul (σ g) _ _).trans (Eq.trans (congrArg (_ • ·) ?_) (map_smul (σ g') _ _).symm)
    have e := (transferUnit f M).stalkHom_germ x hU m
    exact (congrArg (σ g) e).trans ((hσ g _ hU _).trans ((congrArg _ (h U m)).trans
      ((hσ g' _ hU _).symm.trans (congrArg (σ g') e).symm)))

end LanglandsSatake
