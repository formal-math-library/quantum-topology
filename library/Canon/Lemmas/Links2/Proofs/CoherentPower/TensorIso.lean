/-
Coherent transformations out of the product of a diagram with a simplicial set.
-/
import Canon.Published2.CoherentPower
import Canon.TangleGeneral.Local.Proofs.PointedTensor

/-!
# Coherent transformations out of a product

The proofs identify the space of coherent transformations out of the product of a diagram with a
simplicial set `K` with the maps from `K` to the coherent transformations out of the diagram, by way
of strict transformations to the cobar construction. This is the official isomorphism
`Published2.CoherentPower.tensorIso`.

## Main statement

* `Published2.Links.CoherentPower.coherentTensorIso_eq`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed HigherCat HigherCat.Bridge
  Published2.CoherentPower TangleGeneral.Local
open Canon (mapSpace)
open Canon.InjectiveReplacement (Family)

namespace Published2.Links.CoherentPower

/-- The map that classifies a coherent family corresponds, as a map to the space of strict
transformations to the cobar construction, to the strict transformation of the family. -/
theorem homEquiv_ofFamily_comp {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{u}} {L : SSet.{u}}
    {φ : CoherentFamily F G L} (h : φ.IsCoherent) :
    mapSpace.homEquiv (coherentNat.ofFamily φ h ≫ (coherentNatIso F G).hom) =
      coherentEquiv F G L ⟨φ, h⟩ :=
  (Equiv.eq_symm_apply _).1 (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun k =>
    (coherentEquiv_comap (SSet.yonedaEquiv.symm k) ⟨φ, h⟩).symm)

variable {N : ℕ} (B C : NUpleSimplicialSpace.{0} N) (K : SSet.{0})

/-- **Coherent transformations out of a product**: the isomorphism of the proofs between the space
of coherent transformations from `B × K` to `C` and the maps from `K` to the space of coherent
transformations from `B` to `C` is the official one. -/
theorem coherentTensorIso_eq : coherentTensorIso B C K = tensorIso B C K := by
  refine Iso.ext (uncurry_injective ((cancel_mono (coherentNatIso B C).hom).1
    (mapSpace.homEquiv.injective (NatTrans.ext (funext fun j => ?_)))))
  have h₁ : uncurry (coherentTensorIso B C K).hom ≫ (coherentNatIso B C).hom =
      K ◁ (coherentNatIso _ C).hom ≫ member B _ K := by
    rw [← uncurry_natural_right]
    simp [coherentTensorIso, tensorMapIso, uncurry_natural_left, ← Functor.map_comp]
  have h₂ : (mapSpace.homEquiv (coherentNatIso (B ⋙ tensorRight K) C).hom).app j =
      (coherentEquiv _ C _ ⟨_, coherentNat.universal_isCoherent _ C⟩).app j := by
    rw [← homEquiv_ofFamily_comp, coherentNat.ofFamily_universal, Category.id_comp]
  refine Eq.trans ?_ (congrArg (fun f => (mapSpace.homEquiv (f ≫ (coherentNatIso B C).hom)).app j)
    (uncurry_curry (A := K) _).symm)
  refine Eq.trans ?_ (congrArg (fun f => f.app j) (homEquiv_ofFamily_comp
    (isCoherent_toParameter (coherentNat.universal_isCoherent _ C))).symm)
  rw [h₁, ← tensorEquiv_eq_member, mapSpace.homEquiv_tensorEquiv, h₂]
  exact (Family.comp_homEquiv _ _).trans
    (congrArg Family.homEquiv (Family.ext' fun _ _ _ => rfl))

end Published2.Links.CoherentPower
