import Canon.DerivedGeometry.DModules
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.OpenClosed
import Canon.Lemmas.LanglandsStatement.SupportedExtUniv
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# Maps from extensions by zero to functions

The functions on a non-empty open, extended by zero, map to all functions, while a sheaf without
stalk at the generic point of an integral scheme does not.

## Main results

* `LanglandsStatement.exists_extendByZero_hom_ne_zero`
* `LanglandsStatement.hom_structureModule_eq_zero`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- There are functions on a non-empty open. -/
theorem sectionsSupportedInι_structureModule_ne_zero (U : X.left.Opens) [Nonempty U] :
    sectionsSupportedInι (structureModule X) U ≠ 0 := by
  intro h
  let s : (sectionsSupportedIn (structureModule X) U).val.obj (op U) :=
    ⟨(1 : Γ(X.left, U)), fun x hx hx' => absurd hx hx'⟩
  exact one_ne_zero (α := Γ(X.left, U))
    (ConcreteCategory.congr_hom (congrArg (fun g => g.val.app (op U)) h) s)

/-- The functions on a non-empty open, extended by zero, map to all functions. -/
theorem exists_extendByZero_hom_ne_zero (U : X.left.Opens) [Nonempty U] {Z : Set X.left}
    (hZ : IsLocallyClosed Z) (h : Z = U) :
    ∃ f : (extendByZero hZ).obj (structureModule X) ⟶ structureModule X, f ≠ 0 := by
  let O := structureModule X
  obtain ⟨f, hf⟩ := exists_isCanonical_of_open hZ isClosed_univ.isLocallyClosed
    (Set.subset_univ _) U.isOpen ((Set.inter_univ _).trans h.symm) O
  have := isIso_restrictToClosed_univ O
  refine ⟨f ≫ inv (restrictToClosed O isClosed_univ), fun h0 => ?_⟩
  replace h0 : f = 0 := by simpa using congrArg (· ≫ restrictToClosed O isClosed_univ) h0
  refine sectionsSupportedInι_structureModule_ne_zero X U (hom_ext_stalkAb fun x => ?_)
  by_cases hx : x ∈ U
  · have h1 := hf x (h.symm ▸ hx) trivial
    rw [h0, Functor.map_zero, zero_comp] at h1
    have h2 : IsZero ((stalkAb (differentialOperatorSheaf X) x).obj O) :=
      (IsZero.iff_id_eq_zero _).2 (by
        rw [← (stalkExtendByZeroIso hZ O (h.symm ▸ hx)).inv_hom_id, ← h1, comp_zero])
    exact h2.eq_of_tgt _ _
  · exact (isZero_stalkAb_sectionsSupportedIn O hx).eq_of_src _ _

variable {X}

/-- A sheaf without stalk at the generic point of an integral scheme has no map to the functions. -/
theorem hom_structureModule_eq_zero [IsIntegral X.left]
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hN : IsZero ((stalkAb (differentialOperatorSheaf X) (genericPoint X.left)).obj N))
    (f : N ⟶ structureModule X) : f = 0 := by
  refine hom_ext_stalkAb fun x => ?_
  ext t
  obtain ⟨U, hx, s, rfl⟩ := exists_stalkGerm_eq t
  have hη : genericPoint X.left ∈ U :=
    ((genericPoint_spec X.left).mem_open_set_iff U.isOpen).2 (by simpa using ⟨x, hx⟩)
  have h0 : stalkGerm (structureModule X) U _ hη (f.val.app (op U) s) = 0 := by
    rw [← stalkAb_map_stalkGerm, hN.eq_of_src ((stalkAb _ _).map f) 0]
    rfl
  have h1 : f.val.app (op U) s = 0 := by
    obtain ⟨W, hW, i, j, h⟩ := TopCat.Presheaf.germ_eq (structureModule X).val.presheaf _ hη hη
      (f.val.app (op U) s) 0 (h0.trans (map_zero _).symm)
    have : Nonempty W := ⟨_, hW⟩
    exact map_injective_of_isIntegral X.left i (h.trans ((map_zero _).trans (map_zero _).symm))
  rw [stalkAb_map_stalkGerm, h1, map_zero, Functor.map_zero]
  rfl

end LanglandsStatement
