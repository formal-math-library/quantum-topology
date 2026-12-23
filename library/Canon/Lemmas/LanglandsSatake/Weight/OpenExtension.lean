import Canon.Lemmas.ClassicalLanglands.DModule.OpenDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.SupportRigidity
import Canon.Lemmas.ClassicalLanglands.DModule.Exact
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.SatakeCategory.DisjointSupports
import Canon.DerivedGeometry.DModulePullback

/-!
# Modules determined on an open and extensions of modules vanishing there

An extension of a module vanishing on an open `W` by a module whose sections are determined on `W`
splits, and the unit of the extension from `W` is an isomorphism over `W`.

## Main results

* `LanglandsSatake.exists_retraction_of_bijective_restriction`: the splitting.
* `LanglandsSatake.isIso_over_extendFromOpenUnit`: the unit over `W`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry ClassicalLanglands
  Opposite TopologicalSpace

namespace LanglandsSatake

section Sheaf

variable {X : AlgebraicGeometry.Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} {W : X.Opens}

/-- An extension of a module vanishing on `W` by a module whose sections are determined on `W`
splits. -/
theorem exists_retraction_of_bijective_restriction {M E Q : SheafOfModules.{u} R}
    (hM : ∀ V : X.Opens, Function.Bijective
      (M.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op))
    {i : M ⟶ E} {q : E ⟶ Q} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hQ : IsZero (Q.over W)) : ∃ r : E ⟶ M, i ≫ r = 𝟙 M := by
  let F := SheafOfModules.overFunctor R W
  have : PreservesColimitsOfSize.{0, 0} F :=
    (SheafOfModules.overPushforwardOverAdj.{u} (R := R) W).leftAdjoint_preservesColimits
  have := hS.mono_f
  have := hS.epi_g
  have : Epi (F.map i) := by
    have hc := isColimitCoforkMapOfIsColimit' F w hS.gIsCokernel
    refine Preadditive.epi_of_cancel_zero _ fun {Z} m hm => ?_
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc m hm
    rw [← hl, hQ.eq_of_src l 0, comp_zero]
  have : Mono (F.map i) := F.map_mono i
  have : IsIso (F.map i) := isIso_of_mono_of_epi _
  obtain ⟨r, hr⟩ := SheafOfModules.exists_over_map_eq (K := E) (B := M) hM (inv (F.map i))
  refine ⟨r, sub_eq_zero.1 (SheafOfModules.eq_zero_of_over_eq_zero (W := W)
    (fun V => (hM V).1) _ ?_)⟩
  change F.map (i ≫ r - 𝟙 M) = 0
  rw [Functor.map_sub, Functor.map_comp, show F.map r = _ from hr, IsIso.hom_inv_id,
    CategoryTheory.Functor.map_id, sub_self]

variable {M : SheafOfModules.{u} R}

/-- The unit of the extension from `W` is an isomorphism over `W`. -/
theorem isIso_over_extendFromOpenUnit :
    IsIso ((SheafOfModules.overFunctor R W).map ((extendFromOpenUnit W R).app M)) := by
  refine SheafOfModules.isIso_over_of_bijective _ fun T hT => ?_
  have h : T ≤ W ⊓ T := le_inf hT le_rfl
  refine Function.bijective_iff_has_inverse.2 ⟨fun x : M.val.obj (op (W ⊓ T)) => resHom M h x,
    fun x => ?_, fun x => ?_⟩
  · refine (resHom_resHom M h (inf_le_right : W ⊓ T ≤ T) x).trans ?_
    exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op T)) x
  · refine (resHom_resHom M (inf_le_right : W ⊓ T ≤ T) h x).trans ?_
    exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op (W ⊓ T))) x

end Sheaf

end LanglandsSatake

end
