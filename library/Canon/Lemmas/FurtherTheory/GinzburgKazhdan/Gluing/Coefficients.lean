/-
Matrix coefficients of representations as functions of the points of a group.
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.HomComodule
import Canon.Lemmas.Comodule.Tannaka.FibreFunctor.FiniteType
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.BalancedFunctions
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist
import Canon.Lemmas.SatakeCategory.DualGroup.Reductive

/-!
# Matrix coefficients

The function `g ↦ η (g⁻¹ v)` of a vector `v` and a linear form `η` of a representation comes from a
function on the group, with derivative `-η (x v)` at the unit.  Finitely many functions on the
group are of this form for one vector `v`, whose translates span the representation.

## Main results

* `FurtherTheory.GinzburgKazhdan.unitDerivative_apply_pointAct_inv`: the derivative.
* `FurtherTheory.GinzburgKazhdan.exists_cyclic_coefficient`: functions as coefficients.
-/

noncomputable section

open HopfAlgebra WithConv SatakeCategory FDComod

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.GinzburgKazhdan

section Dual

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- The dual of a representation. -/
theorem exists_dual (M : FDComod k H) :
    ∃ (D : FDComod k H) (e : D.carrier ≃ₗ[k] Module.Dual k M), ∀ (φ : H →ₗ[k] k) x m,
      e (act φ D x) m = e x (act (φ ∘ₗ antipode k) M m) := by
  let b := Module.finBasis k M
  have hc : IsComatrix (k := k) (coeff M b) := isComatrix_coeff M b
  refine ⟨ofMatrix (fun i j ↦ antipode k (coeff M b j i)) hc.transpose_antipode,
    (Pi.basisFun k (Fin (Module.finrank k M))).toDualEquiv ≪≫ₗ b.equivFun.dualMap,
    fun φ x m ↦ (toDual_act_transpose_antipode hc φ x (b.equivFun m)).trans ?_⟩
  exact congrArg ((Pi.basisFun k (Fin (Module.finrank k M))).toDual x)
    (LinearMap.congr_fun (act_comm (φ ∘ₗ antipode k) (isoOfMatrix M b).hom) m).symm

end Dual

variable {G : ComplexAlgebraicGroup} (V : FDComod ℂ G.functions)

/-- A matrix coefficient is the value of a function on the group. -/
theorem apply_pointAct (η : V →ₗ[ℂ] ℂ) (g : PointGroup G) (v : V) :
    η (pointAct V g v) = g.ofConv (coeffMap V η v) :=
  apply_act V η g.ofConv.toLinearMap v

/-- A matrix coefficient at the inverse. -/
theorem apply_pointAct_inv (η : V →ₗ[ℂ] ℂ) (g : PointGroup G) (v : V) :
    η (pointAct V g⁻¹ v) = g.ofConv (antipode ℂ (coeffMap V η v)) :=
  apply_pointAct V η g⁻¹ v

/-- The image of a point under an involution of the group, as a homomorphism. -/
def involutionPoint (θ : GarsideBaxter.MooreTachikawa.GroupInvolution G) :
    PointGroup G →* PointGroup G where
  toFun g := toConv (θ.point g.ofConv)
  map_one' := ofConv_injective <| AlgHom.ext fun f ↦ congrArg (algebraMap ℂ ℂ) (θ.counit_apply f)
  map_mul' g h := ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib g h θ.hom)

/-- A matrix coefficient at the image under an involution. -/
theorem apply_pointAct_involutionPoint (θ : GarsideBaxter.MooreTachikawa.GroupInvolution G)
    (η : V →ₗ[ℂ] ℂ) (g : PointGroup G) (v : V) :
    η (pointAct V (involutionPoint θ g) v) = g.ofConv (θ.hom (coeffMap V η v)) :=
  apply_pointAct V η (involutionPoint θ g) v

variable [Algebra.Smooth ℂ G.functions]

/-- The derivative of a matrix coefficient along the inverse. -/
theorem unitDerivative_apply_pointAct_inv (x : G.LieAlg) (η : V →ₗ[ℂ] ℂ) (v : V) :
    unitDerivative x (fun h ↦ η (pointAct V h⁻¹ v)) = -η (V.lieAction x v) := by
  rw [unitDerivative_eq fun h ↦ apply_pointAct_inv V η h v, PointDerivation.toForm_antipode,
    lieAction_apply, apply_act]

/-- The derivative of a matrix coefficient along an involution. -/
theorem unitDerivative_apply_pointAct_involutionPoint
    (θ : GarsideBaxter.MooreTachikawa.GroupInvolution G) (x : G.LieAlg) (η : V →ₗ[ℂ] ℂ) (v : V) :
    unitDerivative x (fun h ↦ η (pointAct V (involutionPoint θ h) v)) =
      η (V.lieAction (θ.lie x) v) := by
  rw [unitDerivative_eq fun h ↦ apply_pointAct_involutionPoint V θ η h v, lieAction_apply,
    apply_act, θ.toForm_lie]

/-- Finitely many functions on the group are matrix coefficients of one vector, whose translates
span the representation. -/
theorem exists_cyclic_coefficient {E : Set G.functions} (hE : E.Finite) :
    ∃ (V : FDComod ℂ G.functions) (v : V),
      Submodule.span ℂ (Set.range fun g : PointGroup G ↦ pointAct V g⁻¹ v) = ⊤ ∧
        ∀ f ∈ E, ∃ η : V →ₗ[ℂ] ℂ, ∀ g, η (pointAct V g⁻¹ v) = g.ofConv f := by
  obtain ⟨W, hW⟩ := exists_stableSub_forall_mem (k := ℂ) hE.toFinset
  obtain ⟨D, e, he⟩ := exists_dual W.comod
  have key (g : PointGroup G) (x : W.comod) :
      e (pointAct D g⁻¹ (e.symm W.counitFun)) x = g.ofConv (regularSubIncl W.1 W.2.2 x) := by
    refine (he _ _ _).trans ?_
    rw [e.apply_symm_apply, apply_act, StableSub.coeffMap_counitFun]
    exact congrArg (fun h : PointGroup G ↦ h.ofConv _) (inv_inv g)
  refine ⟨D, e.symm W.counitFun, ?_, fun f hf ↦ ?_⟩
  · by_contra hlt
    obtain ⟨l, hl, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hlt)
    let x := (Module.evalEquiv ℂ W.comod).symm (l ∘ₗ e.symm.toLinearMap)
    have hx (d : D) : l d = e d x := by
      rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        e.symm_apply_apply]
    have h0 : x = 0 := by
      refine regularSubIncl_injective W.1 W.2.2 ((ext_of_forall_point fun g ↦ ?_).trans
        (map_zero _).symm)
      rw [← key, ← hx, map_zero]
      exact hle (Submodule.subset_span ⟨g, rfl⟩)
    exact hl (LinearMap.ext fun d ↦ by rw [hx, h0, map_zero, LinearMap.zero_apply])
  · obtain ⟨x, rfl⟩ := exists_regularSubIncl_eq W.1 W.2.2 (hW f (hE.mem_toFinset.2 hf))
    exact ⟨LinearMap.applyₗ x ∘ₗ e.toLinearMap, fun g ↦ key g x⟩

end FurtherTheory.GinzburgKazhdan
