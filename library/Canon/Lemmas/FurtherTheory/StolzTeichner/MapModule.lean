import Canon.Lemmas.FurtherTheory.StolzTeichner.Superdomain
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Maps from a superdomain to a module over the exterior algebra

A function on the superdomain `W^{p|q}` has a value in the exterior algebra at every point of `W`.
So the functions on an open set act on the maps from it to any module over the exterior algebra.
Over `ℝ^{0|q}` these maps are the elements of the module.

## Main definitions

* `FurtherTheory.CSManifold.values`: the values of a function.
* `FurtherTheory.CSManifold.mapModule`: the module of maps.
* `FurtherTheory.CSManifold.restrictMap`: the restriction of maps.
-/

open TopologicalSpace Set

noncomputable section

namespace FurtherTheory.CSManifold

open Supermanifold (openImage)

section Maps

variable {X E : Type} [TopologicalSpace X] [AddCommGroup E] [Module ℂ E] {U V : Opens X}

/-- The restriction of maps to a smaller open set. -/
def restrictMap (h : U ≤ V) : (V → E) →ₗ[ℂ] U → E :=
  LinearMap.funLeft ℂ E (Opens.inclusion h)

theorem glue_map {ι : Type} (U : ι → Opens X) (x : ∀ i, U i → E)
    (hx : ∀ i j, restrictMap (inf_le_left : U i ⊓ U j ≤ U i) (x i) =
      restrictMap (inf_le_right : U i ⊓ U j ≤ U j) (x j)) :
    ∃! y : ↥(iSup U) → E, ∀ i, restrictMap (le_iSup U i) y = x i := by
  choose c hc using fun w : ↥(iSup U) => Opens.mem_iSup.1 w.2
  exact ⟨fun w => x (c w) ⟨w.1, hc w⟩, fun i => funext fun w =>
    congrFun (hx (c (Opens.inclusion (le_iSup U i) w)) i) ⟨w.1, hc _, w.2⟩,
    fun y hy => funext fun w => congrFun (hy (c w)) ⟨w.1, hc w⟩⟩

theorem isInducing_restrictMap [TopologicalSpace E] {ι : Type} (U : ι → Opens X) :
    Topology.IsInducing fun (y : ↥(iSup U) → E) i => restrictMap (le_iSup U i) y := by
  choose c hc using fun w : ↥(iSup U) => Opens.mem_iSup.1 w.2
  refine Topology.IsInducing.of_comp
    (g := fun (x : ∀ i, U i → E) w => x (c w) ⟨w.1, hc w⟩)
    (continuous_pi fun i => continuous_pi fun _ => continuous_apply _) ?_ Topology.IsInducing.id
  exact continuous_pi fun w => (continuous_apply _).comp (continuous_apply _)

end Maps

variable {p q : ℕ} {W : Opens (EuclideanSpace ℝ (Fin p))} (U : Opens (superDomain p q W).space)

/-- The values of a function on a superdomain, in the exterior algebra. -/
def values : (superDomain p q W).functions U →ₐ[ℂ] U → ExteriorAlgebra ℂ (Fin q → ℂ) :=
  AlgHom.pi fun x => (Pi.evalAlgHom ℂ _ (⟨x.1.1, x.1, x.2, rfl⟩ : openImage _)).comp
    (Subalgebra.val (grassmannFunctions p q _))

variable {E : Type} [AddCommGroup E] [Module ℂ E]
  (ρ : ExteriorAlgebra ℂ (Fin q → ℂ) →ₐ[ℂ] Module.End ℂ E)

/-- The functions on an open set act on the maps from it to a module over the exterior algebra. -/
@[instance_reducible]
def mapModule : Module ((superDomain p q W).functions U) (U → E) where
  smul a x w := ρ (values U a w) (x w)
  one_smul x := funext fun w => by
    change ρ (values U 1 w) (x w) = x w
    rw [map_one, Pi.one_apply, map_one, Module.End.one_apply]
  mul_smul a b x := funext fun w => by
    change ρ (values U (a * b) w) (x w) = ρ (values U a w) (ρ (values U b w) (x w))
    rw [map_mul, Pi.mul_apply, map_mul, Module.End.mul_apply]
  smul_zero a := funext fun w => map_zero (ρ (values U a w))
  smul_add a x y := funext fun w => map_add (ρ (values U a w)) _ _
  add_smul a b x := funext fun w => by
    change ρ (values U (a + b) w) (x w) = ρ (values U a w) (x w) + ρ (values U b w) (x w)
    rw [map_add, Pi.add_apply, map_add, LinearMap.add_apply]
  zero_smul x := funext fun w => by
    change ρ (values U 0 w) (x w) = 0
    rw [map_zero, Pi.zero_apply, map_zero, LinearMap.zero_apply]

theorem isScalarTower_map : letI := mapModule U ρ
    IsScalarTower ℂ ((superDomain p q W).functions U) (U → E) := by
  let _ := mapModule U ρ
  refine ⟨fun c a x => funext fun w => ?_⟩
  change ρ (values U (c • a) w) (x w) = c • ρ (values U a w) (x w)
  rw [map_smul, Pi.smul_apply, map_smul, LinearMap.smul_apply]

theorem continuous_smul_map [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℂ E]
    (hρ : ∀ v, Continuous (ρ v)) {τ : TopologicalSpace ((superDomain p q W).functions U)}
    (h : ∀ w s, Continuous fun a => (grassmannBasis q).repr (values U a w) s) :
    letI := mapModule U ρ
    Continuous fun p : (superDomain p q W).functions U × (U → E) => p.1 • p.2 := by
  refine continuous_pi fun w => ?_
  have e : ∀ (a : (superDomain p q W).functions U) (x : E), ρ (values U a w) x =
      ∑ s, (grassmannBasis q).repr (values U a w) s • ρ (grassmannBasis q s) x := fun a x => by
    conv_lhs => rw [← (grassmannBasis q).sum_repr (values U a w)]
    rw [map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, LinearMap.smul_apply]
  change Continuous fun p : (superDomain p q W).functions U × (U → E) => ρ (values U p.1 w) (p.2 w)
  simp only [e]
  exact continuous_finsetSum _ fun s _ => ((h w s).comp continuous_fst).smul
    ((hρ _).comp ((continuous_apply w).comp continuous_snd))

end FurtherTheory.CSManifold

end
