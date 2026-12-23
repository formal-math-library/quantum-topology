import Canon.Lemmas.SSet.HomSpaceTwoCocycles
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# The simplicial set of two-cocycles is not contractible

A homotopy from a constant map to the identity of `K(ℤ/2, 2)` would give on its nonzero triangle
a prism of cocycles that is constant on the sides and on the bottom, and nonzero on the top.

## Main results

* `InfinityCat.TwoCocyclesMapSpace.isEmpty_homotopy_const_id`: no homotopy joins a constant map
  to the identity.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite HigherCat

namespace InfinityCat

namespace TwoCocyclesMapSpace

/-- No homotopy runs from a constant map to the identity of the simplicial set of
two-cocycles. -/
theorem isEmpty_homotopy_const_id (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    IsEmpty (SSet.Homotopy (SSet.const v : (twoCocycles : SSet.{0}) ⟶ _)
      (𝟙 (twoCocycles : SSet.{0}))) := by
  refine ⟨fun H => ?_⟩
  let z : (Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}) :=
    SSet.yonedaEquiv.symm ⟨twoCochains.top, top_mem_twoCocycles⟩
  let G : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}) :=
    lift (snd _ _ ≫ z) (fst _ _) ≫ H.h
  have bottom := cochainOf_prism_bottom G v (by
    change _ ≫ lift _ _ ≫ H.h = _
    rw [comp_lift_assoc, lift_snd_assoc, Category.id_comp, lift_fst,
      show lift z (SSet.const (stdSimplex.obj₀Equiv.symm 0)) = z ≫ ι₀ by
        ext m x <;> rfl, Category.assoc, H.h₀, comp_const])
  have top : cochainOf (G ≫ twoCocycles.ι)
      ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) = true := by
    have e : (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0) =
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{0}))).app (op ⦋2⦌)
          (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :=
      Prod.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
        (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    have h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{0})) ≫ G = z := by
      change _ ≫ lift _ _ ≫ H.h = _
      rw [comp_lift_assoc, lift_snd_assoc, Category.id_comp, lift_fst,
        show lift z (SSet.const (stdSimplex.obj₀Equiv.symm 1)) = z ≫ ι₁ by
          ext m x <;> rfl, Category.assoc, H.h₁, Category.comp_id]
    rw [e]
    change cochainOf ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{0})) ≫ G) ≫
      twoCocycles.ι) _ = true
    rw [h]
    rfl
  -- over the boundary of the triangle the prism is constant
  have sides : (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ G =
      (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ SSet.const v := by
    have hz : (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι ≫ z = SSet.const v :=
      twoCocycles_hom_ext_of_hasDimensionLT _ _
    have hv : lift (SSet.const v) (𝟙 (Δ[1] : SSet.{0})) ≫ H.h = SSet.const v :=
      haveI : (Δ[1] : SSet.{0}).HasDimensionLT 2 :=
        (inferInstance : (Δ[1] : SSet.{0}).HasDimensionLE 1)
      twoCocycles_hom_ext_of_hasDimensionLT _ _
    change _ ≫ lift _ _ ≫ H.h = _
    rw [comp_lift_assoc, whiskerLeft_snd_assoc, whiskerLeft_fst, hz, comp_const, comp_const,
      show lift (SSet.const v) (fst Δ[1] ((∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0})) =
        fst _ _ ≫ lift (SSet.const v) (𝟙 _) by rw [comp_lift, comp_const, Category.comp_id],
      Category.assoc, hv, comp_const]
  have h := cochainOf_prism G
  rw [bottom, top, List.map_congr_left (g := fun _ => false) (fun x hx =>
    (cochainOf_eq_of_whiskerLeft_comp_eq sides (snd_mem_boundary_of_mem_prismSides hx)).trans
      (by rw [SSet.const_comp]; exact cochainOf_const _ _))] at h
  simp [prismSides] at h

end TwoCocyclesMapSpace

end InfinityCat
