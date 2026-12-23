import Canon.Lemmas.FurtherTheory.OblomkovSlice.Space
import Canon.OblomkovRozansky.Convolution

/-!
# Maps between slices

A map `𝒳_(ℓ'+1) → 𝒳_(ℓ+1)` of spaces with an action of `G` induces a map of the slices.  A
projection that keeps the first copy of `G × 𝔫` induces a projection.  This gives the maps
`π₁₂°, π₂₃°, π₁₃° : 𝒳_3° → 𝒳_2°` of Oblomkov and Rozansky.

## Main definitions

* `FurtherTheory.GSlice.sliceMorphism`: the map of slices induced by a map of spaces.
* `FurtherTheory.GSlice.sliceProjection`: the projection of slices induced by a projection.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherTheory.GSlice

variable {n ℓ ℓ' : ℕ}

/-! ### Maps -/

/-- The map of slices induced by a map of spaces. -/
def sliceMorphism
    (φ : BorelSpace.Morphism (configurationSpace n (ℓ' + 1)) (configurationSpace n (ℓ + 1))) :
    BorelSpace.Morphism (sliceSpace n ℓ') (sliceSpace n ℓ) where
  toFun p := toSlice (φ.toFun (ofSlice p))
  copies := φ.copies
  regular _ ha := comp_ofSlice_mem (φ.regular _ (comp_toSlice_mem ha))
  map_smul h p := by
    rw [ofSlice_smul, φ.map_smul, toSlice_smul]
    rfl

/-- The projection to the slice commutes with the map of slices. -/
theorem sliceMorphism_toSlice
    (φ : BorelSpace.Morphism (configurationSpace n (ℓ' + 1)) (configurationSpace n (ℓ + 1)))
    (z : (configurationSpace n (ℓ' + 1)).Point) :
    (sliceMorphism φ).toFun (toSlice z) = toSlice (φ.toFun z) := by
  have h : forgetG n (ℓ + 1) (restrictHom _ n φ.copies (frame z)) = 1 := rfl
  conv_rhs => rw [← frame_smul_ofSlice z, φ.map_smul, toSlice_smul, h, one_smul]
  rfl

/-! ### Projections -/

/-- A space with an action of `G × B^(ℓ+1) × T_sc`, restricted to the stabilizer of the slice. -/
def stabilizedSpace (S : BorelSpace (GL (Fin n) ℂ) (regularFunctions (Fin n) ℂ) n (ℓ + 1)) :
    BorelSpace Unit unitFunctions n (ℓ + 1) where
  Point := S.Point
  action := MulAction.compHom S.Point (stabilize n ℓ)
  ring := S.ring
  regular_inv _ _ := Algebra.mem_top
  regular_smul a ha := prodRing_comp_fst (stabilize n ℓ) (fun _ => comp_stabilize_mem)
    (S.regular_smul a ha)

/-- A point with `g₁ = 1` lies on the slice. -/
theorem ofSlice_toSlice {z : (configurationSpace n (ℓ + 1)).Point} (hz : ConfigPoint.g z 0 = 1) :
    ofSlice (toSlice z) = z := by
  have h := frame_smul_ofSlice z
  rwa [show frame z = 1 from Prod.ext hz rfl, one_smul] at h

/-- The points of the slice have `g₁ = 1`. -/
theorem g_ofSlice (p : (sliceSpace n ℓ).Point) : ConfigPoint.g (ofSlice p) 0 = 1 :=
  congrArg Prod.fst (frame_ofSlice p)

variable (P : (configurationSpace n (ℓ + 2)).Projection (configurationSpace n (ℓ + 1)))
  (hP : ∀ z, ConfigPoint.g (P.toMorphism.toFun z) 0 = ConfigPoint.g z 0)

/-- The projection of slices induced by a projection that keeps the first copy of `G`. -/
def sliceProjection : (sliceSpace n (ℓ + 1)).Projection (sliceSpace n ℓ) where
  copy := P.copy
  fibre := stabilizedSpace P.fibre
  equiv :=
    { toFun := fun p => (toSlice (P.equiv (ofSlice p)).1, (P.equiv (ofSlice p)).2)
      invFun := fun q => toSlice (P.equiv.symm (ofSlice q.1, q.2))
      left_inv := fun p => by
        have h : ConfigPoint.g (P.equiv (ofSlice p)).1 0 = 1 := (hP _).trans (g_ofSlice p)
        simp only [ofSlice_toSlice h, Prod.mk.eta, Equiv.symm_apply_apply, toSlice_ofSlice]
      right_inv := fun q => by
        have h : ConfigPoint.g (P.equiv.symm (ofSlice q.1, q.2)) 0 = 1 := by
          rw [← hP, BorelSpace.Projection.toMorphism]
          simp only [Equiv.apply_symm_apply, g_ofSlice]
        simp only [ofSlice_toSlice h, Equiv.apply_symm_apply, toSlice_ofSlice] }
  equiv_smul h p := by
    rw [Equiv.coe_fn_mk, ofSlice_smul, P.equiv_smul, toSlice_smul]
    rfl
  ring_iff a := by
    refine ⟨fun ha => prodRing_comp_fst ofSlice (fun _ => comp_ofSlice_mem)
      ((P.ring_iff _).1 (comp_toSlice_mem ha)), fun ha => ?_⟩
    have h := comp_ofSlice_mem (P.mem_ring_of_mem_prodRing
      (prodRing_comp_fst toSlice (fun _ => comp_toSlice_mem) ha))
    convert h using 1
    funext p
    have h : ConfigPoint.g (P.equiv (ofSlice p)).1 0 = 1 := (hP _).trans (g_ofSlice p)
    simp [ofSlice_toSlice h]

end FurtherTheory.GSlice
