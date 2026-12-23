/-
Mapping cylinders of X-homeomorphisms of X-surfaces, and how they compose.
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.SurfaceModel
import Canon.Lemmas.HQFT.StateSum.Cylinder.Orientation
import Canon.Lemmas.HQFT.StateSum.Cylinder.Stack

/-!
# Mapping cylinders

The mapping cylinder of an X-homeomorphism `f : M → N` of X-surfaces is the cylinder over `M` whose
outgoing base is read as `N` through `f`.  Mapping cylinders of composable X-homeomorphisms glue to
the mapping cylinder of the composite.

## Main definitions

* `FurtherTheory.mappingCylinder f`: the mapping cylinder, an X-cobordism from `M` to `N`.
* `FurtherTheory.mappingCylinderGluing f g`: the mapping cylinders of `f` and `g` glue to that of
  their composite.
-/

open scoped Manifold ContDiff
open Set HQFT InstantonFloer Manifold Manifold.ProdOverHalfSpace DefectTQFT.SurfaceModel

universe v

noncomputable section

namespace FurtherTheory

variable {X : Type v} [TopologicalSpace X] {x : X} {M N L : XManifold.{0} X x 2}

/-- The end of the cylinder over `M` read through an X-homeomorphism onto `N` has the orientation
of an outgoing base. -/
theorem orientation_slice_symm (f : M.XHomeomorph N) (m : N.M) :
    0 < (((M.cylinderCobordism.orientation.sign (M.slice ⊤ (f.toDiffeomorph.symm m)) *
        N.orientation.sign m : ℤˣ) : ℤ) : ℝ) *
      boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ 3) (M.slice ⊤ ∘ f.toDiffeomorph.symm) m) := by
  have hs : MDifferentiableAt (𝓡 2) (𝓡∂ 3) (M.slice ⊤) (f.toDiffeomorph.symm m) :=
    (M.contMDiff_slice ⊤ _).mdifferentiableAt (by simp)
  have hm : (mfderiv (𝓡 2) (𝓡∂ 3) (M.slice ⊤ ∘ f.toDiffeomorph.symm) m :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        mfderiv (𝓡 2) (𝓡∂ 3) (M.slice ⊤) (f.toDiffeomorph.symm m)).comp
        (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 2) (𝓡 2) f.toDiffeomorph.symm m) :=
    mfderiv_comp m hs (f.toDiffeomorph.symm.mdifferentiable (by simp) m)
  have h0 : ∀ v, (show EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 2) (𝓡∂ 3) (M.slice ⊤) (f.toDiffeomorph.symm m)) v 0 = 0 := fun v => by
    rw [M.mfderiv_slice]
    exact (modelEquiv_apply_zero 2 _).trans rfl
  have key : ∀ (w s t : ℤˣ) (d b : ℝ), 0 < (((w * t : ℤˣ) : ℤ) : ℝ) * b →
      0 < (((s * t : ℤˣ) : ℤ) : ℝ) * d → 0 < (((w * s : ℤˣ) : ℤ) : ℝ) * (d * b) := by
    intro w s t d b hb hd
    have h := ManifoldOrientation.coe_sign_mul_self t
    refine (mul_pos hd hb).trans_eq ?_
    push_cast
    linear_combination ((w : ℤ) : ℝ) * ((s : ℤ) : ℝ) * d * b * h
  rw [show boundaryOrientationDet (mfderiv (𝓡 2) (𝓡∂ 3) (M.slice ⊤ ∘ f.toDiffeomorph.symm) m) = _
    from (congrArg boundaryOrientationDet hm).trans (boundaryOrientationDet_comp_right h0 _)]
  exact key _ _ _ _ _ (M.cylinderCobordism.orientation₁ (f.toDiffeomorph.symm m))
    (f.isPreserving.symm (by simp) f.toDiffeomorph m)

/-- The **mapping cylinder** of an X-homeomorphism `f : M → N`: the cylinder over `M` whose outgoing
base is read as `N` through `f`. -/
def mappingCylinder (f : M.XHomeomorph N) : XCobordism.{0} X x 2 where
  toCobordism :=
    { M.cylinderCobordism.toCobordism with
      base₁ := N.toPointedClosedManifold
      incl₁ := M.slice ⊤ ∘ f.toDiffeomorph.symm
      isClosedEmbedding₁ := M.cylinderCobordism.isClosedEmbedding₁.comp
        f.toDiffeomorph.symm.toHomeomorph.isClosedEmbedding
      contMDiff₁ := (M.contMDiff_slice ⊤).comp f.toDiffeomorph.symm.contMDiff
      disjoint_range := M.cylinderCobordism.disjoint_range.mono_right (range_comp_subset_range _ _)
      range_union := (congrArg (range M.cylinderCobordism.incl₀ ∪ ·) (Function.Surjective.range_comp
        f.toDiffeomorph.symm.surjective (M.slice ⊤))).trans M.cylinderCobordism.range_union
      orientation₁ := orientation_slice_symm f }
  charMap := M.cylinderCobordism.charMap
  charMap_basepoint₀ := M.charMap_basepoint
  charMap_basepoint₁ := fun p hp => M.charMap_basepoint _ (by
    rw [← f.symm.image_basepoints]
    exact mem_image_of_mem _ hp)

/-- The outgoing base of the mapping cylinder of `f : M → N` is `N`. -/
def mappingCylinderEnd (f : M.XHomeomorph N) : (mappingCylinder f).xBase₁.XHomeomorph N where
  toDiffeomorph := Diffeomorph.refl (𝓡 2) N.M ∞
  isPreserving := N.orientation.isPreserving_id
  image_basepoints := image_id _
  charMap_comp m := (f.symm.charMap_comp m).symm

/-- The mapping cylinder of `f` is a cylinder over `M`, with the identity at its incoming and `f` at
its outgoing base. -/
def mappingCylinderData (f : M.XHomeomorph N) : M.Cylinder (mappingCylinder f) where
  toDiffeomorph := M.cylinderData.toDiffeomorph
  base₀ := XManifold.XHomeomorph.refl M
  base₁ := f.trans (mappingCylinderEnd f).symm
  zero := M.cylinderData.zero
  one m := (M.cylinderData.one m).trans
    (congrArg (M.slice ⊤) (f.toDiffeomorph.symm_apply_apply m).symm)
  charMap_basepoint := M.cylinderData.charMap_basepoint

/-- The mapping cylinders of `f : M → N` and `g : N → L` glue along `N` to the mapping cylinder of
the composite. -/
def mappingCylinderGluing (f : M.XHomeomorph N) (g : N.XHomeomorph L) :
    XCobordism.Gluing (mappingCylinder f) (mappingCylinder g) (mappingCylinder (f.trans g))
      (mappingCylinderEnd f) where
  j₀ := (cylGluing x M).j₀
  j₁ := (cylGluing x M).j₁ ∘ (XManifold.cylinderMap f.symm).toDiffeomorph
  isClosedEmbedding₀ := (cylGluing x M).isClosedEmbedding₀
  isClosedEmbedding₁ := (cylGluing x M).isClosedEmbedding₁.comp
    (XManifold.cylinderMap f.symm).toDiffeomorph.toHomeomorph.isClosedEmbedding
  contMDiff₀ := (cylGluing x M).contMDiff₀
  contMDiff₁ := (cylGluing x M).contMDiff₁.comp
    (XManifold.cylinderMap f.symm).toDiffeomorph.contMDiff
  isPreserving₀ := (cylGluing x M).isPreserving₀
  isPreserving₁ := (cylGluing x M).isPreserving₁.comp (XManifold.cylinderMap f.symm).isPreserving
    (fun p => ((cylGluing x M).contMDiff₁ p).mdifferentiableAt (by simp))
    ((XManifold.cylinderMap f.symm).toDiffeomorph.mdifferentiable (by simp))
  glue m := (cylGluing x M).glue (f.toDiffeomorph.symm m)
  range_inter := ((congrArg (range (cylGluing x M).j₀ ∩ ·) (Function.Surjective.range_comp
      (XManifold.cylinderMap f.symm).toDiffeomorph.surjective (cylGluing x M).j₁)).trans
    (cylGluing x M).range_inter).trans (Function.Surjective.range_comp
      f.toDiffeomorph.symm.surjective ((cylGluing x M).j₀ ∘ M.slice ⊤)).symm
  range_union := (congrArg (range (cylGluing x M).j₀ ∪ ·) (Function.Surjective.range_comp
      (XManifold.cylinderMap f.symm).toDiffeomorph.surjective (cylGluing x M).j₁)).trans
    (cylGluing x M).range_union
  base₀ := XManifold.XHomeomorph.refl M
  base₁ :=
    { toDiffeomorph := Diffeomorph.refl (𝓡 2) L.M ∞
      isPreserving := L.orientation.isPreserving_id
      image_basepoints := image_id _
      charMap_comp := fun m => f.symm.charMap_comp (g.toDiffeomorph.symm m) }
  incl₀_comp := (cylGluing x M).incl₀_comp
  incl₁_comp m := (cylGluing x M).incl₁_comp (f.toDiffeomorph.symm (g.toDiffeomorph.symm m))
  charMap₀ := (cylGluing x M).charMap₀
  charMap₁ p := ((cylGluing x M).charMap₁ _).trans ((XManifold.cylinderMap f.symm).charMap_comp p)

end FurtherTheory

end
