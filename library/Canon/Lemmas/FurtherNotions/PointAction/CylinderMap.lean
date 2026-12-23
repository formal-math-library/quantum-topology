/-
The cylinder over a diffeomorphism, glued behind a 3-manifold with a tangle.
-/
import Canon.Lemmas.CGP.RightUnit
import Canon.Lemmas.FurtherNotions.QuantumAction.Squeeze
import Canon.Lemmas.WRT.PointStateSpace.MappedFilling

/-!
# The cylinder glued behind a 3-manifold whose boundary is read through a diffeomorphism

An orientation-preserving diffeomorphism `f` from a surface to another one gives the diffeomorphism
`(t, x) ↦ (t, f x)` of the cylinders over them.  Let `f` carry the banded points of a surface onto
other ones.  A 3-manifold glued to the cylinder, with the boundary read through `f` afterwards, is
the 3-manifold with the boundary read through `f`, glued to the cylinder afterwards: the part of a
tangle in the cylinder is moved by `(t, x) ↦ (t, f x)`.

## Main definitions

* `FurtherNotions.PointAction.cylinderMap f`: the diffeomorphism `(t, x) ↦ (t, f x)` of cylinders.

## Main results

* `FurtherNotions.PointAction.isGluing_mapped`: the two orders of gluing agree.
* `FurtherNotions.PointAction.image_cylinderMap_strands`: the straight strands go to straight strands.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Function Set WRT

noncomputable section

namespace FurtherNotions.PointAction

section Cylinder

variable {m : ℕ} {M N : ClosedOrientedManifold m} (f : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier)

/-- The diffeomorphism `(t, x) ↦ (t, f x)` from the cylinder over a manifold to the cylinder over
another one. -/
def cylinderMap : (BordismB.cylinder M).carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯
    (BordismB.cylinder N).carrier :=
  ((cylinderDiffeomorph M).trans ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f)).trans
    (cylinderDiffeomorph N).symm

/-- The diffeomorphism of the cylinders in coordinates. -/
theorem cylinderDiffeomorph_cylinderMap (q : (BordismB.cylinder M).carrier) :
    cylinderDiffeomorph N (cylinderMap f q) =
      ((cylinderDiffeomorph M q).1, f (cylinderDiffeomorph M q).2) :=
  (cylinderDiffeomorph N).apply_symm_apply _

/-- The diffeomorphism of the cylinders preserves the orientation. -/
theorem preserves_cylinderMap (hf : M.orientation.Preserves N.orientation f) :
    (BordismB.cylinder M).orientation.Preserves (BordismB.cylinder N).orientation
      (cylinderMap f) := by
  have h : ((Manifold.Orientation.icc 0 1).prod M.orientation).Preserves
      ((Manifold.Orientation.icc 0 1).prod N.orientation)
      ((Diffeomorph.refl (𝓡∂ 1) (Icc (0 : ℝ) 1) ∞).prodCongr f) :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id _) hf
      mdifferentiable_id (f.contMDiff.mdifferentiable (by simp))
  exact ((preserves_cylinderDiffeomorph M).diffeomorph_trans h).diffeomorph_trans
    (preserves_cylinderDiffeomorph_symm N)

/-- **The cylinder behind a relabelled bordism.**  If `X` is a gluing of `W` and the cylinder, then
`X` with the outgoing end read through `f` is a gluing of `W` with the outgoing end read through
`f` and the cylinder. -/
theorem isGluing_relabelOut_cylinder {L : ClosedOrientedManifold m} {W X : BordismB L M}
    {j₁ : W.carrier → X.carrier} {j₂ : (BordismB.cylinder M).carrier → X.carrier}
    (h : BordismB.IsGluing W (BordismB.cylinder M) X j₁ j₂)
    (hf : M.orientation.Preserves N.orientation f) :
    BordismB.IsGluing (W.relabelOut f hf) (BordismB.cylinder N) (X.relabelOut f hf) j₁
      (j₂ ∘ (cylinderMap f).symm) := by
  have h1 := (h.relabelOut f hf).of_equiv_source (W₁' := W)
    (W₂' := (BordismB.cylinder N).relabelIn f hf) (Diffeomorph.refl _ _ _)
    (Manifold.Orientation.Preserves.id _) ⟨1, one_pos, fun _ _ => rfl⟩ ⟨1, one_pos, fun _ _ => rfl⟩
    (cylinderMap f) (preserves_cylinderMap f hf) ⟨1, one_pos, fun _ _ => rfl⟩
    ⟨1, one_pos, fun p _ => ?_⟩
  · exact (IsGluing.relabelOut_left_iff f hf).2 h1
  · show cylinderMap f ((BordismB.cylinder M).outCollar (p.1, f.symm p.2)) =
      (BordismB.cylinder N).outCollar p
    refine (cylinderDiffeomorph N).injective
      ((cylinderDiffeomorph_cylinderMap f _).trans (Prod.ext rfl ?_))
    exact f.apply_symm_apply p.2

end Cylinder

variable {S : ExtendedSurface} {P Q : BandedPoints S}
  {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}

/-- Squeezing the thickened surface into the cylinder is natural in the surface. -/
theorem cylinderMap_squeeze (q : S.surface.carrier × ℝ) :
    cylinderMap f (QuantumAction.squeeze S.surface q) =
      QuantumAction.squeeze S.surface (Prod.map f id q) :=
  congrArg (fun z : Icc (0 : ℝ) 1 × S.surface.carrier =>
    (cylinderDiffeomorph S.surface).symm (z.1, f z.2))
    ((cylinderDiffeomorph S.surface).apply_symm_apply
      (projIcc 0 1 zero_le_one (Real.sigmoid q.2), q.1))

/-- The straight strands over the banded points go to the straight strands over their images. -/
theorem image_cylinderMap_strands (hfP : P.IsCarried Q f) :
    cylinderMap f '' P.strands = Q.strands := by
  have h : ∀ q, cylinderMap f q ∈ Q.strands ↔ q ∈ P.strands := fun q => by
    show (cylinderDiffeomorph S.surface (cylinderMap f q)).2 ∈ Q.cableSet ↔ _
    rw [cylinderDiffeomorph_cylinderMap, hfP.apply_mem_cableSet_iff]
    rfl
  refine Subset.antisymm (image_subset_iff.2 fun q hq => (h q).2 hq) fun q hq => ?_
  obtain ⟨q, rfl⟩ := (cylinderMap f).surjective q
  exact ⟨q, (h q).1 hq, rfl⟩

/-- The weight of a gluing with the cylinder over an extended surface. -/
theorem weight_of_isGluing_cylinder {E : ExtendedSurface} {W X : ExtendedBordismB E S}
    {j₁ : W.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (h : W.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂) :
    X.weight = W.weight := by
  obtain ⟨-, β, hβ, hw⟩ := h
  have hpull : (BordismB.cylinder S.surface).pullLagrangian S.lagrangian = S.lagrangian :=
    map_comap_map_outEnd_cylinder _ _
  rw [hw, hβ.eq (k := 1) S.isIntersectionForm_intersectionForm]
  show W.weight + 0 - S.intersectionForm.maslovIndexB _ _
    ((BordismB.cylinder S.surface).pullLagrangian S.lagrangian) = W.weight
  rw [hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
    S.intersectionForm_apply_eq_zero]
  ring

/-- **Gluing the cylinder commutes with reading the boundary through a diffeomorphism.**  Let `X`
be a gluing of a 3-manifold `F` with a tangle and the cylinder.  Then the gluing of `X` and the
mapping cylinder of `f` is a gluing of the gluing of `F` and the mapping cylinder of `f`, and the
cylinder, the latter moved by `(t, x) ↦ (t, f x)`. -/
theorem isGluing_mapped (hf : S.surface.orientation.Preserves S.surface.orientation f)
    (hfP : P.IsCarried Q f) {F : PointFilling P} {X : ExtendedBordismB F.1.1 S}
    {LX : Set X.toBordismB.carrier} (hLX : P.IsTangle X.toBordismB.outCollar LX)
    {j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier}
    (h : F.2.1.IsGluing (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian) X j₁ j₂)
    (n : ℤ) :
    (F.mapped hf hfP n).2.1.IsGluing
      (ExtendedBordismB.cylinder S.surface S.isLagrangian S.isLagrangian)
      (PointFilling.mapped hf hfP ⟨F.1, X, LX, hLX⟩ n).2.1 j₁ (j₂ ∘ (cylinderMap f).symm) := by
  refine ⟨isGluing_relabelOut_cylinder f h.1 hf, S.intersectionForm,
    S.isIntersectionForm_intersectionForm, ?_⟩
  have hpull : (BordismB.cylinder S.surface).pullLagrangian S.lagrangian = S.lagrangian :=
    map_comap_map_outEnd_cylinder _ _
  have hpush : X.toBordismB.pushLagrangian F.1.1.lagrangian =
      F.2.1.toBordismB.pushLagrangian F.1.1.lagrangian :=
    (h.1.pushLagrangian_eq _).trans (map_comap_map_inEnd_cylinder _ _)
  have hcor : PointFilling.mappedCorrection hf (⟨F.1, X, LX, hLX⟩ : PointFilling P) =
      F.mappedCorrection hf :=
    congrArg (fun L => S.intersectionForm.maslovIndexB L S.lagrangian
      ((ExtendedBordismB.mappingCylinder (S' := S) f hf).toBordismB.pullLagrangian S.lagrangian))
      hpush
  show X.weight + n - PointFilling.mappedCorrection hf (⟨F.1, X, LX, hLX⟩ : PointFilling P) =
    F.2.1.weight + n - F.mappedCorrection hf + 0 - S.intersectionForm.maslovIndexB _ _
      ((BordismB.cylinder S.surface).pullLagrangian S.lagrangian)
  rw [hcor, hpull, LinearMap.BilinForm.maslovIndexB_eq_zero_of_isotropic_right _ _
    S.intersectionForm_apply_eq_zero, weight_of_isGluing_cylinder h]
  ring

end FurtherNotions.PointAction
