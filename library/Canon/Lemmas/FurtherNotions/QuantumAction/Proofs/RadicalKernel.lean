/-
A skein of a surface with operator zero lies in the radical.
-/
import Canon.Lemmas.FurtherTheory.TwistEigenvalue.SphereValue
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.CutOperator
import Canon.Lemmas.FurtherNotions.QuantumAction.SurfaceCut
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Skein.Bracket.Free

/-!
# Skeins with operator zero

The value of the 3-sphere with a framed link of `ℝ³` in it is a non-zero multiple of the Kauffman
bracket of the link.  An embedding of the thickened surface into `ℝ³` cuts the 3-sphere, so the
bracket of a skein of the thickened surface together with a framed link off it is a matrix
coefficient of the operator of the skein.  So a skein with operator zero vanishes in every
embedding: it lies in the radical.

## Main results

* `FurtherNotions.QuantumAction.injective_sphereVector`: a skein of `ℝ³` whose vector in the 3-sphere
  vanishes is zero.
* `FurtherNotions.QuantumAction.mem_radical_of_surfaceMap_eq_zero`: a skein with operator zero lies in
  the radical.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

/-- The inclusion of `ℝ³` into the 3-sphere, a closed 3-manifold. -/
def spaceSphere (x : EuclideanSpace ℝ (Fin 3)) : (BordismB.sphere 2).carrier :=
  CGP.UnitBall.s3Diffeo (Knot.stereoInv x)

/-- The inclusion of `ℝ³` into the 3-sphere is smooth. -/
theorem contMDiff_spaceSphere : ContMDiff (𝓡 3) (𝓡∂ (2 + 1)) ∞ spaceSphere :=
  CGP.UnitBall.s3Diffeo.contMDiff.comp Knot.contMDiff_stereoInv

/-- The inclusion of `ℝ³` into the 3-sphere is injective. -/
theorem injective_spaceSphere : Injective spaceSphere :=
  CGP.UnitBall.s3Diffeo.injective.comp Knot.isOpenEmbedding_stereoInv.injective

/-- The inclusion of `ℝ³` into the 3-sphere preserves the orientation. -/
theorem preserves_spaceSphere : (Manifold.Orientation.euclidean 3).Preserves
    (BordismB.sphere 2).orientation spaceSphere := by
  have h : (Manifold.sphereOrientation (2 + 1)).Preserves (BordismB.sphere 2).orientation
      CGP.UnitBall.s3Diffeo := Manifold.ModelChange.preserves_equiv _ _ _
  exact fun x => (h _).comp (Knot.preserves_stereoInv x)
    (CGP.UnitBall.s3Diffeo.mdifferentiable (by simp) _)
    (Knot.contMDiff_stereoInv.mdifferentiableAt (by simp))

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
include hp hA

/-- A skein of `ℝ³` whose vector in the 3-sphere vanishes is zero. -/
theorem injective_sphereVector {n : ℤ}
    {q : SkeinModule (BordismB.sphere 2).orientation ℂ A →ₗ[ℂ] StateSpace p A ExtendedSurface.empty}
    (hq : ∀ L, q (SkeinModule.mk (BordismB.sphere 2).orientation ℂ A L) = StateSpace.mk p A
      (⟨BordismB.sphere 2, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty) L)
    {y : SkeinModule (Manifold.Orientation.euclidean 3) ℂ A}
    (hy : q (SkeinModule.map _ (BordismB.sphere 2).orientation ℂ A spaceSphere y) = 0) : y = 0 := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have hη : eta p A ≠ 0 := eta_eq_so3Eta p A ▸ Canon.LinkDiagram.eta_ne_zero hA' hp
  have hκ : kappa p A ≠ 0 := kappa_eq_bhmvKappa p A ▸ Canon.LinkDiagram.bhmvKappa_ne_zero hA' hp
  obtain ⟨b, rfl⟩ : ∃ b : ℂ, b • SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅ = y := by
    refine ⟨SkeinModule.bracketEquiv A y, (SkeinModule.bracketEquiv A).injective ?_⟩
    rw [map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, smul_eq_mul, mul_one]
  have h0 := congrArg (theory hp hA).unit hy
  rw [map_smul, map_smul, SkeinModule.map_mk contMDiff_spaceSphere injective_spaceSphere
    preserves_spaceSphere, FramedLink.map_empty, hq, map_smul,
    theory_unit_mk hp hA (FurtherTheory.TwistEigenvalue.isExtendedValue_sphere_empty p A n),
    map_zero, smul_eq_mul] at h0
  rw [(mul_eq_zero.1 h0).resolve_right (mul_ne_zero (zpow_ne_zero _ hκ) hη), zero_smul]

/-- **Skeins with operator zero.**  A skein of the thickened surface whose operator on `V_p(S)` is
zero lies in the radical: it vanishes in every embedding into `ℝ³`. -/
theorem mem_radical_of_surfaceMap_eq_zero {S : ExtendedSurface} [ConnectedSpace S.surface.carrier]
    {x : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A}
    (hx : surfaceMap hp hA S x = 0) :
    x ∈ QuantumRep.radical (thickenedOrientation S.surface.orientation) A := by
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  have : SimplyConnectedSpace (BordismB.sphere 2).carrier :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine QuantumRep.mem_radical_iff.2 fun j L' hj hinj ho hdisj => ?_
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ (spaceSphere ∘ j) :=
    contMDiff_spaceSphere.comp hj
  have hci : Injective (spaceSphere ∘ j) := injective_spaceSphere.comp hinj
  have hco : (thickenedOrientation S.surface.orientation).Preserves (BordismB.sphere 2).orientation
      (spaceSphere ∘ j) := fun q => (preserves_spaceSphere _).comp (ho q)
    (contMDiff_spaceSphere.mdifferentiableAt (by simp)) (hj.mdifferentiableAt (by simp))
  obtain ⟨n, W₁, W₂, j₁, j₂, h, ε, hε, hin⟩ := exists_isGluing_of_embedding S hc hci hco
  obtain ⟨q, hq⟩ := Export.exists_skeinModule_toStateSpace hp hA'
    (⟨BordismB.sphere 2, n⟩ : ExtendedBordismB ExtendedSurface.empty ExtendedSurface.empty)
  have hL' := FramedLink.coe_map contMDiff_spaceSphere injective_spaceSphere
    preserves_spaceSphere L'
  have hd : Disjoint (range (spaceSphere ∘ j))
      ((L'.map spaceSphere : FramedLink (𝓡∂ (2 + 1)) (BordismB.sphere 2).carrier) :
        Set (BordismB.sphere 2).carrier) := by
    rw [hL', range_comp]
    exact (disjoint_image_iff injective_spaceSphere).2 hdisj
  obtain ⟨v, φ, hφ⟩ := exists_coefficient hp hA h hc hci hco hε hin hd hq
  refine injective_sphereVector hp hA hq (Eq.trans (congrArg q ?_)
    ((hφ x).symm.trans (by rw [hx, LinearMap.zero_apply, map_zero])))
  suffices hmap : (SkeinModule.map _ (BordismB.sphere 2).orientation ℂ A spaceSphere).comp
      (SkeinModule.unionRight _ (Manifold.Orientation.euclidean 3) ℂ A j L') =
      SkeinModule.unionRight _ (BordismB.sphere 2).orientation ℂ A (spaceSphere ∘ j)
        (L'.map spaceSphere) from LinearMap.congr_fun hmap x
  refine SkeinModule.hom_ext _ ℂ A fun K => ?_
  rw [LinearMap.comp_apply, SkeinModule.unionRight_mk hj hinj ho hdisj,
    SkeinModule.unionRight_mk hc hci hco hd, SkeinModule.map_mk contMDiff_spaceSphere
      injective_spaceSphere preserves_spaceSphere]
  refine congrArg _ (FramedLink.ext ?_)
  rw [FramedLink.coe_map contMDiff_spaceSphere injective_spaceSphere preserves_spaceSphere,
    FramedLink.coe_map_union hj hinj ho K hdisj, FramedLink.coe_map_union hc hci hco K hd, hL',
    image_union, image_comp]

end FurtherNotions.QuantumAction
