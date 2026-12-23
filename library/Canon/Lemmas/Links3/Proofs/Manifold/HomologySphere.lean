import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Lemmas.Topology.ManifoldGraph.OrientationAgreement
import Canon.Models.SphereHomology
import Canon.Topology.ThreeManifold.HomologySphere.Surgery

/-!
# Oriented integral homology 3-spheres

`Canon.OrientedHomologySphere` asks for a closed oriented smooth 3-manifold, connected and with
trivial abelianised fundamental groups; `IntegralHomologySphere` asks for a closed connected
oriented smooth 3-manifold in which every singular 1-cycle bounds.  The two types are the same:
they are in bijection by a map which keeps the manifold and the orientation of each tangent space.

## Main results

* `manifoldOrientationEquiv`: the two notions of an orientation agree.
* `orientedHomologySphereEquiv`: the two types of homology spheres agree.
* `exists_equiv_integralHomologySphere`: the bijection respects the smooth
  structure and the orientation.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Published3.Links.HomologySphere

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- On a `C¹` manifold of finite dimension the orientations in the sense of
`Canon.ManifoldOrientation` are those in the sense of `ManifoldOrientation`: the same orientations
of the tangent spaces are locally constant in charts. -/
def manifoldOrientationEquiv : Canon.ManifoldOrientation I M ≃ ManifoldOrientation I M where
  toFun o :=
    { toFun := o.orient
      eventually_det_pos := by
        obtain ⟨o', h⟩ := (ManifoldOrientation.exists_toFun_eq_iff (I := I) o.orient).2
          ⟨Manifold.Orientation.ofOther o, rfl⟩
        exact h ▸ o'.eventually_det_pos }
  invFun o :=
    { orient := o.toFun
      eventually_preserves := by
        obtain ⟨o', h⟩ := (ManifoldOrientation.exists_toFun_eq_iff (I := I) o.toFun).1 ⟨o, rfl⟩
        exact h ▸ o'.toOther.eventually_preserves }
  left_inv _ := rfl
  right_inv _ := rfl

end Orientation

/-- Every singular 1-cycle of a closed connected 3-manifold bounds exactly when the manifold is an
integral homology sphere. -/
theorem isIntegralHomologySphere_iff_cycles (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    Manifold3.IsIntegralHomologySphere (𝓡 3) M ↔
      LinearMap.ker ((TopCat.of M).singularBoundary 0) ≤
        LinearMap.range ((TopCat.of M).singularBoundary 1) := by
  refine Iff.trans ⟨fun h => ?_, fun h => ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩⟩ (SmallChains.cyclesBound_iff_isZero M 0).symm
  · have : Subsingleton (AlgebraicTopology.singularHomology ℤ 1 M) := h.2.2.2.2.2
    exact (ModuleCat.isZero_of_subsingleton (AlgebraicTopology.singularHomology ℤ 1 M)).of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
        ULift.moduleEquiv.toModuleIso.symm).app (TopCat.of M))
  · exact ModuleCat.subsingleton_of_isZero (h.of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).mapIso
        ULift.moduleEquiv.toModuleIso).app (TopCat.of M)))

/-- The oriented integral homology 3-spheres of `Canon.OrientedHomologySphere` are those of
`IntegralHomologySphere`: the bijection keeps the smooth manifold and the orientation of each of
its tangent spaces. -/
def orientedHomologySphereEquiv : Canon.OrientedHomologySphere ≃ IntegralHomologySphere where
  toFun M :=
    { carrier := M.carrier
      connectedSpace := M.isIntegralHomologySphere.connectedSpace
      orientation := manifoldOrientationEquiv (𝓡 3) M.carrier M.orientation
      h₁ := by
        have := M.isIntegralHomologySphere.connectedSpace
        exact (isIntegralHomologySphere_iff_cycles M.carrier).1 M.isIntegralHomologySphere_ofOther }
  invFun X :=
    { carrier := X.carrier
      orientation := (manifoldOrientationEquiv (𝓡 3) X.carrier).symm X.orientation
      isIntegralHomologySphere :=
        (Manifold3.isIntegralHomologySphere_iff_other (Manifold.Orientation.ofOther
          ((manifoldOrientationEquiv (𝓡 3) X.carrier).symm X.orientation))).1
          ((isIntegralHomologySphere_iff_cycles X.carrier).2 X.h₁) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The types `Canon.OrientedHomologySphere` and `IntegralHomologySphere` are in bijection in such a
way that corresponding homology spheres are diffeomorphic by a map whose differential carries the
orientation of each tangent space to that of its image. -/
theorem exists_equiv_integralHomologySphere :
    ∃ e : Canon.OrientedHomologySphere ≃ IntegralHomologySphere,
      ∀ M : Canon.OrientedHomologySphere, ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (e M).carrier,
        ∀ x, ∃ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
          (∀ v, A v = mfderiv (𝓡 3) (𝓡 3) φ x v) ∧
            Orientation.map _ A (M.orientation.orient x) = (e M).orientation.toFun (φ x) := by
  refine ⟨orientedHomologySphereEquiv, fun M => ⟨Diffeomorph.refl (𝓡 3) M.carrier ∞, fun x =>
    ⟨LinearEquiv.refl ℝ _, fun v => ?_, congrFun (congrArg _ (Orientation.map_refl _)) _⟩⟩⟩
  exact (DFunLike.congr_fun (mfderiv_id (I := 𝓡 3) (x := x)) v).symm

end Published3.Links.HomologySphere
