/-
Homology 3-spheres modulo `r` of the proofs and of the library.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.Orientation
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.PathChain
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Published2.HomologySphere

/-!
# Homology 3-spheres modulo `r` of the proofs and the official ones

`Canon.IsClosedOrientableThreeManifold M` finds an orientation of the closed connected 3-manifold
`M` in an atlas whose changes of charts have local degree one, and
`Published2.HomologySphere.IsClosedOrientableThreeManifold M` in local homology. The two agree.

A `ℤ/r`-homology 3-sphere of the proofs is such a manifold in which every element of the
abelianised fundamental group is `r` times another one. The official one has vanishing first
singular homology with coefficients in `ℤ/r`. By the theorem of Hurewicz this is the same, for
every natural number `r`.

## Main statements

* `Published2.Links.HomologySphere.isClosedOrientableThreeManifold_iff`: closed orientable
  3-manifolds.
* `Published2.Links.HomologySphere.isModHomologySphere_iff`: `ℤ/r`-homology 3-spheres.
-/

open AlgebraicTopology
open scoped Manifold TensorProduct

namespace Published2.Links.HomologySphere

universe u

/-- The first homology of a path-connected space with coefficients in `ℤ/r` vanishes exactly when
every element of the abelianised fundamental group at a given point is `r` times another one. -/
theorem subsingleton_singularHomology_one_zmod_iff {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (r : ℕ) (x : X) :
    Subsingleton (singularHomology (ZMod r) 1 X) ↔
      ∀ a : Canon.AbelianizedFundamentalGroup X x, ∃ b, r • b = a := by
  have e := (Hurewicz.hurewiczIso X (A₀ := ModuleCat.of (ZMod r) (ULift.{u} (ZMod r)))
    ULift.moduleEquiv x).toLinearEquiv
  have f : ZMod r ⊗[ℤ] Canon.AbelianizedFundamentalGroup X x ≃ₗ[ℤ] _ :=
    (TensorProduct.congr (Int.quotientSpanNatEquivZMod r).symm.toAddEquiv.toIntLinearEquiv
      (LinearEquiv.refl ℤ _)).trans (TensorProduct.quotTensorEquivQuotSMul _ _)
  rw [show Subsingleton (singularHomology (ZMod r) 1 X) ↔ _ from
    (e.symm.toEquiv.trans f.toEquiv).subsingleton_congr, Submodule.Quotient.subsingleton_iff,
    Submodule.ideal_span_singleton_smul, eq_top_iff]
  refine ⟨fun h a => ?_, fun h a _ => ?_⟩
  · obtain ⟨b, -, hb⟩ := h (Submodule.mem_top (x := a))
    exact ⟨b, (natCast_zsmul b r).symm.trans hb⟩
  · obtain ⟨b, hb⟩ := h a
    exact ⟨b, Submodule.mem_top, (natCast_zsmul b r).trans hb⟩

variable {M : Type} [TopologicalSpace M]

/-- A space is a closed, connected, orientable 3-manifold in the sense of the proofs, which orient
it by an atlas, exactly when it is one in the official sense, oriented in local homology. -/
theorem isClosedOrientableThreeManifold_iff :
    Canon.IsClosedOrientableThreeManifold M ↔
      Published2.HomologySphere.IsClosedOrientableThreeManifold M :=
  ⟨fun h => ⟨.ofOther h.1, h.2,
      ((Export.isOrientableManifold_iff_orientation (by norm_num)).1 h.3).2⟩,
    fun h => ⟨h.1.toOther, h.2, (Export.isOrientableManifold_iff_orientation (by norm_num)).2
      ⟨.ofOther h.1.toOther.isTopologicalManifoldWithBoundary, h.3⟩⟩⟩

/-- For every natural number `r`, a space is a `ℤ/r`-homology 3-sphere in the sense of the proofs,
which read the first homology in the fundamental group, exactly when it is one in the official
sense, by singular homology with coefficients in `ℤ/r`. -/
theorem isModHomologySphere_iff (r : ℕ) :
    Canon.IsModHomologySphere M r ↔ Published2.HomologySphere.IsModHomologySphere r M := by
  have key (h : Published2.HomologySphere.IsClosedOrientableThreeManifold M) :
      PathConnectedSpace M :=
    have := h.connectedSpace
    let _ := h.isClosedManifold.chartedSpace
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  refine ⟨fun h => ?_, fun h => ⟨isClosedOrientableThreeManifold_iff.2 h.1, fun x => ?_⟩⟩
  · have hM := isClosedOrientableThreeManifold_iff.1 h.1
    have := key hM
    obtain ⟨x⟩ := hM.connectedSpace.toNonempty
    exact ⟨hM, (subsingleton_singularHomology_one_zmod_iff r x).2 (h.2 x)⟩
  · have := key h.1
    exact (subsingleton_singularHomology_one_zmod_iff r x).1 h.2

end Published2.Links.HomologySphere
