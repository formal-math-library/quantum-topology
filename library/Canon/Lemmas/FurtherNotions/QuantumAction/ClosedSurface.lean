/-
The surface of a Heegaard splitting as a closed oriented surface over the plane.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Manifold.SmallModel
import Canon.Lemmas.WRT.HeegaardSplitting
import Canon.WRT.HeegaardSplitting

/-!
# The surface of a splitting as a closed surface

A Heegaard splitting of the 3-sphere is given along a surface `F` over any model and in any
universe.  As the thickened surface lies in the sphere, `F` is a closed surface.

## Main result

* `WRT.HeegaardSplitting.exists_closedOrientedManifold`: an orientation-preserving diffeomorphism
  onto a closed oriented surface over the plane, in the lowest universe.
-/

open scoped Manifold ContDiff
open BordismB Function Module Set

namespace WRT.HeegaardSplitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)

include s

/-- The surface of a splitting is a Hausdorff space. -/
theorem t2Space : T2Space F :=
  T2Space.of_injective_continuous (f := fun x : F => s.bicollar (x, 0))
    (fun _ _ h => congrArg Prod.fst (s.injective h))
    (s.isLocalDiffeomorph.contMDiff.continuous.comp (by fun_prop))

/-- The surface of a splitting has dimension two and no boundary. -/
theorem finrank_and_boundaryless : finrank ℝ E₀ = 2 ∧ BoundarylessManifold J F := by
  obtain ⟨-, hF, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  obtain ⟨x⟩ := hF.toNonempty
  have e : ∀ x, (E₀ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    s.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by norm_num) (x, 0)
  refine ⟨?_, ⟨fun x => ?_⟩⟩
  · have h := (e x).toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin] at h
    omega
  · have h : (J.prod 𝓘(ℝ, ℝ)).IsInteriorPoint (x, (0 : ℝ)) := by
      obtain ⟨φ, hφ, -⟩ := s.isLocalDiffeomorph (x, 0)
      refine (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ _).2
        ⟨φ.toOpenPartialHomeomorph.trans ((chartAt (EuclideanSpace ℝ (Fin 3)) (φ (x, 0))).trans
          (e x).symm.toHomeomorph.toOpenPartialHomeomorph), ?_⟩
      simpa using hφ
    exact ((ModelWithCorners.interior_prod (I := J) (J := 𝓘(ℝ, ℝ)) (M := F) (N := ℝ)).le h).1

/-- **The surface of a splitting is a closed oriented surface**, up to an orientation-preserving
diffeomorphism. -/
theorem exists_closedOrientedManifold : ∃ (S : ClosedOrientedManifold 2)
    (e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier), oF.Preserves S.orientation e := by
  obtain ⟨_, -, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  obtain ⟨hdim, hbd⟩ := s.finrank_and_boundaryless
  have := s.t2Space
  -- a copy of the surface in the lowest universe
  have : Small.{0} F := small_of_injective (f := fun x : F => s.bicollar (x, 0))
    fun _ _ h => congrArg Prod.fst (s.injective h)
  let h : Shrink.{0} F ≃ₜ F := (Shrink.homeomorph F).symm
  let _ := h.chartedSpacePullback (H := G₀)
  have := Homeomorph.isManifold_pullback (I := J) h ∞
  have : BoundarylessManifold J (Shrink.{0} F) := ⟨fun y =>
    (Manifold.isInteriorPoint_iff_of_chartAt_eq h (fun _ => rfl) y).2
      BoundarylessManifold.isInteriorPoint⟩
  have hs := Manifold.chartAt_eq_symm (H := G₀) h fun _ => rfl
  obtain ⟨o₀, ho₀⟩ := Manifold.exists_orientation_comp (I := J) h (fun _ => rfl) oF
  let e₁ : F ≃ₘ^∞⟮J, J⟯ Shrink.{0} F :=
    { h.symm.toEquiv with
      contMDiff_toFun := Manifold.contMDiff_of_chartAt_eq h.symm hs
      contMDiff_invFun := Manifold.contMDiff_of_chartAt_eq h fun _ => rfl }
  -- the same surface over the plane
  let e₂ := Manifold.OverVectorSpace.diffeomorph J (Shrink.{0} F) ∞
  obtain ⟨M, _, _, _, ⟨e₃⟩⟩ := Manifold.exists_diffeomorph_euclideanSpace 𝓘(ℝ, E₀) hdim ∞
    (Manifold.OverVectorSpace J (Shrink.{0} F))
  obtain ⟨o, ho, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) (Manifold.OverVectorSpace.orientation o₀) e₃
  let e := e₁.trans (e₂.trans e₃)
  have : T2Space M := e.symm.toHomeomorph.isEmbedding.t2Space
  have : CompactSpace M := e.toHomeomorph.compactSpace
  refine ⟨{ carrier := M, orientation := o }, e, fun x => ?_⟩
  have h₁ : oF.PreservesAt o₀ e₁ x := Manifold.preservesAt_of_chartAt_eq h.symm hs
    (by rw [ho₀, h.apply_symm_apply])
  have h₂ := Manifold.OverVectorSpace.preserves_equiv o₀ (e₁ x)
  exact ((ho _).comp h₂ (e₃.mdifferentiable (by simp) _) (e₂.mdifferentiable (by simp) _)).comp h₁
    ((e₂.trans e₃).mdifferentiable (by simp) _) (e₁.mdifferentiable (by simp) _)

end WRT.HeegaardSplitting
