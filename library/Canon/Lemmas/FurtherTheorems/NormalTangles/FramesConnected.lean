import Canon.Geometry.Manifold.Instances.Stiefel.Frames
import Canon.Lemmas.Matrix.DetPosConnected
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Frames of planes form a connected space

Two frames of planes are exchanged by an invertible map, whose determinant a reflection makes
positive. So a path of maps of positive determinant joins them.

## Main results

* `FurtherTheorems.NormalTangles.isPathConnected_frames`
-/

open Module

noncomputable section

namespace FurtherTheorems.NormalTangles

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {c : ℕ}

/-- Frames of planes are exchanged by linear maps of positive determinant. -/
theorem exists_linearMap_det_pos {v w : Fin c → E} (hv : LinearIndependent ℝ v)
    (hw : LinearIndependent ℝ w) (hc : c < finrank ℝ E) :
    ∃ u : E →ₗ[ℝ] E, 0 < LinearMap.det u ∧ ∀ i, u (v i) = w i := by
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Basis.span hv).equiv (Basis.span hw) (Equiv.refl _))
  have hgv : ∀ i, g (v i) = w i := fun i => by
    have h := hg (Basis.span hv i)
    rw [Basis.equiv_apply, Basis.span_apply, Basis.span_apply] at h
    exact h.symm
  have hg₀ : LinearMap.det (g : E →ₗ[ℝ] E) ≠ 0 := g.isUnit_det'.ne_zero
  obtain h | h := hg₀.lt_or_gt
  · have hs : Submodule.span ℝ (Set.range w) ≠ ⊤ := fun h => by
      have h' := finrank_span_eq_card hw
      rw [h, finrank_top, Fintype.card_fin] at h'
      exact hc.ne' h'
    obtain ⟨x, hx, hx₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (mt Submodule.orthogonal_eq_bot_iff.1 hs)
    refine ⟨(ℝ ∙ x)ᗮ.reflection.toLinearMap ∘ₗ g, ?_, fun i => ?_⟩
    · rw [LinearMap.det_comp, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
        finrank_span_singleton hx₀, pow_one]
      simpa using h
    · refine (congrArg (ℝ ∙ x)ᗮ.reflection (hgv i)).trans
        (Submodule.reflection_mem_subspace_eq_self ?_)
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2
        (Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self i)) hx)
  · exact ⟨g, h, hgv⟩

variable (E) in
/-- **Frames of planes form a path connected space.** -/
theorem isPathConnected_frames (hc : c < finrank ℝ E) :
    IsPathConnected (StiefelManifold.opens E c : Set (Fin c → E)) := by
  let b := finBasis ℝ E
  have hv := b.linearIndependent.comp _ (Fin.castLE_injective hc.le)
  refine ⟨_, hv, fun {w} hw => ?_⟩
  obtain ⟨u, hu, huv⟩ := exists_linearMap_det_pos hv hw hc
  let f (M : Matrix (Fin (finrank ℝ E)) (Fin (finrank ℝ E)) ℝ) : Fin c → E :=
    Matrix.toLin b b M ∘ b ∘ Fin.castLE hc.le
  have hf : Continuous f := continuous_pi fun i => by
    simp only [f, Function.comp_apply, Matrix.toLin_self]
    fun_prop
  have hA : LinearMap.toMatrix b b u ∈ Matrix.DetPos _ :=
    hu.trans_eq (LinearMap.det_toMatrix b u).symm
  have h₁ : f 1 = b ∘ Fin.castLE hc.le :=
    congrArg (fun g : E →ₗ[ℝ] E => g ∘ b ∘ Fin.castLE hc.le) (Matrix.toLin_one b)
  have h₂ : f (LinearMap.toMatrix b b u) = w :=
    (congrArg (fun g : E →ₗ[ℝ] E => g ∘ b ∘ Fin.castLE hc.le) (Matrix.toLin_toMatrix b b u)).trans
      (funext huv)
  rw [← h₁, ← h₂]
  refine ((Matrix.joinedIn_detPos_one hA).symm.map hf).mono ?_
  rintro _ ⟨M, hM, rfl⟩
  refine hv.map' _ ((LinearMap.isUnit_iff_ker_eq_bot _).1 ?_)
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_toLin]
  exact (ne_of_gt hM).isUnit

end FurtherTheorems.NormalTangles
