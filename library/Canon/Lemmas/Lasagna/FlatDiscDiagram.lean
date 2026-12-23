/-
The flat disc as a lasagna diagram.
-/
import Canon.Lasagna.Filling
import Canon.Lemmas.Lasagna.FlatDisc

/-!
# The flat disc as a lasagna diagram

The flat disc of the great circle, framed by `e₂`, is a diagram without inner balls.

## Main results

* `Lasagna.FlatDisc.exists_diagram`: the diagram.
-/

open scoped Manifold ContDiff
open Metric Module Knot.SphereTube
open Kirby.UnknotZeroTrace hiding disc

noncomputable section

namespace Lasagna.FlatDisc

/-- The flat disc of the great circle, framed by `e₂`, is a lasagna diagram without inner balls;
its output link is the great circle, run anticlockwise and framed by `e₂`. -/
theorem exists_diagram :
    ∃ (T : SphereLink) (D : Diagram (Fin.elim0 : Fin 0 → SphereLink) T),
      T.carrier = greatCircle.carrier ∧ D.surface.frames = discFrames ∧
      D.surface.carrier = Set.range disc := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let S : Surface (𝓡 4) (EuclideanSpace ℝ (Fin 4)) :=
    { carrier := Set.range disc
      boundary := disc '' (𝓡∂ 2).boundary (Disc)
      frames := discFrames
      normal := Set.range discField
      exists_parametrization' := ⟨Disc, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, Disc.orientation, disc,
        discField, contMDiff_disc, disc_injective, mfderiv_disc_injective, contMDiff_discField,
        fun _ => rfl, discField_ne, rfl, rfl, frames_eq.symm, rfl⟩ }
  let T : SphereLink := ⟨_, _, 1, greatCircle, (tube 0).coreField 1,
    (tube 0).contMDiff_coreField 1, (tube 0).periodic_coreField 1, (tube 0).proj_coreField 1,
    (tube 0).coreField_ne one_ne_zero, rfl, rfl⟩
  have hT : T.carrier = greatCircle.carrier := by
    ext x
    constructor
    · rintro ⟨v, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact Set.mem_iUnion.2 ⟨i, t, rfl⟩
    · intro hx
      obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
      exact ⟨⟨greatCircle i t, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (greatCircle i) t (1 : ℝ)⟩,
        ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hb : S.boundary = Ball.standard.sphereMap '' T.carrier := by
    rw [hT]
    exact disc_image_boundary
  refine ⟨T, ⟨Fin.elim0, S, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, ?_, ⟨?_, ?_, ?_⟩, ?_⟩, hT, rfl, rfl⟩
  · rintro _ ⟨s, rfl⟩
    rw [mem_closedBall_zero_iff]
    exact (norm_plane _).trans_le s.norm_val_le
  · rw [← hb]
    ext x
    constructor
    · rintro ⟨⟨s, rfl⟩, p, hp⟩
      refine ⟨s, ?_, rfl⟩
      refine (Disc.norm_val_eq_one_iff s).1 ?_
      rw [← norm_plane]
      exact (congrArg norm hp.symm).trans (mem_sphere_zero_iff_norm.1 p.2)
    · intro hx
      refine ⟨Set.image_subset_range _ _ hx, ?_⟩
      obtain ⟨p, -, rfl⟩ := hb.subset hx
      exact Set.mem_range_self p
  · rintro v ⟨i, t, a, ha, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    refine ⟨plane !₂[Real.cos t, Real.sin t], ?_, ?_⟩
    · rw [coe_greatCircle_eq_plane, real_inner_self_eq_norm_sq, norm_plane, hn]
      norm_num
    · refine ⟨!₂[Real.cos t, Real.sin t], !₂[Real.cos t, Real.sin t],
        a • !₂[-Real.sin t, Real.cos t], hn.le, ?_, ?_⟩
      · simp
        nlinarith [Real.cos_sq_add_sin_sq t]
      · refine Prod.ext ?_ ?_
        · refine Bundle.TotalSpace.ext (coe_greatCircle_eq_plane t) (heq_of_eq ?_)
          rw [show Ball.standard.toFun = id from rfl, mfderiv_id]
          rfl
        · exact Bundle.TotalSpace.ext (coe_greatCircle_eq_plane t)
            (heq_of_eq (mfderiv_coe_greatCircle t a))
  · rintro _ ⟨v, ⟨i, t, rfl⟩, rfl⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hn : ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]
    refine ⟨Disc.mk _ hn.le, Eq.trans ?_ (tangentMap_coe_coreField t).symm⟩
    change (⟨plane (Disc.mk _ hn.le).val, normalVector⟩ :
      TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _
    rw [Disc.val_mk]
  · rw [hb]
    simp

end Lasagna.FlatDisc

end
