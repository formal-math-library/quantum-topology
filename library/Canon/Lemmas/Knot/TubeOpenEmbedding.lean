/-
A tubular neighbourhood of a knot, read on `S¹ × ℂ`, is an open embedding.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.TubeTopology

/-!
# The open embedding of `S¹ × ℂ` given by a tube of a knot

A tube `T : Knot.Tube L` of a knot `L` in a 3-manifold is parametrized by `ℝ × ℂ`, with period
`2π` in the first variable.  Read through the angle of a point of the unit circle, it becomes the
map `(z, w) ↦ T 0 (arg z, w)` of `S¹ × ℂ`.

* `Knot.Tube.isOpenEmbedding_apply_arg`: this map is an open embedding.
* `Knot.Tube.image_apply_arg`: the image of a subset of `S¹ × ℂ` is the image under `T 0` of its
  preimage in `ℝ × ℂ`.
* `Knot.Tube.image_apply_arg_core`, `Knot.Tube.image_apply_arg_unitTube`,
  `Knot.Tube.image_apply_arg_closedUnitTube`: the core circle goes onto the knot, the open unit
  disc bundle onto the open tube and the closed unit disc bundle onto the closed tube.
-/

open scoped Manifold
open Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {L : Link (𝓡 3) M 1}

/-- The image of a subset `U` of `S¹ × ℂ` under `(z, w) ↦ T 0 (arg z, w)` is the image under
`T 0` of the preimage of `U` in `ℝ × ℂ`. -/
theorem image_apply_arg (T : Tube L) (U : Set (Circle × ℂ)) :
    (fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2)) '' U =
      T 0 '' (Prod.map Circle.exp id ⁻¹' U) := by
  ext x
  constructor
  · rintro ⟨⟨z, w⟩, hp, rfl⟩
    refine ⟨(Complex.arg (z : ℂ), w), ?_, rfl⟩
    show (Circle.exp (Complex.arg (z : ℂ)), w) ∈ U
    rw [Circle.exp_arg]
    exact hp
  · rintro ⟨⟨t, w⟩, hp, rfl⟩
    exact ⟨(Circle.exp t, w), hp, T.apply_arg_exp 0 t w⟩

/-- A tube of a knot, read on `S¹ × ℂ` as `(z, w) ↦ T 0 (arg z, w)`, is an open embedding. -/
theorem isOpenEmbedding_apply_arg (T : Tube L) :
    IsOpenEmbedding fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2) := by
  have hc : Continuous fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2) := by
    have h := T.continuous_apply_int_mul_arg 0 1
    simpa using h
  have hinj : Function.Injective fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2) := by
    rintro ⟨z, w⟩ ⟨z', w'⟩ h
    obtain ⟨-, h2, m, hm⟩ := T.injective h
    refine Prod.ext ?_ h2
    show z = z'
    rw [← Circle.exp_arg z, ← Circle.exp_arg z']
    exact Circle.exp_eq_exp.2 ⟨m, by linarith⟩
  have hopen : IsOpenMap fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2) := by
    intro U hU
    rw [T.image_apply_arg]
    exact T.isOpenMap 0 _ (hU.preimage (Circle.exp.continuous.prodMap continuous_id))
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap hc hinj hopen

/-- The core circle `S¹ × {0}` goes onto the image of the knot. -/
theorem image_apply_arg_core (T : Tube L) :
    (fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2)) '' {p | p.2 = 0} = L.carrier := by
  rw [T.image_apply_arg]
  ext x
  simp only [Link.carrier, Set.mem_iUnion, Set.mem_range, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨⟨t, w⟩, hp, rfl⟩
    have hw : w = 0 := hp
    exact ⟨0, t, by rw [hw, T.core]⟩
  · rintro ⟨i, t, rfl⟩
    refine ⟨(t, 0), rfl, ?_⟩
    rw [T.core, Subsingleton.elim i 0]

/-- The open unit disc bundle `S¹ × {w | ‖w‖ < 1}` goes onto the open tube. -/
theorem image_apply_arg_unitTube (T : Tube L) :
    (fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2)) '' {p | ‖p.2‖ < 1} =
      T.openTube := by
  rw [T.image_apply_arg, Tube.openTube]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨⟨t, w⟩, hp, rfl⟩
    have hw : ‖w‖ < 1 := hp
    exact ⟨0, (t, w), ⟨Set.mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩
  · rintro ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, w), ?_, by rw [Subsingleton.elim i 0]⟩
    show ‖w‖ < 1
    exact mem_ball_zero_iff.1 hw

/-- The closed unit disc bundle `S¹ × {w | ‖w‖ ≤ 1}` goes onto the closed tube. -/
theorem image_apply_arg_closedUnitTube (T : Tube L) :
    (fun p : Circle × ℂ => T 0 (Complex.arg (p.1 : ℂ), p.2)) '' {p | ‖p.2‖ ≤ 1} =
      T.closedTube := by
  rw [T.image_apply_arg, Tube.closedTube]
  ext x
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨⟨t, w⟩, hp, rfl⟩
    have hw : ‖w‖ ≤ 1 := hp
    exact ⟨0, (t, w), ⟨Set.mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
  · rintro ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    refine ⟨(t, w), ?_, by rw [Subsingleton.elim i 0]⟩
    show ‖w‖ ≤ 1
    exact mem_closedBall_zero_iff.1 hw

end Knot.Tube
