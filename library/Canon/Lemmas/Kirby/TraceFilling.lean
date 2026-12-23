/-
The boundary of the trace of surgery is a Dehn filling of the exterior of the solid tori.
-/
import Canon.Lemmas.Kirby.Trace
import Canon.Manifold3.DehnFilling

/-!
# The boundary of the trace as a Dehn filling

For continuous, jointly injective attaching maps `t i : S¹ × D² → S³` with closed exterior, the
boundary of `Kirby.Trace t` is obtained from the exterior of the open solid tori by attaching the
solid tori `D² × S¹`, the parts `D² × ∂D²` of the handles: the `i`-th one is attached along the
torus `t i (S¹ × ∂D²)`, and its meridian `∂D² × {1}` is the curve `a ↦ t i (a, 1)`, the parallel of
the `i`-th solid torus of the sphere.  The gluing maps are the canonical maps of the pieces
(`Kirby.Trace.isDehnFillingGluing_boundaryMk`), in the sense of `Manifold3.IsDehnFillingGluing`.
-/

open Metric Set Topology

namespace Kirby

namespace Trace

variable {m : ℕ}
  (t : Fin m → Circle × closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- For continuous, jointly injective attaching maps with closed exterior, the canonical maps of
the exterior and of the parts `D² × ∂D²` of the handles into the boundary of the trace are gluing
maps of a Dehn filling of the exterior: solid tori are attached along the tori
`t i (S¹ × ∂D²)`, and the meridian of the `i`-th one is the curve `a ↦ t i (a, 1)`. -/
theorem isDehnFillingGluing_boundaryMk (ht : ∀ i, Continuous (t i)) (hE : IsClosed (exterior t))
    (hinj : ∀ i j p q, t i p = t j q → i = j ∧ p = q) :
    Manifold3.IsDehnFillingGluing (fun x : ↥(exterior t) => boundaryMk t (Sum.inl x))
      (fun i q => boundaryMk t (Sum.inr (i, q)))
      (fun i => {x | ∃ a b : Circle,
        t i (a, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) = x.1})
      (fun i u =>
        ⟨t i (u, ⟨((1 : Circle) : ℂ), mem_closedBall_zero_iff.2 (1 : Circle).norm_coe.le⟩),
          tube_mem_exterior t hinj i u (1 : Circle).norm_coe⟩) := by
  have hT2 := t2Space t ht
  have hcE : CompactSpace ↥(exterior t) := isCompact_iff_compactSpace.1 hE.isCompact
  have hcont := continuous_boundaryMk t
  have key : ∀ (x : ↥(exterior t)) (i : Fin m) (q : closedBall (0 : ℂ) 1 × Circle),
      boundaryMk t (Sum.inl x) = boundaryMk t (Sum.inr (i, q)) ↔
        ∃ h : ‖(q.1 : ℂ)‖ = 1, (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          t i (⟨q.1, mem_sphere_zero_iff_norm.2 h⟩,
            ⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩) := fun x i q =>
    boundaryMk_inl_eq_inr_iff t
  have himg : ∀ i, (fun q : closedBall (0 : ℂ) 1 × Circle => boundaryMk t (Sum.inr (i, q))) ''
      {q | ‖(q.1 : ℂ)‖ = 1} = (fun x => boundaryMk t (Sum.inl x)) ''
        {x : ↥(exterior t) | ∃ a b : Circle,
          t i (a, ⟨b, mem_closedBall_zero_iff.2 b.norm_coe.le⟩) = x.1} := by
    intro i
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq' : ‖(q.1 : ℂ)‖ = 1 := hq
      have hx := tube_mem_exterior t hinj i ⟨q.1, mem_sphere_zero_iff_norm.2 hq'⟩
        (b := ⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩) q.2.norm_coe
      exact ⟨⟨_, hx⟩, ⟨⟨q.1, mem_sphere_zero_iff_norm.2 hq'⟩, q.2, rfl⟩,
        (key ⟨_, hx⟩ i q).2 ⟨hq', rfl⟩⟩
    · rintro ⟨x, ⟨a, b, hab⟩, rfl⟩
      exact ⟨(⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b), a.norm_coe,
        ((key x i (⟨a, mem_closedBall_zero_iff.2 a.norm_coe.le⟩, b)).2 ⟨a.norm_coe, hab.symm⟩).symm⟩
  refine ⟨?_, fun i => ?_, fun i k hik => ?_, ?_, fun i => ?_, himg, fun i u => ?_⟩
  · exact (hcont.comp continuous_inl).isClosedEmbedding fun x y h =>
      (boundaryMk_inl_eq_inl_iff t).1 h
  · refine (hcont.comp (continuous_inr.comp
      (continuous_const.prodMk continuous_id))).isClosedEmbedding fun p q h => ?_
    exact (Prod.mk.inj ((boundaryMk_inr_eq_inr_iff t hinj).1 h)).2
  · rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hik (Prod.mk.inj ((boundaryMk_inr_eq_inr_iff t hinj).1 hq.symm)).1
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨x | ⟨i, q⟩, rfl⟩ := surjective_boundaryMk t z
    · exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (mem_iUnion.2 ⟨i, q, rfl⟩)
  · rw [← himg i]
    ext z
    constructor
    · rintro ⟨⟨x, rfl⟩, ⟨q, hq⟩⟩
      obtain ⟨h, -⟩ := (key x i q).1 hq.symm
      exact ⟨q, h, hq⟩
    · rintro ⟨q, hq, rfl⟩
      have hq' : ‖(q.1 : ℂ)‖ = 1 := hq
      have hx := tube_mem_exterior t hinj i ⟨q.1, mem_sphere_zero_iff_norm.2 hq'⟩
        (b := ⟨q.2, mem_closedBall_zero_iff.2 q.2.norm_coe.le⟩) q.2.norm_coe
      exact ⟨⟨⟨_, hx⟩, (key ⟨_, hx⟩ i q).2 ⟨hq', rfl⟩⟩, ⟨q, rfl⟩⟩
  · exact ((key _ i (Manifold3.solidTorusMeridian u)).2 ⟨u.norm_coe, rfl⟩).symm

end Trace

end Kirby
