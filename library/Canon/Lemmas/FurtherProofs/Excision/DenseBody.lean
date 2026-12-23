/-
The first piece of an excision cobordism is dense.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Connected

/-!
# The first piece of an excision cobordism

A link has codimension two and the neck has more than its core, so the first piece of a standard
excision cobordism is dense, even without the singular surface.

## Main results

* `FarTopology.Excision.TwistedLink.isSlight_link`: a link has codimension two.
* `FarTopology.Excision.TorusExcision.StandardCobordism.dense_body`: the first piece is dense.
-/

open scoped Manifold ContDiff Topology
open Set
open FurtherProofs.Orbifold

namespace FarTopology.Excision

/-- A link has codimension two. -/
theorem TwistedLink.isSlight_link (X : TwistedLink) : IsSlight (𝓡 3) X.link := by
  obtain ⟨n, e, he, hd, hU⟩ := X.isSmoothLink
  have hc (i) : IsClosed (range (e i)) :=
    (isCompact_range (he i).isEmbedding.continuous).isClosed
  rw [← hU]
  refine .of_forall (isClosed_iUnion_of_finite hc) (by simp) fun x hx => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  refine ⟨(⋃ j : {j // j ≠ i}, range (e j))ᶜ,
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => hc j).isOpen_compl.mem_nhds fun h => ?_,
    univ, range fun t : ℝ => EuclideanSpace.single 0 t, fun v => e i (Circle.exp (v 0)),
    isOpen_univ, subset_univ _, ?_, ?_, ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hd j.2) hj hi
  · exact (((he i).contMDiff.comp (contMDiff_circleExp.comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contMDiff)).of_le (by simp)).contMDiffOn
  · rintro y ⟨hy, hy'⟩
    obtain ⟨j, z, rfl⟩ := mem_iUnion.1 hy'
    obtain rfl : j = i := by
      by_contra h
      exact hy (mem_iUnion.2 ⟨⟨j, h⟩, z, rfl⟩)
    exact ⟨_, ⟨Complex.arg z, rfl⟩, by simp⟩
  · have h : ContDiff ℝ 1 fun t : ℝ => EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 3) t :=
      contDiff_piLp' 2 fun i => by
        simp only [PiLp.single_apply]
        split_ifs
        exacts [contDiff_id, contDiff_const]
    refine (add_le_add_left h.dimH_range_le 2).trans ?_
    norm_num

variable {X X' : TwistedLink} {D : TorusExcision X X'} {S : D.StandardCobordism}

/-- **The first piece** is dense, even without the link. -/
theorem TorusExcision.StandardCobordism.dense_body : Dense (S.body '' (univ ×ˢ (X.link ∪ D.tori)ᶜ)) := by
  have h1 (t : ℝ) {y : X.Y} (hy : y ∉ D.tori) :
      S.body (t, y) ∈ closure (S.body '' (univ ×ˢ (X.link ∪ D.tori)ᶜ)) := by
    refine mem_closure_image (S.isLocalDiffeomorphOn_body.isLocalHomeomorphOn.continuousAt
      (show (t, y) ∈ univ ×ˢ D.toriᶜ from ⟨trivial, hy⟩)) ?_
    rw [closure_prod_eq, closure_univ, compl_union, inter_comm]
    exact ⟨trivial, (isClosed_tori D).isOpen_compl.inter_closure
      ⟨hy, X.isSlight_link.dense_compl y⟩⟩
  intro m
  obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ | ⟨⟨θ, z⟩, rfl⟩ := S.cover.superset (mem_univ m)
  · exact h1 t hy
  have h2 : Dense {z : ℂ | (z ^ 2).im ≠ 0} := by
    have h3 := ((dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_re).inter_of_isOpen_left
      ((dense_compl_singleton (0 : ℝ)).preimage Complex.isOpenMap_im)
      (isOpen_compl_singleton.preimage Complex.continuous_re)
    refine h3.mono fun z hz => ?_
    have h4 : (z ^ 2).im = 2 * (z.re * z.im) := by
      rw [sq, Complex.mul_im]
      ring
    show (z ^ 2).im ≠ 0
    rw [h4]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hz.1 hz.2)
  have h3 : Continuous fun z => S.neck (θ, z) :=
    S.isLocalDiffeomorph_neck.isLocalHomeomorph.continuous.comp (by fun_prop)
  refine closure_minimal (image_subset_iff.2 fun z hz => ?_) isClosed_closure
    (mem_closure_image (f := fun z => S.neck (θ, z)) h3.continuousAt (h2 z))
  rw [mem_preimage, S.neck_eq θ z hz]
  exact h1 _ (D.isCollarPair.notMem_coreTori _ θ hz)

end FarTopology.Excision
