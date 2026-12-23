import Canon.Lemmas.Links2.Proofs.EmbeddingSpace.PlaneSign
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.DiscSpace

/-!
# Smaller discs inside embedded discs

The proofs compose an embedding of `r` discs in a surface with a configuration of `s` smaller round
discs inside these discs. The configuration is a family of embeddings in the unit disc, one for each
of the `r` discs. So this is the official composition of an embedding with embeddings in its copies,
up to the numbers of the smaller discs: officially such a disc is numbered by a pair, the disc that
contains it and its number there.

## Main results

* `Published2.Links.DiscSpace.smallerDiscs`: the embedding in the unit disc of the smaller discs
  inside the disc `k`.
* `Published2.Links.DiscSpace.homeomorph_precomp`: the two compositions agree.
-/

open Metric Topology
open scoped Manifold
open Manifold (Orientation)

noncomputable section

namespace Published2.Links.DiscSpace

variable {s r : ℕ} (c : Canon.DiscConfiguration s r)

/-- The smaller discs inside the disc `k` of a configuration, as an embedding in the unit disc. -/
def smallerDiscs (k : Fin r) :
    EmbeddingSpace {i // c.target i = k} discOrientation discOrientation where
  val := ⟨fun p => discHomeomorph.symm (c.toFun (p.1, discHomeomorph p.2)).2, by
    have := c.continuous_toFun
    fun_prop⟩
  property := by
    refine ⟨discHomeomorph.symm.isOpenEmbedding.comp ?_, fun i f y hf hs => ?_⟩
    · refine .of_comp _ (Manifold.isOpenEmbedding_copy k) ?_
      have h : IsOpenEmbedding fun p : {i // c.target i = k} × disc =>
          c.toFun (p.1, discHomeomorph p.2) := c.isOpenEmbedding_toFun.comp
        ((isOpen_discrete _).isOpenEmbedding_subtypeVal.prodMap discHomeomorph.isOpenEmbedding)
      convert h using 2 with p
      exact Prod.ext p.1.2.symm rfl
    · have h := (Links.EmbeddingSpace.isPlaneOrientationPreservingAt_iff
        (.of_forall fun w => by fun_prop)).1 (Canon.isPlaneOrientationPreservingAt_affine
          (c.scale_ne_zero i) (c.centre i) (discHomeomorph (f y)))
      rw [show coords (discHomeomorph (f y)) = f y from coords.apply_symm_apply _] at h
      exact (Published2.EmbeddingSpace.hasLocalSign_comp (f := Subtype.val ∘ f)
        (continuous_subtype_val.continuousAt.comp hf) hs h).congr
          (.of_forall fun z => congrArg coords (add_comm _ _))

/-- The smaller disc `i` is the image of the unit disc under `z ↦ centre i + scale i * z`. -/
theorem smallerDiscs_apply (k : Fin r) (i : {i // c.target i = k}) (x : disc) :
    (discHomeomorph ((smallerDiscs c k).1 (i, x)) : ℂ) =
      c.centre i + c.scale i * discHomeomorph x :=
  congrArg Subtype.val (discHomeomorph.apply_symm_apply (c.toFun (i, discHomeomorph x)).2)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]
  {o : Canon.SurfaceOrientation S} {oS : Orientation I S}

/-- To compose embedded discs with a configuration of smaller discs, as the proofs do, is to
substitute the smaller discs for the discs that contain them, and to number them by their numbers
in the configuration. -/
theorem homeomorph_precomp (h : Agree o oS) (e : Canon.DiscEmbeddings o r) :
    homeomorph h s (c.precomp e) =
      Published2.EmbeddingSpace.select (Equiv.sigmaFiberEquiv c.target).symm.toEmbedding
        (Published2.EmbeddingSpace.substitute (homeomorph h r e, smallerDiscs c)) :=
  Subtype.ext <| ContinuousMap.ext fun p => congrArg e.1 <|
    Prod.ext rfl (discHomeomorph.apply_symm_apply (c.toFun (p.1, discHomeomorph p.2)).2).symm

end Published2.Links.DiscSpace

end
