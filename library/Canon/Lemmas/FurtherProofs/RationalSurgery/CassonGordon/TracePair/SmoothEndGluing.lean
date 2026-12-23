/-
Two oriented manifolds with an action glued along smooth equivariant ends.
-/
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EndGluing
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Model.EquivariantGluing
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Smooth ends

Two manifolds glued along ends which are local diffeomorphisms form a manifold; the ends turn over
the time, so orientations kept by both ends give one of the glued manifold after the second is
reversed; equivariant ends give an equivariant gluing.

## Main results

* `Knot.CassonGordon.isSmooth_glueEnds`, `Knot.CassonGordon.isEquivariantGluing_glueEnds`.
* `Knot.CassonGordon.exists_orientation_glueEnds`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open FurtherProofs.RationalSurgery.CassonGordon (flipLine glueEnds glueEnds_σ IsEquivariantGluing)

variable {L A B : Type} [TopologicalSpace L] [Nonempty L] [TopologicalSpace A] [TopologicalSpace B]
  {a : L × ℝ → A} {b : L × ℝ → B} {ha : IsOpenEmbedding a} {hb : IsOpenEmbedding b}

/-- Ends which commute with actions give an equivariant gluing. -/
theorem isEquivariantGluing_glueEnds {G : Type} [Group G] [MulAction G L] [MulAction G A]
    [MulAction G B] (hsa : ∀ (g : G) x, g • a x = a (g • x.1, x.2))
    (hsb : ∀ (g : G) x, g • b x = b (g • x.1, x.2)) :
    IsEquivariantGluing G (glueEnds ha hb) := by
  refine ⟨fun g x hx => ?_, fun g x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨_, (hsa g y).symm⟩
  · obtain ⟨y, rfl⟩ := hx
    rw [hsa, glueEnds_σ, glueEnds_σ, hsb]
    rfl

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) A] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) B]

/-- Turning the cylinder over is a diffeomorphism. -/
def flipDiffeomorph : (L × ℝ) ≃ₘ⟮(𝓡 3).prod 𝓘(ℝ, ℝ), (𝓡 3).prod 𝓘(ℝ, ℝ)⟯ (L × ℝ) where
  toFun := flipLine
  invFun := flipLine
  left_inv := CassonGordon.flipLine_flipLine
  right_inv := CassonGordon.flipLine_flipLine
  contMDiff_toFun := contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)
  contMDiff_invFun := contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)

/-- Smooth ends give a smooth gluing. -/
theorem isSmooth_glueEnds (hda : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ a)
    (hdb : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ b) :
    (glueEnds ha hb).IsSmooth (𝓡 4) ∞ := by
  constructor
  · rintro _ ⟨x, rfl⟩
    refine (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := a) (hda x)
      (j' := fun z => b (flipLine z)) ?_ (Eventually.of_forall glueEnds_σ)).contMDiffAt
    exact IsLocalDiffeomorphAt.comp (𝓡 4) B (g := b)
      ((flipDiffeomorph (L := L)).isLocalDiffeomorph x) (hdb _)
  · rintro _ ⟨x, rfl⟩
    refine (Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (j := b) (hdb x)
      (j' := fun z => a (flipLine z)) ?_ (Eventually.of_forall fun z => ?_)).contMDiffAt
    · exact IsLocalDiffeomorphAt.comp (𝓡 4) A (g := a)
        ((flipDiffeomorph (L := L)).isLocalDiffeomorph x) (hda _)
    · show (glueEnds ha hb).τ (b z) = a (flipLine z)
      simp [glueEnds, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

variable [IsManifold (𝓡 3) 1 L] [IsManifold (𝓡 4) ∞ A] [IsManifold (𝓡 4) 1 A]
  [IsManifold (𝓡 4) ∞ B] [IsManifold (𝓡 4) 1 B]

omit [IsManifold (𝓡 4) ∞ A] [IsManifold (𝓡 4) ∞ B] in
/-- **The orientation of two manifolds glued along ends.** -/
theorem exists_orientation_glueEnds [IsManifold (𝓡 4) 1 (glueEnds ha hb).Space]
    (hda : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ a)
    (hdb : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) ∞ b)
    {oL : Manifold.Orientation (𝓡 3) L} {oA : Manifold.Orientation (𝓡 4) A}
    {oB : Manifold.Orientation (𝓡 4) B} (hoa : (oL.prod lineOrientation).Preserves oA a)
    (hob : (oL.prod lineOrientation).Preserves oB b) :
    ∃ o : Manifold.Orientation (𝓡 4) (glueEnds ha hb).Space,
      oA.Preserves o (glueEnds ha hb).inl ∧ (-oB).Preserves o (glueEnds ha hb).inr := by
  have hS := isSmooth_glueEnds (ha := ha) (hb := hb) hda hdb
  refine OpenGluing.exists_orientation (D := glueEnds ha hb)
    ⟨fun x hx => (hS.1 x hx).of_le (by simp), fun x hx => (hS.2 x hx).of_le (by simp)⟩ oA (-oB)
    fun y hy => ?_
  obtain ⟨x, rfl⟩ := hy
  have hflip : (oL.prod lineOrientation).PreservesAt (-(oL.prod lineOrientation))
      (Prod.map (id : L → L) fun t : ℝ => -t) x := by
    rw [← Orientation.prod_neg]
    exact Orientation.PreservesAt.prodMap (Orientation.preservesAt_id oL x.1)
      (Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg x.2) (by norm_num) _)
      mdifferentiableAt_id differentiableAt_id.neg.mdifferentiableAt
  refine Orientation.PreservesAt.of_comp_right (hoa x) ?_
    ((hS.1 _ (mem_range_self x)).mdifferentiableAt (by simp))
    ((hda x).contMDiffAt.mdifferentiableAt (by simp))
  refine (Orientation.PreservesAt.comp (g := b) (f := Prod.map (id : L → L) fun t : ℝ => -t)
    (Orientation.preserves_neg_neg_iff.2 hob _) hflip ((hdb _).contMDiffAt.mdifferentiableAt
      (by simp)) ((flipDiffeomorph (L := L)).contMDiff.mdifferentiableAt (by simp))
    ).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  exact (glueEnds_σ z).symm

end FurtherProofs.RationalSurgery.Knot.CassonGordon
