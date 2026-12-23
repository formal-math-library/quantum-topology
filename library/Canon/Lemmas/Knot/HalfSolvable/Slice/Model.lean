/-
The four-manifold glued from the ball and the solid times the circle.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.CutHomology
import Canon.Lemmas.Knot.HalfSolvable.Slice.GluedHomology
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyHomology
import Canon.Lemmas.Knot.HalfSolvable.Slice.ModelBoundary
import Canon.Lemmas.TopManifold.PartNhd

/-!
# `B⁴ ∪ (H × S¹)` glued along a band

A band of the cut standard surface in the exterior of a knot, ending on the tube in an arc, glues
the four-ball to the product of the standard solid with the circle.  The result is a compact
connected orientable four-manifold with boundary the zero surgery, onto which it maps the first
homology, an infinite cyclic group; the second homology is free of rank `2g`.

## Main results

* `Knot.HalfSolvable.exists_model`: the manifold.
-/

open Set Metric Topology BlobComplex CategoryTheory AlgebraicTopology
open scoped Manifold

noncomputable section

namespace Knot.HalfSolvable

open CappedTube (Sphere₃)
open SliceBoundary (arcPoint)
open Surface (StandardCut.carrier)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {g : ℕ}

/-- **The glued four-manifold.** -/
theorem exists_model (ho : Nonempty (TopManifold.Orientation 4
      (Manifold3.smoothHandlebody g × Circle)))
    (β : C(StandardCut.carrier g × ℝ, T.exterior))
    (hβ : IsOpenEmbedding β) (r : TopManifold.boundary 2 (StandardCut.carrier g) ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus →
      q.1 ∈ TopManifold.boundary 2 (StandardCut.carrier g)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (j : C((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1), W))
      (j₂ : C(Manifold3.smoothHandlebody g × Circle, W)),
      (IsClosedEmbedding j ∧ IsClosedEmbedding j₂ ∧ range j ∪ range j₂ = univ) ∧
      (∀ (x : StandardCut.carrier g) (s : Icc (-1 : ℝ) 1),
        j ⟨(β (x, s)).1.1, sphere_subset_closedBall (β (x, s)).1.2⟩ =
          j₂ (⟨x.1, Surface.StandardSolid.standard_subset_solid g x.2.1⟩, arcPoint s)) ∧
      (∀ a b, j a = j₂ b → ∃ (x : StandardCut.carrier g) (s : Icc (-1 : ℝ) 1),
        (a : EuclideanSpace ℝ (Fin 4)) = (β (x, s)).1.1 ∧
          (b.1 : EuclideanSpace ℝ (Fin 3)) = x.1 ∧ b.2 = arcPoint s) ∧
      (CompactSpace W ∧ TopManifold.IsTopologicalManifold 4 W ∧ ConnectedSpace W ∧
        Nonempty (TopManifold.Orientation 4 W)) ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] ℤ) ∧
      Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] (Fin (2 * g) → ℤ)) ∧
      ∃ i : C(T.ZeroSurgerySpace, W), IsEmbedding i ∧ range i = TopManifold.boundary 4 W ∧
        Function.Surjective ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))) := by
  have hC : TopManifold.IsTopologicalManifold 2 (StandardCut.carrier g) :=
    (Surface.StandardCut.isOfType_carrier g).isTopologicalManifold
  obtain ⟨p, hp⟩ := exists_ballPart β hβ r hrim htor hC
  obtain ⟨p', hp'⟩ := exists_solidPart g
  have : CompactSpace (solidPiece g) := (solidPiece g).compactSpace
  have : CompactSpace (Manifold3.smoothHandlebody g) :=
    Surface.StandardSolid.compactSpace_solid g
  have : CompactSpace ballPiece := ballPiece.compactSpace
  have ha := p.isClosedEmbedding_inclVal
  have hb := p'.isClosedEmbedding_inclVal
  have hT2 : T2Space (p.GlueSpace p') := GluedSpace.t2Space ha hb
  have hman : TopManifold.IsTopologicalManifold 4 (p.GlueSpace p') :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x => (p.isGoodPoint p' x).1
  have he₁ := GluedSpace.isClosedEmbedding_inl ha hb
  have he₂ := GluedSpace.isClosedEmbedding_inr ha hb
  let j : C((closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1), p.GlueSpace p') :=
      ⟨GluedSpace.inl p.inclVal p'.inclVal, he₁.continuous⟩
  let j₂ : C(Manifold3.smoothHandlebody g × Circle, p.GlueSpace p') :=
    ⟨GluedSpace.inr p.inclVal p'.inclVal, he₂.continuous⟩
  have hcov : range j ∪ range j₂ = univ := p.range_inl_union_range_inr p'
  let s₁ : C(StandardCut.carrier g × Icc (-1 : ℝ) 1,
      (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨p.inclVal, ha.continuous⟩
  let jA : C(Icc (-1 : ℝ) 1, Circle) :=
    ⟨fun s => arcPoint s, SliceBoundary.continuous_arcPoint.comp continuous_subtype_val⟩
  let c := Surface.StandardSolid.cutInclusion g
  have hs₂ : ∀ q, c.prodMap jA q = p'.inclVal q := fun q => by
    show _ = (p'.incl q).1
    rw [hp']
    rfl
  have hrange : range (c.prodMap jA) = range p'.inclVal := congrArg range (funext hs₂)
  have hseam : ∀ q, j (s₁ q) = j₂ (c.prodMap jA q) := fun q => by
    rw [hs₂]
    exact GluedSpace.inl_seam q
  have hmeet : ∀ a b, j a = j₂ b → ∃ q, s₁ q = a ∧ c.prodMap jA q = b := fun a b h => by
    obtain ⟨q, hq, hq'⟩ := (GluedSpace.inl_eq_inr_iff ha.injective hb.injective).1 h
    exact ⟨q, hq.symm, (hs₂ q).trans hq'.symm⟩
  obtain ⟨Q₁, hQ₁, hsQ₁, hd₁⟩ := p.exists_partNhd
  obtain ⟨Q₂, hQ₂, hsQ₂, hd₂⟩ := p'.exists_partNhd
  rw [← show range (c.prodMap jA) = range fun y => (p'.incl y).1 from hrange] at hsQ₂ hd₂
  have hpc := Surface.StandardCut.pathConnectedSpace_carrier g
  have hpH := Surface.StandardSolid.pathConnectedSpace_solid g
  have hball : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have hJ : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by norm_num⟩
  have hc := Surface.StandardSolid.surjective_map_cutInclusion (g := g)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
  obtain ⟨x₀⟩ := hpc.nonempty
  have hpW : PathConnectedSpace (p.GlueSpace p') :=
    pathConnectedSpace_glued (x₀, ⟨0, by norm_num⟩) hcov hseam
  have hbd : range (c.prodMap jA) ⊆
      TopManifold.boundary 4 (Manifold3.smoothHandlebody g × Circle) := by
    rw [hrange]
    exact range_subset_iff.2 fun y => p'.inclVal_mem_boundary y
  obtain ⟨o⟩ := ho
  obtain ⟨i, hi, hir, h₀, v, hv⟩ := exists_boundaryEmbedding β hβ r hrim htor p hp p' hp'
  refine ⟨p.GlueSpace p', inferInstance, j, j₂, ⟨he₁, he₂, hcov⟩, fun x s => ?_, fun a b h => ?_,
    ⟨inferInstance, hman, inferInstance,
      nonempty_orientation_glued he₁ he₂ hcov ha.isEmbedding
        hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂ hman (solidPiece g).isTopologicalManifold o hbd⟩,
    homology_one_glued he₁ he₂ hcov ha.isEmbedding hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂ hc,
    homology_two_glued he₁ he₂ hcov ha.isEmbedding hseam hmeet hQ₁ hQ₂ hsQ₁ hsQ₂ hd₁ hd₂ hc
      (Surface.StandardCut.subsingleton_homologyTwo_carrier g)
      (Surface.StandardCut.nonempty_homologyOne_carrier_linearEquiv g)
      (Surface.StandardSolid.nonempty_homologyOne_linearEquiv g)
      (Surface.StandardSolid.nonempty_homologyTwo_prodCircle_linearEquiv g),
    i, hi, ?_, fun y => ?_⟩
  · have := hseam (x, s)
    rwa [show s₁ (x, s) = ⟨(β (x, s)).1.1, sphere_subset_closedBall (β (x, s)).1.2⟩ from by
      show (p.incl (x, s)).1 = _
      rw [hp]
      rfl] at this
  · obtain ⟨⟨x, s⟩, rfl, rfl⟩ := hmeet a b h
    refine ⟨x, s, ?_, rfl, rfl⟩
    show ((p.incl (x, s)).1 : EuclideanSpace ℝ (Fin 4)) = _
    rw [hp]
    rfl
  · rw [hir]
    exact Set.ext fun x => (p.isGoodPoint p' x).2.symm
  · obtain ⟨u, hu⟩ := (bijective_circle_glued he₁ he₂ hcov ha.isEmbedding hseam hmeet hQ₁ hQ₂
      hsQ₁ hsQ₂ hd₁ hd₂ hc h₀).2 y
    refine ⟨(ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom v))) u, ?_⟩
    rw [← SingularHomology.homology_map_comp_apply, ← hu]
    exact congrArg (fun f : C(Circle, p.GlueSpace p') => (ModuleCat.Hom.hom
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f))) u)
      (ContinuousMap.ext fun θ => hv θ)

end Knot.HalfSolvable

end
