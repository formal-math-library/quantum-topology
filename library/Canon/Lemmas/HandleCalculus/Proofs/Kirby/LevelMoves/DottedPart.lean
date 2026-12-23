/-
The dotted part of a split model of a diagram read on a node.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.SlideModel
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Reading
import Canon.Other.Proofs.Lemmas.Knot.DiagramLinkingMatrix

/-!
# The dotted part of a split model

The dots of a diagram read on a node have framings and linking numbers zero, so they have them in
every model in space of the diagram.

## Main results

* `HandleCalculus.IsReading.linkingMatrix_eq_zero`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {o : Manifold.Orientation (𝓡 4) M} {N : Cerf.Node M} {D : KirbyDiagram}

/-- The first link of a union has in it its linking matrix. -/
private theorem linkingMatrix_join_castAdd {F G : SpatialFramedLink} (h : F.IsApart G)
    (a c : Fin F.numComponents) :
    (F.join G h).linkingMatrix (Fin.castAdd G.numComponents a) (Fin.castAdd G.numComponents c) =
      F.linkingMatrix a c :=
  SpatialFramedLink.linkingMatrix_eq_of_curves (Fin.castAdd_injective _ _).eq_iff.symm
    (SpatialFramedLink.join_curve_left h a) (SpatialFramedLink.join_curve_left h c)
    (SpatialFramedLink.join_framing_left h a)

/-- The dotted part of a split model of a diagram read on a node has framings and linking numbers
zero. -/
theorem IsReading.linkingMatrix_eq_zero (hD : IsReading N o D) {F G : SpatialFramedLink}
    {h : F.IsApart G} {q : Fin D.numComponents ≃ Fin (F.join G h).numComponents}
    (hm : HasModel D.link (F.join G h) q)
    (hdot : ∀ i, i ∈ D.dotted ↔ (q i).val < F.numComponents) : F.linkingMatrix = 0 := by
  obtain ⟨Y, j, T, F₀, G₀, e, h₀, b₀, q₀, -, -, -, hF₀, hm₀, hdot₀⟩ := hD
  obtain ⟨b, hm⟩ := hm
  have hiso : (((D.link.toLink.reorient b₀).sublink (Equiv.refl _).toEmbedding).reorient
      fun k => xor (b₀ k) (b k)).IsotopicB (D.link.toLink.reorient b) :=
    Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun k t => by
      simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding,
        Equiv.refl_apply]
      cases b₀ k <;> cases b k <;> simp [Knot.Link.flip])
  have hi := (hm₀.transport (L' := ⟨D.link.toLink.reorient b, D.link.framing⟩) (Equiv.refl _)
    (fun k => xor (b₀ k) (b k)) hiso fun _ => rfl).isIsotopicVia hm
  ext a c
  set x := q₀ (q.symm (Fin.castAdd G.numComponents a))
  set y := q₀ (q.symm (Fin.castAdd G.numComponents c))
  have hx : ∀ z : Fin F.numComponents,
      ∃ z₀, q₀ (q.symm (Fin.castAdd G.numComponents z)) = Fin.castAdd G₀.numComponents z₀ :=
    fun z => ⟨⟨_, (hdot₀ _).1 ((hdot _).2
      (lt_of_eq_of_lt (congrArg Fin.val (q.apply_symm_apply (Fin.castAdd G.numComponents z)))
        z.isLt))⟩, Fin.ext rfl⟩
  obtain ⟨a₀, ha⟩ := hx a
  obtain ⟨c₀, hc⟩ := hx c
  have hmat := (hi.linkingMatrix_eq x y).trans
    ((F₀.join G₀ h₀).linkingMatrix_reverseComponents _ x y)
  rw [show x = Fin.castAdd G₀.numComponents a₀ from ha,
    show y = Fin.castAdd G₀.numComponents c₀ from hc, linkingMatrix_join_castAdd h₀, hF₀,
    Matrix.zero_apply, mul_zero] at hmat
  rw [← linkingMatrix_join_castAdd h]
  refine Eq.trans ?_ hmat
  rw [← ha, ← hc]
  have hz : ∀ z,
      (((Equiv.refl (Fin D.numComponents)).trans q₀).symm.trans q) (q₀ (q.symm z)) = z :=
    fun z => (congrArg q (q₀.symm_apply_apply _)).trans (q.apply_symm_apply z)
  exact (congrArg₂ (F.join G h).linkingMatrix (hz _) (hz _)).symm

end HandleCalculus

end
