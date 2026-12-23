/-
Theta curves through three ideal vertices.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.CurveIsotopy

/-!
# Theta curves through ideal vertices

The same two shaded faces may meet at three ideal vertices.  Then the radii of the faces to these
vertices make a theta curve, whose three circles are boundary curves of product discs.  So one of
the discs compresses to the other two.

## Main results

* `FurtherTheory.MapSurface.exists_theta`: the theta curve.
-/

open Jordan Metric Set Topology

namespace FurtherTheory.MapSurface

open TameDisc

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}

/-- **Theta curves exist.**  Three ideal vertices at which the same two shaded faces meet lie on a
theta curve, which consists of radii of the faces. -/
theorem exists_theta (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
    (e : Surface (medialMap Q) ≃ₜ Sphere) {u v w : IdealVertex}
    (huv : (discGraph Q).Adj u v) (huw : (discGraph Q).Adj u w) (hwv : (discGraph Q).Adj w v) :
    ∃ (c c₁ c₂ k : Set (Surface (medialMap Q))) (a b : Surface (medialMap Q)),
      IsProductCurve c ∧ IsProductCurve c₁ ∧ IsProductCurve c₂ ∧
      Joins c s(u, v) ∧ Joins c₁ s(u, w) ∧ Joins c₂ s(w, v) ∧
      IsArc k a b ∧ c ∩ k = {a, b} ∧ c₁ ∪ c₂ = c ∪ k ∧ c₁ ∩ c₂ = k ∧
      ∀ x, vertex (medialMap Q) x ∈ k ↔ x = w := by
  obtain ⟨a, rfl⟩ := Q.edge_surjective u
  obtain ⟨b, rfl, hb, hb'⟩ := exists_parallel huv
  obtain ⟨c, rfl, hc, hc'⟩ := exists_parallel huw
  obtain ⟨χ, hχ, hχv⟩ := exists_isFaceChart hne a
  obtain ⟨ψ, hψ, hψv⟩ := exists_isFaceChart hne (Q.flip a)
  have hspoke (d : IdealEdge) (hd : Q.vert d = Q.vert a)
      (hd' : Q.vert (Q.flip d) = Q.vert (Q.flip a)) : ∃ z w : closedBall (0 : ℂ) 1, ‖z.1‖ = 1 ∧
        ‖w.1‖ = 1 ∧ χ z = vertex _ (Q.edge d) ∧ ψ w = vertex _ (Q.edge d) := by
    obtain ⟨z, hz, hzd⟩ := hχv d hd
    obtain ⟨w, hw, hwd⟩ := hψv (Q.flip d) hd'
    exact ⟨z, w, hz, hw, hzd, edge_flip (Q := Q) d ▸ hwd⟩
  obtain ⟨za, wa, hza, hwa, hχa, hψa⟩ := hspoke a rfl rfl
  obtain ⟨zb, wb, hzb, hwb, hχb, hψb⟩ := hspoke b hb hb'
  obtain ⟨zc, wc, hzc, hwc, hχc, hψc⟩ := hspoke c hc hc'
  have hd := hχ.disjoint hψ (hne a)
  have hz {u v : IdealVertex} {z z' : closedBall (0 : ℂ) 1} (huv : u ≠ v) (h : χ z = vertex _ u)
      (h' : χ z' = vertex _ v) : z ≠ z' := by
    rintro rfl
    exact huv (vertex_injective _ (h.symm.trans h'))
  have hinter {u v : IdealVertex} {z z' w w' : closedBall (0 : ℂ) 1} (huv : u ≠ v)
      (hz₁ : ‖z.1‖ = 1) (hw₁ : ‖w.1‖ = 1) (hz₁' : ‖z'.1‖ = 1) (hw₁' : ‖w'.1‖ = 1)
      (h₁ : χ z = vertex _ u) (h₂ : ψ w = vertex _ u) (h₁' : χ z' = vertex _ v)
      (h₂' : ψ w' = vertex _ v) :=
    spoke_union_spoke_inter hχ.isEmbedding hψ.isEmbedding hd (hψ.disjoint hχ (hne a).symm) hz₁ hw₁
      hz₁' hw₁' (h₁.trans h₂.symm) (h₁'.trans h₂'.symm) (hz huv h₁ h₁')
  have hAB := hinter huv.ne hza hwa hzb hwb hχa hψa hχb hψb
  have hAC := hinter huw.ne hza hwa hzc hwc hχa hψa hχc hψc
  have hBC := hinter hwv.ne' hzb hwb hzc hwc hχb hψb hχc hψc
  have hC := isArc_spoke_union_spoke hχ.isEmbedding hψ.isEmbedding hd hzc hwc (hχc.trans hψc.symm)
  obtain ⟨h₁, j₁⟩ := isProductCurve_spoke e hχ hψ (hne a) hza hzb hwa hwb hχa hχb hψa hψb huv.ne
  obtain ⟨h₂, j₂⟩ := isProductCurve_spoke e hχ hψ (hne a) hza hzc hwa hwc hχa hχc hψa hψc huw.ne
  obtain ⟨h₃, j₃⟩ := isProductCurve_spoke e hχ hψ (hne a) hzc hzb hwc hwb hχc hχb hψc hψb hwv.ne
  refine ⟨_, _, _, _, _, _, h₁, h₂, h₃, j₁, j₂, j₃, hC, ?_, ?_, ?_, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · rw [union_inter_distrib_right, hAC, hBC, union_self]
  · rw [union_comm (spoke χ zc ∪ spoke ψ wc) (spoke χ zb ∪ _), ← union_union_distrib_right]
  · rw [union_comm (spoke χ za ∪ _), ← union_inter_distrib_left, hAB, union_eq_left]
    exact pair_subset hC.left_mem hC.right_mem
  · rcases Sym2.mem_iff.1 ((j₂ x).1 (Or.inr hx)) with rfl | h
    · exact (Sym2.mem_iff.1 ((j₃ _).1 (Or.inl hx))).resolve_right huv.ne
    · exact h
  · rintro rfl
    exact Or.inl (hχc ▸ (isArc_spoke hχ.isEmbedding hzc).right_mem)

end FurtherTheory.MapSurface
