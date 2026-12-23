/-
The triangle move of weighted codes keeps the annular homology.
-/
import Canon.Lemmas.Khovanov.WeightedCodeCube
import Canon.Lemmas.KhovanovR3.FlipPair
import Canon.Lemmas.Reidemeister.GaussPD

/-!
# The triangle move of weighted codes

A triangle of a signed Gauss code is a triangular face of its diagram, and every side of the
face is the arc out of one of the three passages at which the sides start.  When these arcs have
weight zero, the code after the move has the same weights on the arcs off the face, so the
annular homologies of the two codes agree when both have bounded circles.

## Main results

* `Reidemeister.GaussCode.IsTriangle.exists_corners`
* `Reidemeister.WeightedCode.homologyEquiv_triangle`
-/

namespace Reidemeister

open Diagram

namespace GaussCode

variable {n : ℕ}

/-- The face of a triangle, with the exchange of darts induced by the exchange of passages and
with the passages at which its sides start. -/
theorem IsTriangle.exists_corners {G : GaussCode (Fin n)} [G.Planar] {x y z : Fin n}
    {dT dM dB : Bool} (h : G.IsTriangle x y z dT dM dB) :
    ∃ a b c : G.toPD.Dart, KhovanovR3.IsTriangle G.toPD a b c ∧
      slotUpper a.2 = true ∧ slotUpper c.2 = false ∧
      (∀ d, G.toPD.trianglePerm a b c d = G.dartMap (triangleSwap x y z) d) ∧
      ∀ d, KhovanovR3.IsInner a b c d →
        ∃ q ∈ triangleStarts x y z dT dM dB, d = G.outDart q ∨ d = G.edge (G.outDart q) := by
  obtain ⟨hxy, hxz, hyz, hT, hM, hB, hs1, hs2⟩ := h
  have hend : ∀ (d : Bool) (p q : Fin n × Bool),
      (if d then G.nxt q = p else G.nxt p = q) → (if d then q else p) ∈
        triangleStarts x y z dT dM dB → ∀ u, u = G.endDart d p ∨ u = G.endDart (!d) q →
      ∃ r ∈ triangleStarts x y z dT dM dB, u = G.outDart r ∨ u = G.edge (G.outDart r) := by
    intro d p q hn hm u hu
    refine ⟨_, hm, ?_⟩
    have he := G.edge_endDart d hn
    cases d
    · rcases hu with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr he.symm
    · rcases hu with rfl | rfl
      · exact Or.inr ((congrArg G.edge he).symm.trans (G.edge_edge _)).symm
      · exact Or.inl rfl
  have eT := hend dT _ _ hT (by cases dT <;> simp [triangleStarts])
  have eM := hend dM _ _ hM (by cases dM <;> simp [triangleStarts])
  have eB := hend dB _ _ hB (by cases dB <;> simp [triangleStarts])
  have hinner : ∀ {a b c d : G.toPD.Dart}, KhovanovR3.IsInner a b c d →
      d = a ∨ d = G.toPD.rot a ∨ d = b ∨ d = G.toPD.rot b ∨ d = c ∨ d = G.toPD.rot c := by
    rintro a b c _ ⟨⟨i, j⟩, hu, rfl⟩
    have hj : j = 0 ∨ j = 1 := by simpa [KhovanovR3.LDart.inner] using hu
    rcases hj with rfl | rfl <;> fin_cases i <;>
      simp [KhovanovR3.chart, KhovanovR3.corner, Diagram.PD.rot]
  rcases triangle_slots dT dM dB (G.sgn x) (G.sgn y) (G.sgn z) hs1 hs2 with
    ⟨o1, o2, o3⟩ | ⟨o1, o2, o3⟩
  · have r1 : G.toPD.rot (G.endDart dM (x, false)) = G.endDart dT (x, true) :=
      congrArg (Prod.mk x) o1
    have r2 : G.toPD.rot (G.endDart (!dT) (y, true)) = G.endDart dB (y, false) :=
      congrArg (Prod.mk y) o2
    have r3 : G.toPD.rot (G.endDart (!dB) (z, false)) = G.endDart (!dM) (z, true) :=
      congrArg (Prod.mk z) o3
    have g1 : G.edge (G.toPD.rot (G.endDart (!dT) (y, true))) = G.endDart (!dB) (z, false) := by
      rw [r2]
      exact G.edge_endDart dB hB
    have g2 : G.edge (G.toPD.rot (G.endDart (!dB) (z, false))) = G.endDart dM (x, false) := by
      rw [r3, ← G.edge_endDart dM hM, G.edge_edge]
    have g3 : G.edge (G.toPD.rot (G.endDart dM (x, false))) = G.endDart (!dT) (y, true) := by
      rw [r1]
      exact G.edge_endDart dT hT
    refine ⟨_, _, _, ⟨hyz, Ne.symm hxz, Ne.symm hxy, g1, g2, g3⟩, slotUpper_endSlot _ _ _,
      slotUpper_endSlot _ _ _, fun d => ?_, fun d hd => ?_⟩
    · rw [trianglePerm_apply G _ _ _ g1 g2 g3, r1, r2, r3]
      simp only [dartPassage_endDart]
      rw [← triangleSwap_eq_bottom_middle_top hxy hxz hyz]
    · rcases hinner hd with e | e | e | e | e | e
      · exact eT d (Or.inr e)
      · exact eB d (Or.inl (e.trans r2))
      · exact eB d (Or.inr e)
      · exact eM d (Or.inr (e.trans r3))
      · exact eM d (Or.inl e)
      · exact eT d (Or.inl (e.trans r1))
  · have r1 : G.toPD.rot (G.endDart dT (x, true)) = G.endDart dM (x, false) :=
      congrArg (Prod.mk x) o1
    have r2 : G.toPD.rot (G.endDart (!dM) (z, true)) = G.endDart (!dB) (z, false) :=
      congrArg (Prod.mk z) o2
    have r3 : G.toPD.rot (G.endDart dB (y, false)) = G.endDart (!dT) (y, true) :=
      congrArg (Prod.mk y) o3
    have g1 : G.edge (G.toPD.rot (G.endDart dT (x, true))) = G.endDart (!dM) (z, true) := by
      rw [r1]
      exact G.edge_endDart dM hM
    have g2 : G.edge (G.toPD.rot (G.endDart (!dM) (z, true))) = G.endDart dB (y, false) := by
      rw [r2, ← G.edge_endDart dB hB, G.edge_edge]
    have g3 : G.edge (G.toPD.rot (G.endDart dB (y, false))) = G.endDart dT (x, true) := by
      rw [r3, ← G.edge_endDart dT hT, G.edge_edge]
    refine ⟨_, _, _, ⟨hxz, Ne.symm hyz, hxy, g1, g2, g3⟩, slotUpper_endSlot _ _ _,
      slotUpper_endSlot _ _ _, fun d => ?_, fun d hd => ?_⟩
    · rw [trianglePerm_apply G _ _ _ g1 g2 g3, r1, r2, r3]
      simp only [dartPassage_endDart]
      rw [← triangleSwap_eq_middle_bottom_top hxy hxz hyz]
    · rcases hinner hd with e | e | e | e | e | e
      · exact eT d (Or.inl e)
      · exact eM d (Or.inl (e.trans r1))
      · exact eM d (Or.inr e)
      · exact eB d (Or.inr (e.trans r2))
      · exact eB d (Or.inl e)
      · exact eT d (Or.inr (e.trans r3))

end GaussCode

namespace WeightedCode

open KhovanovB KhovanovB.CircleWeight KhovanovB.WeightedCube KhovanovR3

variable {R : Type*} [CommRing R]

/-- Weights on the arcs exist with every numbering of the components without crossings. -/
theorem exists_isEdgeWeight_loops (W : WeightedCode ℤ) {g : Fin W.code.loops → ℤ}
    (hg : (Finset.univ.val.map g) = W.loopWeight) :
    ∃ w, W.IsEdgeWeight w ∧ ∀ l, w (Sum.inr l) = g l := by
  obtain ⟨w, hw⟩ := exists_isEdgeWeight W
  exact ⟨Sum.elim (w ∘ Sum.inl) g, ⟨hw.1, hg⟩, fun _ => rfl⟩

variable {n : ℕ} (G : GaussCode (Fin n)) (hG : G.Planar) (ω : Fin n × Bool → ℤ) (L : Multiset ℤ)
  (hL : L.card = G.loops)

/-- **A triangle move at sides of weight zero** keeps the homology of bounded codes. -/
theorem homologyEquiv_triangle {x y z : Fin n} {dT dM dB : Bool}
    (htri : G.IsTriangle x y z dT dM dB)
    (hz : ∀ q ∈ GaussCode.triangleStarts x y z dT dM dB, ω q = 0)
    (hG' : (G.triangleFlip x y z).Planar) (h₀ : IsBounded ⟨n, G, hG, ω, L, hL⟩) :
    let W : WeightedCode ℤ :=
      ⟨n, G.triangleFlip x y z, hG', fun q => ω (GaussCode.triangleSwap x y z q), L, hL⟩
    W.IsBounded → HomologyEquiv R W ⟨n, G, hG, ω, L, hL⟩ := by
  intro W
  let W₀ : WeightedCode ℤ := ⟨n, G, hG, ω, L, hL⟩
  have := hG'
  obtain ⟨a, b, c, h, ha, hc, hperm, hstart⟩ := htri.exists_corners
  let τ := GaussCode.triangleSwap x y z
  have hτ : τ⁻¹ = τ := GaussCode.triangleSwap_inv htri.1 htri.2.1 htri.2.2.1
  have hττ : ∀ q, τ (τ q) = q := fun q =>
    (congrArg (fun e : Equiv.Perm _ => e (τ q)) hτ.symm).trans (τ.symm_apply_apply q)
  let D := G.toPD
  let D' := (G.triangleFlip x y z).toPD
  have hconj : ∀ d,
      G.dartMap τ (G.edge (G.dartMap τ d)) = (G.triangleFlip x y z).edge d := by
    intro d
    have h' := GaussCode.dartMap_edge_dartMap G (G.triangleFlip x y z) τ rfl (by rw [hτ]; rfl) d
    rwa [hτ] at h'
  have hinv : ∀ d, G.dartMap τ (G.dartMap τ d) = d := by
    intro d
    rw [← GaussCode.dartMap_mul, (congrArg (τ * ·) hτ.symm).trans (mul_inv_cancel τ), GaussCode.dartMap_one]
  have hedge : ∀ d, (G.triangleFlip x y z).edge (G.dartMap τ d) = G.dartMap τ (G.edge d) := by
    intro d
    rw [← hconj, hinv]
  have hF : IsFlipVia D D' a b c (Equiv.refl _) (Equiv.refl _) := by
    refine ⟨fun _ => rfl, fun _ => rfl, fun d => ?_, fun d => ?_⟩
    · unfold flipEdge
      simp only [Equiv.refl_apply]
      rw [hperm, hperm]
      exact (hconj d).symm
    · exact ((G.triangleFlip x y z).toPD_isOver d).trans (G.toPD_isOver d).symm
  have hov : ¬ (D.isOver a = D.isOver b ∧ D.isOver b = D.isOver c) := by
    rw [GaussCode.toPD_isOver, GaussCode.toPD_isOver, GaussCode.toPD_isOver, ha, hc]
    intro hcon
    exact Bool.false_ne_true (hcon.2.symm.trans hcon.1.symm)
  have hl : D.loops = D'.loops := rfl
  have hfib : ∀ y₁ y₂, outerEdge D a b c y₁ = outerEdge D a b c y₂ ↔
      flipOuterEdge (D := D) (D' := D') (a := a) (b := b) (c := c) (Equiv.refl _) hl y₁ =
        flipOuterEdge (D := D) (D' := D') (Equiv.refl _) hl y₂ := by
    rintro (⟨d₁, -⟩ | i) (⟨d₂, -⟩ | j)
    · dsimp only [outerEdge, flipOuterEdge, Sum.elim, Equiv.refl_apply]
      rw [ReidemeisterII.edgeOf_eq_edgeOf_iff, ReidemeisterII.edgeOf_eq_edgeOf_iff]
      refine or_congr (D.trianglePerm a b c).injective.eq_iff.symm ?_
      have e : D'.edge (D.trianglePerm a b c d₁) = D.trianglePerm a b c (D.edge d₁) := by
        rw [hperm, hperm]
        exact hedge d₁
      rw [e, (D.trianglePerm a b c).injective.eq_iff]
    · exact iff_of_false Sum.inl_ne_inr Sum.inl_ne_inr
    · exact iff_of_false Sum.inr_ne_inl Sum.inr_ne_inl
    · dsimp only [outerEdge, flipOuterEdge, Sum.elim]
      exact Sum.inr_injective.eq_iff.trans
        ((Fin.cast_injective hl).eq_iff.symm.trans Sum.inr_injective.eq_iff.symm)
  have heo : ∀ (E : PD) (d : E.Dart), E.edgeOf (E.edge d) = E.edgeOf d := fun E d =>
    (ReidemeisterII.edgeOf_eq_edgeOf_iff _ _).2 (Or.inr (E.edge_edge d).symm)
  have hpair : ∀ {w : D.Edge → ℤ} {w' : D'.Edge → ℤ}, W₀.IsEdgeWeight w → W.IsEdgeWeight w' →
      ∀ d, w' (D'.edgeOf (D.trianglePerm a b c d)) = w (D.edgeOf d) := by
    intro w w' hw hw' d
    rw [hperm]
    have hout : ∀ q, w' (D'.edgeOf (G.dartMap τ (G.outDart q))) = w (D.edgeOf (G.outDart q)) := by
      intro q
      rw [GaussCode.dartMap_outDart, hw.1 q]
      exact (hw'.1 (τ q)).trans (congrArg ω (hττ q))
    cases hd : G.dartOut d
    · have hd' : G.dartOut (G.edge d) = true := by rw [GaussCode.dartOut_edge, hd]; rfl
      have h1 := hout (GaussCode.dartPassage (G.edge d))
      rw [G.outDart_dartPassage _ hd'] at h1
      rw [← hedge] at h1
      exact (congrArg w' (heo D' _)).symm.trans
        (h1.trans (congrArg w (heo D d)))
    · rw [← G.outDart_dartPassage d hd]
      exact hout _
  have hV : ∀ {w : D.Edge → ℤ}, W₀.IsEdgeWeight w → ∀ u ∈ innerEdges D a b c, w u = 0 := by
    rintro w hw u ⟨d, hd, rfl⟩
    obtain ⟨q, hq, e | e⟩ := hstart d hd
    · rw [e]
      exact (hw.1 q).trans (hz q hq)
    · rw [e]
      exact ((congrArg w (heo D (G.outDart q))).trans (hw.1 q)).trans
        (hz q hq)
  have hW : ∀ {w : D.Edge → ℤ} {w' : D'.Edge → ℤ}, W₀.IsEdgeWeight w → W.IsEdgeWeight w' →
      ∀ u ∈ innerEdges D' (D.opp a) (D.opp b) (D.opp c), w' u = 0 := by
    rintro w w' hw hw' u ⟨d, hd, rfl⟩
    have hd' : IsInner a b c (D.trianglePerm a b c d) := (hF.isInner_iff h _).1 (by
      rw [trianglePerm_trianglePerm h]
      exact hd)
    refine Eq.trans ?_ ((hpair hw hw' (D.trianglePerm a b c d)).trans (hV hw _ ⟨_, hd', rfl⟩))
    rw [trianglePerm_trianglePerm h]
  have heq : ∀ {w : D.Edge → ℤ} {w' : D'.Edge → ℤ}, W₀.IsEdgeWeight w → W.IsEdgeWeight w' →
      (∀ l, w' (Sum.inr l) = w (Sum.inr l)) →
      ∀ y, w' (flipOuterEdge (D := D) (D' := D') (Equiv.refl _) hl y) = w (outerEdge D a b c y) := by
    intro w w' hw hw' hloop
    rintro (⟨d, -⟩ | i)
    · dsimp only [outerEdge, flipOuterEdge, Sum.elim, Equiv.refl_apply]
      exact hpair hw hw' d
    · exact hloop i
  intro hW' w' w hw' hw
  obtain ⟨w₁, hw₁, hloop⟩ := exists_isEdgeWeight_loops W (g := fun l => w (Sum.inr l)) hw.2
  exact (HomologyEquiv.refl hW' w' w₁ hw' hw₁).trans (planarEquiv_of_triangle h hF hl hov hfib
    (hV hw) (hW hw hw₁) (heq hw hw₁ hloop) (h₀ w hw) (hW' w₁ hw₁) _ _)

end WeightedCode

end Reidemeister
