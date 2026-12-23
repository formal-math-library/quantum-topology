/-
The hat matrix of a capped left piece on the unit generators of its code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.LeftCode
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.SubfamilyCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Relabel
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.UnitCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Glue.Match.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Assembly.LeftLoops
import Canon.Lemmas.FloerTheory.BorderedUniqueness.ReadCode

/-!
# The counts of a capped left piece

At the complex structure the classes with discs of the capped left piece of a nice piece, with
index one and free of the basepoint, are those of the non-negative domains of index one of the
code in the glued diagram with the marks of the left core, one orbit each.  These are counted by
the polygons of the code of the piece without corners at the extra point, so on the unit
generators of a left piece of a structure by its chord-free part, in the opposite direction.

## Main results

* `FloerTheory.BorderedUniqueness.hatMatrix_leftBased_eq_polygonCount`: the count by polygons.
* `FloerTheory.BorderedUniqueness.hatMatrix_leftBased_eq_unitMatrix`: the chord-free matrix.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.Cells BorderedFloer
  BorderedFloer.Gluing BorderedFloer.CodeGluing BorderedFloer.LoopExchange FarFloer.Based
  FloerTheory.BorderedUniqueness.Cap FloerTheory.DiagonalPiece FloerTheory.BorderedUniqueness.Mirror
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

section Count

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W} (hd : 0 < L.genus + H.genus)
  {n : ℕ} {edge : Fin n × ZMod 4 → Fin n × ZMod 4}
  {circ : Fin n × Bool → Fin (gluedDiagram L H hd).d} {B : Finset (Fin n × ZMod 4)}
  {σ : Fin n × ZMod 4 ≃ (FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)).Dart}
  (hnum : IsDartNumbering (FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)) (leftMarks L H hd)
    edge circ B σ)

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

include hnum

open Classical in
/-- **The hat matrix of a capped left piece counts polygons** of a code in the glued diagram, at
the complex structure. -/
theorem hatMatrix_leftBased_eq_polygonCount (hL : IsNiceBordered L) (hgenus : 2 ≤ L.genus)
    {i : Fin 2} (z z' : (leftBased L H i).Generator)
    {x y : (gluedDiagram L H hd).Generator} {r : Multiset (GluedSurface L H)}
    (hxr : SymmetricProductSpace.points x.1 = r + SymmetricProductSpace.points z.1)
    (hyr : SymmetricProductSpace.points y.1 = r + SymmetricProductSpace.points z'.1)
    (hr : ∀ p ∈ r, p ∈ interior (rightCore L H)) :
    hatMatrix (leftBased L H i)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) z z' =
      (polygonCount edge B (crossingsOf σ x.1) (crossingsOf σ y.1) : ZMod 2) := by
  have : Nonempty (leftBased L H i).Surface := ⟨gluedBasepoint L H⟩
  obtain ⟨ιc, hιc⟩ := exists_leftCurves (L := L) (H := H) hd i
  refine Subfamily.hatDifferential_eq_polygonCount hιc
    (fun c k => by
      cases c
      exacts [(gluedBased L H).contMDiff_lower k, (gluedBased L H).contMDiff_upper k])
    (isNice_leftMarks hd hL) (union_subset (range_w_subset_off (gluedDiagram L H hd)) sdiff_subset)
    (fun c q hq => (exists_w_mem_component (gluedDiagram L H hd) c q hq).imp fun w h =>
      ⟨.inl h.1, h.2⟩)
    (fun _ => .inl ⟨(0 : Fin 1), rfl⟩)
    (fun f hf hw q hq => apply_eq_zero_of_mem_leftMarks hd hf (hw ⟨0, Nat.one_pos⟩) hq)
    hnum hgenus z z' x.2 y.2 hxr hyr
    (fun f hf hw p hp => pointMeasureAt_eq_zero_of_rightCore hd hf (hw ⟨0, Nat.one_pos⟩)
      (FloerAnalysis.Cells.CurvePair.mem_crossings_of_mem_points
        (P := FloerAnalysis.Cells.cellPair (gluedDiagram L H hd)) (z := x.1) x.2
        (by rw [hxr]; exact Multiset.mem_add.2 (.inl hp))) (hr p hp))
    isOpen_interior hr (fun q hq => .inr ⟨hq.2, fun hq' =>
      disjoint_left.1 (disjoint_interior_cores i) hq.1 hq'⟩) fun p hp hoff => ?_
  obtain ⟨hl, hu⟩ : p ∈ Manifold3.circleSet (lowerCircle L H) ∧
      p ∈ Manifold3.circleSet (upperCircle L H) :=
    ⟨circleSet_comp _ (lowerIndex L H) ▸ hp.1, circleSet_comp _ (upperIndex L H) ▸ hp.2⟩
  rcases exists_of_mem_crossings L H hl hu with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hv.2
    exact absurd (show left L H (L.beta j s) ∈
        (FarFloer.Based.Cells.cellPair (leftBased L H i)).union true from
          mem_iUnion.2 ⟨j, mem_range_self s⟩)
      ((FarFloer.Based.Cells.cellPair (leftBased L H i)).mem_off_iff.1 hoff true)
  · exact right_mem_interior_rightCore L H
      (notMem_disc H (crossings_notMem H hv) (closedBall_subset_ball (by norm_num)))

end Count

variable {m g : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {N : TypeD (BorderedGenerators p₀ low up)} {hi : ∀ x, N.idem x = generatorIdem low x.1}
  {L : AnalyticBorderedDiagram torusCircle.reverse}
  {eL : BorderedGenerators p₀ low up → L.Generator}

/-- **The chord-free matrix**: the hat matrix at `i` of the capped left piece, on the unit
generators, is the chord-free part of the structure, from the second to the first. -/
theorem hatMatrix_leftBased_eq_unitMatrix (h₀ : IsLoopCode p₀ edge low P)
    (hup : ∀ d, ¬IsAlphaEnd p₀ d → up (edge d).1 = up d.1)
    (hδ : N.δ = typeDMatrix p₀ edge low up P) (hL : IsLeftPiece L N hi edge P eL)
    (H : AnalyticBorderedDiagram torusCircle) (i : Fin 2)
    (hcap : ∃ y : H.Generator, i ∈ H.occupied y)
    (z z' : (leftBased L H i).Generator) (a a' : BorderedGenerators p₀ low up)
    (hz : ∀ t, SymmetricProductSpace.mk t = z.1 → range t = left L H '' (eL a).1)
    (hz' : ∀ t, SymmetricProductSpace.mk t = z'.1 → range t = left L H '' (eL a').1) :
    hatMatrix (leftBased L H i)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus)) z z' =
      unitMatrix N.idem N.δ a' a := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  obtain ⟨η, hη⟩ := hcap
  obtain ⟨α, β, pt, c, w, h, -, -, heL⟩ := hL.read
  have hgenus : 2 ≤ L.genus := by
    have := Fin.equiv_iff_eq.1 ⟨α⟩
    simp only [AnalyticBorderedDiagram.genus]
    omega
  let β' := β.trans (finCongr (add_comm 1 L.alphaCount))
  have h' := isBorderedCodeAt_renumber α β' (b' := fun j => L.beta (j.cast (add_comm _ _)))
    (fun _ => rfl) (fun j => (by simp [β'])) h
  have hc := isLoopCode_relabel α
    (DiagonalPiece.isLoopCode (isLoopCode_exchange h₀) (up_exchangeEdge hup))
  have : Nontrivial (Fin (m + 8)) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨n, edge', circ, B, σ, ι, hnum, hemb, hleft, hright⟩ :=
    exists_leftCode (H := H) (by decide) hL.isLoopPairAt h' hc hL.nice hd
  obtain ⟨join, r, hsum, hr⟩ := exists_leftJoin hd hη
  rw [hatMatrix_leftBased_eq_polygonCount hd hnum hL.nice hgenus z z' (hsum z) (hsum z') hr,
    ← labelCount_unitCapped h₀ hup hi hδ a a']
  have hspec : ∀ p ≠ oldPoint p₀,
      pt p ∉ L.endChart.symm '' ball 0 (1 / 2) ∧
        pt p ∉ L.endChart.symm '' closedBall 0 (1 / 3) := fun p hp =>
    have := (crossing_spec hL.isLoopPairAt (by decide) h' hp).2
    ⟨notMem_disc L this (ball_subset_ball (by norm_num)),
      notMem_disc L this (closedBall_subset_ball (by norm_num))⟩
  have hkey : ∀ (v : (leftBased L H i).Generator) (b : BorderedGenerators p₀ low up),
      (∀ t, SymmetricProductSpace.mk t = v.1 → range t = left L H '' (eL b).1) →
      (∀ p ≠ oldPoint p₀, ι p ∈ crossingsOf σ (join v).1 ↔ p ∈ (unitCapped hi b).1) ∧
        ∀ q, (∀ p ≠ oldPoint p₀, ι p ≠ q) →
          (q ∈ crossingsOf σ (join v).1 ↔ (σ (q, 0)).1.1 ∈ r) := by
    intro v b hb
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective v.1
    have hmem : ∀ q : GluedSurface L H,
        q ∈ SymmetricProductSpace.points v.1 ↔ q ∈ left L H '' (eL b).1 := fun q => by
      rw [← ht, SymmetricProductSpace.mem_points_mk, ← mem_range, hb t ht]
    have hcore : ∀ u ∈ (eL b).1, left L H u ∈ interior (leftCore L H) := fun u hu =>
      left_mem_interior_leftCore L H (notMem_disc L (crossings_notMem L (generator_subset L _ hu))
        (closedBall_subset_ball (by norm_num)))
    constructor
    · intro p hp
      rw [hnum.mem_crossingsOf (join v).1 (ι p, 0), FloerAnalysis.Cells.CurvePair.vertexSet,
        hleft p hp 0, hsum v]
      refine Multiset.mem_add.trans ((or_congr_right (hmem _)).trans ?_)
      refine ⟨?_, fun hpb => .inr ⟨pt p, heL b ▸ mem_image_of_mem pt hpb, rfl⟩⟩
      rintro (hp' | ⟨u, hu, hue⟩)
      · exact absurd (left_mem_interior_leftCore L H (hspec p hp).2) fun hh =>
          disjoint_left.1 (disjoint_interior_cores i) (hr _ hp') hh
      · obtain rfl : u = pt p := (left L H).injOn (mem_piece L H (notMem_disc L
          (crossings_notMem L (generator_subset L _ hu)) (ball_subset_ball (by norm_num))))
          (mem_piece L H (hspec p hp).1) hue
        rw [heL b] at hu
        obtain ⟨p', hp', he⟩ := hu
        exact h.1.1 he ▸ Finset.mem_coe.1 hp'
    · intro q hq
      rw [hnum.mem_crossingsOf (join v).1 (q, 0), FloerAnalysis.Cells.CurvePair.vertexSet, hsum v]
      refine Multiset.mem_add.trans ((or_congr_right (hmem _)).trans (or_iff_left ?_))
      rintro ⟨u, hu, hue⟩
      exact disjoint_left.1 (disjoint_interior_cores i) (hright q hq) (hue ▸ hcore u hu)
  exact hemb.polygonCount_eq_labelCount hc.edge_edge hnum.isDartCode.edge_edge
    hnum.faceNext_mem_iff (hkey z a hz).1 (hkey z' a' hz').1 fun q hq =>
      ((hkey z a hz).2 q hq).trans ((hkey z' a' hz').2 q hq).symm

end FloerTheory.BorderedUniqueness

end
