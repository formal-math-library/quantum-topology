/-
The tori of a glued diagram as products of those of its two capped pieces.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.LeftBased
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Renumber
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators

/-!
# The tori of the two capped pieces

For an arc `i` the glued circles are those of the capped left piece and of the capped piece of
`i`.  So the tori of the glued diagram are on the pairs of a tuple in the left part and one in
the right part the products of the tori of the two pieces, up to tuples that the lower torus has
besides, and every generator is the pair of generators of the pieces of one arc.

## Main results

* `FloerTheory.BorderedUniqueness.Cap.exists_eq_appendTuple_of_mem_upper`: the upper torus.
* `FloerTheory.BorderedUniqueness.Cap.exists_eq_appendTuple`: the generators.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Manifold3
open BorderedFloer BorderedFloer.Gluing FarFloer.Based
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Cap

variable {W : PointedMatchedCircle 1} (L : AnalyticBorderedDiagram W.reverse)
  (H : AnalyticBorderedDiagram W) (i : Fin 2)

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- The lower circles of the two capped pieces are the glued ones. -/
theorem range_append_lower (k : Fin (L.genus + H.genus)) :
    range ((gluedBased L H).lower (((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans
      (pieceLower L H i)) k)) =
      range (Fin.append (leftLower L H i) (cappedBased L H i).lower k) := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Fin.append_left, Fin.append_right]
  · exact congrArg (fun c => range (lowerCircle L H c))
      (Equiv.apply_symm_apply (lowerIndex L H) _)
  · exact congrArg range (lower_pieceLower L H i a)

/-- The upper circles of the two capped pieces are the glued ones. -/
theorem range_append_upper (k : Fin (L.genus + H.genus)) :
    range ((gluedBased L H).upper (((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans
      (pieceUpper L H)) k)) =
      range (Fin.append (leftUpper L H) (cappedBased L H i).upper k) := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
    simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Fin.append_left, Fin.append_right] <;>
    exact congrArg range (upper_pieceUpper L H _)

/-- Both families, read by the two pieces, are families. -/
theorem isCurveFamily_append :
    IsCurveFamily (Fin.append (leftLower L H i) (cappedBased L H i).lower) ∧
      IsCurveFamily (Fin.append (leftUpper L H) (cappedBased L H i).upper) := by
  constructor
  · have he : Fin.append (leftLower L H i) (cappedBased L H i).lower =
        lowerCircle L H ∘ (lowerPlace L H i ∘ finSumFinEquiv.symm) := by
      funext k
      refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
        simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;> rfl
    rw [he]
    exact isCurveFamily_lowerCircle L H
      ((lowerPlace_bijective L H i).1.comp finSumFinEquiv.symm.injective)
  · have he : Fin.append (leftUpper L H) (cappedBased L H i).upper =
        upperCircle L H ∘ finSumFinEquiv.symm := by
      funext k
      refine Fin.addCases (fun a => ?_) (fun a => ?_) k <;>
        simp only [Fin.append_left, Fin.append_right, Function.comp_apply,
          finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd] <;> rfl
    rw [he]
    exact isCurveFamily_upperCircle L H finSumFinEquiv.symm.injective

/-- The glued tori, read by the two pieces. -/
theorem torus_gluedBased :
    torus (range ∘ (gluedBased L H).lower) =
        torus (range ∘ Fin.append (leftLower L H i) (cappedBased L H i).lower) ∧
      torus (range ∘ (gluedBased L H).upper) =
        torus (range ∘ Fin.append (leftUpper L H) (cappedBased L H i).upper) := by
  refine ⟨(torus_comp_perm _ ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans
      (pieceLower L H i))).symm.trans (congrArg torus (funext fun k => range_append_lower L H i k)),
    (torus_comp_perm _ ((finSumFinEquiv (m := L.genus) (n := H.genus)).symm.trans
      (pieceUpper L H))).symm.trans (congrArg torus (funext fun k => range_append_upper L H i k))⟩

/-- The lower torus on the pairs of the two parts. -/
theorem exists_isTorusBlock_lower :
    ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H))
      (rightPart L H) (range ∘ leftLower L H i) (range ∘ (cappedBased L H i).lower)
      (range ∘ Fin.append (leftLower L H i) (cappedBased L H i).lower) Z :=
  exists_isTorusBlock_append (isCurveFamily_append L H i).1 _ _

/-- The upper torus on the pairs of the two parts. -/
theorem exists_isTorusBlock_upper :
    ∃ Z, IsTorusBlock (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H))
      (rightPart L H) (range ∘ leftUpper L H) (range ∘ (cappedBased L H i).upper)
      (range ∘ Fin.append (leftUpper L H) (cappedBased L H i).upper) Z :=
  exists_isTorusBlock_append (isCurveFamily_append L H i).2 _ _

/-- The gluing of the block of the two parts is that of tuples. -/
theorem gluePair_parts
    (q : SymmetricProductSpace (GluedSurface L H) L.genus ×
      SymmetricProductSpace (GluedSurface L H) H.genus) :
    gluePair (OpenPartialHomeomorph.ofSet (leftPart L H) (isOpen_leftPart L H)) q =
      Stab.appendTuple q := by
  refine SymmetricProductSpace.ext ?_
  rw [points_gluePair, Stab.points_appendTuple, OpenPartialHomeomorph.ofSet_apply,
    Multiset.map_id]

/-- **The upper torus** consists of pairs in the two cores, for every arc. -/
theorem exists_eq_appendTuple_of_mem_upper
    {z : SymmetricProductSpace (GluedSurface L H) (L.genus + H.genus)}
    (hz : z ∈ torus (range ∘ (gluedBased L H).upper)) :
    ∃ p ∈ torus (range ∘ leftUpper L H), ∃ q ∈ torus (range ∘ (cappedBased L H i).upper),
      z = Stab.appendTuple (p, q) ∧ (∀ r ∈ points p, r ∈ leftCore L H) ∧
        ∀ r ∈ points q, r ∈ rightCore L H := by
  rw [(torus_gluedBased L H i).2] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨_, ⟨fun a => r (Fin.castAdd _ a), fun a => by simpa using hr (Fin.castAdd _ a), rfl⟩,
    _, ⟨fun a => r (Fin.natAdd _ a), fun a => by simpa using hr (Fin.natAdd _ a), rfl⟩,
    by rw [Stab.appendTuple_mk, Fin.append_castAdd_natAdd], fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact (upper_subset_cores L H i).2 k (by simpa using hr (Fin.castAdd _ k))
  · obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 ha
    exact (upper_subset_cores L H i).1 k (by simpa using hr (Fin.natAdd _ k))

/-- A tuple on a torus of disjoint circles has no repeated point. -/
theorem nodup_points_of_mem_torus {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {c : Fin d → Circle → S} (hc : IsCurveFamily c) {z : SymmetricProductSpace S d}
    (hz : z ∈ torus (range ∘ c)) : (points z).Nodup := by
  obtain ⟨r, hr, rfl⟩ := hz
  rw [SymmetricProductSpace.points_mk]
  refine Multiset.coe_nodup.2 (List.nodup_ofFn.2 fun a b h => ?_)
  by_contra hne
  exact disjoint_left.1 (hc.disjoint hne) (hr a) (h ▸ hr b)

/-- **Every generator is a pair of generators of the two capped pieces** of some arc. -/
theorem exists_eq_appendTuple (z : (gluedBased L H).Generator) :
    ∃ (i : Fin 2) (a : (leftBased L H i).Generator) (b : (cappedBased L H i).Generator),
      z.1 = Stab.appendTuple (a.1, b.1) ∧ (∀ r ∈ points a.1, r ∈ leftCore L H) ∧
        ∀ r ∈ points b.1, r ∈ rightCore L H := by
  obtain ⟨hCU, hKW⟩ := cores_subset_parts L H
  obtain ⟨eG, heG⟩ := exists_generator_equiv L H
    (by simp only [AnalyticBorderedDiagram.genus]; omega)
  obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z.1
  have hrange := heG z t ht
  set y := (eG z).1.2
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y)
  obtain ⟨eC, heC⟩ := exists_cappedGenerator_equiv L H i
  set b := eC.symm ⟨y, hi ▸ Finset.mem_singleton_self i⟩ with hb
  obtain ⟨p, hp, q, hq, hzpq, hpC, hqK⟩ := exists_eq_appendTuple_of_mem_upper L H i z.2.2
  -- the right part of the generator is the generator of the capped piece
  have hqb : q = b.1 := by
    obtain ⟨s, hs⟩ := SymmetricProductSpace.mk_surjective b.1
    have hsr := heC b s hs
    rw [hb, Equiv.apply_symm_apply] at hsr
    refine SymmetricProductSpace.ext ((Multiset.Nodup.ext
      (nodup_points_of_mem_torus (cappedBased L H i).isCurveFamily_upper hq)
      (nodup_points_of_mem_torus (cappedBased L H i).isCurveFamily_upper b.2.2)).2 fun r => ?_)
    rw [← hs, SymmetricProductSpace.mem_points_mk]
    have hmem : r ∈ range t ↔ r ∈ points p ∨ r ∈ points q :=
      (SymmetricProductSpace.mem_points_mk.symm.trans (iff_of_eq (congrArg (r ∈ ·)
        ((congrArg points (ht.trans hzpq)).trans (Stab.points_appendTuple (p, q)))))).trans
        Multiset.mem_add
    have hd := disjoint_leftPart_rightPart L H
    constructor
    · intro hr
      rcases hrange.le (hmem.2 (.inr hr)) with ⟨x, hx, rfl⟩ | h1
      · exact absurd (hKW (hqK _ hr)) (disjoint_left.1 hd (hCU (interior_subset
          (left_mem_interior_leftCore L H (notMem_disc L (crossings_notMem L
            (generator_subset L (eG z).1.1 hx)) (closedBall_subset_ball (by norm_num)))))))
      · exact hsr.ge h1
    · intro hr
      obtain ⟨x, hx, rfl⟩ := hsr.le hr
      refine (hmem.1 (hrange.ge (.inr ⟨x, hx, rfl⟩))).resolve_left fun h => ?_
      exact disjoint_left.1 hd (hCU (hpC _ h)) (hKW (interior_subset
        (right_mem_interior_rightCore L H (notMem_disc H (crossings_notMem H
          (generator_subset H y hx)) (closedBall_subset_ball (by norm_num))))))
  subst hqb
  obtain ⟨Z, hZ⟩ := exists_isTorusBlock_lower L H i
  have hlow : z.1 ∈ torus (range ∘ Fin.append (leftLower L H i) (cappedBased L H i).lower) :=
    (torus_gluedBased L H i).1 ▸ z.2.1
  have hpl := ((hZ.subset (p, b.1) (fun r hr => hCU (hpC r hr)) (fun r hr => hKW (hqK r hr))
    ((gluePair_parts L H (p, b.1)).trans hzpq.symm ▸ hlow)).resolve_right
      fun h => disjoint_left.1 hZ.disjoint h b.2.1).1
  exact ⟨i, ⟨p, hpl, hp⟩, b, hzpq, hpC, hqK⟩

end FloerTheory.BorderedUniqueness.Cap

end
