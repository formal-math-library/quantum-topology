/-
The free discs of a capped piece of two nice diagrams are regular at the complex structure.
-/
import Canon.Lemmas.BorderedFloer.CurveArcs
import Canon.Lemmas.BorderedFloer.Gluing.Generators
import Canon.Lemmas.BorderedFloer.Gluing.Nice
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.FloerApplications.Based.CONT.DataRefinement
import Canon.Lemmas.FloerApplications.Based.IND.DiagramIndexFormula
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.NICE.Proofs.ModelOrbit
import Canon.Lemmas.FloerApplications.Based.PositivityEnergy.Proofs
import Canon.Lemmas.FloerApplications.Based.TR.DiscIndex
import Canon.Lemmas.FloerApplications.Based.TR.Proofs.GenericRegularity
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.Generators
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Cap.SplitPiece
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Ends.Proofs.SubfamilyPolygon
import Canon.Lemmas.FloerTheory.BorderedUniqueness.HasUnitCycle

/-!
# Capped pieces of nice diagrams

The curves of a capped piece are some of the curves of the glued diagram, which is nice when both
pieces are.  A generator of the left piece that misses the arc completes the generators of the
capped piece to generators of the glued diagram.  The domain of a disc that avoids the basepoint
is zero outside the right core, so at these common points it has measure zero, and for index one
it is an empty bigon or square.  Its discs at the complex structure are regular.

## Main results

* `FloerTheory.BorderedUniqueness.isFreeRegular_cappedBased`: the regularity.
* `FloerTheory.BorderedUniqueness.isGoodRight_complexStructurePath`: the right path.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Cells BorderedFloer
  BorderedFloer.Gluing FarFloer.Based FloerTheory.BorderedUniqueness.Cap

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The points of a tuple on a torus of disjoint curves are not repeated. -/
theorem nodup_points {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    {P : CurvePair S d} {z : SymmetricProductSpace S d} (hz : z ∈ torus (P.circles false)) :
    (SymmetricProductSpace.points z).Nodup := by
  obtain ⟨p, rfl, -, hinj⟩ := CurvePair.exists_lift_of_mem_torus false hz
  rw [SymmetricProductSpace.points_mk]
  exact Multiset.coe_nodup.2 (List.nodup_ofFn.2 hinj)

/-- The points of a tuple that runs over a finite set and over another tuple, disjointly. -/
theorem points_eq_add {S : Type*} [TopologicalSpace S] {a b : ℕ} {z : SymmetricProductSpace S a}
    {z' : SymmetricProductSpace S b} {t : Fin a → S} {t' : Fin b → S}
    (ht : SymmetricProductSpace.mk t = z) (ht' : SymmetricProductSpace.mk t' = z') {A : Set S}
    (hA : A.Finite) (h : range t' = A ∪ range t) (hd : Disjoint A (range t))
    (hnd : (SymmetricProductSpace.points z).Nodup)
    (hnd' : (SymmetricProductSpace.points z').Nodup) :
    SymmetricProductSpace.points z' = hA.toFinset.val + SymmetricProductSpace.points z := by
  subst ht ht'
  refine (Multiset.Nodup.ext hnd' (Multiset.nodup_add.2
    ⟨hA.toFinset.nodup, hnd, Multiset.disjoint_left.2 fun {p} hp hpz => ?_⟩)).2 fun p => ?_
  · exact disjoint_left.1 hd (hA.mem_toFinset.1 hp)
      (SymmetricProductSpace.mem_points_mk.1 hpz)
  · rw [Multiset.mem_add, Finset.mem_val, hA.mem_toFinset, SymmetricProductSpace.mem_points_mk,
      SymmetricProductSpace.mem_points_mk]
    exact Set.ext_iff.1 h p

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

/-- Outside the right core a function that is constant on the regions of the capped piece and
vanishes at its basepoint vanishes. -/
theorem eq_zero_of_notMem_interior_rightCore {i : Fin 2} {f : GluedSurface L H → ℤ}
    (hf : (FarFloer.Based.Cells.cellPair (cappedBased L H i)).IsRegionConstant f)
    (hw : f (gluedBasepoint L H) = 0) {q : GluedSurface L H}
    (hq : q ∈ (FarFloer.Based.Cells.cellPair (cappedBased L H i)).off)
    (hK : q ∉ interior (rightCore L H)) : f q = 0 := by
  obtain ⟨m, hm⟩ := mem_iUnion.1 (mem_baseRegion_cappedBased L H i hq hK)
  rw [hf (gluedBasepoint L H) ((cappedBased L H i).w_notMem m) q hm, hw]

/-- The interiors of the two cores are disjoint. -/
theorem disjoint_interior_cores (i : Fin 2) :
    Disjoint (interior (rightCore L H)) (interior (leftCore L H)) := by
  have h := isSplitPiece_cappedBased L H i
  exact (h.disjoint.mono_left (h.subset_source : rightCore L H ⊆ rightPart L H)).mono
    interior_subset interior_subset

/-- At a crossing in the interior of the left core such a function has point measure zero in any
larger pair. -/
theorem pointMeasureAt_eq_zero {i : Fin 2} {d : ℕ} {P : CurvePair (GluedSurface L H) d}
    {ι : Bool → Fin H.genus → Fin d}
    (hι : ∀ c k, (FarFloer.Based.Cells.cellPair (cappedBased L H i)).curve c k =
      P.curve c (ι c k))
    {f : GluedSurface L H → ℤ}
    (hf : (FarFloer.Based.Cells.cellPair (cappedBased L H i)).IsRegionConstant f)
    (hw : f (gluedBasepoint L H) = 0) {p : GluedSurface L H} (hp : p ∈ P.crossings)
    (hO : p ∈ interior (leftCore L H)) :
    pointMeasureAt (P.circles false) (P.circles true) f p = 0 := by
  have hP := Subfamily.isRegionConstant hι hf
  rw [show pointMeasureAt (P.circles false) (P.circles true) f p = _ from
    CurvePair.pointMeasureAt_eq hP ⟨p, hp⟩, Finset.sum_eq_zero fun j _ => ?_]
  · simp
  obtain ⟨v, hvO, hv⟩ := mem_closure_iff.1 (P.mem_closure_cornerRegion (⟨p, hp⟩, j))
    _ isOpen_interior hO
  rw [CurvePair.dartValue, ← hP _ (P.cornerPoint_mem_off _) v hv]
  exact eq_zero_of_notMem_interior_rightCore hf hw
    (Subfamily.off_subset hι (connectedComponentIn_subset _ _ hv))
    fun h => disjoint_left.1 (disjoint_interior_cores i) h hvO

/-- **The free discs of a capped piece are regular** at the complex structure, when both pieces
are nice and the left one has a generator that completes those of the capped piece. -/
theorem isFreeRegular_cappedBased (hL : IsNiceBordered L) (hH : IsNiceBordered H) (i : Fin 2)
    (hcap : ∀ y : H.Generator, i ∈ H.occupied y → ∃ ξ : L.Generator, L.occupied ξ = {i}ᶜ) :
    IsFreeRegular (cappedBased L H i)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)) := by
  classical
  have hd : 0 < L.genus + H.genus := by simp only [AnalyticBorderedDiagram.genus]; omega
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have : Nonempty (cappedBased L H i).Surface := ⟨gluedBasepoint L H⟩
  intro x y ψ μ hμ hfree hind u hu hne
  set D := gluedDiagram L H hd
  set P := Cells.cellPair D
  set Q := FarFloer.Based.Cells.cellPair (cappedBased L H i)
  obtain ⟨A⟩ := nonempty_analyticData (cappedBased L H i)
  obtain ⟨G, hG⟩ := exists_metric_forall_domain_nonneg_and_energy_le (cappedBased L H i)
  obtain ⟨f, hf, hpos, hconst⟩ := (hG A _ A.isPath_complexStructurePath x y ψ).1 u hu
  have hQf : Q.IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain hf
  have hw : f (gluedBasepoint L H) = 0 :=
    (hf.isWFree_iff fun m => (cappedBased L H i).w_notMem m).1 hfree ⟨0, Nat.one_pos⟩
  -- the curves of the piece among the glued ones
  obtain ⟨ι, hι⟩ : ∃ ι : Bool → Fin H.genus → Fin (L.genus + H.genus),
      ∀ c k, Q.curve c k = P.curve c (ι c k) := by
    refine ⟨fun c k => if c then pieceUpper L H (.inr k) else pieceLower L H i (.inr k),
      fun c k => ?_⟩
    cases c
    · exact (lower_pieceLower L H i k).symm
    · exact (upper_pieceUpper L H (.inr k)).symm
  -- the completed generators
  obtain ⟨eC, heC⟩ := exists_cappedGenerator_equiv L H i
  obtain ⟨ξ, hξ⟩ := hcap (eC x).1 (eC x).2
  obtain ⟨eG, heG⟩ := exists_generator_equiv L H hd
  have hocc : ∀ z : (cappedBased L H i).Generator,
      L.occupied ξ = (H.occupied (eC z).1)ᶜ := fun z => by
    obtain ⟨l, hl⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied (eC z).1)
    obtain rfl : i = l := Finset.mem_singleton.1 (hl ▸ (eC z).2)
    rw [hξ, hl]
  set join : (cappedBased L H i).Generator → D.Generator := fun z =>
    eG.symm ⟨(ξ, (eC z).1), hocc z⟩ with hjoin
  have hfin : (left L H '' ξ.1).Finite := by
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective (join x).1
    exact (finite_range t).subset ((heG _ t ht).symm ▸ by
      rw [hjoin, Equiv.apply_symm_apply]; exact subset_union_left)
  set r : Multiset (GluedSurface L H) := hfin.toFinset.val
  have hsum : ∀ z : (cappedBased L H i).Generator,
      SymmetricProductSpace.points (join z).1 = r + SymmetricProductSpace.points z.1 := by
    intro z
    obtain ⟨t, ht⟩ := SymmetricProductSpace.mk_surjective z.1
    obtain ⟨t', ht'⟩ := SymmetricProductSpace.mk_surjective (join z).1
    have h := heC z t ht
    have h' := heG _ t' ht'
    rw [hjoin, Equiv.apply_symm_apply] at h'
    simp only at h'
    rw [← h] at h'
    refine points_eq_add ht ht' hfin h' (disjoint_left.2 ?_)
      (nodup_points (P := Q) z.2.1) (nodup_points (P := P) (join z).2.1)
    rintro _ ⟨a, ha, rfl⟩ hpz
    obtain ⟨b, hb, he⟩ := h.subset hpz
    exact left_ne_right L H (crossings_notMem L (generator_subset L ξ ha)) (mem_piece' L H
      (notMem_disc H (crossings_notMem H (generator_subset H _ hb))
        (ball_subset_ball (by norm_num)))) he.symm
  -- the common points
  have hzero : ∀ p ∈ r, pointMeasureAt (P.circles false) (P.circles true) f p = 0 := by
    intro p hp
    have hp' : p ∈ P.crossings := by
      have hq : p ∈ SymmetricProductSpace.points (join x).1 := by
        rw [hsum x]; exact Multiset.mem_add.2 (.inl hp)
      exact CurvePair.mem_crossings_of_mem_points (P := P) (z := (join x).1) (join x).2 hq
    obtain ⟨a, ha, rfl⟩ := hfin.mem_toFinset.1 hp
    exact pointMeasureAt_eq_zero hι hQf hw hp' (left_mem_interior_leftCore L H
      (notMem_disc L (crossings_notMem L (generator_subset L ξ ha))
        (closedBall_subset_ball (by norm_num))))
  -- a bigon or a square
  have hn : P.IsNice (range D.w) := isNiceDiagram_gluedDiagram L H hd hL hH
  rcases Subfamily.eq_zero_or_polygon (P := P) (Q := Q) hι hf
      (fun c k => by
        cases c
        exacts [(gluedBased L H).contMDiff_lower k, (gluedBased L H).contMDiff_upper k])
      hn (range_w_subset_off D) (exists_w_mem_component D) x.2 y.2 (join x).2 (join y).2
      (hsum x) (hsum y) hzero (fun q hq => hpos q hq)
      (by rintro _ ⟨m, rfl⟩; exact hw) hind hμ with hf0 | ⟨-, hpoly⟩
  · obtain ⟨z, z', hzz⟩ := hne
    exact absurd ((hconst fun q hq => hf0 q hq) z |>.trans ((hconst fun q hq => hf0 q hq) z').symm)
      hzz
  · exact (FarFloer.Based.NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp'
      (FarFloer.Based.TR.hasDiscIndex_of_smooth hp hp' (FarFloer.Based.TR.hasSmoothDiscs A))
      hpoly).2 ψ hf u hu

/-- The complex structure is a right path of any data of two nice pieces. -/
theorem isGoodRight_complexStructurePath (hL : IsNiceBordered L) (hH : IsNiceBordered H)
    (hcap : ∀ i, ∀ y : H.Generator, i ∈ H.occupied y → ∃ ξ : L.Generator, L.occupied ξ = {i}ᶜ)
    (D : (i : Fin 2) → AnalyticData (cappedBased L H i)) :
    IsGoodRight L H D
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus)) :=
  ⟨fun _ _ _ _ _ => rfl, fun i => ⟨(D i).toNearlySymmetricData.isPath_complexStructurePath,
    isFreeRegular_cappedBased hL hH i (hcap i)⟩⟩

end FloerTheory.BorderedUniqueness

end
