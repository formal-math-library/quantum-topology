/-
The width of the hat homology along moves and free towers.
-/
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerHomology
import Canon.Lemmas.FloerAnalysis.INV.Proofs.TowerReduction
import Canon.Lemmas.FurtherProofs.TautFoliation.SeveralPoints.Width

/-!
# The width of free towers

Admissible moves keep the width of the hat homology, and a free stabilisation makes it one greater:
over a nice diagram it doubles the hat complex, with a shift by one.

## Main results

* `FurtherProofs.TautFoliation.holdsForGenericPath_hasWidth_of_joined`: moves.
* `FurtherProofs.TautFoliation.holdsForGenericPath_hasWidth_freePair`: one free stabilisation.
* `FurtherProofs.TautFoliation.holdsForGenericPath_hasWidth_of_isFreeTower`: towers.
-/

open Set Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.INV
open FloerAnalysis.BP (IsFreeDisc CountsAsNice)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

variable {D D' : PointedDiagram} {n : ℤ}

/-- **Admissible moves keep the width.** -/
theorem holdsForGenericPath_hasWidth_of_joined (I : BP.MoveInputs)
    (h : D.AreJoinedByAdmissibleMoves ∅ D' ∅) (A : AnalyticData D) (A' : AnalyticData D')
    (hn : A'.HoldsForGenericPath fun J =>
      HasWidth (D'.hatDifferential J) D'.HasDegreeDifference n) :
    A.HoldsForGenericPath fun J => HasWidth (D.hatDifferential J) D.HasDegreeDifference n := by
  obtain ⟨P, P', hP, hP', he⟩ := areEquivalentForAllData_of_joined I h A A'
  obtain ⟨J', hJ', hw⟩ := exists_and A'.toNearlySymmetricData hP' hn
  obtain ⟨G, hG, hd, hGP⟩ := hP
  exact ⟨G, hG, hd, fun J hJ => hw.of_equivalence (he _ _ (hGP J hJ) hJ').1.symm⟩

/-- **A free stabilisation** next to a basepoint of a nice diagram makes the width at most one
greater. -/
theorem holdsForGenericPath_hasWidth_freePair {E : PointedDiagram} (hd : 2 ≤ E.d)
    (hnice : Manifold3.IsNiceDiagram univ E.lower E.upper (range E.w)) {q : E.Surface} {ψ O}
    (h : IsFreeDisc E ∅ q ψ O) {m : Fin E.k}
    (hfree : Disjoint (ψ '' closedBall (0 : ℂ) 2) (Manifold3.circleSet E.lower))
    (hm : E.w m ∈ connectedComponentIn
      (univ \ (Manifold3.circleSet E.lower ∪ Manifold3.circleSet E.upper)) (ψ 0))
    (hC : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram univ D.lower D.upper (range D.w) →
        A.HoldsForGenericPath (CountsAsNice D))
    (B : AnalyticData E) (B' : AnalyticData h.stabilised)
    (hB : B.HoldsForGenericPath fun J => HasWidth (E.hatDifferential J) E.HasDegreeDifference n) :
    Manifold3.IsNiceDiagram univ h.stabilised.lower h.stabilised.upper (range h.stabilised.w) ∧
      B'.HoldsForGenericPath fun J =>
        HasWidth (h.stabilised.hatDifferential J) h.stabilised.HasDegreeDifference (n + 1) := by
  have hnice' := isNiceDiagram_freePair h.isFingerDisc hfree hm hnice
  have hj := mem_component_of_outside h.isFingerDisc hfree hm (x := ψ (-(9 / 5))) ?_ ?_
  rotate_left
  · exact ((convex_closedBall (0 : ℂ) 2).isPreconnected.image ψ
      (h.isDisc.contMDiffOn.continuousOn.mono h.subset)).subset_connectedComponentIn
        (mem_image_of_mem ψ (mem_closedBall_self zero_le_two))
        (disc_subset_off h.isFingerDisc hfree) (mem_image_of_mem ψ (by simp; norm_num))
  · rintro ⟨u, hu, he⟩
    obtain rfl := h.isDisc.injOn (h.subset (closedBall_subset_closedBall (by norm_num) hu))
      (h.subset (by simp; norm_num)) he
    norm_num at hu
  rw [← compl_eq_univ_sdiff] at hj
  obtain ⟨x₀, y₀, hmodel, hbigon⟩ := h.isFingerDisc.exists_isFingerModel hj
    (eulerMeasure_fingerTip h.isFingerDisc hfree)
  refine ⟨hnice', ?_⟩
  obtain ⟨J, hJ, hw⟩ := exists_and B.toNearlySymmetricData (hC E B hnice) hB
  obtain ⟨G, hG, hdense, hGP⟩ := hC h.stabilised B' hnice'
  refine ⟨G, hG, hdense, fun J' hJ' => ?_⟩
  have hfin : Finite ↥(range _ ∩ range _) :=
    (hmodel.range_inter ▸ Set.toFinite {x₀, y₀} : (range _ ∩ range _).Finite).to_subtype
  refine hw.copies (BP.PairData.generatorEquiv _) (fun u => BP.height x₀ (u : E.Surface))
    (fun u v => ?_) (fun t t' u => ?_) (fun t t' u v huv => ?_)
    fun t t' u v m hm => hmodel.degree_eq hd (BP.hasIndexFormula _) hm
  · unfold BP.height
    split_ifs <;> norm_num
  · exact (hmodel.hatDifferential_apply hd (BP.hasIndexFormula E) (BP.hasIndexFormula _) hnice
      hbigon hJ (hGP J' hJ') t t' u u).trans (if_pos rfl)
  · exact (hmodel.hatDifferential_apply hd (BP.hasIndexFormula E) (BP.hasIndexFormula _) hnice
      hbigon hJ (hGP J' hJ') t t' u v).trans (if_neg huv)

/-- **The width of a free tower** over a diagram joined to a nice one is at most that of the nice
one and the number of its steps. -/
theorem holdsForGenericPath_hasWidth_of_isFreeTower (I : BP.MoveInputs)
    (hC : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram univ D.lower D.upper (range D.w) →
        A.HoldsForGenericPath (CountsAsNice D))
    {G F : PointedDiagram} (hF : IsFreeTower D F) (hj : D.AreJoinedByAdmissibleMoves ∅ G ∅)
    (hnice : Manifold3.IsNiceDiagram univ G.lower G.upper (range G.w)) (B : AnalyticData G)
    (hB : B.HoldsForGenericPath fun J => HasWidth (G.hatDifferential J) G.HasDegreeDifference n)
    (A : AnalyticData F) : A.HoldsForGenericPath fun J =>
      HasWidth (F.hatDifferential J) F.HasDegreeDifference (n + (F.k - D.k)) := by
  suffices ∀ E, IsFreeTower D E → ∃ (G' : PointedDiagram) (B' : AnalyticData G'),
      E.AreJoinedByAdmissibleMoves ∅ G' ∅ ∧
      Manifold3.IsNiceDiagram univ G'.lower G'.upper (range G'.w) ∧ 2 ≤ G'.d ∧
      B'.HoldsForGenericPath fun J =>
        HasWidth (G'.hatDifferential J) G'.HasDegreeDifference (n + (E.k - D.k)) by
    obtain ⟨G', B', hj', -, -, hB'⟩ := this F hF
    exact holdsForGenericPath_hasWidth_of_joined I hj' A B' hB'
  intro E hE
  induction hE with
  | refl =>
    obtain ⟨G₁, hj₁, hn₁, hd₁⟩ := exists_joined_nice_stabilised (MOV.areJoined_symm hj).1 hnice
    obtain ⟨G₂, hj₂, hn₂, hd₂⟩ := exists_joined_nice_stabilised (MOV.areJoined_symm hj₁).1 hn₁
    obtain ⟨B₂⟩ := Diag.nonempty_analyticData G₂
    have hG := MOV.areJoined_trans hj₁ hj₂
    have := G.d_pos
    refine ⟨G₂, B₂, MOV.areJoined_trans hj hG, hn₂, by omega, ?_⟩
    rw [sub_self, add_zero]
    exact holdsForGenericPath_hasWidth_of_joined I (MOV.areJoined_symm hG) B₂ B hB
  | @tail E E' hE hstep ih =>
    obtain ⟨G', B', hj', hn', hd', hB'⟩ := ih
    obtain ⟨p, ψ, O, h, hdiff⟩ := hstep
    have hk' : E'.k = E.k + 1 := by
      obtain ⟨e, ⟨-, -, -, hw⟩, -⟩ := hdiff
      have h1 := congrArg Set.ncard hw
      rw [ncard_image_of_injective _ (show Injective e from e.injective),
        ncard_range_of_injective h.stabilised.w_injective,
        ncard_range_of_injective E'.w_injective, Nat.card_fin, Nat.card_fin] at h1
      exact h1.symm
    obtain ⟨m, hm⟩ := exists_freeJoined_of_areJoined hj' (notMem_marks_of_isFreeDisc h)
    have : LocallyConnectedSpace G'.Surface := ChartedSpace.locallyConnectedSpace ℂ G'.Surface
    set U : Set G'.Surface :=
      univ \ (Manifold3.circleSet G'.lower ∪ Manifold3.circleSet G'.upper)
    have hU : IsOpen U := isOpen_univ.sdiff ((isClosed_iUnion_of_finite fun i =>
      (G'.isClosed_circles i).1).union
        (isClosed_iUnion_of_finite fun i => (G'.isClosed_circles i).2))
    set C := connectedComponentIn U (G'.w m)
    have hmC : G'.w m ∈ C := mem_connectedComponentIn ⟨mem_univ _, G'.w_notMem m⟩
    obtain ⟨q, hqC, hq, hpq⟩ := hm C (hU.connectedComponentIn.mem_nhds hmC)
    obtain ⟨φ, U', g, hgC⟩ := exists_freeDisc hq (hU.connectedComponentIn.mem_nhds hqC)
    have hfree : Disjoint (φ '' closedBall (0 : ℂ) 2) (Manifold3.circleSet G'.lower) :=
      disjoint_left.2 fun x hx hxl =>
        (connectedComponentIn_subset _ _ (hgC hx)).2 (Or.inl hxl)
    have hmφ : G'.w m ∈ connectedComponentIn U (φ 0) := by
      rw [← connectedComponentIn_eq (hgC (mem_image_of_mem φ (mem_closedBall_self zero_le_two)))]
      exact hmC
    obtain ⟨B''⟩ := Diag.nonempty_analyticData g.stabilised
    obtain ⟨hn'', hhom⟩ := holdsForGenericPath_hasWidth_freePair hd' hn' g hfree hmφ hC B' B'' hB'
    have hst := isAdmissible_stabilised h hj'.1
    have hE' := isAdmissible_of_areDiffeomorphic hdiff hst
    refine ⟨g.stabilised, B'', MOV.areJoined_trans
      (MOV.areJoined_symm (MOV.areJoined_of_isMove hst hE' (Or.inl hdiff))) (hpq h g), hn'',
      show 2 ≤ G'.d + 1 by omega, ?_⟩
    rwa [hk', Nat.cast_add_one, add_sub_right_comm, ← add_assoc]

end FurtherProofs.TautFoliation

end
