/-
Bends of stages are followed by stabilisation edges.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.DiscCentre
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.BendBall
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.BendSum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.DiscDiagram
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.GeneralCentre
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty

/-!
# Stabilisation edges along bends

When long necks identify the moduli spaces, two vertices over stages which differ by a bend, both
strongly admissible, reach one another: on analytic data for which a disc in the ball of the bend is
holomorphic, the connected sum at a point of the disc in general position is a stabilisation edge.

## Main definitions

* `FurtherTheory.FloerNaturality.Placement.HasLongNecks X s`: long necks identify moduli spaces.

## Main results

* `FurtherTheory.FloerNaturality.Placement.isReachable_of_isBendStep`: the edges.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis FloerTheory.StageEdges
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- Long necks at a disc in the region of the basepoint identify the moduli spaces, when its centre
is off a countable set. -/
def HasLongNecks (X : BasedThreeManifold) (s : X.SpinClass) : Prop :=
  ∀ D : AnalyticDiagram X.orientation, 0 < D.genus → D.IsAdmissibleFor Flavour.minus s →
    ∀ J ∈ GenericPaths D, ∃ F : Set D.Surface, F.Countable ∧
      ∀ (z : OpenPartialHomeomorph D.Surface ℂ)
        (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface) (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
        (hdisj : Disjoint (z.symm '' closedBall 0 1)
          ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
        (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
          (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
        (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J),
        z.symm 0 ∉ F → z.symm 0 ∈ connectedComponentIn
          ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ D.basepoint →
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (D' : AnalyticDiagram X.orientation) (J' : D'.StructurePath),
          IsStretchedStabilisation (steepDatum hzm hz hdisj hnear hJ) ε D' J' →
          IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J' →
            IsLongNeck (steepDatum hzm hz hdisj hnear hJ) ε s J'

/-- A point of the stage in the region of the basepoint is one of the diagram. -/
theorem mem_component_basepoint {A : MOV.Stage X.toClosed} {D : AnalyticDiagram X.orientation}
    (hA : A.IsOver D) {q : A.diagram.Surface} {m : Fin A.diagram.k}
    (hq : q ∈ connectedComponentIn
      (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m))
    {x : D.Surface} (hx : D.inclusion x = A.map q) :
    x ∈ connectedComponentIn ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ
      D.basepoint := by
  have hgA := hA.isDiagramOverStage.genus_pos
  obtain ⟨e, ⟨-, hel, heu, -⟩, he⟩ := hA.isDiagramOverStage.exists_pointedDiffeomorphism
    (isSide_of_isOver hA) (by omega)
  have hinj := A.placed.isEmbedding.injective
  have hcirc : ∀ {n m : ℕ} (c : Fin n → Circle → D.Surface)
      (c' : Fin m → Circle → A.diagram.Surface),
      (range fun i => range (e ∘ c i)) = range (range ∘ c') →
      e '' (⋃ i, range (c i)) = ⋃ i, range (c' i) := fun c c' h => by
    rw [image_iUnion, ← sUnion_range, ← sUnion_range]
    exact congrArg sUnion ((congrArg range (funext fun i => (range_comp _ _).symm)).trans h)
  have himg : e '' ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ =
      (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ := by
    refine (image_compl_eq ⟨e.injective, e.surjective⟩).trans (congrArg compl ?_)
    rw [iUnion_union_distrib]
    exact (image_union _ _ _).trans (congrArg₂ _ (hcirc _ _ hel) (hcirc _ _ heu))
  have hbase : e D.basepoint = A.diagram.w m :=
    hinj ((he _).trans (hA.isDiagramOverStage.2.2.2.2.2 m).symm)
  have hxq : e x = q := hinj ((he x).trans hx)
  have hcomp := e.toHomeomorph.image_connectedComponentIn
    (s := ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ) (x := D.basepoint)
    ((AnalyticBridge.pointed D (by omega)).w_notMem 0)
  have hq' : e x ∈ e '' connectedComponentIn
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ D.basepoint := by
    refine hcomp.ge ?_
    rw [hxq]
    refine (congrArg₂ (fun C y => q ∈ connectedComponentIn C y) himg hbase).mpr hq
  exact (e.injective.mem_set_image).1 hq'

/-- **A bend of stages is a stabilisation** with a long neck: a ball in that of the bend meets the
old surface in the disc at which the sum is formed, and outside it the sides are the same. -/
theorem exists_stabilisation_of_isBendChart (hneck : HasLongNecks X s)
    {A B : MOV.Stage X.toClosed} {n n' : FloerVertex X f s} (hn : A.IsOver n.diagram)
    (hn' : B.IsOver n'.diagram) (hadm : n.diagram.IsAdmissibleFor .minus s)
    {ψ : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))} {q : A.diagram.Surface}
    {g : OpenPartialHomeomorph A.diagram.Surface B.diagram.Surface}
    (hψ : MOV.IsBendChart ∅ A.side B.side ψ) (hq : A.map q = ψ.symm 0)
    (hlow : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.lower i)))
    (hupp : ∀ i, Disjoint ψ.source (range (A.map ∘ A.diagram.upper i)))
    (hbase : Disjoint ψ.source (range (A.map ∘ A.diagram.w)))
    (hm : ∃ m, q ∈ connectedComponentIn
      (⋃ j, range (A.diagram.lower j) ∪ range (A.diagram.upper j))ᶜ (A.diagram.w m))
    (hg : A.diagram.IsStabilisationMap B.diagram q g)
    (hw : range B.diagram.w = g '' range A.diagram.w)
    (hoff : ∀ x, (A.map x ∈ ψ.source → 71 ≤ ‖ψ (A.map x)‖) → B.map (g x) = A.map x) :
    ∃ (m m' : FloerVertex X f s) (K : StabilisationDatum m.diagram m.path) (ε : ℝ)
      (J' : m'.diagram.StructurePath), A.IsOver m.diagram ∧ B.IsOver m'.diagram ∧
      m.diagram.IsAdmissibleFor .minus s ∧ K.IsGeneralPosition s ∧
      IsStretchedStabilisation K ε m'.diagram J' ∧ IsLongNeck K ε s J' ∧
      ∃ c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3)),
        c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier ∧ closedBall 0 1 ⊆ c.target ∧
        c.symm '' closedBall 0 1 ⊆ ψ.symm '' closedBall 0 128 ∧
        (∀ x, x ∈ K.chart.symm '' closedBall 0 1 ↔
          m.diagram.inclusion x ∈ c.symm '' closedBall 0 1) ∧
        ∀ x ∉ c.symm '' closedBall 0 1, x ∈ B.side ↔ x ∈ A.side := by
  obtain ⟨m, hm⟩ := hm
  obtain ⟨c, hc, hcs, hct, hcψ, hc0, hcU, hcin, hcV⟩ := exists_flatBall hψ
  have hside := isSide_of_isOver hn
  have hgn := hn.isDiagramOverStage.genus_pos
  have hR : (1 : ℝ) < 9 / 8 := by norm_num
  have hball : ball (0 : EuclideanSpace ℝ (Fin 3)) (9 / 8) ⊆ c.target :=
    ball_subset_closedBall.trans hct
  have hcsrc : ∀ x ∈ c.symm '' ball 0 (9 / 8), x ∈ ψ.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact hcs ▸ c.map_target (hball hv)
  have hfr : frontier A.side = closure A.side \ A.side := A.isOpen_side.frontier_eq
  have hout : ∀ x, n.diagram.inclusion x ∈ c.symm '' ball 0 (9 / 8) →
      x ∉ (⋃ i, range (n.diagram.lower i)) ∪ (⋃ i, range (n.diagram.upper i)) ∪
        {n.diagram.basepoint} := fun x hx hxC => by
    have hxψ := hcsrc _ hx
    rcases hxC with (hxC | hxC) | hxC
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxC
      obtain ⟨j, hj⟩ := hn.lower_eq.le (mem_range_self i)
      exact disjoint_left.1 (hlow j) hxψ (hj.ge (mem_range_self t))
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hxC
      obtain ⟨j, hj⟩ := hn.upper_eq.le (mem_range_self i)
      exact disjoint_left.1 (hupp j) hxψ (hj.ge (mem_range_self t))
    · refine disjoint_left.1 hbase hxψ ?_
      rw [range_comp, mem_singleton_iff.1 hxC]
      exact hn.basepoint_eq.ge rfl
  -- data with a holomorphic disc
  obtain ⟨D, z, hDA, hzm, hz, hmem, hdisj, hnear, hrig⟩ := exists_discDiagram n.diagram (by omega)
    hc hR hball (fun x hx => by
      rw [mem_range_inclusion_iff hn, ← hcU x hx, hfr]
      rfl) hout
  have hD := hDA A hn
  have hDadm : ∀ f, n.diagram.IsAdmissibleFor f s → D.IsAdmissibleFor f s := fun f h =>
    hD.isAdmissibleFor ((hn.isDiagramOverStage.isAdmissibleFor_iff hside).1 h)
  obtain ⟨J, hJ⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D
  obtain ⟨F, hF, hlong⟩ := hneck D hD.isDiagramOverStage.genus_pos (hDadm _ hadm) J hJ
  obtain ⟨a, ha, haF, hgen⟩ := exists_generalCentre (hDadm _ hadm) hJ hzm hz
    (hdisj.mono_right subset_union_left) hF
  obtain ⟨z', hzm', hz', hz0, hzc, hzb⟩ := exists_chart_centre hzm hz ha
  have hz00 : D.inclusion (z.symm 0) = A.map q := by
    obtain ⟨v, hv, he⟩ := (hmem 0 zero_le_one _).1 (mem_image_of_mem _ (mem_closedBall_self le_rfl))
    rw [closedBall_zero, mem_singleton_iff] at hv
    rw [← he, hv, hc0, hq]
  have hreg : z'.symm 0 ∈ connectedComponentIn
      ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ D.basepoint := by
    have hsub : z.symm '' closedBall 0 1 ⊆
        ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)))ᶜ :=
      fun x hx hxC => disjoint_left.1 hdisj hx (Or.inl hxC)
    rw [connectedComponentIn_eq (mem_component_basepoint hD hm hz00), hz0]
    exact IsPreconnected.subset_connectedComponentIn
      ((convex_closedBall (0 : ℂ) 1).isPreconnected.image _ (z.continuousOn_symm.mono hz))
      (mem_image_of_mem _ (mem_closedBall_self zero_le_one)) hsub
      (mem_image_of_mem _ (mem_closedBall_zero_iff.2 ha.le))
  rw [← hzc] at hdisj hnear
  have hmap : ∀ x, A.map x ∉ c.symm '' closedBall 0 1 → B.map (g x) = A.map x := fun x hx =>
    hoff x fun hxψ => by
      by_contra hlt
      exact hx (hcin _ (hcs ▸ hxψ) (A.placed.range_eq.le (mem_range_self x)) (not_le.1 hlt))
  have hsum := eventually_exists_over hzm' hz' hdisj hnear hJ.1 hrig hD hn' hg hw hc
    ((closedBall_subset_closedBall hR.le).trans hct) (by
      rw [hzb]
      exact ⟨_, mem_image_of_mem _ (mem_ball_self one_pos), hz00⟩)
    (fun x => by rw [hzc]; exact hmem 1 le_rfl x) hmap hcV
  obtain ⟨ε, ⟨D', J', hstr, hsym, hB⟩, hε⟩ := (hsum.and
    (hlong z' hzm' hz' hdisj hnear hJ.1 (hz0 ▸ haF) hreg)).exists
  have hneck' := hε D' J' hstr hsym
  obtain ⟨J₁, hJ₁⟩ := FloerTheory.GenericPaths.nonempty_genericPaths D'
  have hgen' : (steepDatum hzm' hz' hdisj hnear hJ.1).IsGeneralPosition s :=
    fun x y φ hφ u hu ζ hζ ⟨p, hp, k, hk⟩ => by
      have h := hgen x y φ hφ u hu ζ hζ ⟨p, hp, k, hk.trans hz0⟩
      rw [← hz0] at h
      exact h
  refine ⟨⟨D, J, (singleton_eq_singleton_iff.1
      (hD.basepoint_eq.symm.trans hn.basepoint_eq)).trans n.inclusion_basepoint,
      hDadm f n.isAdmissible, hJ⟩,
    ⟨D', J₁, (singleton_eq_singleton_iff.1
      (hB.basepoint_eq.symm.trans hn'.basepoint_eq)).trans n'.inclusion_basepoint,
      hB.isAdmissibleFor (hn'.stage_isAdmissibleFor (isSide_of_isOver hn')), hJ₁⟩,
    steepDatum hzm' hz' hdisj hnear hJ.1, ε, J', hD, hB, hDadm _ hadm, hgen', hstr, hneck', c, hc,
    (closedBall_subset_closedBall hR.le).trans hct,
    (image_mono (closedBall_subset_closedBall hR.le)).trans hcψ, fun x => ?_, hcV⟩
  rw [← hmem 1 le_rfl x, ← hzc]
  rfl

/-- **Bends are followed by edges.** -/
theorem isReachable_of_isBendStep (H : HasRecordEdges X f s) (hneck : HasLongNecks X s)
    {A B : MOV.Stage X.toClosed} {n n' : FloerVertex X f s} (hAB : A.IsBendStep B)
    (hn : A.IsOver n.diagram) (hn' : B.IsOver n'.diagram)
    (hadm : n.diagram.IsAdmissibleFor .minus s) : n.IsReachable n' ∧ n'.IsReachable n := by
  obtain ⟨ψ, q, g, hψ, hq, hlow, hupp, hbase, hm, -, hg, hw, hoff, -⟩ := hAB
  obtain ⟨m, m', K, ε, J', hA, hB, hs, hgen, hstr, hlong, -⟩ := exists_stabilisation_of_isBendChart
    hneck hn hn' hadm hψ hq hlow hupp hbase hm hg hw fun x hx => (hoff x hx).2
  exact ⟨(H.same A n m hn hA).trans ((FloerVertex.IsReachable.of_move (.stabilisation m m' K hs
      hgen ε J' hstr hlong)).trans (H.same B m' n' hB hn')),
    (H.same B n' m' hn' hB).trans ((FloerVertex.IsReachable.of_move (.destabilisation m m' K hs
      hgen ε J' hstr hlong)).trans (H.same A m n hA hn))⟩

end FurtherTheory.FloerNaturality.Placement

end
