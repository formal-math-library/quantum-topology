import Canon.Lemmas.FloerApplications.Signs.Slide.Proofs.ThinGraphs
import Canon.Lemmas.FloerTheory.Invariance.Slide.Spin.Proofs.CarriesTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.TriangleGeneratorClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinClass.Proofs.StageTuples

/-!
# Thin slides keep the label of a class

On the surface of a stage at a side let the circles before a slide and a thin family bound discs
in the complement of the side alike, and let a third family cross both with no triple point.  A
triangle through common points of the cores and the thin family, one on each number, joins only
tuples of one class.  For small parameters the rising zeros are such points (Ozsváth and Szabó,
Holomorphic disks, §8.3, §9.1).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Slide.mem_spinTuples_thin_iff`: for given parameters and
  common points.
* `FurtherProofs.DInvariant.FloerTheory.Slide.eventually_mem_spinTuples_thin_iff`: for small
  parameters at the rising zeros.
-/

open scoped Manifold ContDiff Topology

open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 SymmetricProductSpace

open FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis FloerAnalysis.HS FloerAnalysis.Isotopy
  FloerAnalysis.MOV

open FloerAnalysis.MOV.Stage FurtherProofs.DInvariant.FloerAnalysis.MOV.Stage FarFloer.Signs Canon

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.Slide

open _root_.FloerTheory.Slide

open FurtherProofs.DInvariant

/-- The rising zeros are common points of the cores and the thin family. -/
theorem eventually_thinTop_mem {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] {d : ℕ} {K : Set S} {B : SlideFrame S d K}
    {a : Fin d → Circle → S} (ha : IsCurveFamily a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ), IsThinParam B ν η ∧
      ∀ l, thinTop B ν η l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l) := by
  filter_upwards [eventually_thinGraphs ha haA] with ν h
  filter_upwards [h.2 1 one_pos] with η ⟨P, hall⟩
  refine ⟨P, fun l => ⟨(range_posBand_zero B l).subset ⟨_, rfl⟩, ?_⟩⟩
  obtain ⟨-, ⟨hc, hcut, hsign, -⟩, hgraph, -⟩ := hall l
  set s := topPhase B l + Real.arccos (topCos B ν η l) with hs
  have hcos : Real.cos (s - topPhase B l) = topCos B ν η l := by
    rw [hs, add_sub_cancel_left, Real.cos_arccos hc.1.le hc.2.le]
  have h0 : posHeight B ν η l s = 0 :=
    le_antisymm (not_lt.1 fun hp => ((hsign s).1.1 hp).ne hcos)
      (not_lt.1 fun hn => ((hsign s).2.1 hn).ne' hcos)
  have := hgraph s fun e => hcos.le.trans (hcut e).le
  rwa [h0] at this

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M} [ConnectedSpace M.carrier]
  {K : Set A.diagram.Surface} {B : SlideFrame A.diagram.Surface A.diagram.d K} {ν η : ℝ}
  {a : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **Thin slide triangles keep the label of a class.** -/
theorem mem_spinTuples_thin_iff (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (P : IsThinParam B ν η)
    (hη4 : η ≤ 1 / 4) (hw : range A.diagram.w ⊆ K) (ha : IsDiagramFamily A.diagram a)
    (hcore : IsDiagramFamily A.diagram B.coreCurve)
    (hthin : IsDiagramFamily A.diagram (thinFamily B ν η))
    (hxb : CurveFamily.Crosses a B.coreCurve)
    (hxt : CurveFamily.Crosses a (thinFamily B ν η))
    (hno : ∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (thinFamily B ν η k) = ∅)
    (hbd : A.BoundsDiscs A.sideᶜ B.coreCurve ↔ A.BoundsDiscs A.sideᶜ (thinFamily B ν η))
    {top : Fin A.diagram.d → A.diagram.Surface}
    (htop : ∀ l, top l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l))
    {x y : SymmetricProductSpace A.diagram.Surface A.diagram.d}
    (hxm : x ∈ torus (range ∘ a) ∩ torus (range ∘ B.coreCurve))
    (hym : y ∈ torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η))
    (hT : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ thinFamily B ν η)) x (SymmetricProductSpace.mk top) y)) :
    x ∈ A.spinTuples s a B.coreCurve ↔ y ∈ A.spinTuples s a (thinFamily B ν η) := by
  refine mem_spinTuples_iff_of_forall hA ha hcore hxb ha hthin hxt hxm
    (fun hl hu => ⟨hl, hbd.2 hu⟩) fun t ht => ?_
  obtain ⟨hl, hu, _, p, hp, hcls⟩ := (mem_spinTuples_iff ha hcore hxb).1 ht
  obtain ⟨t', ht'⟩ := exists_mem_spinTuples hA ha hthin hxt hl (hbd.1 hu) hym
  obtain ⟨_, _, _, _, _, w', hw', -⟩ := (mem_spinTuples_iff ha hthin hxt).1 ht'
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have := preconnectedSpace_surface hA
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hca := A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2
  have hcb := A.diagram.isCurveFamily_of_isSmoothEmbedding hcore.1 hcore.2
  have hct := A.diagram.isCurveFamily_of_isSmoothEmbedding hthin.1 hthin.2
  obtain ⟨Γ', f', T, hgr, hTc, hTK, hshell, hΓ', hcarry⟩ :=
    exists_carriesTurns P hη4 A.placed.contMDiff htop
  have hb : SpinClass.GraphCoordinates B.shell (fun _ _ => 0) (bandCurve B.shell 0) :=
    ⟨B.isBandFamily_shell.isBand, B.isBandFamily_shell.isCurveFamily_bandCurve (by simp),
      fun _ => differentiable_const _, fun _ _ => rfl, fun _ _ => by norm_num, fun i t => by
        rw [B.isBandFamily_shell.bandCurve_exp (by simp)]; simp [wave]⟩
  obtain ⟨q, hq, hcls'⟩ := SpinClass.exists_isGeneratorSpinClass_of_triangle (ι := A.map) hfr
    (eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self A.side))
    A.placed.contMDiff A.placed.isEmbedding A.placed.injective_mfderiv
    (A.isComplexHeegaardDiagram hA).complexStructure.range_eq hca hcb hct hxb hxt
    (fun i => (ha.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp)
    (fun i j => (finite_curves_inter hcb hct (crosses_core_thinFamily P)).subset
      (inter_subset_inter (subset_iUnion (fun i => range (B.coreCurve i)) i)
        (subset_iUnion (fun j => range (thinFamily B ν η j)) j)))
    hb range_bandCurve_shell_zero hgr (fun _ => rfl) hTc
    (fun h => disjoint_left.1 hTK h (hw (mem_range_self m))) hshell hΓ' hcarry htop
    (fun i j k q h1 h2 h3 => (eq_empty_iff_forall_notMem.1 (hno i j k)) q ⟨⟨h1, h2⟩, h3⟩)
    (fun i h => ha.w_notMem m (mem_iUnion.2 ⟨i, h⟩)) hT ⟨w', hw'⟩ hp hcls
  exact (mem_spinTuples_iff ha hthin hxt).2 ⟨hl, hbd.1 hu, hym, q, hq, hcls'⟩

/-- **Thin slide triangles keep the label** for small parameters, at the rising zeros. -/
theorem eventually_mem_spinTuples_thin_iff (hA : IsSide A.side) (hw : range A.diagram.w ⊆ K)
    (ha : IsDiagramFamily A.diagram a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (_ : IsDiagramFamily A.diagram B.coreCurve)
        (_ : IsDiagramFamily A.diagram (thinFamily B ν η)),
      CurveFamily.Crosses a B.coreCurve → CurveFamily.Crosses a (thinFamily B ν η) →
      (∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (thinFamily B ν η k) = ∅) →
      (A.BoundsDiscs A.sideᶜ B.coreCurve ↔ A.BoundsDiscs A.sideᶜ (thinFamily B ν η)) →
      ∀ (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
        (x y : SymmetricProductSpace A.diagram.Surface A.diagram.d),
      x ∈ torus (range ∘ a) ∩ torus (range ∘ B.coreCurve) →
      y ∈ torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η) →
      Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
        (torus (range ∘ thinFamily B ν η)) x (SymmetricProductSpace.mk (thinTop B ν η)) y) →
      (x ∈ A.spinTuples s a B.coreCurve ↔ y ∈ A.spinTuples s a (thinFamily B ν η)) := by
  filter_upwards [eventually_thinTop_mem
    (A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2) haA] with ν h
  filter_upwards [h, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η ⟨P, htop⟩ hη
  exact fun hcore hthin hxb hxt hno hbd s x y hxm hym hT =>
    mem_spinTuples_thin_iff hA s P hη.2 hw ha hcore hthin hxb hxt hno hbd htop hxm hym hT

end FurtherProofs.DInvariant.FloerTheory.Slide

end
