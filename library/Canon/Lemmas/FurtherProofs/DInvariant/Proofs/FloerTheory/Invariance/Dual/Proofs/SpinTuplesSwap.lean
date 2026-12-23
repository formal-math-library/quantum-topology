import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Slide.Spin.Proofs.SpinTuples

/-!
# Thin slides of the first system keep the label of a class

On the surface of a stage at a side let the circles before a slide and a thin family bound discs
in the closed side alike, and let a third family cross both with no triple point.  Read with the
sides exchanged and the fields negated, a triangle through common points of the cores and the
thin family joins only tuples of one conjugate class, so of one class (Ozsváth and Szabó,
Holomorphic disks, §8.3, §9.1).

## Main results

* `FurtherProofs.DInvariant.FloerTheory.Slide.mem_spinTuples_thin_swap_iff`: for given parameters
  and common points.
* `FurtherProofs.DInvariant.FloerTheory.Slide.eventually_mem_spinTuples_thin_swap_iff`: for small
  parameters.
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

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M} [ConnectedSpace M.carrier]
  {K : Set A.diagram.Surface} {B : SlideFrame A.diagram.Surface A.diagram.d K} {ν η : ℝ}
  {a : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- **Triangles of thin slides of the first system keep the label of a class.** -/
theorem mem_spinTuples_thin_swap_iff (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) (P : IsThinParam B ν η)
    (hη4 : η ≤ 1 / 4) (hw : range A.diagram.w ⊆ K) (ha : IsDiagramFamily A.diagram a)
    (hcore : IsDiagramFamily A.diagram B.coreCurve)
    (hthin : IsDiagramFamily A.diagram (thinFamily B ν η))
    (hxb : CurveFamily.Crosses a B.coreCurve)
    (hxt : CurveFamily.Crosses a (thinFamily B ν η))
    (hno : ∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (thinFamily B ν η k) = ∅)
    (hbd : A.BoundsDiscs (closure A.side) B.coreCurve ↔
      A.BoundsDiscs (closure A.side) (thinFamily B ν η))
    {top : Fin A.diagram.d → A.diagram.Surface}
    (htop : ∀ l, top l ∈ range (B.coreCurve l) ∩ range (thinFamily B ν η l))
    {x y : SymmetricProductSpace A.diagram.Surface A.diagram.d}
    (hxm : x ∈ torus (range ∘ a) ∩ torus (range ∘ B.coreCurve))
    (hym : y ∈ torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η))
    (hT : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
      (torus (range ∘ thinFamily B ν η)) x (SymmetricProductSpace.mk top) y)) :
    x ∈ A.spinTuples s B.coreCurve a ↔ y ∈ A.spinTuples s (thinFamily B ν η) a := by
  refine mem_spinTuples_iff_of_forall hA hcore ha (crosses_swap hxb) hthin ha (crosses_swap hxt)
    ⟨hxm.2, hxm.1⟩ (fun hl hu => ⟨hbd.2 hl, hu⟩) fun t ht => ?_
  obtain ⟨hl, hu, _, p, hp, hcls⟩ := (mem_spinTuples_iff hcore ha (crosses_swap hxb)).1 ht
  obtain ⟨t', ht'⟩ := exists_mem_spinTuples hA hthin ha (crosses_swap hxt) (hbd.1 hl) hu
    ⟨hym.2, hym.1⟩
  obtain ⟨_, _, _, _, _, w', hw', -⟩ := (mem_spinTuples_iff hthin ha (crosses_swap hxt)).1 ht'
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
  have hconj := IsGeneratorSpinClass.conjugate (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
    (Equiv.refl _) (x' := A.map ∘ p) (α' := fun i => A.map ∘ a i)
    (β' := fun j => A.map ∘ B.coreCurve j) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hcls
  obtain ⟨q, hq, hcls'⟩ := SpinClass.exists_isGeneratorSpinClass_of_triangle (ι := A.map) hfr
    (eq_univ_of_subset (union_subset_union_right _ subset_closure) (compl_union_self A.side))
    A.placed.contMDiff A.placed.isEmbedding A.placed.injective_mfderiv
    ((A.isComplexHeegaardDiagram hA).complexStructure.range_eq.trans (inter_comm _ _)) hca hcb hct
    hxb hxt (fun i => (ha.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp)
    (fun i j => (finite_curves_inter hcb hct (crosses_core_thinFamily P)).subset
      (inter_subset_inter (subset_iUnion (fun i => range (B.coreCurve i)) i)
        (subset_iUnion (fun j => range (thinFamily B ν η j)) j)))
    hb range_bandCurve_shell_zero hgr (fun _ => rfl) hTc
    (fun h => disjoint_left.1 hTK h (hw (mem_range_self m))) hshell hΓ' hcarry htop
    (fun i j k q h1 h2 h3 => (eq_empty_iff_forall_notMem.1 (hno i j k)) q ⟨⟨h1, h2⟩, h3⟩)
    (fun i h => ha.w_notMem m (mem_iUnion.2 ⟨i, h⟩)) hT
    ⟨_, IsCompatibleField.neg (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
      (α' := fun i => A.map ∘ a i) (β' := fun j => A.map ∘ thinFamily B ν η j) (fun _ => rfl)
      (fun _ => rfl) hw'⟩ hp hconj
  have hback := IsGeneratorSpinClass.conjugate (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
    (Equiv.refl _) (x' := A.map ∘ q) (α' := fun i => A.map ∘ thinFamily B ν η i)
    (β' := fun j => A.map ∘ a j) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hcls'
  exact (mem_spinTuples_iff hthin ha (crosses_swap hxt)).2 ⟨hbd.1 hl, hu, ⟨hym.2, hym.1⟩, q, hq,
    (SmoothEulerStructure.conj_conj_of_boundaryless t) ▸ hback⟩

/-- **Triangles of thin slides of the first system keep the label** for small parameters, at the
rising zeros. -/
theorem eventually_mem_spinTuples_thin_swap_iff (hA : IsSide A.side) (hw : range A.diagram.w ⊆ K)
    (ha : IsDiagramFamily A.diagram a)
    (haA : Disjoint (B.chart '' segment ℝ (B.shape.oldRight : ℂ) B.shape.keptLeft) (circleSet a)) :
    ∀ᶠ ν in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (_ : IsDiagramFamily A.diagram B.coreCurve)
        (_ : IsDiagramFamily A.diagram (thinFamily B ν η)),
      CurveFamily.Crosses a B.coreCurve → CurveFamily.Crosses a (thinFamily B ν η) →
      (∀ i j k, range (a i) ∩ range (B.coreCurve j) ∩ range (thinFamily B ν η k) = ∅) →
      (A.BoundsDiscs (closure A.side) B.coreCurve ↔
        A.BoundsDiscs (closure A.side) (thinFamily B ν η)) →
      ∀ (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier)
        (x y : SymmetricProductSpace A.diagram.Surface A.diagram.d),
      x ∈ torus (range ∘ a) ∩ torus (range ∘ B.coreCurve) →
      y ∈ torus (range ∘ a) ∩ torus (range ∘ thinFamily B ν η) →
      Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ B.coreCurve))
        (torus (range ∘ thinFamily B ν η)) x (SymmetricProductSpace.mk (thinTop B ν η)) y) →
      (x ∈ A.spinTuples s B.coreCurve a ↔ y ∈ A.spinTuples s (thinFamily B ν η) a) := by
  filter_upwards [eventually_thinTop_mem
    (A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2) haA] with ν h
  filter_upwards [h, Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with η ⟨P, htop⟩ hη
  exact fun hcore hthin hxb hxt hno hbd s x y hxm hym hT =>
    mem_spinTuples_thin_swap_iff hA s P hη.2 hw ha hcore hthin hxb hxt hno hbd htop hxm hym hT

end FurtherProofs.DInvariant.FloerTheory.Slide

end
