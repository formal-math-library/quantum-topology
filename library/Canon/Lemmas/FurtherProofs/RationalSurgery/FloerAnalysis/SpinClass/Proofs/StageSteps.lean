/-
The tuples of a class on the surface of a stage are a label that short steps keep.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.SpinIsotopy
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.StageTuples
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.TriangleClassOfJumps

/-!
# The step label of a class

On the surface of a stage at a side a short step of either system in bands keeps the bounding, as
it is an isotopy, and its triangles through the top crossings keep the class, read with the sides
exchanged when the first system moves.  So the tuples of a class are a label for isotopies
(Ozsváth and Szabó, Holomorphic disks, §8.3, Theorem 7.3).

## Main results

* `FloerAnalysis.MOV.Stage.isStepLabel_spinTuples`: the tuples of a class are a step label.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.IsGeneratorSpinClass
  SymmetricProductSpace FloerAnalysis.Isotopy Canon

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M} {H : Set M.carrier}

/-- The cores and the waves of common bands bound together. -/
private theorem BoundsDiscs.iff_of_step {c c' : Fin A.diagram.d → Circle → A.diagram.Surface}
    (hH : ∀ q, A.map q ∈ H) (hc : IsDiagramFamily A.diagram c) (hc' : IsDiagramFamily A.diagram c')
    {G : Fin A.diagram.d → ℝ × ℝ → A.diagram.Surface}
    (hG : IsBandFamily (range A.diagram.w) G) (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t)) :
    A.BoundsDiscs H c ↔ A.BoundsDiscs H c' := by
  have hv₁ : |((1 / 4, 0) : ℝ × ℝ).1| + |((1 / 4, 0) : ℝ × ℝ).2| < 1 := by norm_num
  have hv₀ : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have e₀ : range (range ∘ c) = range (range ∘ bandCurve G 0) :=
    congrArg range (funext fun i => (h0 i).trans (hG.range_bandCurve_zero i).symm)
  have e₁ : range (range ∘ c') = range (range ∘ bandCurve G (1 / 4, 0)) :=
    congrArg range (funext fun i => by
      simp only [comp_apply]
      rw [hG.range_bandCurve, h1]
      simp [wave])
  have h := HS.isSmoothCircleIsotopy_of_range_eq_left
    (hG.isSmoothCircleIsotopy_bandCurve hv₀ hv₁) e₀ (hG.isCurveFamily_bandCurve hv₀).disjoint
    hc.disjoint
  have h' := isSmoothCircleIsotopy_symm (HS.isSmoothCircleIsotopy_of_range_eq_left
    (isSmoothCircleIsotopy_symm h) e₁ (hG.isCurveFamily_bandCurve hv₁).disjoint hc'.disjoint)
  exact ⟨fun d => d.of_isotopy hH hc hc' h',
    fun d => d.of_isotopy hH hc' hc (isSmoothCircleIsotopy_symm h')⟩

variable [ConnectedSpace M.carrier] {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier}
  {a c c' : Fin A.diagram.d → Circle → A.diagram.Surface}

/-- Short steps of the second system keep the label. -/
theorem respectsSteps_spinTuples (hA : IsSide A.side) (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hc' : IsDiagramFamily A.diagram c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a c') :
    FlavourLevels.RespectsSteps A.diagram a c c' (A.spinTuples s a c) (A.spinTuples s a c') := by
  intro G hG h0 h1 hoff x y hxm hym hT
  have hch := BoundsDiscs.iff_of_step A.map_mem_sides.2 hc hc' hG h0 h1
  refine mem_spinTuples_iff_of_forall hA ha hc hx ha hc' hx' hxm
    (fun hl hu => ⟨hl, hch.2 hu⟩) fun t ht => ?_
  obtain ⟨hl, hu, _, p, hp, hcls⟩ := (mem_spinTuples_iff ha hc hx).1 ht
  obtain ⟨t', ht'⟩ := exists_mem_spinTuples hA ha hc' hx' hl (hch.1 hu) hym
  obtain ⟨_, _, _, _, _, w', hw', -⟩ := (mem_spinTuples_iff ha hc' hx').1 ht'
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have := preconnectedSpace_surface hA
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  obtain ⟨q, hq, hcls'⟩ := SpinClass.exists_isGeneratorSpinClass_of_step (ι := A.map) hfr
    (eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self A.side))
    A.placed.contMDiff A.placed.isEmbedding A.placed.injective_mfderiv
    (A.isComplexHeegaardDiagram hA).complexStructure.range_eq
    (A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hc'.1 hc'.2) hx hx'
    (fun i => (ha.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp) hG
    (mem_range_self m) h0 h1
    (fun i t hsin k hk => hoff i t hsin (mem_iUnion.2 ⟨k, hk⟩))
    (fun i h => ha.w_notMem m (mem_iUnion.2 ⟨i, h⟩)) hT ⟨w', hw'⟩ hp hcls
  exact (mem_spinTuples_iff ha hc' hx').2 ⟨hl, hch.1 hu, hym, q, hq, hcls'⟩

/-- Short steps of the first system keep the label. -/
theorem respectsSteps_spinTuples_swap (hA : IsSide A.side) (ha : IsDiagramFamily A.diagram a)
    (hc : IsDiagramFamily A.diagram c) (hc' : IsDiagramFamily A.diagram c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a c') :
    FlavourLevels.RespectsSteps A.diagram a c c' (A.spinTuples s c a) (A.spinTuples s c' a) := by
  intro G hG h0 h1 hoff x y hxm hym hT
  have hch := BoundsDiscs.iff_of_step A.map_mem_sides.1 hc hc' hG h0 h1
  refine mem_spinTuples_iff_of_forall hA hc ha (crosses_swap hx) hc' ha (crosses_swap hx')
    ⟨hxm.2, hxm.1⟩ (fun hl hu => ⟨hch.2 hl, hu⟩) fun t ht => ?_
  obtain ⟨hl, hu, _, p, hp, hcls⟩ := (mem_spinTuples_iff hc ha (crosses_swap hx)).1 ht
  obtain ⟨t', ht'⟩ :=
    exists_mem_spinTuples hA hc' ha (crosses_swap hx') (hch.1 hl) hu ⟨hym.2, hym.1⟩
  obtain ⟨_, _, _, p', _, w', hw', -⟩ := (mem_spinTuples_iff hc' ha (crosses_swap hx')).1 ht'
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have := preconnectedSpace_surface hA
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hconj := IsGeneratorSpinClass.conjugate (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
    (Equiv.refl _) (x' := A.map ∘ p) (α' := fun i => A.map ∘ a i) (β' := fun j => A.map ∘ c j)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hcls
  obtain ⟨q, hq, hcls'⟩ := SpinClass.exists_isGeneratorSpinClass_of_step (ι := A.map) hfr
    (eq_univ_of_subset (union_subset_union_right _ subset_closure) (compl_union_self A.side))
    A.placed.contMDiff A.placed.isEmbedding A.placed.injective_mfderiv
    ((A.isComplexHeegaardDiagram hA).complexStructure.range_eq.trans (inter_comm _ _))
    (A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hc.1 hc.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hc'.1 hc'.2) hx hx'
    (fun i => (ha.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp) hG
    (mem_range_self m) h0 h1
    (fun i t hsin k hk => hoff i t hsin (mem_iUnion.2 ⟨k, hk⟩))
    (fun i h => ha.w_notMem m (mem_iUnion.2 ⟨i, h⟩)) hT
    ⟨_, IsCompatibleField.neg (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
      (α' := fun i => A.map ∘ a i) (β' := fun j => A.map ∘ c' j) (fun _ => rfl) (fun _ => rfl)
      hw'⟩ hp hconj
  refine (mem_spinTuples_iff hc' ha (crosses_swap hx')).2
    ⟨hch.1 hl, hu, ⟨hym.2, hym.1⟩, q, hq, ?_⟩
  have hback := IsGeneratorSpinClass.conjugate (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
    (Equiv.refl _) (x' := A.map ∘ q) (α' := fun i => A.map ∘ c' i) (β' := fun j => A.map ∘ a j)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hcls'
  exact (SmoothEulerStructure.conj_conj_of_boundaryless t) ▸ hback

/-- **The tuples of a class are a step label.** -/
theorem isStepLabel_spinTuples (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    FlavourLevels.IsStepLabel A.diagram (A.spinTuples s) where
  closed ha hc hx := isClassClosed_spinTuples hA s ha hc hx
  of_range_eq ea ec := spinTuples_of_range_eq ea ec
  upper := respectsSteps_spinTuples hA
  lower := respectsSteps_spinTuples_swap hA

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage
