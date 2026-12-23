/-
The triangles of slides keep the class of a tuple on the surface of a stage.
-/
import Canon.Lemmas.HeegaardFloer.Conjugation.SpinClass
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusHandleslide
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.Proofs.StageTuples
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.SlideTriangleClass

/-!
# Slides keep the label of a class

On the surface of a stage at a side the tuples of a class are kept by the triangles through the
top corners of slide models, whichever side slides: the bounding passes along the slide and the
isotopies, and the class along the triangle.  For a slide on the first side one reads the
conjugate class on the two sides exchanged (Ozsváth and Szabó, Holomorphic disks, §9.1).

## Main results

* `FloerAnalysis.MOV.Stage.respectsSlides_spinTuples`: slides of the second system.
* `FloerAnalysis.MOV.Stage.respectsSlides_spinTuples_swap`: slides of the first system.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.IsGeneratorSpinClass
  SymmetricProductSpace FloerAnalysis.Isotopy Canon

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}
  {s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier} {H : Set M.carrier}

/-- The bounding passes along a slide between two isotopies. -/
private theorem BoundsDiscs.of_slide_chain {b b' c c' : Fin A.diagram.d → Circle →
    A.diagram.Surface}
    (hH : ∀ q, A.map q ∈ H) (hb : IsDiagramFamily A.diagram b) (hb' : IsDiagramFamily A.diagram b')
    (hc : IsDiagramFamily A.diagram c) (hc' : IsDiagramFamily A.diagram c')
    {Q : Set A.diagram.Surface} (h₁ : IsSmoothCircleIsotopy Q c b)
    (h : IsSmoothHandleslide Q c c') (h₂ : IsSmoothCircleIsotopy Q c' b') :
    A.BoundsDiscs H b ↔ A.BoundsDiscs H b' :=
  ⟨fun d => ((d.of_isotopy hH hb hc (isSmoothCircleIsotopy_symm h₁)).of_handleslide hH hc hc'
      h).of_isotopy hH hc' hb' h₂,
    fun d => ((d.of_isotopy hH hb' hc' (isSmoothCircleIsotopy_symm h₂)).of_handleslide hH hc' hc
      (isSmoothHandleslide_symm h)).of_isotopy hH hc hb h₁⟩

variable [ConnectedSpace M.carrier]

/-- **Slides of the second system keep the label.** -/
theorem respectsSlides_spinTuples (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    FlavourLevels.RespectsSlides A.diagram (A.spinTuples s) := by
  intro a₀ c₀ ha₀ hc₀ hx₀ K B η a top hK hF hxF htop hno ⟨c, c', hc, hc', h₁, h, h₂⟩ x y hxm hym hT
  have ha : IsDiagramFamily A.diagram a := hF 0
  have hb : IsDiagramFamily A.diagram B.coreCurve := hF 1
  have hb' : IsDiagramFamily A.diagram B.slidFamily := hF 2
  have hxb : CurveFamily.Crosses a B.coreCurve := hxF 0 1 (by decide)
  have hxb' : CurveFamily.Crosses a B.slidFamily := hxF 0 2 (by decide)
  have hbb' : CurveFamily.Crosses B.coreCurve B.slidFamily := hxF 1 2 (by decide)
  have hch := BoundsDiscs.of_slide_chain A.map_mem_sides.2 hb hb' hc hc' h₁ h h₂
  refine mem_spinTuples_iff_of_forall hA ha hb hxb ha hb' hxb' hxm
    (fun hl hu => ⟨hl, hch.2 hu⟩) fun t ht => ?_
  obtain ⟨hl, hu, _, p, hp, hcls⟩ := (mem_spinTuples_iff ha hb hxb).1 ht
  obtain ⟨t', ht'⟩ := exists_mem_spinTuples hA ha hb' hxb' hl (hch.1 hu) hym
  obtain ⟨_, _, _, _, _, w', hw', -⟩ := (mem_spinTuples_iff ha hb' hxb').1 ht'
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have := preconnectedSpace_surface hA
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  obtain ⟨q, hq, hcls'⟩ := B.exists_isGeneratorSpinClass_of_triangle (ι := A.map) hfr
    (eq_univ_of_subset (union_subset_union_left _ subset_closure) (union_compl_self A.side))
    A.placed.contMDiff A.placed.isEmbedding A.placed.injective_mfderiv
    (A.isComplexHeegaardDiagram hA).complexStructure.range_eq
    (A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hb'.1 hb'.2) hxb hxb'
    (fun i => (ha.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp) hbb' hno
    (hK (mem_range_self m)) (fun i h => ha.w_notMem m (mem_iUnion.2 ⟨i, h⟩)) htop hT ⟨w', hw'⟩ hp
    hcls
  exact (mem_spinTuples_iff ha hb' hxb').2 ⟨hl, hch.1 hu, hym, q, hq, hcls'⟩

/-- **Slides of the first system keep the label.** -/
theorem respectsSlides_spinTuples_swap (hA : IsSide A.side)
    (s : _root_.Manifold.VectorFieldClass (𝓡 3) M.carrier) :
    FlavourLevels.RespectsSlides A.diagram fun a c => A.spinTuples s c a := by
  intro a₀ c₀ ha₀ hc₀ hx₀ K B η a top hK hF hxF htop hno ⟨c, c', hc, hc', h₁, h, h₂⟩ x y hxm hym hT
  have ha : IsDiagramFamily A.diagram a := hF 0
  have hb : IsDiagramFamily A.diagram B.coreCurve := hF 1
  have hb' : IsDiagramFamily A.diagram B.slidFamily := hF 2
  have hxb : CurveFamily.Crosses a B.coreCurve := hxF 0 1 (by decide)
  have hxb' : CurveFamily.Crosses a B.slidFamily := hxF 0 2 (by decide)
  have hbb' : CurveFamily.Crosses B.coreCurve B.slidFamily := hxF 1 2 (by decide)
  have hch := BoundsDiscs.of_slide_chain A.map_mem_sides.1 hb hb' hc hc' h₁ h h₂
  refine mem_spinTuples_iff_of_forall hA hb ha (crosses_swap hxb) hb' ha
    (crosses_swap hxb') ⟨hxm.2, hxm.1⟩
    (fun hl hu => ⟨hch.2 hl, hu⟩) fun t ht => ?_
  obtain ⟨hl, hu, _, p, hp, hcls⟩ :=
    (mem_spinTuples_iff hb ha (crosses_swap hxb)).1 ht
  obtain ⟨t', ht'⟩ := exists_mem_spinTuples hA hb' ha (crosses_swap hxb')
    (hch.1 hl) hu ⟨hym.2, hym.1⟩
  obtain ⟨_, _, _, p', _, hcls₂⟩ :=
    (mem_spinTuples_iff hb' ha (crosses_swap hxb')).1 ht'
  obtain ⟨fr, hfr⟩ := SpinClass.exists_isLocalFrameOn
    (_root_.Manifold.Orientation.ofOther M.orientation)
  have := preconnectedSpace_surface hA
  set m : Fin A.diagram.k := Fin.cast A.k_eq_one.symm 0
  have hconj := IsGeneratorSpinClass.conjugate (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
    (Equiv.refl _) (x' := A.map ∘ p)
    (α' := fun i => A.map ∘ a i) (β' := fun j => A.map ∘ B.coreCurve j) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hcls
  obtain ⟨w', hw', -⟩ := hcls₂
  obtain ⟨q, hq, hcls'⟩ := B.exists_isGeneratorSpinClass_of_triangle (ι := A.map) hfr
    (eq_univ_of_subset (union_subset_union_right _ subset_closure) (compl_union_self A.side))
    A.placed.contMDiff A.placed.isEmbedding A.placed.injective_mfderiv
    ((A.isComplexHeegaardDiagram hA).complexStructure.range_eq.trans (inter_comm _ _))
    (A.diagram.isCurveFamily_of_isSmoothEmbedding ha.1 ha.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hb.1 hb.2)
    (A.diagram.isCurveFamily_of_isSmoothEmbedding hb'.1 hb'.2) hxb hxb'
    (fun i => (ha.isSmoothEmbedding i).contMDiff.comp contMDiff_circleExp) hbb' hno
    (hK (mem_range_self m)) (fun i h => ha.w_notMem m (mem_iUnion.2 ⟨i, h⟩)) htop hT
    ⟨_, IsCompatibleField.neg (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
      (α' := fun i => A.map ∘ a i) (β' := fun j => A.map ∘ B.slidFamily j) (fun _ => rfl)
      (fun _ => rfl) hw'⟩ hp hconj
  refine (mem_spinTuples_iff hb' ha (crosses_swap hxb')).2
    ⟨hch.1 hl, hu, ⟨hym.2, hym.1⟩, q, hq, ?_⟩
  have hback := IsGeneratorSpinClass.conjugate (Equiv.refl (Fin A.diagram.d)) (Equiv.refl _)
    (Equiv.refl _) (x' := A.map ∘ q)
    (α' := fun i => A.map ∘ B.slidFamily i) (β' := fun j => A.map ∘ a j) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hcls'
  exact (SmoothEulerStructure.conj_conj_of_boundaryless t) ▸ hback

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Stage
