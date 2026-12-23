/-
The torsion generators of systems with one span are a graded label that the moves keep.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.Proofs.TorsionJoined
import Canon.Lemmas.FurtherTheory.FloerNaturality.TopClass.TorsionTriangle
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Labels
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.TwoHandles.StepLaw

/-!
# The label of torsion generators

On a pointed surface the torsion generators of two systems of circles with one span of windings
form a label that depends only on the circles as sets and is symmetric in the two systems.  Classes
of discs keep it, and so do triangles whose middle corner is a torsion generator of two systems
with one span: the triangles of short steps and of models of slides.  On each pair of systems it is
a graded set, so degrees kept by the moves are kept on it.

## Main definitions

* `FurtherTheory.FloerNaturality.torsionLabel D a c`: the label.

## Main results

* `FurtherTheory.FloerNaturality.isGradedLabel_torsionLabel`: it is graded.
* `FurtherTheory.FloerNaturality.isStepLabel_torsionLabel`: short steps keep it.
* `FurtherTheory.FloerNaturality.respectsSlides_torsionLabel`: slides keep it.
-/

open FurtherProofs.DInvariant
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels FloerAnalysis.Isotopy
  FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.FloerNaturality

/-- With one basepoint torsion is read at it. -/
theorem isTorsionAt_iff_isTorsionGenerator {E : PointedDiagram} (hk : E.k = 1) (m : Fin E.k)
    (x : E.Generator) :
    IsTorsionAt E x ↔ IsTorsionGenerator (range ∘ E.lower) (range ∘ E.upper) (E.w m) x := by
  have : Subsingleton (Fin E.k) := by rw [hk]; infer_instance
  refine ⟨fun h φ μ n hμ hn => eq_two_mul_of_isTorsionAt hk m h φ μ n hμ hn, fun h => ?_⟩
  rintro k ⟨φ, ν, nw, hν, hn, rfl⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ m, h φ ν (nw m) hν (hn m)]
  ring

variable {D : PointedDiagram}

/-- The torsion generators of two systems of circles with one span of windings. -/
def torsionLabel (D : PointedDiagram) (a c : Fin D.d → Circle → D.Surface) :
    Set (SymmetricProductSpace D.Surface D.d) :=
  {p | windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ c)) ∧
    ∃ (a₀ c₀ : Fin D.d → Circle → D.Surface) (ha : IsDiagramFamily D a₀)
      (hc : IsDiagramFamily D c₀) (hx : CurveFamily.Crosses a₀ c₀)
      (h : p ∈ torus (range ∘ a₀) ∩ torus (range ∘ c₀)),
      range (range ∘ a₀) = range (range ∘ a) ∧ range (range ∘ c₀) = range (range ∘ c) ∧
        IsTorsionAt (withCircles ha hc hx) ⟨p, h⟩}

/-- The label depends only on the circles as sets. -/
theorem torsionLabel_of_range_eq {a a' c c' : Fin D.d → Circle → D.Surface}
    (ha : range (range ∘ a') = range (range ∘ a)) (hc : range (range ∘ c') = range (range ∘ c)) :
    torsionLabel D a' c' = torsionLabel D a c := by
  simp only [torsionLabel, ha, hc]

/-- The label is symmetric. -/
theorem torsionLabel_comm (a c : Fin D.d → Circle → D.Surface) :
    torsionLabel D c a = torsionLabel D a c := by
  have key : ∀ a c : Fin D.d → Circle → D.Surface, torsionLabel D c a ⊆ torsionLabel D a c := by
    rintro a c p ⟨he, c₀, a₀, hc, ha, hx, h, ec, ea, ht⟩
    exact ⟨he.symm, a₀, c₀, ha, hc, crosses_swap hx, h.symm, ea, ec,
      (isTorsionAt_dual_iff (withCircles hc ha hx) _).2 ht⟩
  exact (key a c).antisymm (key c a)

variable {a b c : Fin D.d → Circle → D.Surface} (ha : IsDiagramFamily D a)
  (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)

include ha hc in
/-- The members of the label on two given systems. -/
theorem mem_torsionLabel (hx : CurveFamily.Crosses a c) (x : (withCircles ha hc hx).Generator) :
    x.1 ∈ torsionLabel D a c ↔ windingSpan (range (range ∘ a)) = windingSpan (range (range ∘ c)) ∧
      IsTorsionAt (withCircles ha hc hx) x := by
  refine ⟨?_, fun h => ⟨h.1, a, c, ha, hc, hx, x.2, rfl, rfl, h.2⟩⟩
  rintro ⟨he, a₀, c₀, ha₀, hc₀, hx₀, h, ea, ec, ht⟩
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  exact ⟨he, isTorsionAt_of_isPointedDiffeomorphism (D := withCircles ha hc hx)
    (D' := withCircles ha₀ hc₀ hx₀) (isPointedDiffeomorphism_realMap (D := withCircles ha hc hx)
      (D' := withCircles ha₀ hc₀ hx₀) (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) ea.symm ec.symm
      (image_id _)) rfl (q := q) hq.symm (y := ⟨x.1, h⟩) hq.symm ht⟩

/-- **The label is graded.** -/
theorem isGradedLabel_torsionLabel (hk : D.k = 1) : IsGradedLabel D (torsionLabel D) :=
  fun ha hc hx x hxL y hyL => by
    obtain ⟨he, htx⟩ := (mem_torsionLabel ha hc hx x).1 hxL
    exact isGradedSet_torsion (E := withCircles ha hc hx) hk he.ge x htx y
      ((mem_torsionLabel ha hc hx y).1 hyL).2

/-- Classes of discs keep the label. -/
theorem isClassClosed_torsionLabel (hk : D.k = 1) (hx : CurveFamily.Crosses a c) :
    IsClassClosed (withCircles ha hc hx) (Subtype.val ⁻¹' torsionLabel D a c) := by
  let m : Fin D.k := ⟨0, by omega⟩
  have key : ∀ x y : (withCircles ha hc hx).Generator, (∃ d,
      (withCircles ha hc hx).HasDegreeDifference x y d) → IsTorsionAt (withCircles ha hc hx) x →
      IsTorsionAt (withCircles ha hc hx) y := fun x y ⟨d, hd⟩ ht k hkd => by
    have := ht _ ((hd.trans hkd).trans hd.symm)
    linarith
  intro x y ⟨φ⟩
  obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex
    (withCircles ha hc hx).isCurveFamily_lower (withCircles ha hc hx).isCurveFamily_upper
    (withCircles ha hc hx).crosses φ
  obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity (p := D.w m)
    (fun k h => (withCircles ha hc hx).w_notMem m (Or.inl (mem_iUnion.2 ⟨k, h⟩)))
    (fun k h => (withCircles ha hc hx).w_notMem m (Or.inr (mem_iUnion.2 ⟨k, h⟩))) φ
  have hd := hasDegreeDifference_of_class (D := withCircles ha hc hx) hk m φ hμ hn
  rw [mem_preimage, mem_preimage, mem_torsionLabel ha hc hx x, mem_torsionLabel ha hc hx y]
  exact and_congr_right fun _ => ⟨key x y ⟨_, hd⟩, key y x ⟨_, hd.symm⟩⟩

include ha hb hc in
/-- **Triangles keep the label** when their middle corner is a torsion generator of two systems with
one span. -/
theorem mem_torsionLabel_iff_of_triangle (hk : D.k = 1) (hab : CurveFamily.Crosses a b)
    (hac : CurveFamily.Crosses a c) (hbc : CurveFamily.Crosses b c)
    (hspan : windingSpan (range (range ∘ b)) = windingSpan (range (range ∘ c)))
    (θ : (withCircles hb hc hbc).Generator) (hθ : IsTorsionAt (withCircles hb hc hbc) θ)
    {x y : SymmetricProductSpace D.Surface D.d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ c))
    (h : Nonempty (TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ.1
      y)) : x ∈ torsionLabel D a b ↔ y ∈ torsionLabel D a c := by
  obtain ⟨ψ⟩ := h
  let m : Fin D.k := ⟨0, by omega⟩
  have hd : 2 ≤ D.d ∨ (D.d = 1 ∧ D.genus ≤ 1) := by
    have := D.d_add_one
    have := D.d_pos
    omega
  rw [mem_torsionLabel ha hb hab ⟨x, hx⟩, mem_torsionLabel ha hc hac ⟨y, hy⟩,
    isTorsionAt_iff_isTorsionGenerator (E := withCircles ha hb hab) hk m,
    isTorsionAt_iff_isTorsionGenerator (E := withCircles ha hc hac) hk m, hspan]
  exact and_congr_right fun _ => isTorsionGenerator_iff_of_triangle D.isOfType hd
    (withCircles ha hb hab).isCurveFamily_lower (withCircles ha hb hab).isCurveFamily_upper
    (withCircles ha hc hac).isCurveFamily_upper hab hbc hac
    (fun k => (hb.isSmoothEmbedding k).isEmbedding) (fun k => (hc.isSmoothEmbedding k).isEmbedding)
    hspan (fun k h => ha.w_notMem m (mem_iUnion.2 ⟨k, h⟩))
    (fun k h => hb.w_notMem m (mem_iUnion.2 ⟨k, h⟩))
    (fun k h => hc.w_notMem m (mem_iUnion.2 ⟨k, h⟩)) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
    ((isTorsionAt_iff_isTorsionGenerator (E := withCircles hb hc hbc) hk m θ).1 hθ) ψ

/-- Every generator of two waves in common bands has torsion. -/
theorem isTorsionAt_waves (hk : D.k = 1) {G : Fin D.d → ℝ × ℝ → D.Surface}
    (hG : IsBandFamily (range D.w) G) {v v' : ℝ × ℝ} (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (hne : v ≠ v') (hb : IsDiagramFamily D (bandCurve G v))
    (hc : IsDiagramFamily D (bandCurve G v'))
    (hx : CurveFamily.Crosses (bandCurve G v) (bandCurve G v'))
    (θ : (withCircles hb hc hx).Generator) : IsTorsionAt (withCircles hb hc hx) θ := by
  let j : Fin D.k := ⟨0, by omega⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rintro k ⟨φ, ν, nw, hν, hn, rfl⟩
  rw [maslovDifference, Fintype.sum_subsingleton _ j,
    PointedDiagram.maslovIndex_loop_of_jumps (D := withCircles hb hc hx) (fun n => by
      obtain ⟨φT, fT, hfT, hμT, hout, hjb, -⟩ :=
        hG.exists_periodicClass hv hv' hne θ.2.1 θ.2.2 n
      exact ⟨φT, fT, hfT, hμT, fun i => hout _ fun l q hq e =>
        hG.notMem l q hq (e ▸ mem_range_self i), hjb⟩) j hν (hn j)]
  ring

/-- Short steps keep the label. -/
theorem respectsSteps_torsionLabel (hk : D.k = 1) {a c c' : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a c') :
    RespectsSteps D a c c' (torsionLabel D a c) (torsionLabel D a c') := by
  intro G hG h0 h1 _ x y hxm hym hne
  have hv0 : |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2| < 1 := by simp
  have hv1 : |((1 / 4 : ℝ), (0 : ℝ)).1| + |((1 / 4 : ℝ), (0 : ℝ)).2| < 1 := by norm_num
  have hvne : (0 : ℝ × ℝ) ≠ ((1 / 4 : ℝ), (0 : ℝ)) := fun h => by
    have := congrArg Prod.fst h
    norm_num at this
  have e0 : ∀ i, range (bandCurve G 0 i) = range (c i) := fun i => by
    rw [hG.range_bandCurve_zero, h0]
  have e1 : ∀ i, range (bandCurve G ((1 / 4 : ℝ), (0 : ℝ)) i) = range (c' i) := fun i => by
    rw [hG.range_bandCurve, h1]
    simp [wave]
  have er : range ∘ bandCurve G 0 = range ∘ c := funext e0
  have er' : range ∘ bandCurve G ((1 / 4 : ℝ), (0 : ℝ)) = range ∘ c' := funext e1
  have hb : IsDiagramFamily D (bandCurve G 0) := hc.of_range_eq
    (fun i => (hG.isCircleSystem_waveGraph hv0).isSmoothEmbedding_circleDescent i) e0
  have hb' : IsDiagramFamily D (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) := hc'.of_range_eq
    (fun i => (hG.isCircleSystem_waveGraph hv1).isSmoothEmbedding_circleDescent i) e1
  have hbb : CurveFamily.Crosses (bandCurve G 0) (bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) :=
    fun i j s t hst => (hG.isTransverse_waveGraph hv0 hv1 hvne).velocity_circleDescent
      (hG.isCircleSystem_waveGraph hv0) (hG.isCircleSystem_waveGraph hv1) i j s t hst
  have hiso := hG.isSmoothCircleIsotopy_bandCurve hv0 hv1
  have hθ : stepTop G ∈ torus (range ∘ bandCurve G 0) ∩
      torus (range ∘ bandCurve G ((1 / 4 : ℝ), (0 : ℝ))) :=
    ⟨⟨_, fun k => (topPoint_mem hG _ _ k).1, rfl⟩, ⟨_, fun k => (topPoint_mem hG _ _ k).2, rfl⟩⟩
  rw [← torsionLabel_of_range_eq (a := a) rfl (congrArg range er),
    ← torsionLabel_of_range_eq (a := a) rfl (congrArg range er')]
  rw [← er] at hxm hne
  rw [← er'] at hym hne
  exact mem_torsionLabel_iff_of_triangle ha hb hb' hk (crosses_bandCurve' ha hc hx hG hv0 e0)
    (crosses_bandCurve' ha hc' hx' hG hv1 e1) hbb
    ((FloerTheory.TriangleEdges.windingSpan_le_of_isotopy hiso).antisymm
      (FloerTheory.TriangleEdges.windingSpan_le_of_isotopy (MOV.isSmoothCircleIsotopy_symm hiso)))
    ⟨stepTop G, hθ⟩ (isTorsionAt_waves hk hG hv0 hv1 hvne hb hb' hbb _) hxm hym hne

/-- **Short steps of either system keep the label.** -/
theorem isStepLabel_torsionLabel (hk : D.k = 1) : IsStepLabel D (torsionLabel D) where
  closed ha hc hx := isClassClosed_torsionLabel ha hc hk hx
  of_range_eq := torsionLabel_of_range_eq
  upper ha hc hc' hx hx' := respectsSteps_torsionLabel hk ha hc hc' hx hx'
  lower {a c c'} ha hc hc' hx hx' := by
    rw [torsionLabel_comm a c, torsionLabel_comm a c']
    exact respectsSteps_torsionLabel hk ha hc hc' hx hx'

/-- **Slides keep the label.** -/
theorem respectsSlides_torsionLabel (hk : D.k = 1) : RespectsSlides D (torsionLabel D) := by
  intro a₀ c₀ ha₀ hc₀ hx₀ K B η a top hw hfam hcross htop _ hiso x y hx hy hne
  obtain ⟨c, c', -, -, h₁, h₂, h₃⟩ := hiso
  have hθ : SymmetricProductSpace.mk top ∈
      torus (range ∘ B.coreCurve) ∩ torus (range ∘ B.slidFamily) :=
    ⟨⟨_, fun l => (htop l).1.1, rfl⟩, ⟨_, fun l => (htop l).1.2, rfl⟩⟩
  have hcore : IsDiagramFamily D B.coreCurve := hfam 1
  have hslid : IsDiagramFamily D B.slidFamily := hfam 2
  have hiso' := @FloerTheory.TriangleEdges.windingSpan_le_of_isotopy
  have hspan : windingSpan (range (range ∘ B.coreCurve)) =
      windingSpan (range (range ∘ B.slidFamily)) :=
    ((hiso' (MOV.isSmoothCircleIsotopy_symm h₁)).trans
      ((FloerTheory.TriangleEdges.windingSpan_le_of_handleslide h₂).trans (hiso' h₃))).antisymm
      ((hiso' (MOV.isSmoothCircleIsotopy_symm h₃)).trans
        ((FloerTheory.TriangleEdges.windingSpan_le_of_handleslide
          (MOV.isSmoothHandleslide_symm h₂)).trans (hiso' h₁)))
  exact mem_torsionLabel_iff_of_triangle (hfam 0) hcore hslid hk (hcross 0 1 (by decide))
    (hcross 0 2 (by decide)) (hcross 1 2 (by decide)) hspan ⟨_, hθ⟩
    (isTorsionAt_slidePair (D := withCircles ha₀ hc₀ hx₀) B hk hw
      ⟨hcore.1, hcore.2, hcore.3, hcore.4⟩ ⟨hslid.1, hslid.2, hslid.3, hslid.4⟩
      (hcross 1 2 (by decide)) ⟨_, hθ⟩) hx hy hne

end FurtherTheory.FloerNaturality

end
