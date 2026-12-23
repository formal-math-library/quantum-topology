/-
The steps of a slide back to the lower circles form no cycle.
-/
import Canon.Lemmas.FloerApplications.Based.HAT.DiagramCurves
import Canon.Lemmas.FloerApplications.Based.Isotopy.Slide
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows
import Canon.Lemmas.FloerApplications.Signs.Triangular.Collapse
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Matched
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump

/-!
# No cycle of steps of a slide

The discs and triangles of a step of a slide are read at far points of the fixed circles and the
cores.  At a crossing their alternating sum compares the two ends in the window, and within a
region their values change by the potential of the band times the change of the census, which is
one on the pairs and zero on the partners.  So around a cycle they add up to a non-negative
periodic domain, and there is none.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.not_transGen_self_of_census`: no cycle.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis
open FloerAnalysis.HS
open FloerAnalysis.Isotopy (bandCurve)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {D : BasedDiagram} {G : Fin D.d → ℝ × ℝ → D.Surface} {v : ℝ × ℝ}
  {c : Fin D.d → Circle → D.Surface} {hM : IsDiagramFamily D (bandCurve G v)}
  {hc : IsDiagramFamily D c} {hMβ : CurveFamily.Crosses (bandCurve G v) D.upper}
  {hcβ : CurveFamily.Crosses c D.upper} {E : Type}
  {σ : D.Generator ≃ WaveGenerator hM hMβ}
  {e : D.Generator ⊕ (E ⊕ E) ≃ SlidGenerator hc hcβ}
  {Q Kw : Set D.Surface} {circ : D.Surface → Fin D.d} {lo hi : D.Surface → ℝ}
  {ch : D.Surface → OpenPartialHomeomorph (univ : Set D.Surface) ℂ}
  {q : D.Surface → ZMod 4 → D.Surface} {side : D.Surface → ℤ} {pp pm : D.Surface}
  {par : D.Generator ⊕ E → Fin D.d → ℝ} {θ₁ θ₂ : ℝ} {s : Fin D.d}

/-- The angles of a tuple count in the windows as `t` does. -/
def IsInWindows (D : BasedDiagram) (circ : D.Surface → Fin D.d) (lo hi : D.Surface → ℝ)
    (t : Fin D.d → ℝ) (z : SymmetricProductSpace D.Surface D.d) : Prop :=
  ∀ A : Fin D.d → ℝ, SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (A k))) = z →
    ∀ p ∈ circleSet D.upper ∩ circleSet D.lower,
      windowCount (lo p) (hi p) (A (circ p)) = windowCount (lo p) (hi p) (t (circ p))

/-- **No cycle of steps.**  The ends of the partners and pairs sit in the windows as their
positions, which tell them apart, their census is that of their kind, and the values at two
points beside the band differ by the change of the jumps at the two times. -/
theorem not_transGen_self_of_census (hadm : D.IsAdmissible)
    (hfar : FarFloer.Signs.IsWindowData D.upper D.lower Q Kw circ lo hi ch q)
    (hwQ : range D.w ⊆ Q)
    (hdisj : Disjoint (circleSet c ∪ circleSet (bandCurve G v)) Kw)
    (hside : ∀ D', Disjoint D' Kw → ∀ f : D.Surface → ℤ,
      (∀ u ∈ (univ \ (circleSet D.upper ∪ circleSet D.lower)) \ D', ∀ u' ∈ connectedComponentIn
        ((univ \ (circleSet D.upper ∪ circleSet D.lower)) \ D') u, f u' = f u) →
      ∀ u ∈ Q, ∀ u' ∈ Q,
        u' ∈ connectedComponentIn (univ \ (circleSet D.upper ∪ circleSet D.lower)) u →
          f u' - f u = (side u' - side u) * (f pp - f pm))
    (hflat : ∀ f : D.Surface → ℤ,
      (∀ u ∈ (univ \ (circleSet D.lower ∪ circleSet (bandCurve G v))) \ circleSet D.upper,
        ∀ u' ∈ connectedComponentIn
          ((univ \ (circleSet D.lower ∪ circleSet (bandCurve G v))) \ circleSet D.upper) u,
          f u' = f u) → f pp = f pm)
    (hjump : ∀ f : D.Surface → ℤ,
      (∀ u ∈ (univ \ (circleSet D.upper ∪ circleSet D.lower)) \
          (circleSet c ∪ circleSet (bandCurve G v)),
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet D.upper ∪ circleSet D.lower)) \
          (circleSet c ∪ circleSet (bandCurve G v))) u, f u' = f u) →
      ∀ m k : ℤ, HasJump f (c s) θ₂ m → HasJump f (c s) θ₁ k → f pp - f pm = m - k)
    (hθ : c s (Circle.exp θ₁) ∉ circleSet D.upper ∪ circleSet (bandCurve G v) ∧
      c s (Circle.exp θ₂) ∉ circleSet D.upper ∪ circleSet (bandCurve G v))
    (hcore : ∀ x, (e (.inl x)).1 = x.1)
    (hfst : ∀ i, IsInWindows D circ lo hi (par i) (e (Sum.map id Sum.inl i)).1)
    (hwave : ∀ x, IsInWindows D circ lo hi (par (.inl x)) (σ x).1)
    (hsnd : ∀ i, IsInWindows D circ lo hi (par (.inr i)) (e (.inr (.inr i))).1)
    (hinj : ∀ i i', (∀ p ∈ circleSet D.upper ∩ circleSet D.lower,
      windowCount (lo p) (hi p) (par i (circ p)) = windowCount (lo p) (hi p) (par i' (circ p))) →
        i = i')
    (hκ : ∀ i (t : Fin D.d → ℝ), SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) =
      (e (Sum.map id Sum.inl i)).1 →
        windowCount θ₁ θ₂ (t s) = Sum.elim (fun _ => 0) (fun _ => 1) i)
    (hκ' : ∀ i (t : Fin D.d → ℝ), SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) =
      (e (.inr (.inr i))).1 → windowCount θ₁ θ₂ (t s) = 1)
    (hκ₀ : ∀ t : Fin D.d → ℝ, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) =
      halfTurnPoint G → windowCount θ₁ θ₂ (t s) = 0)
    (p : D.Generator ⊕ E) : ¬ Relation.TransGen (SlideStep σ e) p p := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : T2Space D.Surface := RiemannSurface.toT2Space
  have hcf : IsCurveFamily c :=
    D.isCurveFamily_of_isSmoothEmbedding hc.isSmoothEmbedding hc.disjoint
  have hMf : IsCurveFamily (bandCurve G v) :=
    D.isCurveFamily_of_isSmoothEmbedding hM.isSmoothEmbedding hM.disjoint
  have ha := D.isCurveFamily_upper
  have hb := D.isCurveFamily_lower
  have hclosed : ∀ {c' : Fin D.d → Circle → D.Surface}, IsCurveFamily c' →
      IsClosed (circleSet c') := fun h' =>
    isClosed_iUnion_of_finite fun k => (isCompact_range (h'.continuous k)).isClosed
  set κ : D.Generator ⊕ E → ℤ := Sum.elim (fun _ => 0) fun _ => 1
  set D' := circleSet c ∪ circleSet (bandCurve G v) with hD'
  set T := univ \ (circleSet D.upper ∪ circleSet D.lower)
  have hadm' : IsAdmissibleDiagram univ D.upper D.lower (range D.w) :=
    FarFloer.Based.BasedDiagram.isAdmissible_dual hadm
  intro hcyc
  refine FarFloer.Signs.not_transGen_self_of_potential (G := D.Generator ⊕ E)
    ⟨hclosed ha, hclosed hb⟩ hadm' hwQ hfar.off hfar.meets hfar.chart hfar.quarter
    (corner := fun i p => windowCount (lo p) (hi p) (par i (circ p)))
    (ν := fun i u => -side u * κ i) hinj (r := swap (SlideStep σ e)) (fun y x hxy => ?_) p
    (Relation.transGen_swap.2 hcyc)
  -- every step gives values with the ends of its edge on the fixed circles
  obtain ⟨f, A, A', hfw, hnn, hconst, hA, hA', hjumpA, hpm⟩ :
      ∃ (f : D.Surface → ℤ) (A A' : Fin D.d → ℝ), (∀ u ∈ range D.w, f u = 0) ∧
        (∀ u ∈ T \ D', 0 ≤ f u) ∧
        (∀ u ∈ T \ D', ∀ u' ∈ connectedComponentIn (T \ D') u, f u' = f u) ∧
        (∀ p ∈ circleSet D.upper ∩ circleSet D.lower,
          windowCount (lo p) (hi p) (A (circ p)) = windowCount (lo p) (hi p) (par y (circ p))) ∧
        (∀ p ∈ circleSet D.upper ∩ circleSet D.lower,
          windowCount (lo p) (hi p) (A' (circ p)) = windowCount (lo p) (hi p) (par x (circ p))) ∧
        (∀ k θ, D.upper k (Circle.exp θ) ∈ Kw →
          HasJump f (D.upper k) θ (crossCount θ (A k) (A' k))) ∧
        f pp - f pm = κ x - κ y := by
    have hK : ∀ k θ, D.upper k (Circle.exp θ) ∈ Kw →
        D.upper k (Circle.exp θ) ∉ circleSet D.lower ∧
          D.upper k (Circle.exp θ) ∉ circleSet c ∧
          D.upper k (Circle.exp θ) ∉ circleSet (bandCurve G v) := fun k θ h =>
      ⟨disjoint_left.1 hfar.disjoint h, fun h' => disjoint_left.1 hdisj (Or.inl h') h,
        fun h' => disjoint_left.1 hdisj (Or.inr h') h⟩
    rcases hxy with ⟨-, ⟨x', f, hy, hdom, hfree⟩ | ⟨x₁, x', f, hx, hy, hdom, hfree⟩ |
      ⟨i, φ, f, hy, hdom, hfree⟩⟩
    · subst hy
      have hsub : T \ D' ⊆ (univ \ (circleSet (bandCurve G v) ∪ circleSet c)) \
          circleSet D.upper := fun u hu => ⟨⟨trivial, fun h' => h'.elim (fun h' => hu.2 (Or.inr h'))
            fun h' => hu.2 (Or.inl h')⟩, fun h' => hu.1.2 (Or.inl h')⟩
      obtain ⟨A, A', hA, hA', hj⟩ := hdom.third
      obtain ⟨t, t', ht, ht', hjc⟩ := hdom.upper
      have hconst : ∀ u ∈ T \ D', ∀ u' ∈ connectedComponentIn (T \ D') u, f u' = f u :=
        fun u hu u' hu' => hdom.const u (hsub hu) u' (connectedComponentIn_mono _ hsub hu')
      refine ⟨f, A, A', hfree.1, fun u hu => hfree.2 u (hsub hu), hconst,
        hwave x' A hA, hfst x A' hA',
        fun k θ h => hj k θ (not_or.2 ⟨(hK k θ h).2.2, (hK k θ h).2.1⟩),
        ?_⟩
      rw [hjump f hconst _ _ (hjc s θ₂ fun h' => hθ.2 h'.symm) (hjc s θ₁ fun h' => hθ.1 h'.symm),
        crossCount_sub_crossCount, hκ x t ht, hκ₀ t' ht']
      simp [κ]
    · subst hx hy
      have hsub : T \ D' ⊆ (univ \ (circleSet D.lower ∪ circleSet (bandCurve G v))) \
          circleSet D.upper := fun u hu => ⟨⟨trivial, fun h' => h'.elim
            (fun h' => hu.1.2 (Or.inr h')) fun h' => hu.2 (Or.inr h')⟩,
            fun h' => hu.1.2 (Or.inl h')⟩
      obtain ⟨A, A', hA, hA', hj⟩ := hdom.third
      refine ⟨f, A, A', hfree.1, fun u hu => hfree.2 u (hsub hu),
        fun u hu u' hu' => hdom.const u (hsub hu) u' (connectedComponentIn_mono _ hsub hu'),
        hfst (.inl x') A (hA.trans (hcore x').symm), hwave x₁ A' hA',
        fun k θ h => hj k θ (not_or.2 ⟨(hK k θ h).1, (hK k θ h).2.2⟩), ?_⟩
      simp [κ, hflat f hdom.const]
    · subst hy
      have hsub : T \ D' ⊆ (univ \ (circleSet c ∪ circleSet c)) \ circleSet D.upper :=
        fun u hu => ⟨⟨trivial, fun h' => hu.2 (Or.inl (h'.elim id id))⟩,
          fun h' => hu.1.2 (Or.inl h')⟩
      have hsub' : T \ D' ⊆ offCurves (range ∘ c) (range ∘ D.upper) := fun u hu h' =>
        h'.elim (fun h' => hu.2 (Or.inl h')) fun h' => hu.1.2 (Or.inl h')
      obtain ⟨t, t', A, A', ht, ht', hA, hA', hjc, hj⟩ := exists_boundary_jumps hcf ha hdom
      have hconst : ∀ u ∈ T \ D', ∀ u' ∈ connectedComponentIn (T \ D') u, f u' = f u :=
        fun u hu u' hu' => hdom.eq_of_mem_connectedComponentIn
          (fun k => (isCompact_range (hcf.continuous k)).isClosed)
          (fun k => (isCompact_range (ha.continuous k)).isClosed)
          (hsub' hu) (connectedComponentIn_mono _ hsub' hu')
      have hoff : ∀ θ, c s (Circle.exp θ) ∉ circleSet D.upper ∪ circleSet (bandCurve G v) →
          ∀ l, c s (Circle.exp θ) ∉ range (D.upper l) := fun θ h l hl =>
        h (Or.inl (mem_iUnion.2 ⟨l, hl⟩))
      refine ⟨f, A, A', hfree.1, fun u hu => hfree.2 u (hsub hu), hconst, hsnd i A hA,
        hfst x A' hA', fun k θ h => hj k θ fun l hl => (hK k θ h).2.1 (mem_iUnion.2 ⟨l, hl⟩), ?_⟩
      rw [hjump f hconst _ _ (hjc s θ₂ (hoff _ hθ.2)) (hjc s θ₁ (hoff _ hθ.1)),
        crossCount_sub_crossCount, hκ x t ht, hκ' i t' ht']
      simp [κ]
  refine ⟨hxy.1.symm, f, hfw,
    fun u hu => hnn u ⟨hfar.off hu, fun h => disjoint_left.1 hdisj h (hfar.subset hu)⟩,
    fun u hu u' hu' huu => ?_, fun p hp => ?_⟩
  · rw [hside D' hdisj f hconst u hu u' hu' huu, hpm]
    ring
  · have hpass : HasEdgePassages D.upper D.lower q circ lo hi A A' f := fun p hp =>
      hfar.passage D' ((hclosed hcf).union (hclosed hMf)) hdisj f hconst p hp _ _
        (hjumpA _ _ (hfar.ends p hp).2) (hjumpA _ _ (hfar.ends p hp).1)
    rw [hpass.sum_eq hp, hA p hp, hA' p hp]

end FloerTheory.BorderedUniqueness.Lower

end
