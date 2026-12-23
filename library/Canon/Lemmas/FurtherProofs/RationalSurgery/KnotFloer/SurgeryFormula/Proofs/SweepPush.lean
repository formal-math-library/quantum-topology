/-
The push of a sweep: the band of the finger with everything the three steps ask of it.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SweepQuadruples

/-!
# The push of a sweep

Over the span of a finger the second curve misses the dipped height, the line a sixteenth below
the meridian, the radius between the basepoints and the points of the meridian on the lower
circles.  So a push exists whose band misses all of these, and in a narrower band its pushed family
crosses the lower circles.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.notMem_graph_of_mem_span`: the second curve over a
  span and a graph that is constant beside the opposite radius.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_sweepPush`: the push.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {t : ℕ}
  {F : WindingFrame S (t + 1)} {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
  {K : Knot.Link (𝓡 3) Y 1} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ κ ν ρ : ℝ} {γ δ : Circle → S}
  {G : ℝ × ℝ → S}
  (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  (hb8 : b + ε * q ≤ F.s₀ + 1 / 8)

include D hb8

omit [RiemannSurface S] in
/-- Over a span the second curve misses a graph that leaves the middle only off the second family
and is beside the opposite radius at a height strictly between the ends of the span. -/
theorem notMem_graph_of_mem_span {h : ℝ → ℝ} {θ₀ : ℝ} (hper : Periodic h (2 * π))
    (hclear : ∀ s, |h s| ≤ 1 / 4 ∨ F.band F.μ (s, h s) ∉ circleSet (fractionalFamily F δ))
    (hflat : ∀ s, s - (F.s₀ + π) ∈ Ioo (0 : ℝ) (1 / 8) → h s = θ₀)
    (hν : 0 < ν) (hν' : ν < 1 / 8) (h₁ : -(1 / 8) - ν / 2 < θ₀) (h₂ : θ₀ < -(1 / 24)) {i : ℤ}
    {y : ℝ} (hy : y ∈ fingerSpan a₀ δ₀ q i ν) :
    δ (Circle.exp y) ∉ range (graphCircle (F.band F.μ) h) := by
  intro hm
  obtain ⟨l, rfl⟩ := D.exp_windowParam_of_mem_graph hb8 hper hclear hflat hm
  rcases windowParam_mem_span D.second.strands.pos D.second.frame.pos D.second.frame.le_one hν hν'
    (abs_le.2 ⟨by linarith, by linarith⟩) hy with ⟨-, hl⟩ | ⟨-, hl⟩ <;> linarith

/-- **The push of a sweep** at the window `i`: it fixes the translates, the dipped height, the
middle halves of the tunnels and the line a sixteenth below the meridian, its band misses a given
closed set, the radius between the basepoints and the points of the meridian on the lower
circles, and its pushed family crosses the lower circles. -/
theorem exists_sweepPush (hG : IsCurveBand T ι q
      (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ G)
    (hκ : 0 ≤ κ) (hν : 0 < ν) (hκν : κ + ν < 1 / 16)
    (hclear : ∀ s, |dipHeight κ F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, dipHeight κ F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    (hclear' : ∀ s, |lowHeight κ ν F.s₀ s| ≤ 1 / 4 ∨
      F.band F.μ (s, lowHeight κ ν F.s₀ s) ∉ circleSet (fractionalFamily F δ))
    {Z₁ : Set S} (hZ₁ : IsClosed Z₁) (i : ℤ)
    (hZ₁off : ∀ y ∈ fingerSpan a₀ δ₀ q i ν, δ (Circle.exp y) ∉ Z₁) :
    ∃ (ρ' : ℝ) (G' : ℝ × ℝ → S) (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S) (Z : Set S),
      IsCurveBand T ι q
        (stackedLevel (n + q * m) a₀ δ₀ (angleStrands σ (twistLevel q n m a ε (b + c)))) ρ' G' ∧
      IsFingerPush F a₀ δ₀ q i κ ν δ Z G' e ∧ Z₁ ⊆ Z ∧
      (∀ θ : ℝ, |θ| ≤ 1 / 4 → F.band F.μ (F.s₀, θ) ∈ Z) ∧
      circleSet F.lower ∩ range (F.core F.μ) ⊆ Z ∧
      (∀ p ∈ circleSet (fractionalFamily F δ) ∪
        range (graphCircle (F.band F.μ) (dipHeight κ F.s₀)) ∪ halfBands F ∪
        range (graphCircle (F.band F.μ) fun _ => -(1 / 16)), e p = p) ∧
      CurveFamily.Crosses F.lower (pushedFamily F κ ν e) := by
  have := F.isOfType.t2Space
  obtain ⟨⟨hfs, hfp⟩, -⟩ := moveHeight_spec κ ν F.s₀
  have hfb : ∀ s, |dipHeight κ F.s₀ s| < 1 := fun s =>
    ((moveHeight_mem hκ hν.le (hκν.trans (by norm_num)) F.s₀ s).1).trans (by norm_num)
  set dip := range (graphCircle (F.band F.μ) (dipHeight κ F.s₀))
  set line := range (graphCircle (F.band F.μ) fun _ => (-(1 / 16) : ℝ))
  set radius := (fun r => F.band F.μ (F.s₀, r)) '' Icc (-(1 / 4) : ℝ) (1 / 4) with hrad
  set meet := circleSet F.lower ∩ range (F.core F.μ)
  set Z := Z₁ ∪ dip ∪ line ∪ radius ∪ meet with hZdef
  have hdipc : IsClosed dip := (isCompact_range ((F.isBand F.μ).isSmoothEmbedding_graph hfs hfp
    hfb).contMDiff.continuous).isClosed
  have hlinec : IsClosed line := (isCompact_range ((F.isBand F.μ).isSmoothEmbedding_graph
    contDiff_const (fun _ => rfl) fun _ => by norm_num).contMDiff.continuous).isClosed
  have hradc : IsClosed radius := (isCompact_Icc.image ((F.isBand F.μ).contMDiff.continuous.comp
    (continuous_const.prodMk continuous_id))).isClosed
  have hmeetc : IsClosed meet :=
    (isClosed_iUnion_of_finite fun k =>
      (isCompact_range (F.isCurveFamily_lower.continuous k)).isClosed).inter
      (isCompact_range (F.isCurveFamily_core.continuous F.μ)).isClosed
  have hν8 : ν < 1 / 8 := by linarith
  have hZoff : ∀ y ∈ fingerSpan a₀ δ₀ q i ν, δ (Circle.exp y) ∉ Z := by
    intro y hy h
    rcases h with (((h | h) | h) | h) | h
    · exact hZ₁off y hy h
    · refine D.notMem_graph_of_mem_span hb8 hfp hclear (θ₀ := -(1 / 8)) (fun s hs => ?_) hν hν8
        (by linarith) (by norm_num) hy h
      exact (productHeight_of_le (κ := κ) (δ := ν) (by linarith [hs.1])
        (by linarith [hs.2])).1
    · exact D.notMem_graph_of_mem_span hb8 (h := fun _ => -(1 / 16)) (fun _ => rfl)
        (fun _ => Or.inl (by norm_num)) (fun _ _ => rfl) hν hν8 (by linarith) (by norm_num) hy h
    · obtain ⟨r, hr, he⟩ := h
      exact D.segment_notMem (x := r) (abs_le.2 hr) (Or.inr (mem_iUnion.2
        ⟨F.μ, Circle.exp y, (congrFun (fractionalFamily_self δ) _).trans he.symm⟩))
    · obtain ⟨hl, u, hu⟩ := h
      exact D.second_notMem_lower (h := fun _ => 0) (fun _ => rfl)
        (fun _ => Or.inl (by norm_num)) hu.symm hl
  obtain ⟨ρ₀, G₀, e₀, hG₀, P₀⟩ := D.exists_fingerPush hb8 hG hκ hν hκν hclear'
    (((((hZ₁.union hdipc).union hlinec).union hradc).union hmeetc)) i hZoff
  obtain ⟨r, hr, e, P, hx⟩ := D.exists_fingerPush_crosses P₀ hκ hν (hκν.trans (by norm_num))
  refine ⟨ρ₀ * r, _, e, Z, hG₀.scale hr.1 hr.2, P, fun p hp => Or.inl (Or.inl (Or.inl (Or.inl hp))),
    fun r hr => Or.inl (Or.inr ⟨r, abs_le.1 hr, rfl⟩), fun p hp => Or.inr hp, ?_, hx⟩
  rintro p (((hp | hp) | hp) | hp)
  exacts [P.apply_eq_self_family hp,
    P.apply_eq_self (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hp))))),
    P.apply_eq_self (Or.inl (Or.inr hp)),
    P.apply_eq_self (Or.inr (Or.inl (Or.inl (Or.inr hp))))]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.IsTwistedSystem

end
