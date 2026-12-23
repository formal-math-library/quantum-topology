/-
Logarithms of the turn of a homotopy of fields on the two sides of a diagram.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.FlowLog
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.Sides
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Joined.SurfaceTurn

/-!
# Logarithms of a turn

Let a homotopy of fields on a sutured manifold stand still off a compact part of the interior.
Along a trajectory of a balanced diagram off the lower circles it stands still before a certain
time, and if its two fields are never opposite up to the surface, its turn there has a logarithm.
The same holds above the surface, off the upper circles.

## Main results

* `FurtherNotions.SuturedTransfer.exists_turn_logs`: the turn on the surface, with its logarithms.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology Sutured Sutured.CountedSpinc

noncomputable section

namespace FurtherNotions.SuturedTransfer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {v : ∀ q : M, TangentSpace (𝓡∂ 3) q}
  {Θ : ℝ → M → M} {s : ℝ}

/-- **The turn of a homotopy of fields on the surface**, with logarithms on closed sets off the
circles. -/
theorem exists_turn_logs (h : IsDiagramFlow D v Θ s)
    (H : Slides.IsSideFlow D.inclusion D.lower D.lowerZero v D.height Θ)
    (H' : Slides.IsSideFlow D.inclusion D.upper D.upperZero (fun q => -v q) (fun q => -D.height q)
      fun t q => Θ (-t) q) {F : ℝ → ∀ q : M, TangentSpace (𝓡∂ 3) q}
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡∂ 3) M))
      (Icc 0 1 ×ˢ range (flowMap D Θ)))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, F t (flowMap D Θ x) ≠ 0) {L : Set M} (hL : IsCompact L)
    (hLi : L ⊆ (𝓡∂ 3).interior M) (hFL : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, flowMap D Θ x ∉ L →
      F t (flowMap D Θ x) = F 0 (flowMap D Θ x))
    {A A' : Set D.Surface} (hA : IsClosed A) (hAC : ∀ w ∈ A, w ∉ Manifold3.circleSet D.lower)
    (hA' : IsClosed A') (hAC' : ∀ w ∈ A', w ∉ Manifold3.circleSet D.upper)
    (hopp : ∀ w ∈ A, ∀ t ≤ 0, ∀ r : ℝ, 0 < r →
      F 1 (flowMap D Θ (t, w)) ≠ -(r • F 0 (flowMap D Θ (t, w))))
    (hopp' : ∀ w ∈ A', ∀ t, 0 ≤ t → ∀ r : ℝ, 0 < r →
      F 1 (flowMap D Θ (t, w)) ≠ -(r • F 0 (flowMap D Θ (t, w)))) {B : Set D.Surface}
    (hB : IsCompact B) :
    ∃ (K : Set (ℝ × D.Surface)) (τ : ℝ × D.Surface → ℂ) (g l l' : D.Surface → ℂ)
      (K₀ : Set D.Surface), IsFieldTurn D Θ F K τ ∧ (∀ w ∈ B, ((0 : ℝ), w) ∈ K ∧ g w = τ (0, w)) ∧
      Continuous g ∧ (∀ w, g w = 0 → ∃ r : ℝ, 0 < r ∧
        F 1 (flowMap D Θ (0, w)) = -(r • F 0 (flowMap D Θ (0, w)))) ∧
      IsCompact K₀ ∧ (ContinuousOn l A ∧ ∀ w ∈ A, Complex.exp (l w) = g w) ∧
      (ContinuousOn l' A' ∧ ∀ w ∈ A', Complex.exp (l' w) = g w) ∧ ∀ w ∉ K₀, l w = 0 ∧ l' w = 0 := by
  classical
  have := D.t2Space_surface
  have : LocallyCompactSpace D.Surface := ChartedSpace.locallyCompactSpace ℂ D.Surface
  obtain ⟨K₀, hK₀, hK₀L⟩ := exists_isCompact_forall_flow_notMem H H' hL hLi
  obtain ⟨K₁, hK₁, hKK⟩ := exists_compact_superset (hK₀.union hB)
  obtain ⟨t₁, ht₁⟩ := exists_time_forall_flow_notMem H (hK₁.inter_right hA)
    (fun w hw => hAC w hw.2) hL hLi
  obtain ⟨t₂, ht₂⟩ := exists_time_forall_flow_notMem H' (hK₁.inter_right hA')
    (fun w hw => hAC' w hw.2) hL hLi
  set T := max 0 (max (-t₁) (-t₂))
  have hT : 0 ≤ T := le_max_left _ _
  have hT₁ : -t₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂ : -t₂ ≤ T := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨τ, hτ⟩ := exists_isFieldTurn h hF hF0 ((isCompact_Icc (a := -T) (b := T)).prod hK₁)
  have hone : ∀ t ∈ Icc (-T) T, ∀ w ∈ K₁, flowMap D Θ (t, w) ∉ L → τ (t, w) = 1 :=
    fun t ht w hw hn => hτ.eq_one h ⟨ht, hw⟩ fun t' ht' => hFL t' ht' _ hn
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  set g : D.Surface → ℂ := fun w => if w ∈ K₁ then τ (0, w) else 1 with hg
  have hg1 : ∀ w ∈ K₁, g w = τ (0, w) := fun w hw => if_pos hw
  have hg2 : ∀ w ∉ K₀, g w = 1 := fun w hw => by
    by_cases h1 : w ∈ K₁
    · rw [hg1 w h1, hone 0 h0T w h1 (hK₀L w hw 0)]
    · exact if_neg h1
  obtain ⟨l, hl, hle, hl0⟩ := exists_log_of_family (E := A) hK₀.isClosed
    ((subset_union_left).trans hKK) hT (τ := fun x => τ (-x.1, x.2))
    (hτ.continuousOn.comp (by fun_prop) fun x hx =>
      ⟨⟨neg_le_neg hx.1.2, by linarith [hx.1.1]⟩, hx.2.1⟩)
    (fun x hx => hτ.ne_zero hF0 ⟨⟨neg_le_neg hx.1.2, by linarith [hx.1.1]⟩, hx.2.1⟩
      (hopp x.2 hx.2.2 (-x.1) (by linarith [hx.1.1])))
    (fun w hw => hone _ ⟨le_rfl, by linarith⟩ w hw.1 (ht₁ w hw _ (by linarith)))
    (fun t ht w hw => hone _ ⟨neg_le_neg ht.2, by linarith [ht.1]⟩ w hw.1.1 (hK₀L w hw.2 _))
  obtain ⟨l', hl', hle', hl0'⟩ := exists_log_of_family (E := A') hK₀.isClosed
    ((subset_union_left).trans hKK) hT (τ := τ)
    (hτ.continuousOn.mono fun x hx => ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2.1⟩)
    (fun x hx => hτ.ne_zero hF0 ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2.1⟩
      (hopp' x.2 hx.2.2 x.1 hx.1.1))
    (fun w hw => hone _ ⟨by linarith, le_rfl⟩ w hw.1 (by
      have := ht₂ w hw (-T) (by linarith)
      rwa [neg_neg] at this))
    (fun t ht w hw => hone _ ⟨by linarith [ht.1], ht.2⟩ w hw.1.1 (hK₀L w hw.2 _))
  refine ⟨_, τ, g, l, l', K₀, hτ, fun w hw => ?_, continuous_iff_continuousAt.2 fun w => ?_,
    fun w hw => ?_, hK₀, ⟨hl, fun w hw => ?_⟩, ⟨hl', fun w hw => ?_⟩,
    fun w hw => ⟨hl0 w hw, hl0' w hw⟩⟩
  · have := interior_subset (hKK (Or.inr hw))
    exact ⟨⟨h0T, this⟩, hg1 w this⟩
  · by_cases hw : w ∈ K₀
    · have hn := isOpen_interior.mem_nhds (hKK (Or.inl hw))
      refine ContinuousAt.congr ?_
        (mem_of_superset hn fun w hw => (hg1 w (interior_subset hw)).symm)
      exact (hτ.continuousOn.comp (f := fun w : D.Surface => ((0 : ℝ), w)) (s := interior K₁)
        (by fun_prop) fun w hw => ⟨h0T, interior_subset hw⟩).continuousAt hn
    · exact continuousAt_const.congr
        (mem_of_superset (hK₀.isClosed.isOpen_compl.mem_nhds hw) fun w hw => (hg2 w hw).symm)
  · by_cases h1 : w ∈ K₁
    · by_contra hno
      push Not at hno
      exact hτ.ne_zero hF0 ⟨h0T, h1⟩ hno ((hg1 w h1).symm.trans hw)
    · rw [show g w = 1 from if_neg h1] at hw
      exact absurd hw one_ne_zero
  · by_cases h1 : w ∈ K₁
    · rw [hle w ⟨h1, hw⟩, hg1 w h1, neg_zero]
    · have h0 : w ∉ K₀ := fun h0 => h1 (interior_subset (hKK (Or.inl h0)))
      rw [hl0 w h0, hg2 w h0, Complex.exp_zero]
  · by_cases h1 : w ∈ K₁
    · rw [hle' w ⟨h1, hw⟩, hg1 w h1]
    · have h0 : w ∉ K₀ := fun h0 => h1 (interior_subset (hKK (Or.inl h0)))
      rw [hl0' w h0, hg2 w h0, Complex.exp_zero]

end FurtherNotions.SuturedTransfer

end
