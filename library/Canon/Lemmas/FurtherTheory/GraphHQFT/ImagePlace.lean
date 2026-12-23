/-
Images of tracks under isomorphisms of G-graphs, read off at any place.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageLeg

/-!
# Images of tracks, read off at any place

The image of a track under an isomorphism of `G`-graphs follows the image of the track until it is
close above the stratum.  This can be read off above any inner point of the stratum.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.Iso.mapsTrackAt_iff`: the place does not matter.
-/

open Set Filter Topology RibbonGraphB HQFT
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

/-- A path may go along another one and back. -/
theorem trans_cancel {Y : Type*} [TopologicalSpace Y] {u v w y : Y} (α : Path u v) (β : Path v w)
    (γ : Path v y) : Path.Homotopic.Quotient.mk ((α.trans β).trans (β.symm.trans γ)) =
      .mk (α.trans γ) := by
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (.mk β), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- A point inside a stratum is on no other stratum. -/
theorem RibbonGraph.eq_of_rise_eq {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    {e e' : Γ.Stratum} {p q : ℝ × ℝ} (hp : p ∈ Γ.face e) (hq : q ∈ Γ.face e')
    (hq' : q.2 ∈ Ioo (0 : ℝ) 1) (h : Γ.rise e p 0 = Γ.rise e' q 0) : e = e' := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp₀ := Γ.face_subset e hp h0
  have hq₀ := Γ.face_subset e' hq h0
  have hl : ∀ b, q.2 ≠ level b := by
    rintro (_ | _) h
    exacts [hq'.1.ne' h, hq'.2.ne h]
  rcases e with r | c <;> rcases e' with r' | c'
  · by_contra hr
    exact (Γ.arc_disjoint r r' fun h => hr (h ▸ rfl)).ne_of_mem ⟨_, hp₀, rfl⟩ ⟨_, hq₀, rfl⟩ h
  · obtain ⟨b, top, hm, hb⟩ := Γ.arc_coupon r c' _ hp₀ _ hq₀ h
    obtain ⟨i, hi⟩ := List.get_of_mem hm
    have h₁ := Γ.arc_level c' top i hp₀.1 h0
    rw [hi, ← hb] at h₁
    have h₂ := Γ.injOn_thick (.inr c') hq₀ (joint_mem i _ top hp₀.1 h0) (h.symm.trans h₁)
    refine absurd ?_ (hl top)
    refine (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h₂).trans ?_
    unfold joint
    split_ifs <;> simp
  · obtain ⟨b, -, -, hb⟩ := Γ.arc_coupon r' c _ hq₀ _ hp₀ h.symm
    exact absurd hb (hl b)
  · by_contra hc
    exact (Γ.coupon_disjoint c c' fun h => hc (h ▸ rfl)).ne_of_mem ⟨_, hp₀, rfl⟩ ⟨_, hq₀, rfl⟩ h

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : GGraph X x}

namespace GGraph.Iso

variable (f : P.Iso Q)

/-- `γ'` is the track `f γ`, read off above the point with the place `b`. -/
def MapsTrackAt (b : ℝ × ℝ) {p : P.Point} {q : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
    (γ : P.Track p e) (γ' : Q.Track q e') : Prop :=
  ∃ (w : ↥P.graph.supportᶜ) (w' : ↥Q.graph.supportᶜ) (δ : Path p.1 w) (δ' : Path q.1 w')
    (ρ : Path w (P.graph.copy e)) (ρ' : Path w' (Q.graph.copy e')),
    .mk (δ.trans ρ) = γ ∧ .mk (δ'.trans ρ') = γ' ∧
    (∀ s, (δ' s : Q.space.W) = f.toDiffeomorph (δ s)) ∧
    (∀ s, (ρ s : P.space.W) ∈ P.graph.above e ∧ (ρ' s : Q.space.W) ∈ Q.graph.above e') ∧
    ∃ a ∈ P.graph.face e, ∃ h ∈ Ioc (0 : ℝ) 1,
      f.toDiffeomorph (P.graph.rise e a 0) = Q.graph.rise e' b 0 ∧
      (w : P.space.W) = P.graph.rise e a h ∧
        ∀ z ∈ Ioc 0 h, f.toDiffeomorph (P.graph.rise e a z) ∈ Q.graph.above e'

variable {p : P.Point} {q : Q.Point} {e : P.graph.Stratum} {e' : Q.graph.Stratum}
  {γ : P.Track p e} {γ' : Q.Track q e'}

theorem MapsTrackAt.of_mem {b b' : ℝ × ℝ} (hb : b ∈ Q.graph.face e')
    (hb₁ : b.1 ∈ Ioo (0 : ℝ) 1) (hb₂ : b.2 ∈ Ioo (0 : ℝ) 1) (hb' : b' ∈ Q.graph.face e')
    (hb₁' : b'.1 ∈ Ioo (0 : ℝ) 1) (hb₂' : b'.2 ∈ Ioo (0 : ℝ) 1) (h : f.MapsTrackAt b γ γ') :
    f.MapsTrackAt b' γ γ' := by
  obtain ⟨w, w', δ, δ', ρ, ρ', rfl, rfl, hδ, hρ, a, ha, h, hh, hab, hw, H⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain rfl : e.map f.arc f.coupon = e' := by
    obtain ⟨b₀, hb₀, h₀⟩ : f.toDiffeomorph (P.graph.rise e a 0) ∈
        (Q.graph.rise (e.map f.arc f.coupon) · 0) '' Q.graph.face (e.map f.arc f.coupon) :=
      f.image_face e ▸ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact Q.graph.eq_of_rise_eq hb₀ hb hb₂ (h₀.trans hab)
  obtain ⟨κ, hκ⟩ := f.exists_curve e (RibbonGraph.line b b') (Q.graph.line_mem_face _ hb hb')
  obtain rfl : κ 0 = a := by
    have := P.graph.injOn_thick e (P.graph.face_subset e (hκ 0).1 h0) (P.graph.face_subset e ha h0)
      (f.toDiffeomorph.injective ((hκ 0).2.trans (Eq.trans (by simp [RibbonGraph.line]) hab.symm)))
    exact Prod.ext (congrArg (·.1) this) (congrArg (·.2.1) this)
  obtain ⟨η₁, hη₁, H₁⟩ := f.exists_height e (fun s => (hκ s).1) (K := univ)
    isCompact_univ fun s _ => f.eventually_mem_above e (hκ s).1
      (Q.graph.line_mem_face _ hb hb' s)
      ((convex_Ioo (0 : ℝ) 1).lineMap_mem hb₁ hb₁' s.2)
      ((convex_Ioo (0 : ℝ) 1).lineMap_mem hb₂ hb₂' s.2) (hκ s).2
  obtain ⟨q, hq⟩ := q
  obtain rfl : q = f.mapCompl p.1 :=
    Subtype.ext (by have := hδ 0; rwa [Path.source, Path.source] at this)
  obtain rfl : w' = f.mapCompl w :=
    Subtype.ext (by have := hδ 1; rwa [Path.target, Path.target] at this)
  obtain rfl : δ' = δ.map f.mapCompl.continuous := Path.ext (funext fun s => Subtype.ext (hδ s))
  set η := min η₁ h
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hη₁ hh.1, (min_le_right _ _).trans hh.2⟩
  let x : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem e (hκ 0).1 hη⟩
  let y : ↥P.graph.supportᶜ := ⟨_, P.graph.rise_notMem e (hκ 1).1 hη⟩
  obtain ⟨α, hα⟩ := P.graph.exists_path_of_curve e (fun s => (hκ s).1) hη
    (unitInterval.nonneg' : (0 : I) ≤ 1) (x := x) (y := y) rfl rfl
  have hK : ({(κ 0).1} : Set ℝ) ×ˢ ({(κ 0).2} : Set ℝ) ×ˢ Ioc 0 h ⊆ box := by
    rintro ⟨s, t, z⟩ ⟨rfl : s = _, rfl : t = _, hz⟩
    exact P.graph.face_subset e ha ⟨by linarith [hz.1], hz.2.trans hh.2⟩
  obtain ⟨τ, hτ⟩ := P.graph.exists_path_of_convex ((P.graph.continuousOn_thick e).mono hK)
    ((convex_singleton _).prod ((convex_singleton _).prod (convex_Ioc _ _)))
    (fun p hp => P.graph.thick_notMem e (hK hp) hp.2.2.1.ne') (x := w) (y := x)
    ⟨((κ 0).1, (κ 0).2, h), ⟨rfl, rfl, hh.1, le_rfl⟩, hw.symm⟩
    ⟨((κ 0).1, (κ 0).2, η), ⟨rfl, rfl, hη.1, min_le_right _ _⟩, rfl⟩
  have hσ : ∀ s, ((τ.trans α) s : P.space.W) ∈ P.graph.above e ∩
      f.toDiffeomorph ⁻¹' Q.graph.above (e.map f.arc f.coupon) := by
    refine P.graph.trans_mem_above (fun s => ?_) fun s => ?_
    · obtain ⟨⟨_, _, z⟩, ⟨rfl : _ = _, rfl : _ = _, hz⟩, hs⟩ := hτ s
      exact hs ▸ ⟨P.graph.rise_mem_above e ha ⟨hz.1, hz.2.trans hh.2⟩, H z hz⟩
    · obtain ⟨s', -, hs⟩ := hα s
      exact hs ▸ ⟨P.graph.rise_mem_above e (hκ s').1 hη, H₁ η ⟨hη.1, min_le_left _ _⟩ s' trivial⟩
  refine ⟨y, f.mapCompl y, δ.trans (τ.trans α), (δ.trans (τ.trans α)).map f.mapCompl.continuous,
    (τ.trans α).symm.trans ρ, ((τ.trans α).map f.mapCompl.continuous).symm.trans ρ', ?_, ?_,
    fun _ => rfl, fun s => ⟨?_, ?_⟩, κ 1, (hκ 1).1, η, hη,
    (hκ 1).2.trans (by simp [RibbonGraph.line]), rfl,
    fun z hz => H₁ z ⟨hz.1, hz.2.trans (min_le_left _ _)⟩ 1 trivial⟩
  · exact trans_cancel _ _ _
  · rw [Path.map_trans]
    exact trans_cancel _ _ _
  · exact P.graph.trans_mem_above (α := (τ.trans α).symm) (fun s => (hσ _).1) (fun s => (hρ s).1) s
  · exact Q.graph.trans_mem_above (α := ((τ.trans α).map f.mapCompl.continuous).symm)
      (fun s => (hσ _).2) (fun s => (hρ s).2) s

theorem mapsTrackAt_iff {b : ℝ × ℝ} (hb : b ∈ Q.graph.face e') (hb₁ : b.1 ∈ Ioo (0 : ℝ) 1)
    (hb₂ : b.2 ∈ Ioo (0 : ℝ) 1) : f.MapsTrackAt b γ γ' ↔ f.MapsTrack γ γ' := by
  have hc := Q.graph.centre_mem_face e'
  have h : ((1 / 2 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by norm_num
  exact ⟨MapsTrackAt.of_mem f hb hb₁ hb₂ hc h h, MapsTrackAt.of_mem f hc h h hb hb₁ hb₂⟩

end GGraph.Iso

end FurtherTheory.GraphHQFT
