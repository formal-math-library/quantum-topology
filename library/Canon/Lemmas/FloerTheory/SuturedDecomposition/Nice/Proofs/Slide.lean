/-
A handleslide of the map of a stage.
-/
import Canon.Bridge.Proofs.Sutured.Nice.StageSystem
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.Slide.MapIso
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Nice.Proofs.Slide.SlidStage

/-!
# A slide in a stage

A slide of the map of a polygonal stage, of a free edge over a free circle, is made by a
handleslide of the circles of one family in the surface, off the completed edges of that family:
there is a polygonal stage with the slid map.  This is the handleslide of the algorithm of
Juhász, Theorem 6.4.

## Main results

* `FarFloer.Sutured.exists_stage_slide`.
-/

noncomputable section

open Set Function Topology
open Sutured Sutured.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem
open scoped Manifold ContDiff

namespace FarFloer.Sutured

attribute [local implicit_reducible] CurveFrame.toSquareMap SquareMap.slide LineMap.slideOver

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {F : Frame M} {Q : DecomposingSurface γ → Prop}

/-- **A slide in a stage.**  A slide of the map of a polygonal stage leads to a polygonal stage
with the slid map, if moved surfaces keep the property. -/
theorem exists_stage_slide (hQ : IsMoveInvariant Q) (hγ : γ.IsBalanced) (s : Stage F Q)
    (c : Bool) {L L' : LineMap} (hs : s.IsPolygonal) (hiso : Nonempty ((s.lineMapOf c).Iso L))
    (hb : BetaSlide L L') :
    ∃ s' : Stage F Q, s'.IsPolygonal ∧ Nonempty ((s'.lineMapOf c).Iso L') := by
  obtain ⟨k, H, G, hcirc, hw0, hoff, hmk⟩ := s.exists_system c
  obtain ⟨g0⟩ := s.nonempty_systemIso c G rfl (fun a i => hcirc a i) hmk
  obtain ⟨g⟩ := hiso
  obtain ⟨L1, hb1, ⟨g1⟩⟩ := exists_betaSlide_of_iso (g0.symm.trans g) hb
  rcases hb1 with ⟨h, free, free_side⟩
  rename_i t e
  have hβ : ∀ l, H.beta l = range (s.fine.curve c l) := fun l => by
    have := hcirc false l
    rwa [Bool.false_xor] at this
  have hadd : s.addedUnion c ⊆ H.betaUnion := fun z hz => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨_, (hβ _).symm ▸ (s.range_natAdd c l).symm ▸ hl⟩
  set O := F.surface \ s.addedUnion c
  -- free circles are circles of the diagram
  have hfree : ∀ d : H.Dart, (d.1 : F.Closed) ∉ s.addedUnion c →
      ∃ i₀, (G.sideOf false d).1 = Fin.castAdd F.num i₀ ∧ H.beta (G.sideOf false d).1 ⊆ O := by
    intro d hd
    obtain ⟨i, u, σ, v, hdat⟩ := G.exists_dartAt false d
    rw [hdat.sideOf_eq]
    have hmem : (d.1 : F.Closed) ∈ range (s.fine.curve c i) := by
      rw [← hβ, hdat.1]
      exact G.core_mem_circle false i u
    obtain ⟨i₀, rfl⟩ := s.exists_eq_castAdd hmem hd
    refine ⟨i₀, rfl, fun z hz => ?_⟩
    rw [hβ] at hz
    exact ⟨s.range_castAdd_subset c i₀ hz, fun hm => hd ((s.mem_addedUnion_iff hmem hz).2 hm)⟩
  obtain ⟨i₀, hi₀, htO⟩ := hfree t free
  obtain ⟨j₀, hj₀, heO⟩ := hfree e (free_side e (SquareMap.self_mem_side e))
  have hside : ∀ x ∈ G.toSquareMap.side e,
      H.regionSet (dartRegion G.isTransverse x) ⊆ O := fun x hx z hz => by
    refine ⟨subset_closure.trans
      (not_not.1 (mt (hmk x).2 (h.not_marked_side x hx))) hz, fun hm => ?_⟩
    exact regionSet_subset_complement _ hz (Or.inr (hadd hm))
  obtain ⟨site, G₁, t', e', hte, hsrc, hover, hends, hsub⟩ :=
    exists_site_in hw0 h (F.isOpen_surface.sdiff (s.isClosed_addedUnion c)) htO heO hside
  -- the slide named by the ends of the site
  obtain ⟨h', ⟨g2⟩⟩ : ∃ h' : G₁.toSquareMap.CanSlide t' e', Nonempty (LineMap.Iso
      ((⟨G₁.toSquareMap, fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion (!c),
        fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion c⟩ : LineMap).slideOver h')
      ((⟨G.toSquareMap, fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion (!c),
        fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion c⟩ : LineMap).slideOver h)) := by
    let I := frameIso G G₁ (A := fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion (!c))
      (B := fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion c)
      (A' := fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion (!c))
      (B' := fun d : H.Dart => (d.1 : F.Closed) ∈ s.addedUnion c)
      (fun _ => Iff.rfl) fun _ => Iff.rfl
    rcases hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(squareIso I).canSlide h, ⟨(slideOverIso I h).symm⟩⟩
    · exact ⟨(squareIso I).canSlide h.sB,
        ⟨((slideOverSwapIso h).trans (slideOverIso I h.sB)).symm⟩⟩
  have hdisc : ∀ z ∈ H.complement, closure (connectedComponentIn H.complement z) ⊆ F.surface →
      Nonempty (connectedComponentIn H.complement z ≃ₜ Metric.ball (0 : ℂ) 1) := fun z hz hcl => by
    rw [hoff] at hz hcl ⊢
    exact hs.disc z hz hcl
  have hin : IsSlideIn site G₁ t' e' F.surface :=
    ⟨hends, h', hmk, hdisc, hsub.trans sdiff_subset⟩
  -- the stage
  obtain ⟨s', ρ, hcirc'⟩ := exists_slid_stage hQ hγ G hcirc site (hsrc ▸ hi₀) (hover ▸ hj₀) hsub
  obtain ⟨k', H₂, G₂, hcirc₂, -, hoff₂, hmk₂⟩ := s'.exists_system c
  obtain ⟨g3⟩ := s'.nonempty_systemIso c G₂ rfl (fun a i => hcirc₂ a i) hmk₂
  have hc : ∀ a i, site.slidSystem.circle a i = H₂.circle a (ρ a i) := fun a i =>
    (hcirc' a i).trans (hcirc₂ a _).symm
  obtain ⟨g4⟩ := nonempty_slideIso hin G₂ ρ hc hmk₂
    (A := (· ∈ s.addedUnion (!c))) (B := (· ∈ s.addedUnion c))
    (fun i p hp q hq => by
      have hi := hcirc true i
      rw [Bool.true_xor] at hi
      exact s.mem_addedUnion_iff (hi.subset hp) (hi.subset hq))
    (fun p hp => (hsub hp).2)
  refine ⟨s', ⟨?_, ?_⟩, ⟨((g3.trans g4.symm).trans g2).trans g1⟩⟩
  -- every circle is crossed
  · have hcross : ∀ b l, ∃ p ∈ site.slidSystem.crossings, p ∈ site.slidSystem.circle b l := by
      intro b l
      obtain ⟨θ, hθ⟩ := hs.exists_crossing (Bool.xor b c) l
      set p := s.fine.path (Bool.xor b c) l θ
      have hp : p ∈ H.circle b l := by
        rw [hcirc]
        exact ⟨_, rfl⟩
      have hpc : p ∈ H.crossings := by
        have hin' : ∀ d, p ∈ H.circleUnion d := fun d => by
          have hu : p ∈ s.fine.union (Bool.xor d c) := by
            cases Bool.xor d c
            exacts [hθ.1, hθ.2]
          obtain ⟨l', hl'⟩ := mem_iUnion.1 hu
          exact mem_iUnion.2 ⟨l', by rw [hcirc]; exact hl'⟩
        exact ⟨hin' true, hin' false⟩
      have hpc' : p ∈ site.slidSystem.crossings := (site.crossings_slidSystem p).2 (Or.inl hpc)
      refine ⟨p, hpc', ?_⟩
      cases b
      · obtain ⟨l', hl'⟩ := mem_iUnion.1 hpc'.2
        suffices hll : l' = l by rwa [hll] at hl'
        by_contra hne
        simp only [SlideSite.slidSystem, beta_triple] at hl'
        by_cases hls : l' = site.src
        · subst hls
          rw [update_self] at hl'
          exact Set.disjoint_left.1 (site.disjoint_slidCircle_beta (G.disjoint false) (Ne.symm hne))
            hl' hp
        · rw [update_of_ne hls] at hl'
          exact Set.disjoint_left.1 (G.disjoint false hne) hl' hp
      · exact hp
    intro b l
    obtain ⟨l₀, rfl⟩ := (ρ (Bool.xor b c)).surjective l
    obtain ⟨p, hp, hpl⟩ := hcross (Bool.xor b c) l₀
    have hin' : ∀ d, p ∈ s'.fine.union (Bool.xor d c) := fun d => by
      have hu : p ∈ site.slidSystem.circleUnion d := by
        cases d
        exacts [hp.2, hp.1]
      obtain ⟨l', hl'⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨_, hcirc' d l' ▸ hl'⟩
    rw [hcirc', Bool.xor_assoc, Bool.xor_self, Bool.xor_false] at hpl
    obtain ⟨z, rfl⟩ := hpl
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨θ, by simpa [FloerAnalysis.Cells.CurvePair.path] using hin' c,
      by simpa [FloerAnalysis.Cells.CurvePair.path] using hin' (!c)⟩
  -- the regions in the surface are discs
  · have hoff' : s'.fine.off = site.slidSystem.complement := by
      rw [← hoff₂]
      show (H₂.circleUnion true ∪ H₂.circleUnion false)ᶜ =
        (site.slidSystem.circleUnion true ∪ site.slidSystem.circleUnion false)ᶜ
      rw [circleUnion_renumber ρ hc, circleUnion_renumber ρ hc]
    intro q hq hcl
    have hreg : s'.fine.regionOf q = connectedComponentIn site.slidSystem.complement q :=
      congrArg (connectedComponentIn · q) hoff'
    rw [hreg] at hcl ⊢
    exact hin.disc_slid (hoff' ▸ hq) hcl

end FarFloer.Sutured

end
