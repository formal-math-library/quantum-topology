/-
Triangle domains of a glued surface read on one piece from its far points.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.FloerTheory.BorderedPairing.PieceDomain
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Window
import Canon.Lemmas.FloerAnalysis.HS.Collapse

/-!
# Triangles seen on a piece

In the regions of a piece fix far points and paths between them, and at each crossing its window.
A closed set that misses their compact union, as small translates of one of the families do on
the piece, is invisible there: a function with the jumps of a triangle gives a function on the
regions of the piece with the corners of the first vertex and of the windows of the last.

## Main results

* `FloerTheory.BorderedUniqueness.exists_collapse`: the compact set, the windows and the function.
-/

open scoped Manifold Topology
open Set Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis BorderedFloer
open BorderedFloer.Gluing FloerTheory.BorderedPairing
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {d : ℕ} {a b : Fin d → Circle → Y}
  {e : OpenPartialHomeomorph H.Surface Y} {L U : Set Y} {A B : Set H.Surface}

open Classical in
/-- **A triangle seen on a piece.**  The two families `a`, `b` have on the piece the traces `A`,
`B`, the two sets of curves of the diagram in one of the orders.  For finitely many points `E` off
the curves there are a compact set in the piece off `b` and neighbourhoods of the crossings such
that a function with edge jumps across `a`, the third closed set missing the compact set, gives a
function on the regions of the piece with values among its own, its values at `E`, and the
corners of the first tuple less those of the windows that the last meets. -/
theorem exists_collapse (he : IsPieceOf H e L U) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hab : Crosses a b)
    (hA : ∀ p ∉ H.endChart.symm '' ball 0 (1 / 2), (e p ∈ circleSet a ↔ p ∈ A))
    (hB : ∀ p ∉ H.endChart.symm '' ball 0 (1 / 2), (e p ∈ circleSet b ↔ p ∈ B))
    (hAB : A ∪ B = H.alphaSet ∪ H.betaSet) (hAB' : A ∩ B = H.alphaSet ∩ H.betaSet)
    {E : Set H.Surface} (hE : E.Finite) (hEoff : ∀ p ∈ E, p ∉ H.alphaSet ∪ H.betaSet) :
    ∃ (K : Set Y) (V : H.Surface → Set Y), IsCompact K ∧
      K ⊆ e '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∧ Disjoint K (circleSet b) ∧
      (∀ p ∈ H.alphaSet ∩ H.betaSet, IsOpen (V p) ∧ e p ∈ V p ∧
        V p ⊆ e '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ ∧
        ∀ p' ∈ H.alphaSet ∩ H.betaSet, e p' ∈ closure (V p) → p' = p) ∧
      ∀ C, IsClosed C → Disjoint C K → ∀ f : Y → ℤ,
        (∀ u ∈ (circleSet a ∪ circleSet b ∪ C)ᶜ,
          ∀ u' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ C)ᶜ u, f u' = f u) →
        ∀ x v : SymmetricProductSpace Y d, HS.HasEdgeJumps f a (circleSet b ∪ C) x v →
          (∀ z ∈ points x, z ∈ circleSet b) → (∀ z ∈ points v, z ∈ C) →
          ∃ n : H.Surface → ℤ,
            (∀ p ∉ H.alphaSet ∪ H.betaSet,
              ∀ p' ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ p, n p' = n p) ∧
            (∀ p ∉ H.alphaSet ∪ H.betaSet,
              ∃ q ∈ (circleSet a ∪ circleSet b ∪ C)ᶜ, n p = f q) ∧
            (∀ p ∈ E, n p = f (e (radialPush H p))) ∧
            ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ Ψ : OpenPartialHomeomorph H.Surface ℂ,
              IsStraightening 1 p Ψ ∧
              (∀ z ∈ Ψ.source, (z ∈ A ↔ (Ψ z).im = 0) ∧ (z ∈ B ↔ (Ψ z).re = 0)) ∧
              CornerChart.alternatingSum n (CornerChart.onUniv Ψ) =
                (if e p ∈ points x then 1 else 0) -
                  if ∃ z ∈ points v, z ∈ V p then 1 else 0 := by
  set O := (H.endChart.symm '' closedBall (0 : ℂ) (1 / 2))ᶜ with hOdef
  have hO : IsOpen O := (isClosed_disc H).isOpen_compl
  have hd : ∀ z ∈ O, z ∉ H.endChart.symm '' ball 0 (1 / 2) := fun z hz h =>
    hz (image_mono ball_subset_closedBall h)
  have hOe : O ⊆ e.source := fun z hz => he.mem_source z (hd z hz)
  have hOimg : e '' O ⊆ e '' (H.endChart.symm '' ball 0 (1 / 2))ᶜ :=
    image_mono fun z hz => hd z hz
  have hmemO : ∀ p ∈ H.alphaSet ∩ H.betaSet, p ∈ O := fun p hp =>
    notMem_disc H (notMem_source_of_crossing hp) (closedBall_subset_ball (by norm_num))
  have : Nonempty (OpenPartialHomeomorph Y ℂ) := ⟨chartAt ℂ (e H.puncture)⟩
  have hcross : ∀ p ∈ H.alphaSet ∩ H.betaSet, e p ∈ circleSet a ∩ circleSet b := fun p hp => by
    have hp' : p ∈ A ∩ B := hAB' ▸ hp
    exact ⟨(hA p (hd p (hmemO p hp))).2 hp'.1, (hB p (hd p (hmemO p hp))).2 hp'.2⟩
  have hfin : (H.alphaSet ∩ H.betaSet).Finite := by
    refine Set.Finite.of_finite_image ((finite_curves_inter ha hb hab).subset ?_)
      (e.injOn.mono fun p hp => hOe (hmemO p hp))
    rintro _ ⟨p, hp, rfl⟩
    exact hcross p hp
  -- the windows of the crossings, each in a closed neighbourhood without other crossings
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace ℂ Y
  have hN : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∃ N ∈ 𝓝 (e p), IsClosed N ∧
      N ⊆ (e '' ((H.alphaSet ∩ H.betaSet) \ {p}))ᶜ := fun p hp =>
    exists_mem_nhds_isClosed_subset <| ((hfin.sdiff (t := {p})).image e).isClosed.compl_mem_nhds
      fun ⟨p', hp', h⟩ => hp'.2 (e.injOn (hOe (hmemO p' hp'.1)) (hOe (hmemO p hp)) h)
  choose! N hNn hNc hNp using hN
  choose! Ψ V W hΨ hax hΨW hVo hpV hVW hWc hWW hWb hsum using
    fun p (hp : p ∈ H.alphaSet ∩ H.betaSet) =>
    exists_window ha hb hab (hcross p hp)
      (Filter.inter_mem ((e.isOpen_image_of_subset_source hO hOe).mem_nhds
        (mem_image_of_mem e (hmemO p hp))) (hNn p hp))
  -- the middles of the quarters, read in the piece
  have hT : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∀ j,
      (Ψ p).symm '' HeegaardFloer.sector j ⊆ e '' (O \ (H.alphaSet ∪ H.betaSet)) := by
    rintro p hp j _ ⟨z, hz, rfl⟩
    have hzt : z ∈ (Ψ p).target := (hΨ p hp).target_eq ▸ sector_subset_ball j hz
    obtain ⟨y, hy, hye⟩ := (hΨW p hp ((Ψ p).map_target hzt)).1
    have hoff := (CornerChart.isCrossingChart_onUniv (hΨ p hp).target_eq (hΨ p hp).mem_source
      (hΨ p hp).map_self (hax p hp)).cornerSet_subset j ⟨z, hz, rfl⟩
    simp only [CornerChart.onUniv_symm_apply] at hoff
    refine ⟨y, ⟨hy, fun h => hoff.2 ?_⟩, hye⟩
    rw [← hye]
    rw [← hAB] at h
    exact h.imp (hA y (hd y hy)).2 (hB y (hd y hy)).2
  set mid : H.Surface → ZMod 4 → H.Surface := fun p j =>
    e.symm (quadrantPoint (CornerChart.onUniv (Ψ p)) j) with hmiddef
  have hmid : ∀ p ∈ H.alphaSet ∩ H.betaSet, ∀ j, mid p j ∈ O \ (H.alphaSet ∪ H.betaSet) ∧
      e (mid p j) = quadrantPoint (CornerChart.onUniv (Ψ p)) j := by
    intro p hp j
    obtain ⟨y, hy, hye⟩ := hT p hp j ⟨_, CornerChart.middle_mem_sector j, rfl⟩
    have he' : quadrantPoint (CornerChart.onUniv (Ψ p)) j = e y := hye.symm
    simp only [hmiddef, he', e.left_inv (hOe hy.1), and_true]
    exact hy
  obtain ⟨R, hR, hRoff, hRmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H
  set Q := R ∪ E ∪ ⋃ p ∈ H.alphaSet ∩ H.betaSet, range (mid p) with hQdef
  have hQfin : Q.Finite := (hR.union hE).union (hfin.biUnion fun p _ => finite_range _)
  have hQT : Q ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := by
    rintro z ((hz | hz) | hz)
    · exact disjoint_left.1 hRoff hz
    · exact hEoff z hz
    · obtain ⟨p, hp, j, rfl⟩ := mem_iUnion₂.1 hz
      exact (hmid p hp j).1.2
  have : LocallyPathConnectedSpace H.Surface := ChartedSpace.locallyPathConnectedSpace ℂ H.Surface
  obtain ⟨K₀, hK₀c, hK₀T, hQK, hjoin⟩ := HS.exists_isCompact_joining
    ((DomainFiniteness.isClosed_alphaSet H).union
      (DomainFiniteness.isClosed_betaSet H)).isOpen_compl hQfin hQT
  -- the push of the piece
  have hne : ∀ z ∈ (H.alphaSet ∪ H.betaSet)ᶜ, z ≠ H.puncture := fun z hz h =>
    hz (.inl (h ▸ .inl (.inl rfl)))
  have hcont : ContinuousOn (fun z => e (radialPush H z)) (H.alphaSet ∪ H.betaSet)ᶜ :=
    e.continuousOn.comp ((continuousOn_radialPush H).mono hne)
      fun z hz => he.mem_source _ (radialPush_notMem H z (hne z hz))
  have hoff : ∀ {z}, z ∉ H.alphaSet ∪ H.betaSet →
      e (radialPush H z) ∉ circleSet a ∪ circleSet b := fun {z} hz => by
    have hpd := radialPush_notMem H z (hne z hz)
    rw [mem_union, hA _ hpd, hB _ hpd, ← mem_union, hAB]
    exact restrict_notMem H (OpenPartialHomeomorph.refl _) (L := H.alphaSet) (U := H.betaSet)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) hz
  refine ⟨(fun z => e (radialPush H z)) '' K₀ ∪ ⋃ p ∈ H.alphaSet ∩ H.betaSet, W p, V,
    (hK₀c.image_of_continuousOn (hcont.mono hK₀T)).union (hfin.isCompact_biUnion hWc), ?_, ?_,
    fun p hp => ⟨hVo p hp, hpV p hp, (hVW p hp).trans (inter_subset_left.trans hOimg),
      fun p' hp' h => by_contra fun hne => hNp p hp
        ((hNc p hp).closure_subset_iff.2 ((hVW p hp).trans inter_subset_right) h)
        ⟨p', ⟨hp', hne⟩, rfl⟩⟩, ?_⟩
  · refine union_subset ?_ (iUnion₂_subset fun p hp =>
      (hWW p hp).trans (inter_subset_left.trans hOimg))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, radialPush_notMem H z (hne z (hK₀T hz)), rfl⟩
  · refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, disjoint_iUnion₂_left.2 hWb⟩
    rintro _ ⟨z, hz, rfl⟩ h
    exact hoff (hK₀T hz) (.inr h)
  intro C hC hCK f hf x v hj hxb hvC
  have hCK₀ : ∀ z ∈ K₀, e (radialPush H z) ∈ (circleSet a ∪ circleSet b ∪ C)ᶜ := fun z hz =>
    not_or.2 ⟨hoff (hK₀T hz), disjoint_right.1 hCK (.inl (mem_image_of_mem _ hz))⟩
  set g : H.Surface → ℤ := fun z => f (e (radialPush H z)) with hgdef
  set D := {z | e (radialPush H z) ∈ C} with hDdef
  have hg : ∀ u ∈ (H.alphaSet ∪ H.betaSet)ᶜ \ D,
      ∀ u' ∈ connectedComponentIn ((H.alphaSet ∪ H.betaSet)ᶜ \ D) u, g u' = g u := by
    intro u hu u' hu'
    refine hf _ (not_or.2 ⟨hoff hu.1, hu.2⟩) _ ?_
    refine (isPreconnected_connectedComponentIn.image _ (hcont.mono
      ((connectedComponentIn_subset _ _).trans sdiff_subset))).subset_connectedComponentIn
      ⟨u, mem_connectedComponentIn hu, rfl⟩ ?_ ⟨u', hu', rfl⟩
    rintro _ ⟨z, hz, rfl⟩
    have h := connectedComponentIn_subset _ _ hz
    exact not_or.2 ⟨hoff h.1, h.2⟩
  obtain ⟨n, hnQ, hn, hval⟩ := HS.exists_extension g
    (fun p hp => (hRmeet p hp).elim fun z hz => ⟨z, hz.2, .inl (.inl hz.1)⟩) hQT
    (hjoin D (disjoint_left.2 fun z hz hzK => hCK₀ z hzK (.inr hz))) hg
  refine ⟨n, hn, fun p hp => ?_, fun p hp => hnQ (.inl (.inr hp)), fun p hp => ?_⟩
  · obtain ⟨z, hz, hpz⟩ := hval p hp
    exact ⟨_, hCK₀ z (hQK hz), hpz⟩
  -- the corners
  obtain ⟨Φ, hΦ, haxΦ, hq⟩ := exists_straightening_image e.symm he.holomorphic_symm
    (by rw [OpenPartialHomeomorph.symm_symm]; exact he.holomorphic)
    (e.isOpen_image_of_subset_source hO hOe) (by
      rintro _ ⟨y, hy, rfl⟩
      exact e.map_source (hOe hy))
    (A := circleSet a) (B := circleSet b) (L := A) (U := B) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [e.left_inv (hOe hy)]
      exact (hA y (hd y hy)).symm) (by
      rintro _ ⟨y, hy, rfl⟩
      rw [e.left_inv (hOe hy)]
      exact (hB y (hd y hy)).symm)
    (mem_image_of_mem e (hmemO p hp)) (hΨ p hp) (hax p hp)
  rw [e.left_inv (hOe (hmemO p hp))] at hΦ
  refine ⟨Φ, hΦ, haxΦ, ?_⟩
  have hquad : ∀ j, n (quadrantPoint (CornerChart.onUniv Φ) j) =
      f (quadrantPoint (CornerChart.onUniv (Ψ p)) j) := by
    intro j
    obtain ⟨w, ⟨hw, -⟩, hwΦ⟩ := hq j
    rw [← apply_eq_of_mem_cornerSet (n := n) (A := A) (B := B) (by rw [hAB]; exact hn)
      (CornerChart.isCrossingChart_onUniv hΦ.target_eq hΦ.mem_source hΦ.map_self haxΦ) hwΦ]
    have hsub : e.symm '' ((Ψ p).symm '' HeegaardFloer.sector j) ⊆
        (H.alphaSet ∪ H.betaSet)ᶜ := by
      rintro _ ⟨_, hy, rfl⟩
      obtain ⟨y, hy', rfl⟩ := hT p hp j hy
      rw [e.left_inv (hOe hy'.1)]
      exact hy'.2
    have hpre : IsPreconnected (e.symm '' ((Ψ p).symm '' HeegaardFloer.sector j)) := by
      refine IsPreconnected.image ?_ _ (e.continuousOn_symm.mono ?_)
      · exact (convex_sector j).isPreconnected.image _ ((Ψ p).continuousOn_symm.mono
          ((hΨ p hp).target_eq ▸ sector_subset_ball j))
      · intro y hy
        obtain ⟨z, hz, rfl⟩ := hT p hp j hy
        exact e.map_source (hOe hz.1)
    have hw' : e.symm w ∈ e.symm '' ((Ψ p).symm '' HeegaardFloer.sector j) :=
      mem_image_of_mem _ (by
        obtain ⟨z, hz, rfl⟩ := hw
        exact ⟨z, hz, rfl⟩)
    rw [hn _ (hQT (.inr (mem_iUnion₂.2 ⟨p, hp, j, rfl⟩))) (e.symm w)
      (hpre.subset_connectedComponentIn (mem_image_of_mem _
        ⟨_, CornerChart.middle_mem_sector j, rfl⟩) hsub hw'),
      hnQ (.inr (mem_iUnion₂.2 ⟨p, hp, j, rfl⟩))]
    simp only [hgdef]
    rw [radialPush_of_notMem H (hd _ (hmid p hp j).1.1), (hmid p hp j).2]
  rw [← hsum p hp C hC (hCK.mono_right
    ((subset_biUnion_of_mem (u := W) hp).trans subset_union_right)) f hf x v hj hxb hvC]
  simp only [CornerChart.alternatingSum, hquad]

end FloerTheory.BorderedUniqueness

end
