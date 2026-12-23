/-
Words of cables read as drawn cables in ribbon tubes.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.PlacedCable
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.RibbonPicture
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TurnedReading

/-!
# Readings of drawn cables

A framed tangle diagram without ends is read off the projection of a link.  The word of its cable
reads as the mirror image of the cable in a narrow ribbon tube of the mirrored link.

## Main definitions

* `FoamCat.IsTubeCrossing`: the crossing of two parallels at real places of a tube.
* `FoamCat.SlotsOver`: the slots around a crossing.

## Main results

* `FoamCat.StrandParameters.exists_wordReading_placedCable`: the reading.
* `FoamCat.IsTurnedPicture.exists_wordReading_tube`: the reading of a cable with a turn.
-/

noncomputable section

open Diagram Diagram.Layered Filter KhRTwo Set
open FoamCat.KirbyColour
open scoped Manifold Topology

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ}
  (S : StrandParameters T D δ) {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r}

/-- In the layer `j` the strands of the components `i` and `i'` cross, and there **the crossing `c`
of the drawn link is that of the parallels** at the real places `x` and `x'` of a tube, which they
pass at `θ` and `θ'`. -/
structure IsTubeCrossing (τ : Knot.Tube L) (Z : Canon.DrawnDiagram) (j : ℕ) (i i' : Fin r)
    (up up' : Bool) (x x' θ θ' : ℝ) (c : Fin Z.diagram.numCrossings) : Prop where
  exists_layer : ∃ p q o, T.layers[j]? = some (p, .cross (some i, up) (some i', up') o, q)
  abs_left : |θ - (S.cross j).1| < δ
  abs_right : |θ' - (S.cross j).2| < δ
  meets : planePoint (τ i (θ, (x : ℂ))) = planePoint (τ i' (θ', (x' : ℂ)))
  crossingPoint_eq : Z.drawing.crossingPoint c = planePoint (τ i (θ, (x : ℂ)))

/-- **The slots of the crossing `c`**, anticlockwise from `s` on, lie on the curves `α` and `β` of
the plane before the time `0` and on `α` and `β` after it. -/
def SlotsOver (Z : Canon.DrawnDiagram) (c : Fin Z.diagram.numCrossings) (s : Fin 4)
    (α β : ℝ → ℝ × ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), IsOver Z (.inl (c, s)) (α (-t)) ∧ IsOver Z (.inl (c, s + 1)) (β (-t)) ∧
    IsOver Z (.inl (c, s + 2)) (α t) ∧ IsOver Z (.inl (c, s + 3)) (β t)

/-- The projection of the points of a ribbon tube of a mirrored link at real places. -/
theorem planePoint_ribbonPoint_eq (hD : D.IsProjectionOf L) {τ : Knot.Tube L.mirror} {ε : ℝ}
    (hτ : τ.IsRibbon ε) (i : Fin r) (x θ : ℝ) :
    planePoint (ribbonPoint D (fun i t => L i t 2) i (-(ε * Real.arctan x)) θ) =
      planePoint (τ i (θ, (x : ℂ))) := by
  rw [← mirrorMap_ribbonPoint hD hτ, Knot.mirrorMap_apply]
  rfl

variable {S}

/-- The crossing of two parallels in a tube is one in the picture of the parallels. -/
theorem IsTubeCrossing.isMeeting (hD : D.IsProjectionOf L) {τ : Knot.Tube L.mirror} {ε : ℝ}
    (hτ : τ.IsRibbon ε) {m : Fin r → ℕ} {y : Fin r → ℕ → ℝ} {Z : Canon.DrawnDiagram} {j : ℕ}
    {i i' : Fin r} {up up' : Bool} {a b : ℕ} (ha : a < m i) (hb : b < m i') {θ θ' : ℝ}
    {c : Fin Z.diagram.numCrossings}
    (h : IsTubeCrossing S τ Z j i i' up up' (y i a) (y i' b) θ θ' c) :
    IsMeeting S Z m (fun i a => -(ε * Real.arctan (y i a))) j (laneIndex (m i) up a)
        (laneIndex (m i') up' b) c ∧
      ∀ s, IsMeetingSlot S Z (fun i t => L i t 2) m (fun i a => -(ε * Real.arctan (y i a))) c s →
        SlotsOver Z c s (fun t => planePoint (τ i (θ + upSign up * t, (y i a : ℂ))))
          fun t => planePoint (τ i' (θ' + upSign up' * t, (y i' b : ℂ))) := by
  obtain ⟨p, q, o, hl⟩ := h.exists_layer
  have h1 := planePoint_ribbonPoint_eq hD hτ
  have h2 : parallel (D i)
        (-(ε * Real.arctan (y i (laneIndex (m i) up (laneIndex (m i) up a))))) θ =
      parallel (D i')
        (-(ε * Real.arctan (y i' (laneIndex (m i') up' (laneIndex (m i') up' b))))) θ' := by
    rw [laneIndex_laneIndex up ha, laneIndex_laneIndex up' hb,
      ← planePoint_ribbonPoint_eq_iff (z := fun i t => L i t 2), h1, h1, h.meets]
  have h3 : Z.drawing.crossingPoint c = planePoint (ribbonPoint D (fun i t => L i t 2) i
      (-(ε * Real.arctan (y i (laneIndex (m i) up (laneIndex (m i) up a))))) θ) := by
    rw [laneIndex_laneIndex up ha, h.crossingPoint_eq, h1]
  refine ⟨⟨p, q, _, _, o, i, i', θ, θ', hl, rfl, rfl, laneIndex_lt up ha, laneIndex_lt up' hb,
    h.abs_left, h.abs_right, h2, h3⟩, fun s hs => ?_⟩
  have h4 := (hs j p q up up' o i i' _ _ θ θ' hl (laneIndex_lt up ha) (laneIndex_lt up' hb)
    h.abs_left h.abs_right h2 h3).2
  simp only [parallelTrack, laneIndex_laneIndex up ha, laneIndex_laneIndex up' hb, h1] at h4
  exact h4

/-- **Each crossing is that of two parallels.** -/
theorem IsParallelPicture.exists_isTubeCrossing (hD : D.IsProjectionOf L) {τ : Knot.Tube L.mirror}
    {ε ε₀ : ℝ} (hτ : τ.IsRibbon ε) {m : Fin r → ℕ} {y : Fin r → ℕ → ℝ} {Z : Canon.DrawnDiagram}
    {G : Fin r → ℕ → Set ℝ} (h : IsParallelPicture Z D (fun i t => L i t 2) ε₀ δ m
      (fun i a => -(ε * Real.arctan (y i a))) G) (c : Fin Z.diagram.numCrossings) :
    ∃ (j : ℕ) (i i' : Fin r) (up up' : Bool) (a b : ℕ) (θ θ' : ℝ), a < m i ∧ b < m i' ∧
      IsTubeCrossing S τ Z j i i' up up' (y i a) (y i' b) θ θ' c := by
  obtain ⟨⟨j, a, b⟩, p, q, ⟨_, up⟩, ⟨_, up'⟩, o, i, i', θ, θ', hl, rfl, rfl, ha, hb, hθ, hθ', he,
    hc⟩ := (h.existsUnique_isMeeting S c).exists
  have h1 := planePoint_ribbonPoint_eq hD hτ
  refine ⟨j, i, i', up, up', _, _, θ, θ', laneIndex_lt up ha, laneIndex_lt up' hb, ⟨p, q, o, hl⟩,
    hθ, hθ', ?_, ?_⟩
  · rw [← h1, ← h1]
    exact planePoint_ribbonPoint_eq_iff.2 he
  · rw [← h1]
    exact hc

/-- The place of the parallel number `a` of the component `i`, if there is one. -/
def placeAt {m : Fin r → ℕ} (x : Parallel m → ℝ) (i : Fin r) (a : ℕ) : ℝ :=
  if h : a < m i then x ⟨i, a, h⟩ else 0

theorem placeAt_of_lt {m : Fin r → ℕ} {x : Parallel m → ℝ} {i : Fin r} {a : ℕ} (h : a < m i) :
    placeAt x i a = x ⟨i, a, h⟩ :=
  dif_pos h

/-- **A drawn cable in a narrow ribbon tube** of a mirrored link is, mirrored, a picture of
parallels. -/
theorem isParallelPicture_placedCable (hD : D.IsProjectionOf L) {ε₀ : ℝ}
    (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ) {τ : Knot.Tube L.mirror} {ε : ℝ}
    (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀) {m : Fin r → ℕ} {x : Parallel m → ℝ} (hx : ArePlaces x)
    {X : DrawnLink} (hX : X.link.carrier = (placedCable τ hx).carrier) :
    IsParallelPicture (mirrorDrawn X) D (fun i t => L i t 2) ε₀ δ m
      (fun i a => -(ε * Real.arctan (placeAt x i a))) fun _ _ => ∅ := by
  refine isParallelPicture_mirrorDrawn hD hg hτ hε (fun i a b hab hb => ?_)
    (fun _ _ _ hθ => absurd hθ (notMem_empty _)) (fun i a ha θ _ => ?_) fun P hP => ?_
  · rw [placeAt_of_lt (hab.trans hb), placeAt_of_lt hb]
    exact hx _ _ rfl hab
  · rw [hX, mem_carrier_placedCable]
    exact ⟨⟨i, a, ha⟩, θ, by rw [placeAt_of_lt ha]⟩
  · rw [hX, mem_carrier_placedCable] at hP
    obtain ⟨⟨i, a⟩, θ, hP⟩ := hP
    exact ⟨i, a, a.2, _, θ, hP, Or.inl (placeAt_of_lt a.2).symm⟩

/-- **The word of a cable reads as the drawn cable** in a narrow ribbon tube of the mirrored link.
At the level `j` the parallel `a` of the strand number `s` lies where this parallel has the
parameter of the strand, and the crossing of two parallels is that piece of the grid of their
layer. -/
theorem StrandParameters.exists_wordReading_placedCable (S : StrandParameters T D δ)
    (hD : D.IsProjectionOf L) {ε₀ : ℝ} (hg : IsFamilyGrid D (fun i t => L i t 2) ε₀ δ)
    {τ : Knot.Tube L.mirror} {ε : ℝ} (hτ : τ.IsRibbon ε) (hε : 2 * ε ≤ ε₀) {m : Fin r → ℕ}
    {x : Parallel m → ℝ} (hx : ArePlaces x) {X : DrawnLink}
    (hX : X.link.carrier = (placedCable τ hx).carrier) :
    ∃ R : WordReading (cableWord T.layers (segmentBase T.layers m)) (mirrorDrawn X).diagram,
      (∀ (j s : ℕ) (i : Fin r) (up : Bool) (a : Fin (m i)), j ≤ T.layers.length →
        (levelWord [] T.layers j)[s]? = some (some i, up) → ∀ q,
          (R.LiesOn (cableLevel T.layers (segmentBase T.layers m) j,
              (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum +
                laneIndex (m i) up a) q ↔
            IsOver (mirrorDrawn X) q (planePoint (τ i (S.place (j, s), (x ⟨i, a⟩ : ℂ)))))) ∧
      ∀ (j : ℕ) (i i' : Fin r) (up up' : Bool) (a : Fin (m i)) (b : Fin (m i')) (θ θ' : ℝ)
        (c : Fin (mirrorDrawn X).diagram.numCrossings),
        IsTubeCrossing S τ (mirrorDrawn X) j i i' up up' (x ⟨i, a⟩) (x ⟨i', b⟩) θ θ' c →
          R.piece c = cableLevel T.layers (segmentBase T.layers m) j +
              (m i - 1 - laneIndex (m i) up a) * m i' + laneIndex (m i') up' b ∧
            SlotsOver (mirrorDrawn X) c (R.slot c)
              (fun t => planePoint (τ i (θ + upSign up * t, (x ⟨i, a⟩ : ℂ))))
              fun t => planePoint (τ i' (θ' + upSign up' * t, (x ⟨i', b⟩ : ℂ))) := by
  have hy : ∀ (i : Fin r) (a : Fin (m i)), x ⟨i, a⟩ = placeAt x i a := fun i a =>
    (placeAt_of_lt a.2).symm
  simp only [hy]
  obtain ⟨R, h1, h2, h3⟩ := (isParallelPicture_placedCable hD hg hτ hε hx hX).exists_wordReading S
  refine ⟨R, fun j s i up a hj hs q => ?_, fun j i i' up up' a b θ θ' c hc => ?_⟩
  · rw [h2 j s i up a hj hs a.2 q, planePoint_ribbonPoint_eq hD hτ]
  · obtain ⟨h4, h5⟩ := hc.isMeeting hD hτ a.2 b.2
    obtain ⟨p, q, o, hl⟩ := hc.exists_layer
    exact ⟨h3 j _ _ c p q _ _ o hl h4, h5 _ (h1 c)⟩

/-- **The word of a cable with a turn reads as a drawn link** in a narrow ribbon tube of the
mirrored link, whose parallels `g` and `g + 1` of the component `i₀` turn back at the marked
point. -/
theorem IsTurnedPicture.exists_wordReading_tube (hD : D.IsProjectionOf L) {τ : Knot.Tube L.mirror}
    {ε ε₀ : ℝ} (hτ : τ.IsRibbon ε) {m : Fin r → ℕ} {y : Fin r → ℕ → ℝ} {Z : Canon.DrawnDiagram}
    {M : TangleMarking T} {i₀ : Fin r} {g : ℕ} (h : IsTurnedPicture Z D (fun i t => L i t 2) ε₀ δ m
      (fun i a => -(ε * Real.arctan (y i a))) i₀ g (S.place (M.point i₀)))
    (hM : ∀ j a b, D.IsCrossingParam i₀ j a b → ∃ a', IsExit S i₀ a' (M.point i₀)) {up : Bool}
    (hup : (levelWord [] T.layers (M.point i₀).1)[(M.point i₀).2]? = some (some i₀, up)) :
    let μ := segmentBase T.layers m
    let l₀ := cableLevel T.layers μ (M.point i₀).1
    let offset (j s : ℕ) := (((levelWord [] T.layers j).take s).map fun x => cableBase m x.1).sum
    let p₀ := offset (M.point i₀).1 (M.point i₀).2 + if up then g else m i₀ - 2 - g
    ∃ R : WordReading ((cableWord T.layers μ).take l₀ ++ [.cap p₀, .cup p₀] ++
        (cableWord T.layers μ).drop l₀) Z.diagram,
      (∀ (j s : ℕ) (i : Fin r) (b : Bool) (a : ℕ),
        (levelWord [] T.layers j)[s]? = some (some i, b) → a < m i → ∀ q,
          (j ≤ (M.point i₀).1 →
            (R.LiesOn (cableLevel T.layers μ j, offset j s + laneIndex (m i) b a) q ↔
              IsOver Z q (planePoint
                (τ i (turnPlace S (M.point i₀) up (j, s), (y i a : ℂ)))))) ∧
          ((M.point i₀).1 ≤ j → j ≤ T.layers.length →
            (R.LiesOn (cableLevel T.layers μ j + 2, offset j s + laneIndex (m i) b a) q ↔
              IsOver Z q (planePoint
                (τ i (turnPlace S (M.point i₀) (!up) (j, s), (y i a : ℂ))))))) ∧
      ∀ (j : ℕ) (i i' : Fin r) (b b' : Bool) (a a' : ℕ) (θ θ' : ℝ)
        (c : Fin Z.diagram.numCrossings), a < m i → a' < m i' →
        IsTubeCrossing S τ Z j i i' b b' (y i a) (y i' a') θ θ' c →
          R.piece c = cableLevel T.layers μ j + (if j < (M.point i₀).1 then 0 else 2) +
              (m i - 1 - laneIndex (m i) b a) * m i' + laneIndex (m i') b' a' ∧
            SlotsOver Z c (R.slot c) (fun t => planePoint (τ i (θ + upSign b * t, (y i a : ℂ))))
              fun t => planePoint (τ i' (θ' + upSign b' * t, (y i' a' : ℂ))) := by
  obtain ⟨R, h1, h2, h3⟩ := h.exists_wordReading hM hup
  refine ⟨R, fun j s i b a hs ha q => ?_, fun j i i' b b' a a' θ θ' c ha ha' hc => ?_⟩
  · simpa only [planePoint_ribbonPoint_eq hD hτ] using h2 j s i b a hs ha q
  · obtain ⟨h4, h5⟩ := hc.isMeeting hD hτ ha ha'
    obtain ⟨p, q, o, hl⟩ := hc.exists_layer
    exact ⟨h3 j _ _ c p q _ _ o hl h4, h5 _ (h1 c)⟩

end FoamCat

end
