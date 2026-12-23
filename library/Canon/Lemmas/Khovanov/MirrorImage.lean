import Canon.Topology.Knot.Khovanov.Mirror

/-!
# The mirror image of a link diagram: first properties

The mirror image `D!` of a plane diagram `D` has the image, the crossings and the velocities of
`D`, the over and under branches exchanged and the crossing signs negated; mirroring twice gives
`D` back, and `D!` presents the mirror image of a link that `D` presents.
-/

namespace Khovanov.PlaneDiagram

variable (D : PlaneDiagram)

/-- The mirror image has the same plane image. -/
theorem mirrorImage_image : D.mirrorImage.image = D.image := rfl

/-- The mirror image has the same crossings. -/
theorem mirrorImage_crossings : D.mirrorImage.crossings = D.crossings := by
  ext x
  constructor
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    exact ⟨i, j, s, t, hs, ht, fun e => hne (congrArg (fun p : (ℝ × ℝ) × ℝ => (p.1, -p.2)) e)⟩
  · rintro ⟨i, j, s, t, hs, ht, hne⟩
    refine ⟨i, j, s, t, hs, ht, fun e => hne ?_⟩
    have h1 := congrArg Prod.fst e
    have h2 := congrArg Prod.snd e
    exact Prod.ext h1 (neg_injective h2)

/-- At each crossing the over and under branches are exchanged. -/
theorem isCrossing_mirrorImage {x : ℝ × ℝ} {i j : Fin D.n} {p q : ℝ} :
    D.mirrorImage.IsCrossing x j q i p ↔ D.IsCrossing x i p j q := by
  constructor
  · rintro ⟨hq, hp, hlt⟩
    exact ⟨hp, hq, neg_lt_neg_iff.1 hlt⟩
  · rintro ⟨hp, hq, hlt⟩
    exact ⟨hq, hp, neg_lt_neg_iff.2 hlt⟩

/-- Each crossing of the mirror image, read with its own over branch, has the opposite sign. -/
theorem crossingSign_mirrorImage (i j : Fin D.n) (p q : ℝ) :
    D.mirrorImage.crossingSign j q i p = -D.crossingSign i p j q := by
  change SignType.sign _ = -SignType.sign _
  rw [← Left.sign_neg]
  congr 1
  change (D.velocity j q).1 * (D.velocity i p).2 - (D.velocity j q).2 * (D.velocity i p).1 =
    -((D.velocity i p).1 * (D.velocity j q).2 - (D.velocity i p).2 * (D.velocity j q).1)
  ring

/-- Mirroring twice gives the diagram back. -/
theorem mirrorImage_mirrorImage : D.mirrorImage.mirrorImage = D := by
  obtain ⟨n, f, _, _, _, _, _, _, _⟩ := D
  simp only [mirrorImage, neg_neg, Prod.mk.eta]

/-- The reflection of `ℝ³` in the plane `x₂ = 0` negates the height of a point. -/
theorem mirrorMap_spacePoint (p : (ℝ × ℝ) × ℝ) :
    ParametrizedKnot.mirrorMap (spacePoint p) = spacePoint (p.1, -p.2) := by
  ext k
  fin_cases k
  · simp [ParametrizedKnot.mirrorMap, spacePoint]
  · simp [ParametrizedKnot.mirrorMap, spacePoint]
  · simp [ParametrizedKnot.mirrorMap, spacePoint]
    ring

/-- If `D` traces the link `L`, then `D!` traces the mirror image of `L`. -/
theorem Traces.mirrorImage {L : ParametrizedLink D.n} (hL : D.Traces L) :
    D.mirrorImage.Traces L.mirror := fun i t => by
  change ParametrizedKnot.mirrorMap (L.toFun (i, _)) = _
  rw [hL i t, mirrorMap_spacePoint]
  rfl

/-- If `D` presents the link `L`, then `D!` presents the mirror image of `L`. -/
theorem Presents.mirrorImage {L : ParametrizedLink D.n} (hL : D.Presents L) :
    D.mirrorImage.Presents L.mirror := by
  obtain ⟨L₀, h₀, hiso⟩ := hL
  exact ⟨L₀.mirror, Traces.mirrorImage D h₀, hiso.mirror⟩

/-- If `D` presents a knot type, then `D!` presents the type of the mirror image of one of its
representatives. -/
theorem PresentsKnot.mirrorImage {K : KnotType} (hK : D.PresentsKnot K) :
    ∃ f : ParametrizedKnot,
      KnotType.mk f = K ∧ D.mirrorImage.PresentsKnot (KnotType.mk f.mirror) := by
  obtain ⟨h, f, hfK, hf⟩ := hK
  refine ⟨f, hfK, h, f.mirror, rfl, fun t => ?_⟩
  rw [ParametrizedKnot.mirror_apply, hf t, mirrorMap_spacePoint]
  rfl

end Khovanov.PlaneDiagram
