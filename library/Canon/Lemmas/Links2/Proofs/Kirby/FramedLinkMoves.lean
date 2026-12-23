import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.FennRourke
import Canon.Bridge.Proofs.Kirby.HandleSlide
import Canon.Bridge.Proofs.Kirby.MoveTranslation
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink

/-!
# Kirby and Fenn–Rourke moves

The proofs on surgery move framed links of `ℝ³` whose framings are vector fields; the official moves
are between framed links of the 3-sphere whose framings are integers.  Each framed link of the
proofs gives an official one, `Published2.Links.SpatialFramedLink.sphereLink`, and up to isotopy
every official framed link of the 3-sphere arises so.

## Main results

* `Published2.Links.KirbyMoves.isKirbyEquivalent_iff`: Kirby equivalence is the official one.
* `Published2.Links.KirbyMoves.isFennRourkeMove_iff`: a Fenn–Rourke move is an official one up to
  isotopy.
* `Published2.Links.KirbyMoves.isFennRourkeEquivalent_iff`: Fenn–Rourke equivalence is the official
  one.
-/

noncomputable section

open scoped Manifold
open Canon Metric
open Published2.Links.SpatialFramedLink (sphereLink)

namespace Published2.Links.KirbyMoves

variable {F G : SpatialFramedLink}

/-- The Kirby equivalence of the proofs agrees with the official `Kirby.Equivalent`, for all framed
links `F` and `G`. -/
theorem isKirbyEquivalent_iff :
    F.IsKirbyEquivalent G ↔ Kirby.Equivalent (sphereLink F) (sphereLink G) :=
  (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsMove) (fun _ _ h hF hG => h.isKirbyEquivalent hF hG)
    (fun a b h => h.eqvGen_isMove a b) (x := ⟨_, sphereLink F⟩) (y := ⟨_, sphereLink G⟩)
    (.refl _) (.refl _)).symm

/-- Surgery on an unknotted component of framing `±1` in the proofs agrees with the official
`Kirby.IsFennRourkeBlowDown` up to isotopy, for all framed links `F` and `G`. -/
theorem isUnknotSurgery_iff :
    F.IsUnknotSurgery G ↔ ∃ (m n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (sphereLink F).IsotopicB L ∧ Kirby.IsFennRourkeBlowDown L L' ∧
        L'.IsotopicB (sphereLink G) := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      Kirby.exists_isFennRourkeBlowDown h (Equiv.refl _) (Equiv.refl _)
    exact ⟨_, _, x.2.toSphere, y.2.toSphere, Knot.IntFramedLink.isotopicB_toSphere.2 hx, hxy,
      Knot.IntFramedLink.isotopicB_toSphere.2 hy⟩
  · rintro ⟨m, n, L, L', hF, h, hG⟩
    obtain ⟨A, B, a, b, hAB, hA, hB⟩ := h.exists_isUnitCircleSurgery
    exact ⟨A, B, (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere
      (Equiv.refl _) a).2 (hF.trans hA), hAB,
      (Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere b (Equiv.refl _)).2
        (hB.symm.trans hG)⟩

/-- The Fenn–Rourke moves of the proofs agree with the official `Kirby.IsFennRourkeMove` up to
isotopy, for all framed links `F` and `G`: the proofs allow an isotopy before and after the move,
which officially are steps of their own. -/
theorem isFennRourkeMove_iff :
    F.IsFennRourkeMove G ↔ ∃ (m n : ℕ)
      (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      (sphereLink F).IsotopicB L ∧ Kirby.IsFennRourkeMove L L' ∧ L'.IsotopicB (sphereLink G) := by
  rw [SpatialFramedLink.IsFennRourkeMove, isUnknotSurgery_iff, isUnknotSurgery_iff]
  constructor
  · rintro (⟨m, n, L, L', hF, h, hG⟩ | ⟨m, n, L, L', hG, h, hF⟩)
    · exact ⟨m, n, L, L', hF, .inl h, hG⟩
    · exact ⟨n, m, L', L, hF.symm, .inr h, hG.symm⟩
  · rintro ⟨m, n, L, L', hF, h | h, hG⟩
    · exact .inl ⟨m, n, L, L', hF, h, hG⟩
    · exact .inr ⟨n, m, L', L, hG.symm, h, hF.symm⟩

/-- The Fenn–Rourke equivalence of the proofs agrees with the official
`Kirby.FennRourkeEquivalent`, for all framed links `F` and `G`. -/
theorem isFennRourkeEquivalent_iff :
    F.IsFennRourkeEquivalent G ↔ Kirby.FennRourkeEquivalent (sphereLink F) (sphereLink G) := by
  rw [Kirby.fennRourkeEquivalent_iff_eqvGen]
  exact (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsFennRourkeMove)
    (fun a b h hF hG => h.isFennRourkeEquivalent_ofPeriodOne a b hF hG)
    (fun a b h => Kirby.eqvGen_of_spatial_isFennRourkeMove a b h) (x := ⟨_, sphereLink F⟩)
    (y := ⟨_, sphereLink G⟩) (.refl _) (.refl _)).symm

end Published2.Links.KirbyMoves
