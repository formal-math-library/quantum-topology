/-
The Kauffman bracket of the cables of a knot diagram depends only on the knot and the writhe.
-/
import Canon.Lemmas.Diagram.CableMarking
import Canon.Lemmas.Diagram.CableWrithe
import Canon.Lemmas.Knot.FramedTwistLinking
import Canon.Lemmas.Knot.PushoffCable
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.LinkPoly.Bigon
import Canon.Lemmas.LinkPoly.BracketTriangle
import Canon.Lemmas.LinkPoly.Curl
import Canon.Lemmas.LinkPoly.Iso
import Canon.Lemmas.LinkPoly.JonesBridge
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.Reidemeister.Assembly

/-!
# The bracket of a cable is an invariant of the knot and the writhe

The blackboard cable of a knot diagram with `k` copies is a diagram of the link of `k` push-offs
of the knot along the blackboard framing.  Two diagrams of isotopic knots with the same writhe
carry isotopic blackboard framed knots, hence isotopic push-off links; by Reidemeister's theorem
their cables are joined by moves, and the Kauffman bracket, corrected by the writhe, does not
change along the moves.  The writhe of the cable is `k ^ 2` times the writhe of the diagram, so
the brackets of the two cables agree.

## Main results

* `LinkPoly.bracketAt_eq_of_planarChain`: the Kauffman state sum at a unit is the same for two
  oriented codes with the same writhe joined by moves through planar codes.
* `LinkPoly.bracketAt_cable_eq_of_isDiagramOfSphere`: the Kauffman state sums of the cables of
  two diagrams of isotopic knots of the 3-sphere with the same writhe agree.
-/

open scoped Manifold ContDiff

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The Kauffman state sum at a unit `A`, multiplied by `(-A ^ 3) ^ (-w)` for the writhe `w`, is
the same for two oriented codes joined by a chain of relabellings and oriented Reidemeister moves
through planar codes. -/
theorem zpow_neg_writhe_mul_bracketAt_eq_of_planarChain (A : Rˣ)
    {X Y : Σ D : PD, D.Orientation} (h : PD.PlanarChain X Y) :
    (((-A ^ 3) ^ (-X.1.writhe X.2) : Rˣ) : R) * bracketAt A X.1 =
      (((-A ^ 3) ^ (-Y.1.writhe Y.2) : Rˣ) : R) * bracketAt A Y.1 := by
  refine eq_of_planarChain_of_regular (a := -A ^ 3) (Λ := bracketAt A)
    (F := fun X => (((-A ^ 3) ^ (-X.1.writhe X.2) : Rˣ) : R) * bracketAt A X.1)
    (fun D D' _ _ hm => ?_) (fun D D' _ _ hc => ?_) (fun D D' _ _ hc => ?_)
    (fun D o _ => rfl) h
  · rcases hm with hm | hm | hm
    · rw [← eval₂_kauffmanBracket, ← eval₂_kauffmanBracket, kauffmanBracket_eq_of_iso hm]
    · exact (bracketAt_of_isOmega2 A hm).symm
    · rw [← eval₂_kauffmanBracket, ← eval₂_kauffmanBracket, kauffmanBracket_eq_of_isOmega3 hm]
  · rw [bracketAt_of_addsCurl_true A hc, Units.val_neg, Units.val_pow_eq_pow_val]
  · rw [bracketAt_of_addsCurl_false A hc, inv_neg, Units.val_neg, ← inv_pow,
      Units.val_pow_eq_pow_val]

/-- The Kauffman state sum at a unit is the same for two oriented codes with the same writhe
that are joined by a chain of relabellings and oriented Reidemeister moves through planar
codes. -/
theorem bracketAt_eq_of_planarChain (A : Rˣ) {X Y : Σ D : PD, D.Orientation}
    (h : PD.PlanarChain X Y) (hw : X.1.writhe X.2 = Y.1.writhe Y.2) :
    bracketAt A X.1 = bracketAt A Y.1 := by
  have key := zpow_neg_writhe_mul_bracketAt_eq_of_planarChain A h
  rw [hw] at key
  exact (Units.mul_right_inj _).1 key

/-- **The bracket of a cable depends only on the knot and the writhe.**  Let the oriented codes
`P` and `P'` be diagrams of isotopic knots of the 3-sphere, with the same writhe.  Then for every
`k` the cables of `P` and of `P'` with `k` copies have the same Kauffman state sum at every unit
of a commutative ring. -/
theorem bracketAt_cable_eq_of_isDiagramOfSphere (A : Rˣ) {P P' : PD} {o : P.Orientation}
    {o' : P'.Orientation}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') (hK : K.IsotopicB K')
    (hw : P.writhe o = P'.writhe o') (k : ℕ) :
    bracketAt A (P.cable fun _ => k) = bracketAt A (P'.cable fun _ => k) := by
  obtain ⟨L, hKL, D, hPD, L₁, hL₁, hD⟩ := hP
  obtain ⟨L', hKL', D', hPD', L₁', hL₁', hD'⟩ := hP'
  -- the two knots over the plane diagrams are isotopic, as knots and as framed knots
  have hLL' : L.IsotopicB L' :=
    Knot.Link.isotopic_of_isotopic_toSphere ((hKL.symm.trans hK).trans hKL')
  have hiso : L₁.IsotopicB L₁' := (hL₁.symm.trans hLL').trans hL₁'
  have hwD : D.writhe = D'.writhe := by rw [← hPD.writhe_eq, ← hPD'.writhe_eq, hw]
  have hfr : (horizontalFramed L₁ hD.deriv_horizontal).IsotopicB
      (horizontalFramed L₁' hD'.deriv_horizontal) :=
    (PlaneDiagram.IsProjectionOf.framed_isotopic_iff_toLink_and_writhe_eq
      (K₁ := horizontalFramed L₁ hD.deriv_horizontal)
      (K₂ := horizontalFramed L₁' hD'.deriv_horizontal) hD
      (fun i t => ⟨rfl, inner_leftNormal_self _⟩) hD'
      (fun i t => ⟨rfl, inner_leftNormal_self _⟩)).2 ⟨hiso, hwD⟩
  -- the cables are diagrams of the push-off cables with a small step
  obtain ⟨oE, hoE⟩ := P.exists_orientation_cable_const o k
  obtain ⟨oE', hoE'⟩ := P'.exists_orientation_cable_const o' k
  obtain ⟨ε₁, hε₁, h1⟩ := hPD.exists_isDiagramOf_cable hD k hoE
  obtain ⟨ε₂, hε₂, h2⟩ := hPD'.exists_isDiagramOf_cable hD' k hoE'
  obtain ⟨ε₃, hε₃, h3⟩ := (horizontalFramed L₁ hD.deriv_horizontal).exists_pos_isPushoffCable k
  obtain ⟨ε₄, hε₄, h4⟩ := (horizontalFramed L₁' hD'.deriv_horizontal).exists_pos_isPushoffCable k
  obtain ⟨ε₅, hε₅, h5⟩ := hfr.exists_pos_isotopic_of_isPushoffCable k
  have hε : 0 < min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅) :=
    lt_min (lt_min hε₁ hε₂) (lt_min (lt_min hε₃ hε₄) hε₅)
  have hle₁ : min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅) ≤ ε₁ :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅) ≤ ε₂ :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅) ≤ ε₃ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle₄ : min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅) ≤ ε₄ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle₅ : min (min ε₁ ε₂) (min (min ε₃ ε₄) ε₅) ≤ ε₅ :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨C, hC⟩ := h3 _ hε hle₃
  obtain ⟨C', hC'⟩ := h4 _ hε hle₄
  have hCC' : C.IsotopicB C' := h5 _ hε hle₅ C C' hC hC'
  have hd1 := h1 _ hε hle₁ C hC
  have hd2 := (h2 _ hε hle₂ C' hC').of_isotopic hCC'.symm
  -- Reidemeister's theorem and the bracket
  refine bracketAt_eq_of_planarChain A (X := ⟨_, oE⟩) (Y := ⟨_, oE'⟩) (hd1.planarChain hd2) ?_
  show (P.cable fun _ => k).writhe oE = (P'.cable fun _ => k).writhe oE'
  rw [P.writhe_cable_const o k oE hoE, P'.writhe_cable_const o' k oE' hoE', hw]

end LinkPoly
