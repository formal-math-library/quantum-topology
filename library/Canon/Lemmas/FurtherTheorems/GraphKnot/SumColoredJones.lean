/-
The coloured Jones polynomials of a connected sum of knots.
-/
import Canon.Lemmas.Diagram.ConnectSumCircles
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.KinkedMirror
import Canon.Lemmas.Knot.SumPositionCodes
import Canon.Lemmas.LinkPoly.CableCurl
import Canon.Lemmas.LinkPoly.ColoredJonesInvariance
import Canon.Lemmas.LinkPoly.ColoredJonesRatio
import Canon.Lemmas.WRT.KnotSurgery

/-!
# The coloured Jones polynomials of a connected sum

The coloured Jones polynomial of colour `n` of a connected sum, times the value `[n]` on the round
circle, is the product of the polynomials of the two summands.  The cable of a connected sum of
two diagrams is made of the two cables cut open
(`LinkPoly.kauffmanBracket_cable_of_isConnectedSum`), and the Jones–Wenzl idempotent turns each of
them into a scalar.

## Main results

* `FurtherTheorems.multiBracket_chebyshevS_mul_eval_of_isConnectedSum`: the brackets of the diagrams.
* `FurtherTheorems.coloredJones_mul_of_isSphereConnectedSum`: the polynomials of the knots.
-/

open scoped Manifold

namespace FurtherTheorems

open Diagram LinkPoly LaurentPolynomial Polynomial TemperleyLiebB

/-- The connected sum of two directed codes along arcs that leave their crossings. -/
theorem isConnectedSum_connectSum {D E : PD} {a : D.Dart} {b : E.Dart} {o : D.Orientation}
    {u : E.Orientation} (h : o.out a = u.out b) :
    PD.IsConnectedSum D E (D.connectSum a E b) o u (o.connectSum u h) a b (PD.sumDart D E) where
  loops := rfl
  smooth_false x := by
    rcases x with d | d
    · exact PD.connectSum_smooth_sumInl _ d
    · exact PD.connectSum_smooth_sumInr _ d
  smooth_true x := by
    rcases x with d | d
    · exact PD.connectSum_smooth_sumInl _ d
    · exact PD.connectSum_smooth_sumInr _ d
  isOver x := by
    rcases x with d | d
    · exact PD.connectSum_isOver_sumInl d
    · exact PD.connectSum_isOver_sumInr d
  out x := by
    rcases x with d | d
    · exact PD.Orientation.connectSum_out_sumInl d
    · exact PD.Orientation.connectSum_out_sumInr d
  edge_inl _ h1 h2 := PD.connectSum_edge_sumInl_of_ne h1 h2
  edge_inr _ h1 h2 := PD.connectSum_edge_sumInr_of_ne h1 h2
  edge_left := PD.connectSum_edge_sumInl_self
  edge_right := PD.connectSum_edge_sumInl_edge

/-- The bracket of a connected sum of two knot diagrams cabled by a Chebyshev polynomial, times
the value of this polynomial at the loop value, is the product of the cabled brackets. -/
theorem multiBracket_chebyshevS_mul_eval_of_isConnectedSum {D E F : PD} {o : D.Orientation}
    {u : E.Orientation} {w : F.Orientation} {a : D.Dart} {b : E.Dart}
    {ψ : D.Dart ⊕ E.Dart ≃ F.Dart} (h : PD.IsConnectedSum D E F o u w a b ψ) (hD : D.IsPlanar)
    (hE : E.IsPlanar) (hD1 : D.numComponentsB = 1) (hE1 : E.numComponentsB = 1)
    (hF1 : F.numComponentsB = 1) (ha : o.out a = true) (hb : u.out b = true) (N : ℕ) :
    multiBracket F (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue =
      multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket E (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) := by
  let V : ∀ n : ℕ, TemperleyLiebB.Diagram n n →₀ ℤ[T;T⁻¹] := fun n =>
    (D.cableCutOpen o a n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit
  let W : ∀ n : ℕ, TemperleyLiebB.Diagram n n →₀ ℤ[T;T⁻¹] := fun n =>
    (E.cableCutOpen u b n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit
  have e : multiBracket F (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (compose StateSum.loopValue (V N) (W N)) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
    multiBracket_chebyshevS_of_slides F (by rw [F.card_component, hF1])
      (fun n => compose StateSum.loopValue (V n) (W n))
      (fun n => (kauffmanBracket_cable_of_isConnectedSum h hD hE ha hb n).symm)
      (compose_cupAt_compose StateSum.loopValue V W
        (fun n j hj => D.compose_cupAt_kauffmanSumAt_cutCable hD hD1 o a ha n j hj)
        fun n j hj => E.compose_cupAt_kauffmanSumAt_cutCable hE hE1 u b hb n j hj)
      (compose_compose_capAt StateSum.loopValue V W
        (fun n j hj => D.compose_capAt_kauffmanSumAt_cutCable hD hD1 o a ha n j hj)
        fun n j hj => E.compose_capAt_kauffmanSumAt_cutCable hE hE1 u b hb n j hj) N
  have eD : multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (V N) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
    multiBracket_chebyshevS_eq_eps_mul_eval hD hD1 o a ha N
  have eE : multiBracket E (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (W N) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
    multiBracket_chebyshevS_eq_eps_mul_eval hE hE1 u b hb N
  rw [e, eD, eE, eps_compose]
  ring

/-- The coloured Jones polynomial of a connected sum of knots, times the one of the round circle,
is the product of those of the summands. -/
theorem coloredJones_mul_of_isSphereConnectedSum
    {K₁ K₂ K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsSphereConnectedSum K₁ K₂ K) {D₁ D₂ D : PD} {o₁ : D₁.Orientation}
    {o₂ : D₂.Orientation} {o : D.Orientation} (hD₁ : D₁.IsDiagramOfSphere o₁ K₁)
    (hD₂ : D₂.IsDiagramOfSphere o₂ K₂) (hD : D.IsDiagramOfSphere o K) (n : ℕ) :
    coloredJones D o (n + 1) * coloredJones roundCircle roundCircleOrientation (n + 1) =
      coloredJones D₁ o₁ (n + 1) * coloredJones D₂ o₂ (n + 1) := by
  obtain ⟨P₁, P₂, p₁, p₂, hP₁, hP₂, hP⟩ := hK.exists_codes
  have key : ∀ {P : PD} (p : P.Orientation), P.numCrossings = 0 → P.numComponentsB = 1 →
      coloredJones P p (n + 1) = coloredJones roundCircle roundCircleOrientation (n + 1) :=
    fun {P} p h0 h1 => by
      rw [coloredJones_of_numCrossings_eq_zero P p h0, coloredJones_roundCircle,
        ← P.numComponents_of_numCrossings_eq_zero h0, h1, pow_one]
  rw [coloredJones_eq_of_isDiagramOfSphere (.refl _) hD₁ hP₁,
    coloredJones_eq_of_isDiagramOfSphere (.refl _) hD₂ hP₂]
  rcases hP with ⟨h0, hQ⟩ | ⟨h0, hQ⟩ | ⟨a, b, ha, hb, hQ⟩
  · rw [coloredJones_eq_of_isDiagramOfSphere (.refl _) hD hQ, key p₁ h0 hP₁.numComponents_eq,
      mul_comm]
  · rw [coloredJones_eq_of_isDiagramOfSphere (.refl _) hD hQ, key p₂ h0 hP₂.numComponents_eq]
  have hm := multiBracket_chebyshevS_mul_eval_of_isConnectedSum
    (isConnectedSum_connectSum (ha.trans hb.symm)) hP₁.isPlanar hP₂.isPlanar
    hP₁.numComponents_eq hP₂.numComponents_eq hQ.numComponents_eq ha hb n
  have hO : coloredJones roundCircle roundCircleOrientation (n + 1) =
      (-1) ^ n * (Chebyshev.S ℤ[T;T⁻¹] (n : ℤ)).eval StateSum.loopValue := by
    rw [coloredJones_roundCircle, ← Chebyshev.aeval_S (R := ℤ), StateSum.loopValue,
      aeval_chebyshevS_loop, ← mul_assoc, ← mul_pow]
    simp
  rw [coloredJones_eq_of_isDiagramOfSphere (.refl _) hD hQ, hO]
  unfold coloredJones
  unfold multiBracket at hm
  rw [WRT.coloredJonesAt_succ, WRT.coloredJonesAt_succ, WRT.coloredJonesAt_succ,
    Kirby.ExoticTrace.writhe_connectSum, hP₁.card_component, hP₂.card_component,
    hQ.card_component, neg_add, zpow_add, Units.val_mul]
  generalize WRT.twistFactor (isUnit_T (R := ℤ) 1).unit n ^ (-P₁.writhe p₁) = x
  generalize WRT.twistFactor (isUnit_T (R := ℤ) 1).unit n ^ (-P₂.writhe p₂) = y
  linear_combination (x : ℤ[T;T⁻¹]) * y * (-1) ^ n * (-1) ^ n * hm

end FurtherTheorems
