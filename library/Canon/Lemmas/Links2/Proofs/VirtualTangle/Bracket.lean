import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Category
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Planar
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Smoothing
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.PairingIso

/-!
# The state sum of a plane tangle diagram

The proofs attach to a tangle code, for any weights of the two smoothings and any value of a circle,
a combination of planar matchings.  The official bracket `TangleB.PD.bracket` has the variable `q`,
the weights `1` and `-q⁻¹` and the value `q + q⁻¹` of a circle.  For every plane tangle diagram the
states join the same ends and have the same circles, although these are found in different ways: the
proofs count classes of an equivalence, the official version joins the ends of the arcs one pair
after the other.

## Main results

* `Published2.Links.VirtualTangle.stripMatching_eq`: the arcs and the circles of a state agree.
* `Published2.Links.VirtualTangle.homEquiv_matchingSum`: the state sums agree.
-/

open Canon Canon.UnorientedVirtualTangleDiagram Equiv Sum

namespace Published2.Links.VirtualTangle

/-- Closed curves under two maps are counted as the classes of the equivalence that they generate,
on either side of a bijection that carries the maps to each other. -/
theorem numCircles_eq_of_equiv {α β : Type*} (φ : α ≃ β) {f g : α → α} {f' g' : β → β}
    (hf : ∀ x, φ (f x) = f' (φ x)) (hg : ∀ x, φ (g x) = g' (φ x)) :
    StateCircles.numCircles f' g' = Nat.card (Quotient (generatedSetoid f g)) := by
  have h : StateCircles.circleSetoid f' g' = generatedSetoid f' g' := by
    refine congrArg Relation.EqvGen.setoid (funext₂ fun x y => ?_)
    rw [eq_comm (a := y), eq_comm (a := y)]
  rw [StateCircles.numCircles, h]
  exact Nat.card_congr (Quotient.congr φ fun x y => (generatedSetoid_map_iff φ hf hg).symm).symm

variable {a b : ℕ} (T : TangleB.PD a b)

/-- The number of circles formed by two planar matchings is counted in the same way. -/
theorem loops_toEndPairing (P Q : PlanarMatching a b) :
    EndPairing.loops (toEndPairing P) (toEndPairing Q) =
      StateCircles.numCircles P.partner Q.partner :=
  (numCircles_eq_of_equiv (stripBoundaryEquiv a b).symm
    (fun _ => (stripBoundaryEquiv a b).symm_apply_apply _)
    fun _ => (stripBoundaryEquiv a b).symm_apply_apply _).symm

/-- The official pairing of the end points in a state, as a planar matching. -/
def stateMatching (s : T.State) : PlanarMatching a b :=
  (TemperleyLieb.matchingEquiv a b).symm ⟨T.partner s, T.partner_isDiagram s⟩

/-- The resolution that is `true` on the crossings of a set. -/
abbrev stateOf (B : Finset T.Crossing) : T.State := fun c => decide (c ∈ B)

/-- **Circles of a state closed up**: the closed curves of a state, with those formed by its arcs
and a planar matching, are counted in the same way by the two kinds of codes. -/
theorem numCircles_add_numCircles (B : Finset T.Crossing) (P : PlanarMatching a b) :
    T.numCircles (stateOf T B) + StateCircles.numCircles (T.partner (stateOf T B)) P.partner =
      T.toUnoriented.numClosed (T.toUnoriented.smoothPartner B) + T.toUnoriented.numFreeCircles +
        StateCircles.numCircles (stripMatching (isPlanar_toUnoriented T) B).partner P.partner := by
  have hp := T.toUnoriented.isPartner_smoothPartner B
  have h1 := T.toRaw.numCircles_add_numCircles (stateOf T B)
    (Function.Involutive.toPerm P.partner P.partner_involutive) P.partner_involutive P.partner_ne
  have h2 := hp.card_pairPartner (toEndPairing P)
  have h3 : hp.endPairing (toEndPairing P) =
      toEndPairing (stripMatching (isPlanar_toUnoriented T) B) := by
    refine hp.endPairing_eq _ fun i => ?_
    obtain ⟨x, rfl⟩ := (stripBoundaryEquiv a b).surjective i
    simpa [toEndPairing] using (stateSetoid_stripBoundaryEquiv_iff (isPlanar_toUnoriented T) B).2
      (.inr (rfl : _ = (stripMatching (isPlanar_toUnoriented T) B).partner x))
  rw [h3, loops_toEndPairing] at h2
  have h4 : StateCircles.numCircles T.edge (Sum.map (T.smooth (stateOf T B)) P.partner) =
      Nat.card (Quotient (generatedSetoid T.toUnoriented.edge
        (T.toUnoriented.pairPartner (T.toUnoriented.smoothPartner B) (toEndPairing P)))) := by
    refine numCircles_eq_of_equiv T.placeMap T.placeMap_edge_toUnoriented ?_
    rintro (x | i)
    · exact placeMap_smoothPartner T B rfl
    · exact congrArg Sum.inr ((stripBoundaryEquiv a b).symm_apply_apply _)
  change T.numCircles (stateOf T B) +
    StateCircles.numCircles (T.partner (stateOf T B)) P.partner = T.loops +
      StateCircles.numCircles T.edge (Sum.map (T.smooth (stateOf T B)) P.partner) at h1
  have h5 : T.toUnoriented.numFreeCircles = T.loops := rfl
  omega

/-- A planar matching is determined by the pairing of the ends round the boundary. -/
theorem toEndPairing_injective : Function.Injective (toEndPairing : PlanarMatching a b → _) :=
  fun P Q h => PlanarMatching.ext (funext fun x => (stripBoundaryEquiv a b).injective (by
    simpa [toEndPairing] using congrFun (congrArg Subtype.val h) (stripBoundaryEquiv a b x)))

/-- **The arcs of a state agree**: in every state of a plane tangle diagram the ends are joined in
the same way, and there are as many closed curves. -/
theorem stripMatching_eq (B : Finset T.Crossing) :
    stripMatching (isPlanar_toUnoriented T) B = stateMatching T (stateOf T B) ∧
      T.toUnoriented.numClosed (T.toUnoriented.smoothPartner B) + T.toUnoriented.numFreeCircles =
        T.numCircles (stateOf T B) := by
  set M := stripMatching (isPlanar_toUnoriented T) B
  set S := stateMatching T (stateOf T B)
  have h : ∀ P : PlanarMatching a b, _ + EndPairing.loops (toEndPairing S) (toEndPairing P) =
      _ + EndPairing.loops (toEndPairing M) (toEndPairing P) := fun P => by
    rw [loops_toEndPairing, loops_toEndPairing]
    exact numCircles_add_numCircles T B P
  have hS := h S
  have hM := h M
  by_cases hMS : M = S
  · refine ⟨hMS, ?_⟩
    rw [hMS] at hS
    omega
  · have h1 := EndPairing.loops_lt (toEndPairing_injective.ne hMS)
    have h2 := EndPairing.loops_lt (toEndPairing_injective.ne (Ne.symm hMS))
    omega

/-- The sets of crossings are the resolutions. -/
def stateEquiv : Finset T.Crossing ≃ T.State where
  toFun := stateOf T
  invFun s := Finset.univ.filter fun c => s c = true
  left_inv B := by ext; simp
  right_inv s := by ext; simp [stateOf]

/-- The official bracket of a plane tangle diagram at `q`, times a factor `u` for each crossing, as
a sum over the states of its code. -/
theorem smul_mapRange_bracket {R : Type*} [CommRing R] (q : Rˣ) {u v δ : R}
    (hv : v = -((q⁻¹ : Rˣ) : R) * u) (hδ : δ = q + ((q⁻¹ : Rˣ) : R)) :
    u ^ T.numCrossings • Finsupp.mapRange
        (LaurentPolynomial.eval₂ (Int.castRingHom R) q) (map_zero _) T.bracket =
      ∑ B, T.toUnoriented.stateWeight u v δ B • Finsupp.single
        (TemperleyLieb.matchingEquiv a b (stripMatching (isPlanar_toUnoriented T) B)) 1 := by
  let φ := LaurentPolynomial.eval₂ (Int.castRingHom R) q
  have hφ : ∀ k : ℤ, φ (LaurentPolynomial.T k) = ((q ^ k : Rˣ) : R) :=
    LaurentPolynomial.eval₂_T _ _
  have h1 : T.bracket = ∑ s : T.State, Finsupp.single (T.pairing s (T.partner_isDiagram s)) _ :=
    Finset.sum_congr rfl fun s _ => dif_pos (T.partner_isDiagram s)
  have h2 := Finsupp.mapRange_finsetSum φ.toAddMonoidHom Finset.univ fun s : T.State =>
    Finsupp.single (T.pairing s (T.partner_isDiagram s))
      ((-LaurentPolynomial.T (-1)) ^ (Finset.univ.filter fun c => s c = true).card *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ T.numCircles s)
  rw [← h1] at h2
  refine (congrArg (u ^ T.numCrossings • ·) h2).trans ?_
  rw [Finset.smul_sum]
  refine (Fintype.sum_equiv (stateEquiv T) _ _ fun B => ?_).symm
  obtain ⟨h2, h3⟩ := stripMatching_eq T B
  have h4 : (Finset.univ.filter fun c => stateOf T B c = true) = B := (stateEquiv T).left_inv B
  have h5 : B.card ≤ T.numCrossings := by simpa using B.card_le_univ
  have h6 : T.toUnoriented.stateWeight u v δ B = u ^ T.numCrossings *
      φ ((-LaurentPolynomial.T (-1)) ^ B.card *
        (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ T.numCircles (stateOf T B)) := by
    change u ^ (T.numCrossings - B.card) * v ^ B.card * δ ^ (_ + _) = _
    rw [h3, hv, hδ, mul_pow, map_mul, map_pow, map_pow, map_neg, map_add, hφ, hφ, zpow_one,
      zpow_neg_one, ← Nat.sub_add_cancel h5, pow_add, Nat.sub_add_cancel h5]
    ring
  rw [h2, h6]
  change _ = u ^ T.numCrossings • Finsupp.mapRange φ.toAddMonoidHom _ (Finsupp.single _ _)
  rw [Finsupp.mapRange_single, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  exact congrArg (fun C : Finset T.Crossing => Finsupp.single _ (u ^ T.numCrossings *
    φ ((-LaurentPolynomial.T (-1)) ^ C.card *
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ T.numCircles (stateOf T B)))) h4.symm

/-- **The state sums agree**: let the smoothings have the weights `u` and `v = -q⁻¹ u` and a circle
the value `q + q⁻¹`.  Then the combination of planar matchings which the proofs attach to a plane
tangle diagram is the official bracket at `q`, times a factor `u` for each crossing. -/
theorem homEquiv_matchingSum {R : Type*} [CommRing R] (q : Rˣ) {u v δ : R}
    (hv : v = -((q⁻¹ : Rˣ) : R) * u) (hδ : δ = q + ((q⁻¹ : Rˣ) : R)) :
    TemperleyLieb.homEquiv δ a b (T.toUnoriented.matchingSum u v δ) =
      (u ^ T.numCrossings • Finsupp.mapRange
        (LaurentPolynomial.eval₂ (Int.castRingHom R) q) (map_zero _) T.bracket :
          TemperleyLiebB.Diagram a b →₀ R) := by
  rw [matchingSum_eq_sum _ _ _ (isPlanar_toUnoriented T), map_sum]
  refine Eq.trans ?_ (smul_mapRange_bracket T q hv hδ).symm
  exact Finset.sum_congr rfl fun B _ => by
    rw [map_smul, TemperleyLieb.homEquiv_diagram]
    rfl

end Published2.Links.VirtualTangle
