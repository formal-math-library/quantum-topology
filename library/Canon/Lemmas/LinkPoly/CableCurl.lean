import Canon.Lemmas.Diagram.CurlSum
import Canon.Lemmas.Diagram.CableSum
import Canon.Lemmas.Diagram.CutOpenSum
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.LinkPoly.CutCableBracket

/-!
# The bracket of a knot diagram with a curl, cabled by a Chebyshev polynomial

Adding a curl to a planar diagram of a knot multiplies its bracket cabled by the Chebyshev
polynomial `S_N` by the cabled bracket of the diagram with one crossing, divided by the value of
`S_N` at the loop value (`LinkPoly.multiBracket_chebyshevS_mul_eval_of_addsCurl`).

The diagram with the curl is the connected sum of the diagram and the diagram with one crossing
(`Diagram.PD.AddsCurl.exists_isConnectedSum`).  The cable of a connected sum is made of the two
cables cut open, so its bracket is the closure of the product of the brackets of the two cut
cables (`LinkPoly.kauffmanBracket_cable_of_isConnectedSum`).  The bracket of a cut cable of a
knot diagram slides through cups and caps, so the Jones–Wenzl idempotent turns the product into
the product of two scalars.
-/

namespace LinkPoly

open Diagram LaurentPolynomial Polynomial TemperleyLiebB

/-- The code with one crossing is planar. -/
theorem isPlanar_kinkCode (b : Bool) : (Example.kinkCode b).IsPlanar := by
  cases b <;> decide

/-- The code with one crossing has one component. -/
theorem numComponents_kinkCode (b : Bool) : (Example.kinkCode b).numComponentsB = 1 := by
  cases b <;> decide

/-- **The cable of a connected sum.**  Let the oriented diagram `D'` be the connected sum of the
planar oriented diagrams `D` and `K` along the arcs at the darts `d₁` and `d₂`, at which the
curves leave their crossings.  The Kauffman bracket of the `k`-cable of `D'` is the closure of
the product of the brackets of the `k`-cables of `D` and of `K` cut open across these arcs. -/
theorem kauffmanBracket_cable_of_isConnectedSum {D K D' : PD} {o : D.Orientation}
    {oK : K.Orientation} {o' : D'.Orientation} {d₁ : D.Dart} {d₂ : K.Dart}
    {ψ : D.Dart ⊕ K.Dart ≃ D'.Dart} (h : PD.IsConnectedSum D K D' o oK o' d₁ d₂ ψ)
    (hD : D.IsPlanar) (hK : K.IsPlanar) (ho₁ : o.out d₁ = true) (ho₂ : oK.out d₂ = true)
    (k : ℕ) :
    kauffmanBracket (D'.cable fun _ => k) =
      markovTrace ℤ[T;T⁻¹] StateSum.loopValue k
        (compose StateSum.loopValue
          ((D.cableCutOpen o d₁ k).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit)
          ((K.cableCutOpen oK d₂ k).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit)) := by
  obtain ⟨Φ, hΦ⟩ := h.exists_isCutSum k
  have key := hΦ.bracketAt_eq
    ((D.cable fun _ => k).modelCutDart_injective (D.cableEquiv k) (t := fun d => !D.isOver d)
      (out := o.out) d₁)
    ((D.cable fun _ => k).edge_modelCutDart_ne D.isBase o.out_edge
      (D.out_smooth_false_smooth_true o) (D.cableEquiv k) (D.cableEquiv_edge k) d₁)
    ((K.cable fun _ => k).modelCutDart_injective (K.cableEquiv k) (t := fun d => !K.isOver d)
      (out := oK.out) d₂)
    ((K.cable fun _ => k).edge_modelCutDart_ne K.isBase oK.out_edge
      (K.out_smooth_false_smooth_true oK) (K.cableEquiv k) (K.cableEquiv_edge k) d₂)
    (isUnit_T (R := ℤ) 1).unit (hD.cableCutOpen o d₁ ho₁ k).isDiagram_partner
    (hK.cableCutOpen oK d₂ ho₂ k).isDiagram_partner
  rw [neg_unit_T_sq_sub_inv_sq] at key
  exact key

/-- **The first Reidemeister move for the bracket cabled by a Chebyshev polynomial.**  Let `D`
be a planar diagram of a knot with at least one crossing, and let `D'` be `D` with a curl added.
The bracket of `D'` cabled by the Chebyshev polynomial `S_N`, times the value of `S_N` at the
loop value, is the cabled bracket of `D` times the cabled bracket of the diagram with one
crossing of the sign of the curl. -/
theorem multiBracket_chebyshevS_mul_eval_of_addsCurl {positive : Bool} {D D' : PD}
    (hD : D.IsPlanar) (h1 : D.numComponentsB = 1) (h0 : 0 < D.numCrossings)
    (h : PD.AddsCurl positive D D') (N : ℕ) :
    multiBracket D' (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue =
      multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) *
        multiBracket (Example.kinkCode positive) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) := by
  obtain ⟨o'⟩ := D'.nonempty_orientation
  have hl : D.loops = 0 := D.loops_eq_zero_of_numComponents_eq_one h1 h0
  obtain ⟨o, oK, d₁, d₂, ψ, ho₁, ho₂, hsum⟩ := h.exists_isConnectedSum hl o'
  have hK := isPlanar_kinkCode positive
  have hK1 := numComponents_kinkCode positive
  have h1' : D'.numComponentsB = 1 := h.numComponents_eq.symm.trans h1
  let W : ∀ n : ℕ, TemperleyLiebB.Diagram n n →₀ ℤ[T;T⁻¹] := fun n =>
    (D.cableCutOpen o d₁ n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit
  let Θ : ∀ n : ℕ, TemperleyLiebB.Diagram n n →₀ ℤ[T;T⁻¹] := fun n =>
    ((Example.kinkCode positive).cableCutOpen oK d₂ n).kauffmanSumAt (isUnit_T (R := ℤ) 1).unit
  have hWcup : ∀ (n j : ℕ) (hj : j ≤ n),
      compose StateSum.loopValue (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1)
          (W (n + 2)) =
        compose StateSum.loopValue (W n) (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1) :=
    fun n j hj => D.compose_cupAt_kauffmanSumAt_cutCable hD h1 o d₁ ho₁ n j hj
  have hWcap : ∀ (n j : ℕ) (hj : j ≤ n),
      compose StateSum.loopValue (W (n + 2))
          (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) =
        compose StateSum.loopValue (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) (W n) :=
    fun n j hj => D.compose_capAt_kauffmanSumAt_cutCable hD h1 o d₁ ho₁ n j hj
  have hΘcup : ∀ (n j : ℕ) (hj : j ≤ n),
      compose StateSum.loopValue (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1)
          (Θ (n + 2)) =
        compose StateSum.loopValue (Θ n) (Finsupp.single (TemperleyLiebB.Diagram.cupAt j hj) 1) :=
    fun n j hj => PD.compose_cupAt_kauffmanSumAt_cutCable hK hK1 oK d₂ ho₂ n j hj
  have hΘcap : ∀ (n j : ℕ) (hj : j ≤ n),
      compose StateSum.loopValue (Θ (n + 2))
          (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) =
        compose StateSum.loopValue (Finsupp.single (TemperleyLiebB.Diagram.capAt j hj) 1) (Θ n) :=
    fun n j hj => PD.compose_capAt_kauffmanSumAt_cutCable hK hK1 oK d₂ ho₂ n j hj
  have e' : multiBracket D' (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (compose StateSum.loopValue (W N) (Θ N)) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
    multiBracket_chebyshevS_of_slides D' (by rw [D'.card_component, h1'])
      (fun n => compose StateSum.loopValue (W n) (Θ n))
      (fun n => (kauffmanBracket_cable_of_isConnectedSum hsum hD hK ho₁ ho₂ n).symm)
      (compose_cupAt_compose StateSum.loopValue W Θ hWcup hΘcup)
      (compose_compose_capAt StateSum.loopValue W Θ hWcap hΘcap) N
  have eD : multiBracket D (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (W N) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
    multiBracket_chebyshevS_eq_eps_mul_eval hD h1 o d₁ ho₁ N
  have eK : multiBracket (Example.kinkCode positive) (fun _ => Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      TL.eps ℤ[T;T⁻¹] StateSum.loopValue N (Θ N) *
        (Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)).eval StateSum.loopValue :=
    multiBracket_chebyshevS_eq_eps_mul_eval hK hK1 oK d₂ ho₂ N
  rw [e', eD, eK, eps_compose]
  ring

end LinkPoly
