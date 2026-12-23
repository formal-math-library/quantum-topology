import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Canon.Lemmas.Diagram.CableCircles
import Canon.Lemmas.Links2.Proofs.Diagram.UnitCircleBracket
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Rational
import Canon.Lemmas.Links2.Proofs.VirtualTangle.Smoothing
import Canon.Lemmas.Tangle.MatchingPlanar
import Canon.Lemmas.Tangle.ResolveSemantics
import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.PairingIso
import Canon.Published2.ConwayTangle.Bracket

/-!
# The Kauffman bracket of a tangle with four ends

Resolving its crossings writes a tangle diagram with four ends as a combination of the tangles `0`
and `∞`.  The proofs say with `Canon.RowBracket.IsPairOf` that a pair of ring elements is such a
pair of coefficients, for virtual tangles too, and compute the pair `Canon.RowBracket.rationalPair`
of a rational tangle along its continued fraction.  Officially the coefficients are the pair
`Published2.ConwayTangle.bracketPair`, with the coefficient of `∞` first.

## Main results

* `Published2.Links.ConwayTangle.isPairOf_bracketPair`: the official coefficients of a plane tangle
  diagram are coefficients in the proofs.
* `Published2.Links.ConwayTangle.isPairOf_iff`: all coefficients in the proofs.
* `Published2.Links.ConwayTangle.forall_isPairOf_eq_iff`: the official ones are the only ones
  exactly if the value `d` of a circle and `1 - d` are not zero divisors.
* `Published2.Links.ConwayTangle.rationalPair_eq`: the coefficients of rational tangles.
-/

open Sum Canon Canon.UnorientedVirtualTangleDiagram
open TangleB.PD (boundaryEquiv)

namespace Published2.Links.ConwayTangle

/-- The classes of places under two involutions are the closed curves that they form. -/
theorem numClassesUnder_eq_numCircles {α : Type} [Fintype α] [DecidableEq α] {f g : α → α}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    numClassesUnder f g = StateCircles.numCircles f g := by
  refine (numClassesUnder_eq_card_quotient hf hg).trans ?_
  have hs : generatedSetoid f g = StateCircles.circleSetoid f g := by
    refine le_antisymm (Setoid.eqvGen_le ?_) (Setoid.eqvGen_le ?_) <;>
      rintro x y (hxy | hxy)
    · exact .rel _ _ (Or.inl hxy.symm)
    · exact .rel _ _ (Or.inr hxy.symm)
    · exact .rel _ _ (Or.inl hxy.symm)
    · exact .rel _ _ (Or.inr hxy.symm)
  rw [StateCircles.numCircles, ← hs]

variable {a b : ℕ}

/-- The closed curves of a resolution of a plane tangle diagram whose ends are capped off by a
pairing: those of the resolution and those that its curves form with the caps. -/
theorem capCircles_toUnoriented (T : TangleB.PD a b) (B : Finset T.Crossing)
    {π : Fin (a + b) → Fin (a + b)} (hπ : IsPairing π) :
    T.toUnoriented.capCircles B π = T.numCircles (fun c => decide (c ∈ B)) +
      StateCircles.numCircles (boundaryEquiv a b ∘ T.partner (fun c => decide (c ∈ B)) ∘
        (boundaryEquiv a b).symm) π := by
  set s : T.State := fun c => decide (c ∈ B)
  let κ : Equiv.Perm (Fin a ⊕ Fin b) := (boundaryEquiv a b).symm.permCongr
    (Function.Involutive.toPerm π hπ.1)
  have hκ : ∀ p, κ p = (boundaryEquiv a b).symm (π (boundaryEquiv a b p)) := fun p => rfl
  have h := T.toRaw.numCircles_add_numCircles s κ (fun p => by simp [hκ, hπ.1 _])
    fun p hp => hπ.2 (boundaryEquiv a b p) (by
      rw [hκ, Equiv.symm_apply_eq] at hp; exact hp)
  have h1 : numClassesUnder T.toUnoriented.edge (T.toUnoriented.capPartner B π) =
      StateCircles.numCircles T.edge (Sum.map (T.smooth s) κ) := by
    have hp : ∀ x, T.placeMap (T.toUnoriented.capPartner B π x) =
        Sum.map (T.smooth s) κ (T.placeMap x) := by
      rintro (x | i)
      · exact VirtualTangle.placeMap_smoothPartner T B rfl
      · refine congrArg inr ?_
        rw [hκ]
        exact congrArg _ (congrArg π (Equiv.apply_symm_apply _ i).symm)
    have h0 := numClassesUnder_eq_numCircles T.toUnoriented.edge.injective
      (capPartner_involutive T.toUnoriented hπ B).injective
    have h0' := StateCircles.numCircles_eq_of_equiv T.placeMap T.placeMap_edge_toUnoriented hp
    exact h0.trans h0'
  have h2 : StateCircles.numCircles (T.partner s) κ =
      StateCircles.numCircles (boundaryEquiv a b ∘ T.partner s ∘ (boundaryEquiv a b).symm) π :=
    StateCircles.numCircles_eq_of_equiv (boundaryEquiv a b) (fun x => by simp) fun x => by simp [hκ]
  rw [← h2]
  show numClassesUnder _ _ + T.loops = _
  rw [h1, add_comm]
  exact h.symm

/-- The closed curves of a tangle without crossings whose ends are capped off by a pairing. -/
theorem capCircles_empty {n : ℕ} {U : UnorientedVirtualTangleDiagram n} (hU : U.numCrossings = 0)
    {e π : Fin n → Fin n} (he : ∀ i, U.edge (inr i) = inr (e i)) (hπ : IsPairing π) :
    U.capCircles ∅ π = StateCircles.numCircles e π + U.numFreeCircles := by
  have : IsEmpty (Fin U.numCrossings × Fin 4) := by rw [hU]; infer_instance
  have h0 := numClassesUnder_eq_numCircles U.edge.injective (capPartner_involutive U hπ ∅).injective
  have h1 := StateCircles.numCircles_eq_of_equiv (Equiv.emptySum _ (Fin n)).symm (e := e) (p := π)
    (α := U.edge) (τ := U.capPartner ∅ π) (fun i => (he i).symm) fun _ => rfl
  exact congrArg (· + U.numFreeCircles) (h0.trans h1.symm)

variable {R : Type*} [CommRing R]

/-- The curves of a resolution join the four ends as the tangle `0` does or as the tangle `∞`
does. -/
theorem partner_cases (T : TangleB.PD 2 2) (s : T.State) :
    (T.partner s Diagram.endNW = Diagram.endNE ∧
        boundaryEquiv 2 2 ∘ T.partner s ∘ (boundaryEquiv 2 2).symm = ![1, 0, 3, 2]) ∨
      (T.partner s Diagram.endNW = Diagram.endSW ∧
        boundaryEquiv 2 2 ∘ T.partner s ∘ (boundaryEquiv 2 2).symm = ![3, 2, 1, 0]) := by
  have h : ∀ τ : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2, TemperleyLiebB.IsDiagram τ →
      (τ Diagram.endNW = Diagram.endNE ∧
        boundaryEquiv 2 2 ∘ τ ∘ (boundaryEquiv 2 2).symm = ![1, 0, 3, 2]) ∨
      (τ Diagram.endNW = Diagram.endSW ∧
        boundaryEquiv 2 2 ∘ τ ∘ (boundaryEquiv 2 2).symm = ![3, 2, 1, 0]) := by
    decide +kernel
  exact h _ (TangleB.PD.partner_isDiagram T s)

/-- **The coefficients of a tangle diagram agree**: the official pair of coefficients of a plane
tangle diagram with four ends on the tangles `∞` and `0` is, in the other order, a pair of
coefficients of its code on the tangles `0` and `∞`, at every unit of every commutative ring. -/
theorem isPairOf_bracketPair (A : Rˣ) (T : TangleB.PD 2 2) :
    RowBracket.IsPairOf A T.toUnoriented (Published2.ConwayTangle.bracketPair A T).swap := by
  intro π hπ
  set d : R := RowBracket.loop A
  have hz : zeroTangle.capSum (A : R) ((A⁻¹ : Rˣ) : R) d π =
      d ^ StateCircles.numCircles ![1, 0, 3, 2] π :=
    (capSum_of_numCrossings_eq_zero _ _ _ _ rfl π).trans
      (congrArg (d ^ ·) (capCircles_empty rfl (by decide) hπ))
  have hi : inftyTangle.capSum (A : R) ((A⁻¹ : Rˣ) : R) d π =
      d ^ StateCircles.numCircles ![3, 2, 1, 0] π :=
    (capSum_of_numCrossings_eq_zero _ _ _ _ rfl π).trans
      (congrArg (d ^ ·) (capCircles_empty rfl (by decide) hπ))
  let w : T.State → R := fun s => (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
    ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card * d ^ T.numCircles s
  have hw : T.toUnoriented.capSum (A : R) ((A⁻¹ : Rˣ) : R) d π =
      ∑ s : T.State, w s * if T.partner s Diagram.endNW = Diagram.endNE then
        d ^ StateCircles.numCircles ![1, 0, 3, 2] π else
          d ^ StateCircles.numCircles ![3, 2, 1, 0] π := by
    refine (Fintype.sum_equiv (Diagram.stateEquiv T.numCrossings) _ _ fun s => ?_).symm
    have hs : (fun c => decide (c ∈ Diagram.stateEquiv T.numCrossings s)) = s :=
      (Diagram.stateEquiv T.numCrossings).symm_apply_apply s
    have hcard : (Finset.univ.filter fun c => s c = false).card =
        T.numCrossings - (Diagram.stateEquiv T.numCrossings s).card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun c => s c = true)
      simp only [Bool.not_eq_true, Finset.card_univ, Fintype.card_fin] at this
      exact Nat.eq_sub_of_add_eq' this
    have hcirc := capCircles_toUnoriented T (Diagram.stateEquiv T.numCrossings s) hπ
    rw [hs] at hcirc
    rw [hcirc, pow_add, ← mul_assoc]
    refine congrArg₂ (· * ·) (congrArg (· * _) ?_) ?_
    · rw [hcard]; rfl
    · rcases partner_cases T s with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [if_pos h1, h2]
      · rw [if_neg (by rw [h1]; decide), h2]
  have h1 : (Published2.ConwayTangle.bracketPair A T).1 =
      ∑ s : T.State with T.partner s Diagram.endNW = Diagram.endSW, w s := rfl
  have h2 : (Published2.ConwayTangle.bracketPair A T).2 =
      ∑ s : T.State with T.partner s Diagram.endNW = Diagram.endNE, w s := rfl
  rw [hz, hi, hw, Prod.fst_swap, Prod.snd_swap, h1, h2, Finset.sum_mul, Finset.sum_mul,
    Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases partner_cases T s with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- Isomorphic codes have the same state sums for every pairing of the ends. -/
theorem capSum_eq_of_isIso {n : ℕ} {U V : UnorientedVirtualTangleDiagram n} (h : U.IsIso V)
    (x y d : R) (π : Fin n → Fin n) : U.capSum x y d π = V.capSum x y d π := by
  obtain ⟨hfree, e, r, hedge⟩ := isIso_iff.1 h
  refine Fintype.sum_equiv e.finsetCongr _ _ fun B => ?_
  have hn : U.numCrossings = V.numCrossings := Fin.equiv_iff_eq.1 ⟨e⟩
  have hc : (e.finsetCongr B).card = B.card := Finset.card_map _
  have hcirc : U.capCircles B π = V.capCircles (e.finsetCongr B) π := by
    refine congrArg₂ (· + ·) (numClassesUnder_congr (placeEquiv e r) hedge ?_) hfree
    rintro (z | i)
    · exact placeEquiv_smoothPartner e r B (inl z)
    · rfl
  rw [hc, hcirc]
  exact congrArg (fun k => x ^ (k - B.card) * _ * _) hn

/-- Two pairs of coefficients of one code on the tangles `0` and `∞`: their difference `(a, b)` is
any pair with `(a + b) d = 0` and `a d (1 - d) = 0`, where `d` is the value of a circle. -/
theorem isPairOf_iff_of_isPairOf {A : Rˣ} {U : UnorientedVirtualTangleDiagram 4} {v w : R × R}
    (hw : RowBracket.IsPairOf A U w) : RowBracket.IsPairOf A U v ↔
      ((v.1 - w.1) + (v.2 - w.2)) * RowBracket.loop A = 0 ∧
        (v.1 - w.1) * (RowBracket.loop A * (1 - RowBracket.loop A)) = 0 := by
  set d : R := RowBracket.loop A
  have key (π : Fin 4 → Fin 4) (hπ : IsPairing π) :
      U.capSum (A : R) ((A⁻¹ : Rˣ) : R) d π = v.1 * zeroTangle.capSum (A : R) ((A⁻¹ : Rˣ) : R) d π +
          v.2 * inftyTangle.capSum (A : R) ((A⁻¹ : Rˣ) : R) d π ↔
        (v.1 - w.1) * d ^ zeroTangle.capCircles ∅ π +
          (v.2 - w.2) * d ^ inftyTangle.capCircles ∅ π = 0 := by
    rw [hw π hπ, capSum_of_numCrossings_eq_zero _ _ _ _ rfl,
      capSum_of_numCrossings_eq_zero _ _ _ _ rfl]
    constructor <;> intro h <;> linear_combination -h
  have cases : ∀ π : Fin 4 → Fin 4, IsPairing π →
      (zeroTangle.capCircles ∅ π = 2 ∧ inftyTangle.capCircles ∅ π = 1) ∨
      (zeroTangle.capCircles ∅ π = 1 ∧ inftyTangle.capCircles ∅ π = 2) ∨
      (zeroTangle.capCircles ∅ π = 1 ∧ inftyTangle.capCircles ∅ π = 1) := by
    unfold IsPairing Function.Involutive
    decide +kernel
  constructor
  · intro h
    have h1 := (key ![1, 0, 3, 2] (by unfold IsPairing Function.Involutive; decide)).1
      (h _ (by unfold IsPairing Function.Involutive; decide))
    have h3 := (key ![2, 3, 0, 1] (by unfold IsPairing Function.Involutive; decide)).1
      (h _ (by unfold IsPairing Function.Involutive; decide))
    rw [show zeroTangle.capCircles ∅ ![1, 0, 3, 2] = 2 by decide +kernel,
      show inftyTangle.capCircles ∅ ![1, 0, 3, 2] = 1 by decide +kernel] at h1
    rw [show zeroTangle.capCircles ∅ ![2, 3, 0, 1] = 1 by decide +kernel,
      show inftyTangle.capCircles ∅ ![2, 3, 0, 1] = 1 by decide +kernel] at h3
    exact ⟨by linear_combination h3, by linear_combination h3 - h1⟩
  · rintro ⟨h1, h2⟩ π hπ
    refine (key π hπ).2 ?_
    rcases cases π hπ with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h, h']
    · linear_combination h1 - h2
    · linear_combination d * h1 + h2
    · linear_combination h1

/-- The coefficients of a code on the tangles `0` and `∞` are determined if the value `d` of a
circle and `1 - d` are not zero divisors. -/
theorem eq_of_isPairOf {A : Rˣ} (hd : RowBracket.loop A ∈ nonZeroDivisors R)
    (hd' : 1 - RowBracket.loop A ∈ nonZeroDivisors R) {U : UnorientedVirtualTangleDiagram 4}
    {v w : R × R} (hv : RowBracket.IsPairOf A U v) (hw : RowBracket.IsPairOf A U w) : v = w := by
  obtain ⟨h1, h2⟩ := (isPairOf_iff_of_isPairOf hw).1 hv
  have h3 := (mul_right_mem_nonZeroDivisors_eq_zero_iff (mul_mem hd hd')).1 h2
  rw [h3, zero_add] at h1
  exact Prod.ext (sub_eq_zero.1 h3)
    (sub_eq_zero.1 ((mul_right_mem_nonZeroDivisors_eq_zero_iff hd).1 h1))

/-- **Pairs of coefficients of a tangle diagram**, at every unit of every commutative ring: those in
the sense of the proofs differ from the official pair, taken in the other order, by the pairs
`(a, b)` with `(a + b) d = 0` and `a d (1 - d) = 0`, where `d` is the value of a circle. -/
theorem isPairOf_iff {A : Rˣ} (T : TangleB.PD 2 2) {v : R × R} :
    RowBracket.IsPairOf A T.toUnoriented v ↔
      ((v.1 - (Published2.ConwayTangle.bracketPair A T).2) +
          (v.2 - (Published2.ConwayTangle.bracketPair A T).1)) * RowBracket.loop A = 0 ∧
        (v.1 - (Published2.ConwayTangle.bracketPair A T).2) *
          (RowBracket.loop A * (1 - RowBracket.loop A)) = 0 :=
  isPairOf_iff_of_isPairOf (isPairOf_bracketPair A T)

/-- **The official pair of coefficients is the only one** in the sense of the proofs, up to the
order, exactly if the value `d` of a circle and `1 - d` are not zero divisors. -/
theorem forall_isPairOf_eq_iff {A : Rˣ} (T : TangleB.PD 2 2) :
    (∀ v, RowBracket.IsPairOf A T.toUnoriented v →
        v = (Published2.ConwayTangle.bracketPair A T).swap) ↔
      RowBracket.loop A ∈ nonZeroDivisors R ∧ 1 - RowBracket.loop A ∈ nonZeroDivisors R := by
  refine ⟨fun h => ⟨mem_nonZeroDivisors_iff_right.2 fun x hx => ?_,
    mem_nonZeroDivisors_iff_right.2 fun x hx => ?_⟩,
    fun h v hv => eq_of_isPairOf h.1 h.2 hv (isPairOf_bracketPair A T)⟩
  · have := congrArg Prod.fst (h ((Published2.ConwayTangle.bracketPair A T).swap + (x, 0))
      ((isPairOf_iff T).2 ⟨by simp [hx], by simp [← mul_assoc, hx]⟩))
    simpa using this
  · have := congrArg Prod.fst (h ((Published2.ConwayTangle.bracketPair A T).swap + (x, -x))
      ((isPairOf_iff T).2 ⟨by simp, by simp [mul_left_comm x, hx]⟩))
    simpa using this

/-- Ring homomorphisms carry the official coefficients to the official coefficients. -/
theorem map_bracketPair {S : Type*} [CommRing S] (f : R →+* S) (A : Rˣ) (T : TangleB.PD 2 2) :
    Prod.map f f (Published2.ConwayTangle.bracketPair A T) =
      Published2.ConwayTangle.bracketPair (Units.map f.toMonoidHom A) T := by
  have key : ∀ p : T.State → Prop, ∀ [DecidablePred p],
      f (∑ s : T.State with p s, (A : R) ^ (Finset.univ.filter fun c => s c = false).card *
        ((A⁻¹ : Rˣ) : R) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ T.numCircles s) =
      ∑ s : T.State with p s, (f A) ^ (Finset.univ.filter fun c => s c = false).card *
        (f ((A⁻¹ : Rˣ) : R)) ^ (Finset.univ.filter fun c => s c = true).card *
          (-(f A) ^ 2 - (f ((A⁻¹ : Rˣ) : R)) ^ 2) ^ T.numCircles s := fun p _ => by
    simp only [map_sum, map_mul, map_pow, map_sub, map_neg]
  exact Prod.ext (key _) (key _)

open LaurentPolynomial in
/-- **Coefficients of rational tangles agree**: for every continued fraction, at every unit of every
commutative ring, the pair that the proofs compute along the continued fraction is the official one
of the rational tangle, in the other order. -/
theorem rationalPair_eq (A : Rˣ) (l : List ℤ) : RowBracket.rationalPair A l =
    (Published2.ConwayTangle.bracketPair A (_root_.Diagram.rationalTangle l)).swap := by
  have hne : ∀ x : ℤ[T;T⁻¹], eval₂ (Int.castRingHom ℤ) 1 x ≠ 0 → x ∈ nonZeroDivisors ℤ[T;T⁻¹] :=
    fun x hx => mem_nonZeroDivisors_of_ne_zero fun h => hx (by rw [h, map_zero])
  have hloop : eval₂ (Int.castRingHom ℤ) 1 (RowBracket.loop RowBracket.variableUnit) = -2 := by
    rw [RowBracket.map_loop, show Units.map (eval₂ (Int.castRingHom ℤ) 1).toMonoidHom
      RowBracket.variableUnit = 1 from Units.ext (by simp [RowBracket.variableUnit])]
    simp [RowBracket.loop]
  have hgen : RowBracket.rationalPair RowBracket.variableUnit l =
      (Published2.ConwayTangle.bracketPair RowBracket.variableUnit
        (_root_.Diagram.rationalTangle l)).swap := by
    refine eq_of_isPairOf (hne _ (by rw [hloop]; decide))
      (hne _ (by rw [map_sub, map_one, hloop]; decide)) (fun π hπ => ?_)
        (isPairOf_bracketPair _ _)
    rw [← capSum_eq_of_isIso (VirtualTangle.isIso_rationalTangle l)]
    exact RowBracket.isCombination_rationalTangle _ l π hπ
  let f : ℤ[T;T⁻¹] →+* R := eval₂ (Int.castRingHom R) A
  have hA : Units.map f.toMonoidHom RowBracket.variableUnit = A :=
    Units.ext (by simp [f, RowBracket.variableUnit])
  have := congrArg (Prod.map f f) hgen
  rw [RowBracket.map_rationalPair, hA] at this
  rw [this, ← hA, ← map_bracketPair]
  rfl

end Published2.Links.ConwayTangle
