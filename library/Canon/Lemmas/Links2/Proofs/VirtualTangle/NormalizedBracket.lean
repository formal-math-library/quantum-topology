import Canon.Lemmas.Links2.Proofs.VirtualTangle.Bracket
import Canon.Tangle.NormalizedKauffmanBracket

/-!
# The normalised bracket of an oriented tangle diagram

The proofs attach to a code `Canon.VirtualTangleDiagram` of an oriented tangle diagram a morphism of
the Temperley–Lieb category, its normalised Kauffman bracket.  The official oriented diagrams are
plane diagrams `TangleB.PD a b` with an orientation.  Their codes are exactly the planar codes, and
for these the two brackets agree.

## Main definitions and results

* `Published2.Links.VirtualTangle.orientedCode`: the code of an oriented plane tangle diagram.
* `Published2.Links.VirtualTangle.exists_orientedCode_eq_iff`: the planar codes are the codes that
  occur.
* `Published2.Links.VirtualTangle.homEquiv_khovanovBracket`: the brackets of diagrams without
  directions agree.
* `Published2.Links.VirtualTangle.homEquiv_normalizedBracket`: the normalised brackets agree.
* `Published2.Links.VirtualTangle.homEquiv_normalizedBracket_of_even`: the same for the official
  normalised bracket of an `(m, n)`-tangle.
-/

open Canon Canon.UnorientedVirtualTangleDiagram LaurentPolynomial Sum
open TangleB.PD (boundaryEquiv)

namespace Published2.Links.VirtualTangle

variable {a b : ℕ}

/-- The bracket of the proofs is the state sum with the weights `1` and `-q⁻¹`. -/
theorem khovanovBracket_eq_matchingSum (D : UnorientedVirtualTangleDiagram (a + b)) :
    D.khovanovBracket = D.matchingSum 1 (-T (-1)) (T 1 + T (-1)) :=
  khovanovBracket_eq_sum_pairingSum D

/-- **Brackets agree**: the bracket which the proofs attach to the code of a plane tangle diagram is
the official one. -/
theorem homEquiv_khovanovBracket (P : TangleB.PD a b) :
    TemperleyLieb.homEquiv _ a b P.toUnoriented.khovanovBracket = P.bracket := by
  let q : ℤ[T;T⁻¹]ˣ := ⟨T 1, T (-1), by rw [← T_add]; rfl, by rw [← T_add]; rfl⟩
  have h := homEquiv_matchingSum P q (u := 1) (v := -T (-1)) (δ := T 1 + T (-1)) (mul_one _).symm
    rfl
  have hq : eval₂ (Int.castRingHom ℤ[T;T⁻¹]) q = RingHom.id _ := by
    ext x
    · simp
    · simp [q]
  rw [khovanovBracket_eq_matchingSum, h, one_pow, one_smul]
  simp only [hq]
  exact Finsupp.mapRange_id _

variable (P : TangleB.PD a b) (o : P.Orientation)

/-- The darts of an oriented tangle diagram, named by slots and ends: the slots of a crossing are
numbered counterclockwise from the dart at which the lower strand arrives. -/
def orientedPlace : (Fin P.numCrossings × Fin 4) ⊕ Fin (a + b) ≃ P.Dart :=
  (placeEquiv (D := P.toUnoriented) (D' := P.toUnoriented) (Equiv.refl _)
    fun c => o.out (inl (c, P.slotShift c))).trans P.placeMap

/-- The strands are directed as in a code of the proofs: the lower strand arrives at the slot `0`
and leaves at the slot `2`. -/
theorem out_orientedPlace (x : (Fin P.numCrossings × Fin 4) ⊕ Fin (a + b)) :
    o.out (orientedPlace P o x) = Sum.elim (fun y : Fin P.numCrossings × Fin 4 =>
      ![false, o.out (orientedPlace P o (inl (y.1, 1))), true,
        !o.out (orientedPlace P o (inl (y.1, 1)))] y.2)
      (fun i => o.out (orientedPlace P o (inr i))) x := by
  rcases x with ⟨c, i⟩ | i
  · have key : ∀ (f : ZMod 4 → Bool) (k : ZMod 4), (∀ j, f (j + 2) = !f j) → ∀ i : Fin 4,
        f ((ZMod.finEquiv 4) (i + if f k then 2 else 0) + k) =
          ![false, f ((ZMod.finEquiv 4) (1 + if f k then 2 else 0) + k), true,
            !f ((ZMod.finEquiv 4) (1 + if f k then 2 else 0) + k)] i := by decide
    exact key (fun j => o.out (inl (c, j))) (P.slotShift c) (fun j => o.out_opp (c, j)) i
  · rfl

/-- The code of an oriented plane tangle diagram: the same crossings and arcs, the slots of a
crossing being numbered counterclockwise from the dart at which the lower strand arrives, and the
end points round the boundary of the strip. -/
def orientedCode : Canon.VirtualTangleDiagram (a + b) where
  numCrossings := P.numCrossings
  numFreeCircles := P.loops
  edge := (orientedPlace P o).trans (P.edgePerm.trans (orientedPlace P o).symm)
  edge_edge x := by
    show (orientedPlace P o).symm (P.edge (orientedPlace P o
      ((orientedPlace P o).symm (P.edge (orientedPlace P o x))))) = x
    rw [Equiv.apply_symm_apply, P.edge_edge, Equiv.symm_apply_apply]
  edge_ne x h := P.edge_ne (orientedPlace P o x) ((Equiv.symm_apply_eq _).1 h)
  isPositive c := o.out (orientedPlace P o (inl (c, 1)))
  isInward i := o.out (orientedPlace P o (inr i))
  edge_outgoing x := by
    refine (out_orientedPlace P o _).symm.trans
      (Eq.trans ?_ (congrArg not (out_orientedPlace P o x)))
    exact (congrArg o.out ((orientedPlace P o).apply_symm_apply _)).trans (o.out_edge _)

/-- Without the directions, the code of an oriented tangle diagram is that of the diagram. -/
theorem isIso_orientedCode :
    (orientedCode P o).toUnorientedVirtualTangleDiagram.IsIso P.toUnoriented := by
  refine isIso_iff.2 ⟨rfl, Equiv.refl _, fun c => o.out (inl (c, P.slotShift c)), fun x => ?_⟩
  refine P.placeMap.injective (Eq.trans ?_ (P.placeMap_edge_toUnoriented _).symm)
  exact (orientedPlace P o).apply_symm_apply _

/-- The sign of a crossing in three ways: by the direction of the upper strand at the slot `1`, by
the resolution which respects the directions, and by the order in which the strands leave. -/
theorem sign_cases (c : P.Crossing) :
    (o.out (orientedPlace P o (inl (c, 1))) = true ↔
      ∀ i : ZMod 4, o.out (inl (P.smooth (fun _ => false) (c, i))) = !o.out (inl (c, i))) ∧
    (o.out (orientedPlace P o (inl (c, 1))) = false ↔
      ∀ i : ZMod 4, o.out (inl (P.smooth (fun _ => true) (c, i))) = !o.out (inl (c, i))) ∧
    (o.out (orientedPlace P o (inl (c, 1))) = true ↔ ∃ i : ZMod 4, P.isOver (c, i) = true ∧
      o.out (inl (c, i)) = true ∧ o.out (inl (c, i + 1)) = true) ∧
    (o.out (orientedPlace P o (inl (c, 1))) = false ↔ ∃ i : ZMod 4, P.isOver (c, i) = true ∧
      o.out (inl (c, i)) = true ∧ o.out (inl (c, i - 1)) = true) := by
  have key : ∀ (f : ZMod 4 → Bool) (t : Bool), (∀ j, f (j + 2) = !f j) →
      let k : ZMod 4 := if t = true then 0 else 1
      let p := f ((ZMod.finEquiv 4) (1 + if f k then 2 else 0) + k)
      let front := fun i : ZMod 4 => decide (i = 1 ∨ i = 3) == t
      (p = true ↔ ∀ i, f (if front i = false then i + 1 else i - 1) = !f i) ∧
      (p = false ↔ ∀ i, f (if front i = true then i + 1 else i - 1) = !f i) ∧
      (p = true ↔ ∃ i, front i = true ∧ f i = true ∧ f (i + 1) = true) ∧
      (p = false ↔ ∃ i, front i = true ∧ f i = true ∧ f (i - 1) = true) := by decide
  have h := key (fun j => o.out (inl (c, j))) (P.oddOver c) fun j => o.out_opp (c, j)
  have hs : ∀ (t : Bool) (i : ZMod 4), P.smooth (fun _ => t) (c, i) =
      (c, if P.isOver (c, i) = t then i + 1 else i - 1) := fun t i =>
    (apply_ite (Prod.mk c) _ _ _).symm
  simp only [hs]
  exact h

/-- The codes of the oriented plane tangle diagrams are the planar codes. -/
theorem exists_orientedCode_eq_iff {D : VirtualTangleDiagram (a + b)} :
    (∃ (P : TangleB.PD a b) (o : P.Orientation), orientedCode P o = D) ↔ D.IsPlanar := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨P, o, rfl⟩
    exact (isIso_orientedCode P o).isPlanar_iff.2 (isPlanar_toUnoriented P)
  let P := ofUnoriented D.toUnorientedVirtualTangleDiagram h
  let o : P.Orientation :=
    { out := fun x => Sum.elim (fun y : Fin D.numCrossings × Fin 4 =>
        ![false, D.isPositive y.1, true, !D.isPositive y.1] y.2) D.isInward
          ((dartEquiv _ a b).symm x)
      out_edge := fun x => by
        refine Eq.trans ?_ (D.edge_outgoing ((dartEquiv _ a b).symm x))
        exact congrArg _ ((dartEquiv _ a b).symm_apply_apply _)
      out_opp := fun x => by
        have key : ∀ (p : Bool) (i : Fin 4), (![false, p, true, !p] : Fin 4 → Bool) (i + 2) =
          !(![false, p, true, !p] : Fin 4 → Bool) i := by decide
        exact key (D.isPositive x.1) x.2
      loopDir := fun _ => false }
  refine ⟨P, o, ?_⟩
  have hp : orientedPlace P o = dartEquiv _ a b := by
    ext1 x
    rcases x with ⟨c, i⟩ | i
    · exact congrArg Sum.inl (Prod.ext rfl ((add_zero _).trans (add_zero i)))
    · rfl
  have key : ∀ {D D' : VirtualTangleDiagram (a + b)}, D.numCrossings = D'.numCrossings →
      D.numFreeCircles = D'.numFreeCircles → HEq D.edge D'.edge → HEq D.isPositive D'.isPositive →
        D.isInward = D'.isInward → D = D' := by
    rintro ⟨⟨n, k, E, _, _⟩, p, i, _⟩ ⟨⟨n', k', E', _, _⟩, p', i', _⟩ hn hk hE hp hi
    dsimp only at hn hk hE hp hi
    subst hn hk hi
    obtain rfl := eq_of_heq hE
    obtain rfl := eq_of_heq hp
    rfl
  refine key rfl rfl (heq_of_eq (Equiv.ext fun x => ?_)) (heq_of_eq (funext fun c => ?_))
    (funext fun i => ?_)
  · have hφ : ∀ x, (dartEquiv D.numCrossings a b).symm (dartEquiv _ a b (D.edge
        ((dartEquiv _ a b).symm (dartEquiv _ a b x)))) = D.edge x := fun x => by
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    show (orientedPlace P o).symm (P.edge (orientedPlace P o x)) = D.edge x
    rw [hp]
    exact hφ x
  · show o.out (orientedPlace P o (inl (c, 1))) = D.isPositive c
    rw [hp]
    rfl
  · exact congrArg D.isInward ((boundaryEquiv a b).apply_symm_apply i)

/-- **Normalised brackets agree**: the normalised bracket which the proofs attach to the code of an
oriented plane tangle diagram is the official one. -/
theorem homEquiv_normalizedBracket :
    TemperleyLieb.homEquiv _ a b (orientedCode P o).normalizedBracket = P.normalizedBracket o := by
  have h0 : (orientedCode P o).numPositive = P.yCount o :=
    congrArg Finset.card (Finset.filter_congr fun c _ => (sign_cases P o c).1)
  have h1 : (orientedCode P o).numNegative = P.xCount o :=
    congrArg Finset.card (Finset.filter_congr fun c _ => (sign_cases P o c).2.1)
  rw [VirtualTangleDiagram.normalizedBracket, map_smul, khovanovBracket_eq_matchingSum,
    (isIso_orientedCode P o).matchingSum_eq, ← khovanovBracket_eq_matchingSum,
    homEquiv_khovanovBracket, h0, h1]
  rfl

/-- The two official normalised brackets agree. -/
theorem normalizedKauffmanBracket_eq {m n : ℕ} (P : TangleB.PD (2 * n) (2 * m))
    (o : P.Orientation) : P.normalizedBracket o = P.normalizedKauffmanBracket m n o := by
  have h0 : P.yCount o = TangleB.PD.normalizedKauffmanBracket.positiveCrossings P o :=
    congrArg Finset.card (Finset.filter_congr fun c _ =>
      (sign_cases P o c).1.symm.trans (sign_cases P o c).2.2.1)
  have h1 : P.xCount o = TangleB.PD.normalizedKauffmanBracket.negativeCrossings P o :=
    congrArg Finset.card (Finset.filter_congr fun c _ =>
      (sign_cases P o c).2.1.symm.trans (sign_cases P o c).2.2.2)
  rw [TangleB.PD.normalizedBracket, h0, h1]
  rfl

/-- **Normalised brackets agree** for `(m, n)`-tangles, which have `2 n` end points on the bottom
line and `2 m` on the top line: the bracket of the proofs is the official bracket `K(D)`. -/
theorem homEquiv_normalizedBracket_of_even {m n : ℕ} (P : TangleB.PD (2 * n) (2 * m))
    (o : P.Orientation) :
    TemperleyLieb.homEquiv _ (2 * n) (2 * m) (orientedCode P o).normalizedBracket =
      P.normalizedKauffmanBracket m n o :=
  (homEquiv_normalizedBracket P o).trans (normalizedKauffmanBracket_eq P o)

end Published2.Links.VirtualTangle
