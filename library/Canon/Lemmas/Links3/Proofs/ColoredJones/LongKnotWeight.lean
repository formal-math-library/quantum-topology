import Canon.Lemmas.Diagram.TurnOverCircles
import Canon.Lemmas.Links3.Proofs.ColoredJones.LargeColour
import Canon.Lemmas.Links3.Proofs.Diagram.CodeComponents
import Canon.Lemmas.Links3.Proofs.StateSum.VertexModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.MelvinMorton.Expansion
import Canon.Published3.ColoredJones.LongKnotWeight

/-!
# The state sum of a long knot in variable colour

The proof of the Melvin–Morton conjecture looks at a knot from the other side of the plane: in its
state sum the lower strand of a crossing comes first, and the exponents of the edges are their
clockwise turns.  So the weight of a labelling of a diagram is the official weight for the diagram
turned over, with `q^{1/2} = A²` and `x^{1/2} = Z²`.  The basis vectors differ by scalars that can
vanish.  They cancel in the weight of a labelling, as every edge ends at one crossing and begins at
one; this is seen for two variables `A` and `Z`.

## Main results

* `Published3.Links.LongKnotWeight.colourStateWeight_eq`: the weights of a labelling agree.
-/

noncomputable section

open Diagram Finset LaurentPolynomial
open Diagram.PD (ofUnoriented ofLinkOrientation)
open Canon.MelvinMorton hiding gauge
open Published3.LargeColour Published3.Links.LargeColour

namespace Published3.Links.LongKnotWeight

section Map

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

/-- A ring map takes a power of a unit to the power of its image. -/
theorem map_val_zpow (u : Rˣ) (n : ℤ) :
    φ ((u ^ n : Rˣ) : R) = ((Units.map φ.toMonoidHom u ^ n : Sˣ) : S) :=
  congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) u n)

/-- A ring map takes a Gaussian binomial coefficient to that of the image. -/
theorem map_qBinomial (v : Rˣ) : ∀ n k : ℕ, φ (QuantumGroup.qBinomial v n k) =
    QuantumGroup.qBinomial (Units.map φ.toMonoidHom v) n k
  | _, 0 => by simp
  | 0, _ + 1 => by simp [QuantumGroup.qBinomial]
  | n + 1, k + 1 => by
    simp only [QuantumGroup.qBinomial, map_add, map_mul, map_val_zpow, map_qBinomial v n]

/-- A ring map takes the large colour R-matrix to that of the images. -/
theorem map_rMatrix (s z : Rˣ) (a b : ℕ × ℕ) : φ (rMatrix s z a b) =
    rMatrix (Units.map φ.toMonoidHom s) (Units.map φ.toMonoidHom z) a b := by
  rw [rMatrix, rMatrix]
  split_ifs
  · simp only [coefficient, map_mul, map_prod, map_sub, map_one, Units.val_mul, map_val_zpow,
      map_qBinomial]
  · exact map_zero φ

end Map

section Crossings

variable (D : Canon.LinkDiagram) {R : Type*} [CommRing R] (A Z : Rˣ)
  (l : Fin D.numCrossings × Bool → ℕ)

/-- The official entry for the labels at a crossing, the lower strand first. -/
def officialEntry (c : Fin D.numCrossings) : R :=
  rMatrix (A ^ (if D.isPositive c then 2 else -2 : ℤ)) (Z ^ (if D.isPositive c then 2 else -2 : ℤ))
    (l (D.nextVisit (c, true)), l (D.nextVisit (c, false))) (l (c, false), l (c, true))

/-- The weight of the proofs for the labels at a crossing. -/
def entry (c : Fin D.numCrossings) : R :=
  colourWeight A Z (D.isPositive c) (l (c, true)) (l (c, false)) (l (D.nextVisit (c, true)))
    (l (D.nextVisit (c, false)))

/-- The weights of all crossings agree up to the scalars of the labels. -/
theorem prod_entry_mul_gauge :
    (∏ c, entry D A Z l c) * ∏ v, gauge A Z (l v) =
      (∏ c, officialEntry D A Z l c) * ∏ v, gauge A Z (l v) := by
  have h1 (f : Fin D.numCrossings × Bool → R) : ∏ v, f v = ∏ c, f (c, true) * f (c, false) := by
    rw [Fintype.prod_prod_type]
    simp
  calc _ = (∏ c, entry D A Z l c) * ∏ v, gauge A Z (l (D.nextVisit v)) := by
        rw [Equiv.prod_comp D.nextVisit fun v => gauge A Z (l v)]
    _ = _ := by
        rw [h1, h1, ← prod_mul_distrib, ← prod_mul_distrib]
        exact prod_congr rfl fun c _ => colourWeight_mul_gauge A Z _ _ _ _ _

/-- The first of two variables. -/
def varA : ℤ[T;T⁻¹][T;T⁻¹]ˣ := Units.map LaurentPolynomial.C.toMonoidHom (isUnit_T 1).unit

/-- The second of two variables. -/
def varZ : ℤ[T;T⁻¹][T;T⁻¹]ˣ := (isUnit_T 1).unit

/-- The ring map that puts two units in the place of the variables. -/
def evalTwo : ℤ[T;T⁻¹][T;T⁻¹] →+* R := eval₂ (eval₂ (Int.castRingHom R) A) Z

/-- The value of the first variable. -/
theorem map_varA : Units.map (evalTwo A Z).toMonoidHom varA = A := by
  ext
  change evalTwo A Z (LaurentPolynomial.C (T 1)) = A
  rw [evalTwo, eval₂_C, eval₂_T, zpow_one]

/-- The value of the second variable. -/
theorem map_varZ : Units.map (evalTwo A Z).toMonoidHom varZ = Z := by
  ext
  change evalTwo A Z (T 1) = Z
  rw [evalTwo, eval₂_T, zpow_one]

/-- The scalars of the labels are not zero for two variables. -/
theorem gauge_var_ne_zero (j : ℕ) : gauge varA varZ j ≠ 0 := by
  refine mul_ne_zero (Units.ne_zero _) (prod_ne_zero_iff.2 fun i _ h => ?_)
  have h1 := congrArg (evalTwo (1 : ℚˣ) (Units.mk0 2 two_ne_zero)) h
  rw [map_sub, map_one, Units.val_mul, map_mul, map_val_zpow, map_val_zpow, map_varA, map_varZ,
    map_zero] at h1
  norm_num at h1

/-- **The weights of all crossings agree.** -/
theorem prod_entry_eq : ∏ c, entry D A Z l c = ∏ c, officialEntry D A Z l c := by
  have h := mul_right_cancel₀ (prod_ne_zero_iff.2 fun v _ => gauge_var_ne_zero (l v))
    (prod_entry_mul_gauge D varA varZ l)
  have h1 := congrArg (evalTwo A Z) h
  simpa only [map_prod, entry, officialEntry, map_colourWeight, map_rMatrix, map_zpow, map_varA,
    map_varZ] using h1

end Crossings

/-- The edges of a diagram as edges of the diagram turned over. -/
def turnOverEdge (P : PD) : P.Edge ≃ P.turnOver.Edge :=
  Equiv.sumCongr (Quotient.congr P.turnOverDart fun d d' => by
    rw [P.edgeSetoid_iff, P.turnOver.edgeSetoid_iff, P.turnOver_edge_turnOverDart,
      EmbeddingLike.apply_eq_iff_eq, EmbeddingLike.apply_eq_iff_eq]) (.refl _)

/-- The edge at a dart of the diagram turned over. -/
theorem turnOverEdge_symm_edgeOf (P : PD) (c : P.Crossing) (i : ZMod 4) :
    (turnOverEdge P).symm (P.turnOver.edgeOf (c, i)) = P.edgeOf (c, -i) :=
  rfl

variable (D : Canon.LinkDiagram) (h : D.IsPlanar)

/-- The weight of a crossing of the diagram turned over. -/
theorem crossingWeight_turnOver {R : Type*} [CommRing R] (s z : Rˣ) (c : Fin D.numCrossings)
    (f : ZMod 4 → ℕ) :
    Published3.LargeColour.crossingWeight s z (ofLinkOrientation D h).turnOver c
        (fun i => f (-i)) =
      rMatrix (s ^ (if D.isPositive c then 1 else -1 : ℤ))
        (z ^ (if D.isPositive c then 1 else -1 : ℤ)) (f (D.outSlot c true), f (D.outSlot c false))
        (f (D.inSlot c false), f (D.inSlot c true)) := by
  have h3 : (-1 : ZMod 4) = 3 := by decide
  have hlow : Published3.QuantumSl2.lowerLeft (ofLinkOrientation D h).turnOver c =
      if D.isPositive c then 0 else 3 := by
    simp only [Published3.QuantumSl2.lowerLeft, PD.Orientation.turnOver, neg_zero, h3]
    change (if D.isOutgoing (c, 0) then (if D.isOutgoing (c, 3) then (2 : ZMod 4) else 1) else
      if D.isOutgoing (c, 3) then 3 else 0) = _
    cases hc : D.isPositive c <;> simp [Canon.LinkDiagram.isOutgoing, hc]
  have hs := (PD.turnOver_sign _ (ofLinkOrientation D h) c).trans (PD.sign_ofLinkOrientation D h c)
  unfold Published3.LargeColour.crossingWeight
  dsimp only
  rw [hlow, hs]
  have h0 : ∀ f : ZMod 4 → ℕ, f (-(3 + 2)) = f 3 ∧ f (-(3 + 3)) = f 2 ∧ f (-(3 + 1)) = f 0 ∧
      f (-3) = f 1 ∧ f (-(0 + 3)) = f 1 ∧ f (-(0 + 2)) = f 2 ∧ f (-0) = f 0 ∧ f (-(0 + 1)) = f 3 :=
    fun f => ⟨congrArg f (by decide), congrArg f (by decide), congrArg f (by decide),
      congrArg f (by decide), congrArg f (by decide), congrArg f (by decide),
      congrArg f (by decide), congrArg f (by decide)⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h0 f
  simp only [Canon.LinkDiagram.sign, Canon.LinkDiagram.inSlot, Canon.LinkDiagram.outSlot]
  by_cases hc : D.isPositive c = true
  · simp only [hc, Bool.false_eq_true, if_false, if_true, zpow_one, h5, h6, h7, h8]
    rfl
  · simp only [hc, Bool.false_eq_true, if_false, if_true, zpow_neg_one, h1, h2, h3, h4]
    rw [if_neg (by decide)]
    rfl

/-- The edges of a diagram turned over: for each visit of a crossing of the diagram the edge that
ends there, and the free circles. -/
def edgeEquiv : (Fin D.numCrossings × Bool) ⊕ Fin D.numFreeCircles ≃
    (ofUnoriented D.toUnorientedDiagram h).turnOver.Edge :=
  (visitEdgeEquiv D h).trans (turnOverEdge _)

/-- **The weights of a labelling agree**: the weight of a labelling of the edges of a planar
oriented diagram, with the edge at `v₀` cut open, is the official weight for the diagram turned
over.  Free circles make no turns, so they have the weight `1`. -/
theorem colourStateWeight_eq {R : Type*} [CommRing R] (A Z : Rˣ)
    (s : Fin D.numCrossings × Bool → ℤ) (v₀ : Fin D.numCrossings × Bool)
    (l : Fin D.numCrossings × Bool → ℕ) (k : Fin D.numFreeCircles → ℕ) :
    colourStateWeight D A Z s v₀ l =
      longKnotWeight (A ^ 2) (Z ^ 2) (ofLinkOrientation D h).turnOver
        (fun e => Sum.elim s 0 ((edgeEquiv D h).symm e)) (edgeEquiv D h (.inl v₀))
        fun e => Sum.elim l k ((edgeEquiv D h).symm e) := by
  refine congrArg₂ (· * ·) ((prod_entry_eq D A Z l).trans (prod_congr rfl fun c _ => ?_)) ?_
  · refine Eq.trans ?_ (crossingWeight_turnOver D h (A ^ 2) (Z ^ 2) c fun i =>
      Sum.elim l k ((visitEdgeEquiv D h).symm
        ((ofUnoriented D.toUnorientedDiagram h).edgeOf (c, i)))).symm
    have h2 (u : Rˣ) (b : Bool) : (u ^ 2) ^ (if b then 1 else -1 : ℤ) =
        u ^ (if b then 2 else -2 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      cases b <;> rfl
    have hin (b : Bool) := congrArg (Sum.elim l k) (visitEdgeEquiv_symm_inSlot D h c b)
    have hout (b : Bool) := congrArg (Sum.elim l k) (visitEdgeEquiv_symm_outSlot D h c b)
    rw [officialEntry, h2, h2]
    exact congrArg₂ _ (congrArg₂ Prod.mk (hout true).symm (hout false).symm)
      (congrArg₂ Prod.mk (hin false).symm (hin true).symm)
  · refine Eq.trans ?_ ((edgeEquiv D h).prod_comp _)
    rw [Fintype.prod_sum_type]
    simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, EmbeddingLike.apply_eq_iff_eq,
      Sum.inl.injEq, reduceCtorEq, if_false]
    refine (mul_one _).symm.trans (congrArg₂ (· * ·) (prod_congr rfl fun v _ => ?_)
      (prod_eq_one fun j _ => ?_).symm)
    · rw [← edgeWeight_eq]
      by_cases hv : v = v₀
      · rw [if_pos hv, hv, Function.update_self]
        rfl
      · rw [if_neg hv, Function.update_of_ne hv]
    · simp [pivotalWeight]

end Published3.Links.LongKnotWeight
