/-
The official discs and those of cobordisms as kinds of discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Kinds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialCount
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.Problem
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Chord

/-!
# The kinds of discs that are counted

The differential of a conormal torus, that of a link, the product of two mixed chords and the maps
given by a cobordism count discs of different kinds, with the same buildings at their ends.

## Main definitions

* `KnotContact.knotKind`: the discs of a conormal torus.
* `KnotContact.linkKind`, `KnotContact.productKind`: those of a link with one and with two positive
  punctures.
* `KnotContact.Cobordism.kind`, `KnotContact.Cobordism.productKind`: those of a cobordism.
-/

noncomputable section

namespace KnotContact

/-- The restriction of a disc to the open half plane. -/
def IsDisc.halfMap {L : Set Phase} {J : Phase → Phase →L[ℝ] Phase} {k : ℕ} {x : Fin k → ℝ}
    {u : ℂ → Phase} {top : ℂ → Phase} {ends : Fin k → ℂ → Phase} (h : IsDisc L J x u top ends) :
    HalfMap where
  toFun z := u z
  continuous_toFun := h.contDiffOn.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    fun z => ⟨z.im_pos.le, fun i hi => z.im_pos.ne' (by
      rw [← UpperHalfPlane.coe_im, hi, Complex.ofReal_im])⟩

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase} {N : ℝ → Space}

/-- The discs of a conormal torus. -/
def knotKind (hN : IsSeifertNormal K N) (cap : ∀ c : ReebChord K, FramedCapping J c)
    (path : ∀ c, FramedPath K N c) : DiscKind (ReebChord K) (ReebChord K) where
  Disc := ConeDisc K J
  top := ConeDisc.positive
  arity := ConeDisc.arity
  puncture := ConeDisc.puncture
  chord := ConeDisc.negative
  map := ConeDisc.halfMap
  scalings := Units.posSubgroup ℝ
  IsRigid := ConeDisc.IsRigid
  HasSign D := D.HasFramedSign cap
  HasArcs D β m := ∃ A n, D.HasArcTurns hN (fun c => (path c).toCappingCoord) A ∧
    D.HasFramedWeight hN path n ∧
    β = (fun j => Multiplicative.ofAdd (A j 0, A j 1)) ∧ m = n 2

section Link

variable {p : Space} (J)

/-- The rules that say which classes the boundary arcs of a disc on a link have, and which exponent
of `U`. -/
abbrev LinkRule (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase) : Type :=
  (D : LinkDisc K p J) → (Fin (D.arity + 1) → Multiplicative (ℤ × ℤ)) → ℤ → Prop

/-- The rule by the frames `e` of the chords.  The exponent is that of the image of `U` under `κ`,
which is zero where `U` is set to one. -/
def linkRule (S : LinkCoordinates K p) (e : LinkChord K p → S.FramedChord) (κ : ℤ →+ ℤ) :
    LinkRule K p J := fun D β m =>
  ∃ A, S.HasClasses D.toFun D.puncture
      (fun i => bif D.isPositive i then (e (D.chord i)).reverse else e (D.chord i)) (e D.top) A ∧
    (β = fun j => Multiplicative.ofAdd (A j 0, A j 1)) ∧ m = κ (∑ j, A j 2)

variable {J}

/-- The discs of a link with one positive puncture whose chords are those given by `sel`. -/
def linkKind (W : LinkRule K p J) {X : Type} (sel : X → LinkChord K p) (cap : X → EndOperator) :
    DiscKind X X where
  Disc := Σ D : LinkDisc K p J, {c : X × (Fin D.arity → X) //
    D.top = sel c.1 ∧ ∀ i, D.isPositive i = false ∧ D.chord i = sel (c.2 i)}
  top t := t.2.1.1
  arity t := t.1.arity
  puncture t := t.1.puncture
  chord t := t.2.1.2
  map t := t.1.isDisc.halfMap
  scalings := Units.posSubgroup ℝ
  IsRigid t := (sel t.2.1.1).degree = ∑ i, (sel (t.2.1.2 i)).degree + 1
  HasSign t := (linkTarget K p J).HasSign t.1.puncture t.1.toFun (t.1.top.radial J)
    ((linkTarget K p J).symmetryFields t.1.puncture t.1.toFun) (cap t.2.1.1)
      fun i => cap (t.2.1.2 i)
  HasArcs t := W t.1

/-- The discs of a link with two positive punctures, at infinity at a chord to the knot from `p` and
at the last finite puncture at one to `p` from the knot, and with pure chords at the other ones. -/
def productKind (W : LinkRule K p J) (cap cocap : LinkChord K p → EndOperator) :
    DiscKind (LinkChord K p × LinkChord K p) (LinkChord K p) where
  Disc := Σ (D : LinkDisc K p J) (n : ℕ), {c : LinkChord K p × (Fin n → LinkChord K p) //
    ∃ h : n + 1 = D.arity, (D.top.IsToKnot ∧ c.1.IsFromKnot ∧ ∀ i, (c.2 i).IsPure) ∧
      (D.isPositive (Fin.cast h (Fin.last n)) = true ∧ D.chord (Fin.cast h (Fin.last n)) = c.1) ∧
        ∀ i : Fin n, D.isPositive (Fin.cast h i.castSucc) = false ∧
          D.chord (Fin.cast h i.castSucc) = c.2 i}
  top t := (t.1.top, t.2.2.1.1)
  arity t := t.2.1
  puncture t i := t.1.puncture (Fin.cast t.2.2.2.fst i.castSucc)
  chord t := t.2.2.1.2
  map t := t.1.isDisc.halfMap
  scalings := Units.posSubgroup ℝ
  IsRigid t := t.1.top.degree + t.2.2.1.1.degree = ∑ i, (t.2.2.1.2 i).degree + 1
  HasSign t := (linkTarget K p J).HasSign t.1.puncture t.1.toFun (t.1.top.radial J)
    ((linkTarget K p J).symmetryFields t.1.puncture t.1.toFun) (cap t.1.top)
      (t.1.insertedAt cap cocap)
  HasArcs t β m := ∃ γ, W t.1 γ m ∧
    β = fun j => γ (Fin.cast (congrArg (· + 1) t.2.2.2.fst) j.castSucc)

/-- The second positive puncture of such a disc. -/
def secondPuncture {W : LinkRule K p J} {cap cocap : LinkChord K p → EndOperator}
    (t : (productKind W cap cocap).Disc) : ℝ :=
  t.1.puncture (Fin.cast t.2.2.2.fst (Fin.last t.2.1))

end Link

/-- A chord of the torus as a chord of the link. -/
def ReebChord.toLinkChord (p : Space) (c : ReebChord K) : LinkChord K p :=
  ⟨c.start, c.length, c.length_pos, .inl c.start_mem, .inl c.finish_mem⟩

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- The rules that say which classes the boundary arcs of a disc have, and which exponent of `U`. -/
abbrev ArcRule : Type :=
  (D : C.Disc) → (Fin (D.arity + 1) → Multiplicative (ℤ × ℤ)) → ℤ → Prop

/-- The rule by the frames `e₀` of the lower and `e₁` of the upper chords.  The exponent is that of
the image of `U` under `κ`, which is zero where `U` is set to one. -/
def arcRule (S : LinkCoordinates K₀ p₀) (e₀ : LinkChord K₀ p₀ → S.FramedChord)
    (e₁ : LinkChord K₁ p₁ → S.FramedChord) (κ : ℤ →+ ℤ) : C.ArcRule := fun D β m =>
  ∃ A, S.HasClasses D.toFun D.puncture (fun i => (D.chord i).elim e₀ fun a => (e₁ a).reverse)
      (e₁ D.top) A ∧
    (β = fun j => Multiplicative.ofAdd (A j 0, A j 1)) ∧ m = κ (∑ j, A j 2)

/-- The discs of a cobordism with one positive puncture, at a chord of `X`, and negative ones at
chords of `Y`. -/
def kind (W : C.ArcRule) {X Y : Type} (upper : X → LinkChord K₁ p₁) (lower : Y → LinkChord K₀ p₀)
    (cap₁ : X → EndOperator) (cap₀ : Y → EndOperator) : DiscKind X Y where
  Disc := Σ D : C.Disc, {c : X × (Fin D.arity → Y) //
    D.top = upper c.1 ∧ ∀ i, D.chord i = .inl (lower (c.2 i))}
  top t := t.2.1.1
  arity t := t.1.arity
  puncture t := t.1.puncture
  chord t := t.2.1.2
  map t := t.1.isDisc.halfMap
  scalings := ⊥
  IsRigid t := (upper t.2.1.1).degree = ∑ i, (lower (t.2.1.2 i)).degree
  HasSign t := t.1.HasSign (cap₁ t.2.1.1) fun i => cap₀ (t.2.1.2 i)
  HasArcs t := W t.1

/-- The discs of a cobordism with two positive punctures, at infinity at a chord to the knot from
the point and at the last finite puncture at one to the point from the knot, and with pure chords at
the other ones. -/
def productKind (W : C.ArcRule) (cap₀ : LinkChord K₀ p₀ → EndOperator)
    (cap₁ cocap₁ : LinkChord K₁ p₁ → EndOperator) :
    DiscKind (LinkChord K₁ p₁ × LinkChord K₁ p₁) (LinkChord K₀ p₀) where
  Disc := Σ (D : C.Disc) (n : ℕ), {c : LinkChord K₁ p₁ × (Fin n → LinkChord K₀ p₀) //
    ∃ h : n + 1 = D.arity, (D.top.IsToKnot ∧ c.1.IsFromKnot ∧ ∀ i, (c.2 i).IsPure) ∧
      D.chord (Fin.cast h (Fin.last n)) = .inr c.1 ∧
        ∀ i : Fin n, D.chord (Fin.cast h i.castSucc) = .inl (c.2 i)}
  top t := (t.1.top, t.2.2.1.1)
  arity t := t.2.1
  puncture t i := t.1.puncture (Fin.cast t.2.2.2.fst i.castSucc)
  chord t := t.2.2.1.2
  map t := t.1.isDisc.halfMap
  scalings := ⊥
  IsRigid t := t.1.top.degree + t.2.2.1.1.degree = ∑ i, (t.2.2.1.2 i).degree
  HasSign t := t.1.HasSign (cap₁ t.1.top) fun i => (t.1.chord i).elim cap₀ cocap₁
  HasArcs t β m := ∃ γ, W t.1 γ m ∧
    β = fun j => γ (Fin.cast (congrArg (· + 1) t.2.2.2.fst) j.castSucc)

end Cobordism

end KnotContact

end
