/-
The choices with which the discs of a link and of a cobordism are counted.
-/
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Lift
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.OfficialKinds

/-!
# Data for counting discs

The discs of a link are counted with coordinates of the torus and frames of the chords, which give
the words, and with operators at the chords, which give the signs.  The letters are all chords of
the link, where `U` is set to one, or those of the torus alone.

A cobordism is counted with such data below and above.  Its boundary arcs are read in the
coordinates of the lower torus; the frames of the upper chords are carried there.

## Main definitions

* `KnotContact.CountData`, `KnotContact.CountData.kind`: the choices for a link and its discs.
* `KnotContact.CountData.IsGeneric`: generic choices.
* `KnotContact.CountData.productKind`, `KnotContact.CountData.IsGenericProduct`: the same for discs
  with two positive punctures.
* `KnotContact.LinkCoordinates.IsPullBack`: framed chords carried by a diffeomorphism.
* `KnotContact.Cobordism.countKind`, `KnotContact.Cobordism.IsGeneric`: the discs of a cobordism
  between two such data.
* `KnotContact.Cobordism.countProductKind`, `KnotContact.Cobordism.IsGenericProduct`: the same for
  discs with two positive punctures.
* `KnotContact.Cobordism.back`: maps of the upper data in the target of the cobordism.
-/

open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

/-- The choices with which the discs of a link are counted. -/
structure CountData (K : SpaceKnot) (p : Space) (X : Type) where
  /-- The coordinates of the torus. -/
  coordinates : LinkCoordinates K p
  /-- The frames of the chords. -/
  framing : LinkChord K p → coordinates.FramedChord
  /-- The image of `U`. -/
  exponent : ℤ →+ ℤ
  /-- The letters are chords. -/
  chord : X → LinkChord K p
  /-- The operators at the chords. -/
  cap : X → EndOperator

namespace CountData

variable {K : SpaceKnot} {p : Space} {X : Type} (M : CountData K p X)

/-- The discs with one positive puncture. -/
def kind (J : Phase → Phase →L[ℝ] Phase) : DiscKind X X :=
  linkKind (linkRule J M.coordinates M.framing M.exponent) M.chord M.cap

/-- The degree of a letter. -/
def degree (c : X) : ℕ :=
  (M.chord c).degree

/-- The letters are all chords of the link, or those of the torus. -/
structure HasLetters : Prop where
  /-- There is one letter for a chord. -/
  injective : Function.Injective M.chord
  /-- All pure chords are letters, and no other ones or all. -/
  range_eq : Set.range M.chord = {c | c.IsPure} ∨ Set.range M.chord = Set.univ ∧ M.exponent = 0

/-- The chords are nondegenerate, the almost complex structure is admissible, all discs are regular,
and the operators are those of the chords. -/
structure IsGeneric (J : Phase → Phase →L[ℝ] Phase) : Prop extends M.HasLetters where
  /-- The structure is admissible. -/
  isAdmissible : IsAdmissible J
  /-- The chords are nondegenerate. -/
  hasMorseLinkChords : HasMorseLinkChords K p
  /-- The frames are exact frames of the chords. -/
  framing : ∀ c, (M.framing c).IsExact ∧ (M.framing c).IsOver (c.cylinder false)
  /-- The operators are capping operators. -/
  isCapping : ∀ c, IsCapping J (M.chord c) (M.cap c)
  /-- The discs are regular. -/
  isRegular : ∀ D : (M.kind J).Disc, D.1.IsRegular

section Product

variable (M : CountData K p (LinkChord K p)) (cocap : LinkChord K p → EndOperator)
  (J : Phase → Phase →L[ℝ] Phase)

/-- The discs with two positive punctures, for the operators `cocap` at the second one. -/
def productKind : DiscKind (LinkChord K p × LinkChord K p) (LinkChord K p) :=
  KnotContact.productKind (linkRule J M.coordinates M.framing M.exponent) M.cap cocap

/-- Generic choices for which the discs with two positive punctures are regular, too. -/
structure IsGenericProduct : Prop extends M.IsGeneric J where
  /-- The letters are the chords. -/
  chord_eq : ∀ c, M.chord c = c
  /-- The operators at the second positive puncture are coherent cocapping operators. -/
  isCocapping : ∀ c : LinkChord K p, c.IsFromKnot →
    IsCocapping J c (cocap c) ∧ AreCoherent J c (M.cap c) (cocap c)
  /-- The discs are regular. -/
  isRegular_product : ∀ D : (M.productKind cocap J).Disc, D.1.IsRegular

end Product

end CountData

/-- The framed chords `τ e` are the framed chords `e` carried by the inverse of the diffeomorphism
`φ`, and so are the classes of discs. -/
structure LinkCoordinates.IsPullBack {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {S₀ : LinkCoordinates K₀ p₀} {S₁ : LinkCoordinates K₁ p₁}
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) (τ : S₁.FramedChord → S₀.FramedChord) :
    Prop where
  /-- Cylinders are carried to cylinders. -/
  isOver : ∀ e, e.IsExact → ∀ U, e.IsOver U →
    (τ e).IsOver fun w => cotangentLift φ.symm (U w)
  /-- Reversed chords are carried to reversed chords. -/
  reverse : ∀ e, e.IsExact → τ e.reverse = (τ e).reverse
  /-- Discs keep their classes. -/
  hasClasses : ∀ {k : ℕ} {u : ℂ → Phase} {x : Fin k → ℝ} {e : Fin k → S₁.FramedChord}
    {c : S₁.FramedChord} {A : Fin (k + 1) → Fin 3 → ℤ}, (∀ i, (e i).IsExact) → c.IsExact →
      S₁.IsFramedDisc u x e c → S₁.HasClasses u x e c A →
        S₀.HasClasses (fun z => cotangentLift φ.symm (u z)) x (fun i => τ (e i)) (τ c) A

namespace Cobordism

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁)

/-- A map to the target of the upper data as a map to that of the cobordism. -/
def back (u : HalfMap) : HalfMap where
  toFun z := cotangentLift C.map.symm (u z)
  continuous_toFun := (contDiff_cotangentLift C.map.symm).continuous.comp u.continuous

variable {X Y : Type} (M₁ : CountData K₁ p₁ X) (M₀ : CountData K₀ p₀ Y)
  (τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord)

/-- The discs of a cobordism with one positive puncture. -/
def countKind : DiscKind X Y :=
  C.kind (C.arcRule M₀.coordinates M₀.framing (fun c => τ (M₁.framing c)) M₀.exponent) M₁.chord
    M₀.chord M₁.cap M₀.cap

/-- The data below and above are generic and of one sort, the diffeomorphism is near the identity,
and all discs are regular. -/
structure IsGeneric : Prop where
  /-- The upper data are generic. -/
  upper : M₁.IsGeneric J₁
  /-- The lower data are generic. -/
  lower : M₀.IsGeneric J₀
  /-- The images of `U` agree. -/
  exponent_eq : M₁.exponent = M₀.exponent
  /-- The letters are of one sort. -/
  range_eq_univ_iff : Set.range M₁.chord = Set.univ ↔ Set.range M₀.chord = Set.univ
  /-- The diffeomorphism is near the identity. -/
  isShort : C.IsShort
  /-- The frames of the upper chords are carried to the cobordism. -/
  isPullBack : LinkCoordinates.IsPullBack C.map τ
  /-- The discs are regular. -/
  isRegular : ∀ D : (C.countKind M₁ M₀ τ).Disc, D.1.problem.IsRegular

section Product

variable (M₁ : CountData K₁ p₁ (LinkChord K₁ p₁)) (M₀ : CountData K₀ p₀ (LinkChord K₀ p₀))
  (τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord)
  (cocap₁ : LinkChord K₁ p₁ → EndOperator) (cocap₀ : LinkChord K₀ p₀ → EndOperator)

/-- The discs of a cobordism with two positive punctures. -/
def countProductKind : DiscKind (LinkChord K₁ p₁ × LinkChord K₁ p₁) (LinkChord K₀ p₀) :=
  C.productKind (C.arcRule M₀.coordinates M₀.framing (fun c => τ (M₁.framing c)) M₀.exponent)
    M₀.cap M₁.cap cocap₁

/-- A generic cobordism for which the discs with two positive punctures are regular, too. -/
structure IsGenericProduct : Prop extends C.IsGeneric M₁ M₀ τ where
  /-- The upper data are generic. -/
  upper_product : M₁.IsGenericProduct cocap₁ J₁
  /-- The lower data are generic. -/
  lower_product : M₀.IsGenericProduct cocap₀ J₀
  /-- The discs are regular. -/
  isRegular_product : ∀ D : (C.countProductKind M₁ M₀ τ cocap₁).Disc, D.1.problem.IsRegular

end Product

end Cobordism

end KnotContact

end
