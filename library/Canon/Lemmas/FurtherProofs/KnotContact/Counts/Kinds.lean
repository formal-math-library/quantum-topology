/-
Kinds of discs, their counts, and the buildings of two levels.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.EndCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.MapSpace
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordAlgebra
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Kinds of discs

The discs of a conormal torus, those of a link and those of a cobordism are counted in one way.  A
kind of discs says which chords they have at infinity and at their finite punctures, when they are
rigid, and what their signs and their words are.  A count lists one rigid disc of each class.

The discs with one parameter have two sorts of ends: a disc of the lower data hangs at one puncture,
or a disc of the upper data has a disc of the cobordism at each of its punctures.

## Main definitions

* `KnotContact.DiscKind X Y`, `KnotContact.DiscKind.maps`: kinds of discs and their spaces of maps.
* `KnotContact.DiscKind.Count`, `KnotContact.DiscKind.Count.toDiscCount`: counts.
* `KnotContact.DiscKind.Count.Hanging`, `KnotContact.DiscKind.Count.Covered`: the two sorts of
  buildings, with their signs and neighbourhoods.
-/

open Set
open scoped LaurentPolynomial OnePoint

noncomputable section

namespace KnotContact

/-- A kind of discs with chords of `X` at infinity and of `Y` at the finite punctures. -/
structure DiscKind (X Y : Type) where
  /-- The discs. -/
  Disc : Type
  /-- The chord at infinity. -/
  top : Disc → X
  /-- The number of finite punctures. -/
  arity : Disc → ℕ
  /-- The finite punctures. -/
  puncture : (D : Disc) → Fin (arity D) → ℝ
  /-- The chords at the finite punctures. -/
  chord : (D : Disc) → Fin (arity D) → Y
  /-- The disc as a map of the open half plane. -/
  map : Disc → HalfMap
  /-- The scalings of the covectors that are symmetries. -/
  scalings : Subgroup ℝˣ
  /-- The disc is isolated up to the symmetries, by its degrees. -/
  IsRigid : Disc → Prop
  /-- The sign of a rigid disc. -/
  HasSign : Disc → ℤˣ → Prop
  /-- The classes of the boundary arcs and the exponent of `U`. -/
  HasArcs : (D : Disc) → (Fin (arity D + 1) → Multiplicative (ℤ × ℤ)) → ℤ → Prop

namespace DiscKind

variable {X Y : Type} (𝒟 : DiscKind X Y)

/-- Two discs are the same up to the symmetries. -/
def IsSame (D E : 𝒟.Disc) : Prop :=
  HalfMap.IsMoved 𝒟.scalings (𝒟.map D) (𝒟.map E)

/-- The discs with the chord `a` at infinity, the word `w` and the exponent `m` of `U`, as maps. -/
def maps (a : X) (w : ChordWord Y) (m : ℤ) : Set HalfMap :=
  {u | ∃ D β, 𝒟.top D = a ∧ 𝒟.HasArcs D β m ∧ w = alternatingWord β (𝒟.chord D) ∧ 𝒟.map D = u}

/-- The classes of these discs. -/
abbrev Moduli (a : X) (w : ChordWord Y) (m : ℤ) : Type :=
  MapModuli 𝒟.scalings (𝒟.maps a w m)

/-- A list of the rigid discs, one of each class, finitely many for each chord at infinity, with
their signs and words. -/
structure Count where
  /-- The list for a chord at infinity. -/
  index : X → Type
  /-- It is finite. -/
  fintype : ∀ a, Fintype (index a)
  /-- The discs. -/
  disc : ∀ {a}, index a → 𝒟.Disc
  /-- Their signs. -/
  sign : ∀ {a}, index a → ℤˣ
  /-- The classes of their arcs. -/
  arc : ∀ {a} (i : index a), Fin (𝒟.arity (disc i) + 1) → Multiplicative (ℤ × ℤ)
  /-- Their exponents of `U`. -/
  fibre : ∀ {a}, index a → ℤ
  /-- They have the given chord at infinity. -/
  top_eq : ∀ {a} (i : index a), 𝒟.top (disc i) = a
  /-- They are rigid. -/
  isRigid : ∀ {a} (i : index a), 𝒟.IsRigid (disc i)
  /-- The signs are theirs. -/
  hasSign : ∀ {a} (i : index a), 𝒟.HasSign (disc i) (sign i)
  /-- The classes and exponents are theirs. -/
  hasArcs : ∀ {a} (i : index a), 𝒟.HasArcs (disc i) (arc i) (fibre i)
  /-- There is one disc of each class. -/
  injective : ∀ {a} (i j : index a), 𝒟.IsSame (disc i) (disc j) → i = j
  /-- Every rigid disc is listed. -/
  exists_isSame : ∀ D, 𝒟.IsRigid D → ∃ i : index (𝒟.top D), 𝒟.IsSame (disc i) D

namespace Count

variable {𝒟}

/-- The count with values in the algebra of words over the Laurent polynomials in `U`. -/
def toDiscCount (C : 𝒟.Count) : DiscCount ℤ[T;T⁻¹] X Y where
  disc := C.index
  fintype := C.fintype
  coeff i := (C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)
  arity i := 𝒟.arity (C.disc i)
  arc := C.arc
  chord i := 𝒟.chord (C.disc i)

/-- The buildings with a disc of `C₀` at one finite puncture of a disc of `F`, with the joint word
`w` and the joint exponent `m`. -/
def Hanging {𝒟₀ : DiscKind Y Y} (F : 𝒟.Count) (C₀ : 𝒟₀.Count) (a : X) (w : ChordWord Y)
    (m : ℤ) : Type :=
  {t : Σ (i : F.index a) (j : Fin (𝒟.arity (F.disc i))), C₀.index (𝒟.chord (F.disc i) j) //
    F.toDiscCount.wordWith t.1 t.2.1 (C₀.toDiscCount.word t.2.2) = w ∧
      F.fibre t.1 + C₀.fibre t.2.2 = m}

/-- The buildings with discs of `F` at all finite punctures of a disc of `C₁`, with the joint word
`w` and the joint exponent `m`. -/
def Covered {X' : Type} {𝒟₁ : DiscKind X' X} (C₁ : 𝒟₁.Count) (F : 𝒟.Count) (a : X')
    (w : ChordWord Y) (m : ℤ) : Type :=
  {t : Σ i : C₁.index a, ∀ j : Fin (𝒟₁.arity (C₁.disc i)), F.index (𝒟₁.chord (C₁.disc i) j) //
    substWord (C₁.arc t.1) (fun j => F.toDiscCount.word (t.2 j)) = w ∧
      C₁.fibre t.1 + ∑ j, F.fibre (t.2 j) = m}

/-- The sign of a building with one disc hanging: the product of the signs, and that of moving the
hanging disc past the chords before it. -/
def hangingSign {𝒟₀ : DiscKind Y Y} (deg : Y → ℕ) {F : 𝒟.Count} {C₀ : 𝒟₀.Count} {a : X}
    {w : ChordWord Y} {m : ℤ} (t : F.Hanging C₀ a w m) : ℤ :=
  (-1) ^ (∑ i with i < t.1.2.1, deg (𝒟.chord (F.disc t.1.1) i)) * F.sign t.1.1 * C₀.sign t.1.2.2

/-- The product of the signs of a building with discs at all punctures. -/
def coveredSign {X' : Type} {𝒟₁ : DiscKind X' X} {C₁ : 𝒟₁.Count} {F : 𝒟.Count} {a : X'}
    {w : ChordWord Y} {m : ℤ} (t : C₁.Covered F a w m) : ℤ :=
  C₁.sign t.1.1 * ∏ j, (F.sign (t.1.2 j) : ℤ)

/-- The maps near a building with one disc hanging.  In a cobordism the covectors are small near the
hanging disc: only large multiples of them are near those of the disc of the lower data. -/
def hangingNhd {𝒟₀ : DiscKind Y Y} {F : 𝒟.Count} {C₀ : 𝒟₀.Count} {a : X} {w : ChordWord Y}
    {m : ℤ} (t : F.Hanging C₀ a w m) : ℝ → Set (𝒟.Moduli a w m) := fun ε =>
  buildingNhd 𝒟.scalings {c | c ∈ 𝒟₀.scalings ∧ (𝒟.scalings = ⊥ → ε⁻¹ < (c : ℝ))} _
    (𝒟.map (F.disc t.1.1)) (fun _ : Unit => 𝒟₀.map (C₀.disc t.1.2.2))
    (fun _ => ((𝒟.puncture (F.disc t.1.1) t.1.2.1 : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε

/-- The maps near a building with discs at all punctures, among the discs of the kind `𝒟'`; `back`
carries the maps of the upper data to the target of the cobordism.  Near the building the covectors
are large: only small multiples of them are near those of the disc of the upper data. -/
def coveredNhd {X' : Type} {𝒟₁ : DiscKind X' X} {𝒟' : DiscKind X' Y} (back : HalfMap → HalfMap)
    {C₁ : 𝒟₁.Count} {F : 𝒟.Count} {a : X'} {w : ChordWord Y} {m : ℤ} (t : C₁.Covered F a w m) :
    ℝ → Set (𝒟'.Moduli a w m) := fun ε =>
  buildingNhd {c | c ∈ 𝒟₁.scalings ∧ (c : ℝ) < ε} 𝒟.scalings _ (back (𝒟₁.map (C₁.disc t.1.1)))
    (fun j => 𝒟.map (F.disc (t.1.2 j)))
    (fun j => ((𝒟₁.puncture (C₁.disc t.1.1) j : ℝ) : OnePoint ℝ)) (fun _ => ∞) ε

end Count

end DiscKind

end KnotContact

end
