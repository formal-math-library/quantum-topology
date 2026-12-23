/-
The rings of the alphabets of a cut crossing web glued to the web in the other order.
-/
import Canon.Lemmas.FoamCategories.Comparison.UnionAlphabet

/-!
# The closed middle rings

A crossing web cut at its middle and glued to the web in the other order leaves the alphabets `l`,
`m`, `m'` of the middles and two pairs of rungs.  The closed ring sees only the unions `P₁`, `P₂`
of the pairs, with the rows `e(P₂ + m') - e(P₁ + m)`; the open ring sees the rungs.

## Main definitions

* `FoamCat.closedColour`, `FoamCat.openColour`: the colours before and after splitting.
* `FoamCat.closedHom`: the inclusion of the rings.
* `FoamCat.closedRow`: the rows.
-/

open MvPolynomial

noncomputable section

namespace FoamCat

/-- The colours of `l`, `m`, `m'` and the two unions of the rungs. -/
def closedColour (q n p : ℕ) : Fin 5 → ℕ :=
  ![q, n, n, p, p]

/-- The colours of `l`, `m`, `m'`, `r`, `w`, `u` and `u''`. -/
def openColour (q n t c s s' : ℕ) : Fin 7 → ℕ :=
  ![q, n, n, t, c, s, s']

/-- The ring of `l`, `m`, `m'` and the two unions. -/
abbrev ClosedRing (k : Type*) [CommRing k] (q n p : ℕ) : Type _ :=
  MvPolynomial (Σ i, Fin (closedColour q n p i)) k

/-- The ring of the seven alphabets. -/
abbrev OpenRing (k : Type*) [CommRing k] (q n t c s s' : ℕ) : Type _ :=
  MvPolynomial (Σ i, Fin (openColour q n t c s s' i)) k

variable (k : Type) [CommRing k] (q n p t c s s' : ℕ)

/-- The inclusion: the unions are those of `w`, `r` and of `u''`, `u`. -/
def closedHom : ClosedRing k q n p →ₐ[k] OpenRing k q n t c s s' :=
  aeval fun x => match x with
    | ⟨0, j⟩ => X ⟨0, j⟩
    | ⟨1, j⟩ => X ⟨1, j⟩
    | ⟨2, j⟩ => X ⟨2, j⟩
    | ⟨3, j⟩ => unionAlphabet p (fun i : Fin c => X ⟨4, i⟩) (fun i : Fin t => X ⟨3, i⟩) j
    | ⟨4, j⟩ => unionAlphabet p (fun i : Fin s' => X ⟨6, i⟩) (fun i : Fin s => X ⟨5, i⟩) j

/-- The rows: `e(P₂ + m') - e(P₁ + m)`. -/
def closedRow (j : Fin (p + n)) : ClosedRing k q n p :=
  unionAlphabet (p + n) (fun i : Fin p => X ⟨4, i⟩) (fun i : Fin n => X ⟨2, i⟩) j -
    unionAlphabet (p + n) (fun i : Fin p => X ⟨3, i⟩) (fun i : Fin n => X ⟨1, i⟩) j

end FoamCat
