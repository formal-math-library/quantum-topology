/-
The conclusion of the invariance of minus and hat grid homology as a relation between marked
grid diagrams.
-/
import Canon.Grid.MinusHomology
import Canon.Grid.Moves
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Grid.Swap
import Canon.Lemmas.Grid.Transpose
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Marked grid diagrams with the same minus and hat homology

`G.MinusHatEquiv k G' m m' e e' S S'` is the conclusion of the invariance statement
`Grid.Diagram.minusHomology_addEquiv_of_presentsAt`, for a ring of coefficients `k`, with the
isomorphism of modules over the polynomial ring of the marked variables written as an additive
isomorphism that commutes with these variables: `m i` and `m' i` are the marked columns of the
component number `i` of the two diagrams, and `e`, `e'` number the components.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n n' n'' l : ℕ} (k : Type*) [CommRing k]

/-- The marked diagrams `(G, m, e)` and `(G', m', e')`, with the signs `S` and `S'`, have the
same minus homology and the same hat homology: there is an additive isomorphism of the minus
homologies that carries the variable of the column `m i` to the variable of the column `m' i`
and the summand of bidegree `(d, s ∘ e)` onto the summand of bidegree `(d, s ∘ e')`, and the
summands of the homologies with the variables of the marked columns set to zero are isomorphic
in every bidegree. -/
def MinusHatEquiv (G : Diagram n) (G' : Diagram n') (m : Fin l → Fin n) (m' : Fin l → Fin n')
    (e : G.Component ≃ Fin l) (e' : G'.Component ≃ Fin l)
    (S : EmptyRectB n → ℤˣ) (S' : EmptyRectB n' → ℤˣ) : Prop :=
  (∃ Φ : G.minusHomology k S ≃+ G'.minusHomology k S',
      (∀ (p : MvPolynomial (Fin l) k) (h : G.minusHomology k S),
        Φ (MvPolynomial.rename m p • h) = MvPolynomial.rename m' p • Φ h) ∧
      ∀ (d : ℤ) (s : Fin l → ℚ),
        (G.minusHomologyPiece k S d (fun c => s (e c))).map Φ.toAddMonoidHom =
          G'.minusHomologyPiece k S' d (fun c => s (e' c))) ∧
    ∀ (d : ℤ) (s : Fin l → ℚ),
      Nonempty (G.gridHomology k S (Finset.univ.image m) d (fun c => s (e c)) ≃+
        G'.gridHomology k S' (Finset.univ.image m') d (fun c => s (e' c)))

variable {k}

/-- A marked diagram has the same minus and hat homology as itself. -/
theorem MinusHatEquiv.refl (G : Diagram n) (m : Fin l → Fin n) (e : G.Component ≃ Fin l)
    (S : EmptyRectB n → ℤˣ) : G.MinusHatEquiv k G m m e e S S := by
  refine ⟨⟨AddEquiv.refl _, fun p h => rfl, fun d s => ?_⟩, fun d s => ⟨AddEquiv.refl _⟩⟩
  ext x
  simp

/-- The relation `MinusHatEquiv` is symmetric. -/
theorem MinusHatEquiv.symm {G : Diagram n} {G' : Diagram n'} {m : Fin l → Fin n}
    {m' : Fin l → Fin n'} {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} (h : G.MinusHatEquiv k G' m m' e e' S S') :
    G'.MinusHatEquiv k G m' m e' e S' S := by
  obtain ⟨⟨Φ, hΦ, hpiece⟩, hhat⟩ := h
  refine ⟨⟨Φ.symm, fun p x => ?_, fun d s => ?_⟩, fun d s => ⟨(hhat d s).some.symm⟩⟩
  · apply Φ.injective
    rw [AddEquiv.apply_symm_apply, hΦ, AddEquiv.apply_symm_apply]
  · rw [← hpiece d s]
    ext x
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [AddEquiv.symm_apply_apply]
    · intro hx
      exact ⟨Φ x, ⟨x, hx, rfl⟩, Φ.symm_apply_apply x⟩

/-- The relation `MinusHatEquiv` is transitive. -/
theorem MinusHatEquiv.trans {G : Diagram n} {G' : Diagram n'} {G'' : Diagram n''}
    {m : Fin l → Fin n} {m' : Fin l → Fin n'} {m'' : Fin l → Fin n''}
    {e : G.Component ≃ Fin l} {e' : G'.Component ≃ Fin l} {e'' : G''.Component ≃ Fin l}
    {S : EmptyRectB n → ℤˣ} {S' : EmptyRectB n' → ℤˣ} {S'' : EmptyRectB n'' → ℤˣ}
    (h : G.MinusHatEquiv k G' m m' e e' S S') (h' : G'.MinusHatEquiv k G'' m' m'' e' e'' S' S'') :
    G.MinusHatEquiv k G'' m m'' e e'' S S'' := by
  obtain ⟨⟨Φ, hΦ, hpiece⟩, hhat⟩ := h
  obtain ⟨⟨Φ', hΦ', hpiece'⟩, hhat'⟩ := h'
  refine ⟨⟨Φ.trans Φ', fun p x => ?_, fun d s => ?_⟩,
    fun d s => ⟨(hhat d s).some.trans (hhat' d s).some⟩⟩
  · rw [AddEquiv.trans_apply, hΦ, hΦ', AddEquiv.trans_apply]
  · rw [← hpiece' d s, ← hpiece d s]
    ext x
    simp only [AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom, AddEquiv.trans_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨Φ y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, rfl⟩

end Diagram

end Grid
