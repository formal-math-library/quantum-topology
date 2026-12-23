import Canon.Lemmas.KhovanovRozansky.Moves.GlueWiring
import Canon.Lemmas.KhovanovRozansky.Moves.MultiContract
import Canon.Lemmas.KhovanovRozansky.Moves.Shift
import Canon.Lemmas.MatrixFactorization.GlueShift

/-!
# Locality of the complexes of wirings

A wiring made of a local part and an outside part that meet in interface variables only has the
complex obtained by gluing the complex of the local part over the interface to the tensor product
of the outside part (`KhovanovRozansky.complexEquiv_wiringComplex_glue`).  Gluing keeps the
equivalence of complexes and commutes with the shift of the parity.  Hence a local part may be
replaced by another one whose complex over the interface is equivalent up to shifts of the
parity.

* `KhovanovRozansky.complexEquiv_glueComplex_shiftIter`: gluing commutes with the iterated shift
  of the parity.
* `KhovanovRozansky.rename_add_wiringPiece_fst_eq`: the potentials of the two parts of a glued
  wiring add up to the potential of the boundary.
* `KhovanovRozansky.complexEquiv_wiringComplex_of_local`: locality.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

variable {ι ι' κ : Type} {n : ℕ}

/-- Gluing commutes with the iterated parity shift, up to equivalence. -/
theorem complexEquiv_glueComplex_shiftIter {μ lam : Type} (k : μ → lam) (f₀ : κ → lam)
    (hf₀ : Function.Injective f₀) {w₁ : MvPolynomial μ ℚ} {u₀ : MvPolynomial lam ℚ}
    {w : MvPolynomial κ ℚ} (X₀ : CochainComplex (GradedFactorization lam n u₀) ℤ)
    (hB : MvPolynomial.rename k w₁ + u₀ = MvPolynomial.rename f₀ w)
    (Y : CochainComplex (GradedFactorization μ n w₁) ℤ) (s : ℕ) :
    ComplexEquiv (glueComplex k f₀ hf₀ X₀ hB (shiftIter s Y))
      (shiftIter s (glueComplex k f₀ hf₀ X₀ hB Y)) := by
  induction s with
  | zero => rw [shiftIter_zero, shiftIter_zero]
  | succ s ih =>
    rw [shiftIter_succ, shiftIter_succ]
    exact (complexEquiv_glueComplex_shift k f₀ hf₀ X₀ hB (shiftIter s Y)).trans ih.shift

/-- The potential of a wiring glued from a local part and an outside part, over the boundary:
the potential of the outside part and that of the local part over the interface add up to the
potential of the boundary. -/
theorem rename_add_wiringPiece_fst_eq {ν μ lam : Type} (jν : μ → ν) (iν : ν → ι) (g : lam → ι)
    (k : μ → lam) (f₀ : κ → lam) (hg : Function.Injective g) (hsq : ∀ x, iν (jν x) = g (k x))
    (l₁ : List (PieceCode ν)) (l₀ : List (PieceCode lam)) (w₁ : MvPolynomial μ ℚ)
    (w : MvPolynomial κ ℚ) (hw₁ : (wiringPiece n l₁).1 = MvPolynomial.rename jν w₁)
    (hw : (wiringPiece n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g))).1 =
      MvPolynomial.rename (g ∘ f₀) w) :
    MvPolynomial.rename k w₁ + (wiringPiece n l₀).1 = MvPolynomial.rename f₀ w := by
  apply MvPolynomial.rename_injective g hg
  have h : iν ∘ jν = g ∘ k := funext hsq
  rw [map_add, MvPolynomial.rename_rename, MvPolynomial.rename_rename, ← h,
    ← MvPolynomial.rename_rename jν iν, ← hw₁, ← hw, wiringPiece_append_fst, wiringPiece_map_fst,
    wiringPiece_map_fst]

/-- **Locality.**  Two wirings are made of one common outside part `l₀`, over variables `lam`,
and of local parts `l₁`, `l₁'` over variables `ν`, `ν'`; the local parts meet the outside in the
interface variables `μ` only, and the variables of the wirings are exactly those of the two
parts (`ι` is the pushout of `ν ← μ → lam`, and `ι'` that of `ν' ← μ → lam`).  If the complexes of
the local parts over the interface are equivalent up to `s` shifts of the parity, so are the
complexes of the two wirings over any boundary among the outside variables. -/
theorem complexEquiv_wiringComplex_of_local {ν ν' μ lam : Type}
    (jν : μ → ν) (jν' : μ → ν') (iν : ν → ι) (iν' : ν' → ι') (g : lam → ι) (g' : lam → ι')
    (k : μ → lam) (f₀ : κ → lam)
    (hiν : Function.Injective iν) (hiν' : Function.Injective iν') (hg : Function.Injective g)
    (hg' : Function.Injective g') (hk : Function.Injective k) (hf₀ : Function.Injective f₀)
    (hsq : ∀ x, iν (jν x) = g (k x)) (hsq' : ∀ x, iν' (jν' x) = g' (k x))
    (hcov : ∀ x, x ∈ Set.range iν ∨ x ∈ Set.range g)
    (hcov' : ∀ x, x ∈ Set.range iν' ∨ x ∈ Set.range g')
    (hint : ∀ x y, iν x = g y → x ∈ Set.range jν)
    (hint' : ∀ x y, iν' x = g' y → x ∈ Set.range jν')
    (l₁ : List (PieceCode ν)) (l₁' : List (PieceCode ν')) (l₀ : List (PieceCode lam))
    (w₁ : MvPolynomial μ ℚ) (w : MvPolynomial κ ℚ) (s : ℕ)
    (hw₁ : (wiringPiece n l₁).1 = MvPolynomial.rename jν w₁)
    (hw₁' : (wiringPiece n l₁').1 = MvPolynomial.rename jν' w₁)
    (hw : (wiringPiece n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g))).1 =
      MvPolynomial.rename (g ∘ f₀) w)
    (hloc : ComplexEquiv (wiringComplex n l₁ jν w₁) (shiftIter s (wiringComplex n l₁' jν' w₁))) :
    ComplexEquiv
      (wiringComplex n (l₁.map (PieceCode.map iν) ++ l₀.map (PieceCode.map g)) (g ∘ f₀) w)
      (shiftIter s
        (wiringComplex n (l₁'.map (PieceCode.map iν') ++ l₀.map (PieceCode.map g')) (g' ∘ f₀)
          w)) := by
  have hB : MvPolynomial.rename k w₁ + (wiringPiece n l₀).1 = MvPolynomial.rename f₀ w :=
    rename_add_wiringPiece_fst_eq jν iν g k f₀ hg hsq l₁ l₀ w₁ w hw₁ hw
  have h1 := complexEquiv_wiringComplex_glue (n := n) jν iν g k f₀ hiν hg hk hf₀ hsq hcov hint
    l₁ l₀ w₁ w hw₁ hB
  have h2 := ComplexEquiv.glueComplex k f₀ hf₀ (wiringPiece n l₀).2 hB hloc
  have h3 := complexEquiv_glueComplex_shiftIter k f₀ hf₀ (wiringPiece n l₀).2 hB
    (wiringComplex n l₁' jν' w₁) s
  have h4 := complexEquiv_wiringComplex_glue (n := n) jν' iν' g' k f₀ hiν' hg' hk hf₀ hsq' hcov'
    hint' l₁' l₀ w₁ w hw₁' hB
  exact ((h1.trans h2).trans h3).trans (h4.symm.shiftIter s)

end KhovanovRozansky
