/-
The operator of a word of chord ends and the weight system of the general linear Lie algebra.
-/
import Canon.Lemmas.FiniteTypeBound.ChordSum
import Canon.Lemmas.Lie.EnvelopingCyclic
import Canon.Lemmas.Lie.MatchingStateSum
import Canon.Published2.GlWeightSystem

/-!
# The weight system of `𝔤𝔩_N` on polynomials

The proofs let `𝔤𝔩_N` act on the polynomials in the `N²` entries of a matrix, from the left, and
attach an operator to every word of chord ends.  For the ends of a chord diagram it is the operator
of the official universal weight of the diagram in this representation.  Officially `𝔤𝔩_N` acts on
the polynomials in `N` variables.  On the polynomials in the entries of one column of the matrix the
two are the same.

## Main results

* `Published2.Links.GlWeight.chordSum_eq`: the operator of a word of chord ends is that of the
  official weight of its diagram.
* `Published2.Links.GlWeight.glEnd_rename`: the actions of `𝔤𝔩_N` agree on every column.
* `Published2.Links.GlWeight.chordSum_rename`: so do the operators of the chord diagrams.
-/

open FiniteTypeBound MvPolynomial
open Published2.GlWeight (polynomialRep polynomialWeight traceForm traceForm_nondegenerate
  traceForm_isSymm traceForm_lieInvariant)

noncomputable section

namespace Published2.Links.GlWeight

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {N : ℕ}

/-- **The actions agree on a column**: a matrix acts on the polynomials in the entries of the column
`j` of a matrix as officially on the polynomials in `N` variables. -/
theorem glEnd_rename (A : Matrix (Fin N) (Fin N) ℚ) (j : Fin N) (f : MvPolynomial (Fin N) ℚ) :
    glEnd A (rename (·, j) f) = rename (·, j) (polynomialRep ℚ N A f) := by
  change glDerivation A (rename (·, j) f) =
    rename (·, j) (mkDerivation ℚ (fun j => ∑ i, A i j • X i) f)
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp, Derivation.leibniz, map_add, rename_X, glDerivation_X,
      mkDerivation_X]
    simp [smul_eq_C_mul]

/-- The action of `𝔤𝔩_N` on the polynomials in the entries of a matrix, as a representation. -/
def glRep (N : ℕ) :
    Matrix (Fin N) (Fin N) ℚ →ₗ⁅ℚ⁆ Module.End ℚ (MvPolynomial (Fin N × Fin N) ℚ) :=
  { glEnd with map_lie' := glEnd_lie _ _ }

/-- The actions of the enveloping algebra agree on a column as well. -/
theorem lift_glRep_rename (u : UniversalEnvelopingAlgebra ℚ (Matrix (Fin N) (Fin N) ℚ)) (j : Fin N)
    (f : MvPolynomial (Fin N) ℚ) :
    UniversalEnvelopingAlgebra.lift ℚ (glRep N) u (rename (·, j) f) =
      rename (·, j) (UniversalEnvelopingAlgebra.lift ℚ (polynomialRep ℚ N) u f) := by
  induction u using UniversalEnvelopingAlgebra.induction_left with
  | one => simp
  | add a c ha hc => rw [map_add, map_add, LinearMap.add_apply, ha, hc, ← map_add]; rfl
  | smul c a ha => rw [map_smul, map_smul, LinearMap.smul_apply, ha, ← map_smul]; rfl
  | ι_mul x a ha =>
    rw [map_mul, map_mul, Module.End.mul_apply, ha, UniversalEnvelopingAlgebra.lift_ι_apply,
      UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply]
    exact glEnd_rename x j _

/-- The basis dual to the matrix units `e_ij` is `e_ji`. -/
theorem dualBasis_traceForm (p : Fin N × Fin N) :
    (traceForm ℚ N).dualBasis (traceForm_nondegenerate ℚ N)
      (Matrix.stdBasis ℚ (Fin N) (Fin N)) p = unitMatrix p.swap := by
  refine ((traceForm ℚ N).toDual (traceForm_nondegenerate ℚ N)).injective
    ((Matrix.stdBasis ℚ (Fin N) (Fin N)).ext fun q => ?_)
  rw [LinearMap.BilinForm.toDual_def, LinearMap.BilinForm.toDual_def,
    LinearMap.BilinForm.apply_dualBasis_left, Matrix.stdBasis_eq_single]
  change _ = (unitMatrix p.swap * unitMatrix q).trace
  rw [unitMatrix_mul]
  by_cases h : p.1 = q.1 <;> by_cases h' : p.2 = q.2 <;>
    simp [unitMatrix, Prod.ext_iff, h, h', eq_comm]

/-- The word `h` lists the ends of the chords of the linear chord diagram `D` in their order, each
named by its chord and one of the two sides of the chord. -/
structure IsWordOf {κ : Type*} [DecidableEq κ] (h : List (κ × Bool)) (D : LinearChordDiagram) :
    Prop where
  isProper : IsProper h
  length_eq : h.length = 2 * D.degree
  fst_eq_iff : ∀ p q (hp : p < h.length) (hq : q < h.length),
    (h[p]).1 = (h[q]).1 ↔ q = p ∨ q = D.pair p

/-- **The operators of the chord diagrams**: for every linear chord diagram `D` the operator that
the proofs attach to a word of its chord ends is the operator of the official universal weight of
`D` in the representation of `𝔤𝔩_N` on the polynomials in the entries of a matrix. -/
theorem chordSum_eq {κ : Type*} [Fintype κ] [DecidableEq κ] {h : List (κ × Bool)}
    {D : LinearChordDiagram} (hD : IsWordOf h D) :
    chordSum h = UniversalEnvelopingAlgebra.lift ℚ (glRep N)
      (D.lieWeight (traceForm ℚ N) (traceForm_nondegenerate ℚ N) (traceForm_isSymm ℚ N)
        (traceForm_lieInvariant ℚ N) (Matrix.stdBasis ℚ (Fin N) (Fin N))) := by
  have hl := hD.length_eq
  let c (p : Fin (2 * D.degree)) : κ := (h[p.1]'(by omega)).1
  have hs (k : κ) : ∃ p, c p = k := by
    have hk : (k, false) ∈ h := List.count_pos_iff.1 ((hD.isProper (k, false)).symm ▸ Nat.one_pos)
    obtain ⟨p, hp, hk⟩ := List.getElem_of_mem hk
    exact ⟨⟨p, by omega⟩, congrArg Prod.fst hk⟩
  choose s hs using hs
  have hc (p q : Fin (2 * D.degree)) : c p = c q ↔ q = p ∨ (q : ℕ) = D.pair p :=
    (hD.fst_eq_iff p q (by omega) (by omega)).trans (or_congr_left Fin.ext_iff.symm)
  -- the same word with the sides of the chords in the order of the line
  let h' : List (κ × Bool) := List.ofFn fun p => (c p, !decide ((p : ℕ) < D.pair p))
  have hh' : h'.Nodup := by
    refine List.nodup_ofFn.2 fun p q hpq => ?_
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpq
    obtain h₁ | h₁ := (hc p q).1 h₁
    · exact h₁.symm
    · rw [← h₁, h₁, D.pair_pair, ← h₁, Bool.not_inj_iff, decide_eq_decide] at h₂
      exact Fin.ext (by omega)
  have hfst : h.map Prod.fst = h'.map Prod.fst := by
    rw [List.map_ofFn]
    refine List.ext_getElem (by simp [hl]) fun p _ _ => ?_
    simp [c]
  rw [chordSum_congr hD.isProper.nodup hh' hfst, chordSum, LinearChordDiagram.lieWeight,
    Finset.sum_filter_pair_eq_sum_comp D.pair c s hs hc, map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [map_list_prod, List.map_ofFn, List.map_ofFn]
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun p => ?_))
  rw [Function.comp_apply, Function.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply,
    dualBasis_traceForm, Matrix.stdBasis_eq_single]
  change glEnd (unitMatrix _) = glEnd _
  by_cases h : (p : ℕ) < D.pair p <;> simp [endValue, h, unitMatrix]

/-- **The weight systems agree on a column**: for every linear chord diagram `D` the operator that
the proofs attach to a word of its chord ends acts on the polynomials in the entries of the column
`j` of a matrix as the official operator of `D` on the polynomials in `N` variables. -/
theorem chordSum_rename {κ : Type*} [Fintype κ] [DecidableEq κ] {h : List (κ × Bool)}
    {D : LinearChordDiagram} (hD : IsWordOf h D) (j : Fin N) (f : MvPolynomial (Fin N) ℚ) :
    chordSum h (rename (·, j) f) = rename (·, j) (polynomialWeight ℚ D f) := by
  rw [chordSum_eq hD, lift_glRep_rename]
  rfl

end Published2.Links.GlWeight

end
