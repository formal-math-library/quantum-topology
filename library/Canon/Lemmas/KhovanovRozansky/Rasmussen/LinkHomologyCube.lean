import Canon.Lemmas.Homology.IteratedParity
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ClosureWiring
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowHomology
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowWiring
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowCube
import Canon.Lemmas.KhovanovRozansky.ComplexCohomology
import Canon.Lemmas.KhovanovRozansky.Moves.Perm

/-!
# The `sl(n)` homology of a closed braid on the cube of resolutions

The `sl(n)` homology of Khovanov and Rozansky of the closure diagram of a braid word `w` is the
homology `H(H(C, d₊ + d₋), d_v*)` of Rasmussen's cube of resolutions over the polynomial ring
on the marks of the closed braid.

The complex of the closure diagram is equivalent to the complex of the level wiring, with one
variable for every mark (`complexEquiv_strict_closure_levelComplex`), and this to the complex
of its normal form (`equiv_wiringPiece_levelCodes`), a tensor product of complexes of two
Koszul factorizations of rank one and of Koszul factorizations of rank one.  That tensor
product is split over the cube of resolutions, the summand of a resolution being its Koszul
factorization on the exterior algebra of the marks (`exists_splitting_rowPieces`), so that the
homology of its complex of cohomologies is, one parity at a time, the iterated homology of
`d₊ + d₋` and `d_v` (`nonempty_rowComplex_homology_linearEquiv_of_splitting`).

## Main result

* `KhovanovRozansky.Rasmussen.nonempty_linkHomology_linearEquiv_krHomology`: the `sl(n)`
  homology of the closure diagram is `krHomology`.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-! ### The two parities of the cube -/

/-- The projections onto the two parities add up to the identity. -/
theorem parityProj_zero_add_one : parityProj w 0 + parityProj w 1 = LinearMap.id := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  rw [LinearMap.add_apply, Pi.add_apply, Pi.add_apply, parityProj_apply, parityProj_apply,
    LinearMap.id_apply]
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h (I.card : ZMod 2) with h0 | h1
  · rw [if_pos h0, if_neg (by rw [h0]; decide), add_zero]
  · rw [if_neg (by rw [h1]; decide), if_pos h1, zero_add]

/-- The projection onto a parity is idempotent. -/
theorem parityProj_comp_self (e : ZMod 2) : parityProj w e ∘ₗ parityProj w e = parityProj w e := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  rw [LinearMap.comp_apply, parityProj_apply, parityProj_apply]
  split_ifs <;> rfl

/-- The sum `d₊ + d₋` changes the parity. -/
theorem dKoszulPoly_comp_parityProj (e : ZMod 2) :
    dKoszulPoly n w ∘ₗ parityProj w e = parityProj w (e + 1) ∘ₗ dKoszulPoly n w := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, parityProj_apply]
  show (dPlus n w MvPolynomial.X (parityProj w e z) +
      dMinus n w MvPolynomial.X (parityProj w e z)) ε I
    = if (I.card : ZMod 2) = e + 1 then
        (dPlus n w MvPolynomial.X z + dMinus n w MvPolynomial.X z) ε I else 0
  simp only [Pi.add_apply, dPlus_coeff, dMinus_coeff, parityProj_apply]
  have h1 : ∀ r ∈ Iᶜ, (((insert r I).card : ℕ) : ZMod 2) = (I.card : ZMod 2) + 1 := by
    intro r hr
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.1 hr), Nat.cast_add, Nat.cast_one]
  have h2 : ∀ r ∈ I, (((I.erase r).card : ℕ) : ZMod 2) = (I.card : ZMod 2) + 1 := by
    intro r hr
    have h := Finset.card_erase_add_one hr
    have h' : ((I.card : ℕ) : ZMod 2) = ((I.erase r).card : ZMod 2) + 1 := by
      rw [← h, Nat.cast_add, Nat.cast_one]
    rw [h', add_assoc]
    have : (1 : ZMod 2) + 1 = 0 := by decide
    rw [this, add_zero]
  have key : ∀ a : ZMod 2, (a + 1 = e ↔ a = e + 1) := by
    intro a
    revert a e
    decide
  by_cases hI : (I.card : ZMod 2) = e + 1
  · rw [if_pos hI]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [if_pos (by rw [h1 r hr]; exact (key _).2 hI)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [if_pos (by rw [h2 r hr]; exact (key _).2 hI)]
  · rw [if_neg hI]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
    · intro r hr
      rw [if_neg (by rw [h2 r hr]; exact fun h => hI ((key _).1 h)), mul_zero]
    · intro r hr
      rw [if_neg (by rw [h1 r hr]; exact fun h => hI ((key _).1 h)), mul_zero]

/-- The differential `d_v` preserves the parity. -/
theorem dVertPoly_comp_parityProj (e : ZMod 2) :
    dVertPoly w ∘ₗ parityProj w e = parityProj w e ∘ₗ dVertPoly w := by
  refine LinearMap.ext fun z => funext fun ε => funext fun I => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, parityProj_apply]
  show dVert w MvPolynomial.X (parityProj w e z) ε I
    = if (I.card : ZMod 2) = e then dVert w MvPolynomial.X z ε I else 0
  simp only [dVert_apply, parityProj_apply]
  by_cases hI : (I.card : ZMod 2) = e
  · simp only [if_pos hI]
  · simp only [if_neg hI, mul_zero, ite_self, Finset.sum_const_zero]

/-- The pieces of the cube are stable under the projections onto the parities. -/
theorem parityProj_mem_krPiece (e : ZMod 2) (i j : ℤ) (z : CubeSpace w (MvPolynomial (Mark w) ℚ))
    (hz : z ∈ krPiece n w i j) : parityProj w e z ∈ krPiece n w i j := by
  rw [mem_krPiece_iff] at hz ⊢
  intro ε I
  rw [parityProj_apply]
  split_ifs
  · exact hz ε I
  · exact ⟨fun _ => HasDegree.zero _, fun _ => rfl⟩

/-! ### The complex of the closure diagram and the normal form of the level wiring -/

/-- The complex of the level wiring is equivalent to the complex of its normal form. -/
theorem complexEquiv_levelComplex_rowComplex :
    ComplexEquiv (levelComplex n w) (rowComplex n w) := by
  obtain ⟨hw, he⟩ := equiv_wiringPiece_levelCodes n w
  have h₂ := tensorList_rowPieces_fst n w
  have h₁ : (wiringPiece n (levelCodes w)).1 =
      MvPolynomial.rename (noBoundary (Mark w)) (boundaryPotential n fun _ => false) :=
    hw.trans h₂
  rw [levelComplex, wiringComplex_of _ _ _ (noBoundary_injective (Mark w)) h₁, rowComplex,
    dif_pos h₂]
  exact complexEquiv_restrict_ofEq hw he _ (noBoundary_injective (Mark w)) _ h₁ h₂

/-- The homology of the complex of rational vector spaces of the closure diagram, in one parity,
is that of the normal form of the level wiring. -/
theorem nonempty_linkComplex_homology_linearEquiv (e : ZMod 2) (i j : ℤ) :
    Nonempty ((linkComplex n (Braid.closureDiagram w) (Braid.closureOrientation w) e j).homology i
      ≃ₗ[ℚ] (((toHmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false) ⋙
        cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (rowComplex n w)).homology i) := by
  obtain ⟨φ⟩ := (complexEquiv_strict_closure_levelComplex n w).trans
    (complexEquiv_levelComplex_rowComplex n w)
  obtain ⟨e₁⟩ := nonempty_complexCohomology_linearEquiv (Iso.refl _) e i j
    (K := hmfComplex (complex.strict n (TangleB.PD.ofLinkCode (Braid.closureDiagram w))
        (linkOrientation (Braid.closureDiagram w) (Braid.closureOrientation w))
        (Marking.minimal (TangleB.PD.ofLinkCode (Braid.closureDiagram w))) (fun _ => false)
        (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)))
  obtain ⟨e₂⟩ := nonempty_complexCohomology_linearEquiv φ e i j
  exact ⟨e₁.symm.trans e₂⟩

/-- The homology of the complex of rational vector spaces of the normal form of the level
wiring, in the parity `e` and the degree `j`, is the part of parity `e` of
`H(H(C, d₊ + d₋), d_v*)`. -/
theorem nonempty_rowComplex_homology_linearEquiv (e : ZMod 2) (i j : ℤ) :
    Nonempty ((((toHmfAll (Fin 0 ⊕ Fin 0) n (boundaryPotential n fun _ => false) ⋙
        cohomologyFunctor e j).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          (rowComplex n w)).homology i ≃ₗ[ℚ]
      iterHomology (dKoszulPoly n w) (dVertPoly w)
        (krPiece n w (i - 1) j ⊓ LinearMap.range (parityProj w e))
        (krPiece n w i j ⊓ LinearMap.range (parityProj w e))) := by
  obtain ⟨S, Φ, hdeg, hd, hhom, hmat0, hmat⟩ := exists_splitting_rowPieces n w
  exact nonempty_rowComplex_homology_linearEquiv_of_splitting n w S Φ hdeg hd hhom hmat0 hmat e i j

/-! ### The `sl(n)` homology of the closure diagram on the cube -/

/-- The `sl(n)` homology of the closure diagram of a braid word is the homology
`H(H(C, d₊ + d₋), d_v*)` of the cube of resolutions of Rasmussen. -/
theorem nonempty_linkHomology_linearEquiv_krHomology (i j : ℤ) :
    Nonempty (linkHomology n (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃ₗ[ℚ]
      krHomology n w i j) := by
  obtain ⟨a₀⟩ := nonempty_linkComplex_homology_linearEquiv n w 0 i j
  obtain ⟨a₁⟩ := nonempty_linkComplex_homology_linearEquiv n w 1 i j
  obtain ⟨b₀⟩ := nonempty_rowComplex_homology_linearEquiv n w 0 i j
  obtain ⟨b₁⟩ := nonempty_rowComplex_homology_linearEquiv n w 1 i j
  obtain ⟨c⟩ := nonempty_iterHomology_linearEquiv_prod (dKoszulPoly n w) (dVertPoly w)
    (krPiece n w (i - 1) j) (krPiece n w i j) (parityProj w 0) (parityProj w 1)
    (parityProj_zero_add_one w) (parityProj_comp_self w 0) (parityProj_comp_self w 1)
    (dKoszulPoly_comp_parityProj n w 0) (dKoszulPoly_comp_parityProj n w 1)
    (dVertPoly_comp_parityProj w 0) (fun v hv => parityProj_mem_krPiece n w 0 _ j v hv)
    (fun v hv => parityProj_mem_krPiece n w 0 i j v hv)
  exact ⟨((a₀.trans b₀).prodCongr (a₁.trans b₁)).trans c.symm⟩

end Rasmussen

end KhovanovRozansky
