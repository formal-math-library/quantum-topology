import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeHomologyModel
import Canon.Lemmas.KhovanovRozansky.Rasmussen.LinkHomologyCube
import Canon.Lemmas.Soergel.Rasmussen.ModelConcentrated
import Canon.Lemmas.Soergel.Rasmussen.Staircase

/-!
# The `sl(n)` homology of a closed braid lives in one parity

The complex of graded rational vector spaces of the closure diagram of a braid word on `m`
strands is obtained from a complex of 2-periodic factorizations by taking their cohomology in
one of the two parities.  Its homology vanishes in the parity other than that of `m`, for every
`n`: the `sl(n)` homology of a closed braid lives in the parity of the number of its strands, the
number of circles of its oriented resolution.

On the cube of resolutions of the word, the parity of a coefficient is that of its set of marks.
A cycle of `d₊ + d₋` of a piece of the cube is projected onto the cube of quotients and read
on the Koszul chains of the model of the Rouquier complex of the word, where the parity is that
of the exterior degree.  The Koszul homology of the model is concentrated in the top exterior
degree `m`, so that a cycle of `dKR n` is the sum of a chain of exterior degree `m` and of a
boundary; the part of the other parity of the cycle is the boundary of a part of the same
chain.  The kernel of the projection being acyclic, the cycle on the cube is a boundary as well.

## Main results

* `Soergel.BimoduleComplex.IsConcentrated.exists_dKR_eq_of_parity`: in a concentrated balanced
  complex a homogeneous cycle of `dKR N` without coefficients of the parity of the number of
  variables is a boundary.
* `KhovanovRozansky.Rasmussen.exists_dKoszulPoly_eq_of_parity`: the same on the cube of
  resolutions of a braid word.
* `KhovanovRozansky.Rasmussen.subsingleton_homology_linkComplex_closureDiagram`: the complex of
  graded vector spaces of the closure diagram has no homology in the parity other than that of
  the number of strands.
-/

namespace Soergel

section Parity

variable {k : Type} [CommRing k] {n : ℕ} {V : Type} [AddCommGroup V] [Module k V]

/-- The part of a family indexed by the sets of indices at the sets whose number of elements
has the parity `e`. -/
def parityComp (k : Type) [CommRing k] {n : ℕ} {V : Type} [AddCommGroup V] [Module k V]
    (e : ZMod 2) : (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  LinearMap.pi fun I => if (I.card : ZMod 2) = e then LinearMap.proj I else 0

/-- The coefficients of the part of a parity. -/
theorem parityComp_apply (e : ZMod 2) (f : Finset (Fin n) → V) (I : Finset (Fin n)) :
    parityComp k e f I = if (I.card : ZMod 2) = e then f I else 0 := by
  simp only [parityComp, LinearMap.pi_apply]
  split_ifs <;> rfl

/-- Adding an element to a set changes the parity of its number of elements. -/
theorem card_insert_eq_iff_parity {I : Finset (Fin n)} {i : Fin n} (hi : i ∉ I) (e : ZMod 2) :
    (((insert i I).card : ℕ) : ZMod 2) = e ↔ (I.card : ZMod 2) = e + 1 := by
  rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
  generalize (I.card : ZMod 2) = a
  revert a e
  decide

/-- Removing an element from a set changes the parity of its number of elements. -/
theorem card_erase_eq_iff_parity {I : Finset (Fin n)} {i : Fin n} (hi : i ∈ I) (e : ZMod 2) :
    (((I.erase i).card : ℕ) : ZMod 2) = e ↔ (I.card : ZMod 2) = e + 1 := by
  rw [← Finset.card_erase_add_one hi, Nat.cast_add, Nat.cast_one]
  generalize (((I.erase i).card : ℕ) : ZMod 2) = a
  revert a e
  decide

/-- The contraction exchanges the parts of the two parities. -/
theorem koszulDiff_parityComp (θ : Fin n → V →ₗ[k] V) (e : ZMod 2)
    (f : Finset (Fin n) → V) :
    koszulDiff θ (parityComp k e f) = parityComp k (e + 1) (koszulDiff θ f) := by
  funext J
  rw [koszulDiff_apply', parityComp_apply]
  split_ifs with h
  · rw [koszulDiff_apply']
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_compl.mp hi
    rw [parityComp_apply, if_pos ((card_insert_eq_iff_parity hi' e).2 h)]
  · refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_compl.mp hi
    rw [parityComp_apply, if_neg fun h' => h ((card_insert_eq_iff_parity hi' e).1 h'),
      map_zero, smul_zero]

/-- The exterior multiplication exchanges the parts of the two parities. -/
theorem koszulWedge_parityComp (π : Fin n → V →ₗ[k] V) (e : ZMod 2)
    (f : Finset (Fin n) → V) :
    koszulWedge π (parityComp k e f) = parityComp k (e + 1) (koszulWedge π f) := by
  funext I
  rw [koszulWedge_apply, parityComp_apply]
  split_ifs with h
  · rw [koszulWedge_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [parityComp_apply, if_pos ((card_erase_eq_iff_parity hi e).2 h)]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [parityComp_apply, if_neg fun h' => h ((card_erase_eq_iff_parity hi e).1 h'),
      map_zero, smul_zero]

end Parity

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {N : ℕ}

/-- The map `dKR N` exchanges the parts of the two parities. -/
theorem dKR_parityComp (e : ZMod 2) (f : Finset (Fin n) → M.carrier) :
    M.dKR N (parityComp k e f) = parityComp k (e + 1) (M.dKR N f) := by
  rw [dKR, LinearMap.add_apply, LinearMap.add_apply, map_add, hochschildDiff_eq,
    koszulDiff_parityComp]
  exact congrArg _ (koszulWedge_parityComp _ e f)

/-- **A concentrated complex has its Koszul factorizations in one parity.** In a concentrated
balanced complex on `n` strands, a cycle of `dKR N` of degree `s` whose coefficients at the
sets with a number of elements of the parity of `n` vanish is a boundary of `dKR N`. -/
theorem IsConcentrated.exists_dKR_eq_of_parity (hM : M.IsConcentrated N) (h : M.IsBalanced N)
    {s b : ℤ} {f : Finset (Fin n) → M.carrier} (hf : f ∈ M.totalPiece N s b)
    (hf0 : M.dKR N f = 0)
    (hpar : ∀ I : Finset (Fin n), (I.card : ZMod 2) = (n : ZMod 2) → f I = 0) :
    ∃ x : Finset (Fin n) → M.carrier, M.dKR N x = f := by
  obtain ⟨v, hv, x, -, hfx⟩ := IsConcentrated.exists_top_add_dKR hM h hf hf0
  have hne : ∀ a : ZMod 2, a ≠ (n : ZMod 2) → a = (n : ZMod 2) + 1 := by
    generalize (n : ZMod 2) = c
    revert c
    decide
  have hfp : parityComp k ((n : ZMod 2) + 1) f = f := by
    funext I
    rw [parityComp_apply]
    split_ifs with hI
    · rfl
    · exact (hpar I (by_contra fun hI' => hI (hne _ hI'))).symm
  have hvp : parityComp k ((n : ZMod 2) + 1) v = 0 := by
    funext I
    rw [parityComp_apply]
    split_ifs with hI
    · refine eq_zero_of_mem_koszulChains (Submodule.mem_inf.mp hv).1 I fun hc => ?_
      have hc' : I.card = n := by exact_mod_cast hc
      rw [hc'] at hI
      exact absurd hI (by
        generalize (n : ZMod 2) = c
        revert c
        decide)
    · rfl
  refine ⟨parityComp k (n : ZMod 2) x, ?_⟩
  rw [dKR_parityComp, ← hfp]
  conv_rhs => rw [hfx, map_add, hvp, zero_add]

end BimoduleComplex

end Soergel

namespace KhovanovRozansky

namespace Rasmussen

open MvPolynomial MatrixFactorization CategoryTheory

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- **The Koszul factorizations of the cube of resolutions of a braid word on `m` strands live in
the parity of `m`.** A cycle of `d₊ + d₋` in a piece of the cube whose coefficients at the sets
of marks with a number of elements of the parity of `m` vanish is a boundary of `d₊ + d₋`. -/
theorem exists_dKoszulPoly_eq_of_parity {i j : ℤ} {z : CubeSpace w (MvPolynomial (Mark w) ℚ)}
    (hz : z ∈ krPiece n w i j) (hd : dKoszulPoly n w z = 0)
    (hpar : ∀ (ε : Fin w.length → Bool) (I : Finset (Mark w)),
      (I.card : ZMod 2) = (m : ZMod 2) → z ε I = 0) :
    ∃ u : CubeSpace w (MvPolynomial (Mark w) ℚ), dKoszulPoly n w u = z := by
  obtain ⟨θ, hl, hr, -, hdeg⟩ := exists_linearEquiv_rouquierModel n w
  have hcomm : ∀ y : QuotientCubeSpace n w, chainEquiv θ (dKoszulQuot n w y) =
      (Soergel.rouquierModel ℚ m w).dKR n (chainEquiv θ y) := fun y => by
    change chainEquiv θ (dPlusQ n w y + dMinusQ n w y) = _
    rw [map_add, chainEquiv_dPlusQ hl hr, chainEquiv_dMinusQ hl hr]
    rfl
  have hy : proj n w z ∈ krQuotPiece n w i j := by
    rw [← map_proj_krPiece]
    exact ⟨z, hz, rfl⟩
  obtain ⟨x, hx⟩ := Soergel.BimoduleComplex.IsConcentrated.exists_dKR_eq_of_parity
    (Soergel.isConcentrated_rouquierModel n w) (Soergel.isBalanced_rouquierModel ℚ m w n)
    ((mem_krQuotPiece_iff_chainEquiv_mem hdeg i j _).1 hy)
    (by rw [← hcomm, ← proj_dKoszulPoly, hd, map_zero, map_zero])
    (fun J hJ => (chainEquiv_apply_eq_zero_iff θ _ J).2 fun ε => by
      rw [proj_apply, hpar ε (outer w J) (by rw [card_outer]; exact hJ), map_zero])
  obtain ⟨u₀, hu₀⟩ := proj_surjective n w ((chainEquiv θ).symm x)
  have hp : proj n w (z - dKoszulPoly n w u₀) = 0 := by
    rw [map_sub, proj_dKoszulPoly, hu₀, sub_eq_zero]
    apply (chainEquiv θ).injective
    rw [hcomm, LinearEquiv.apply_symm_apply, hx]
  obtain ⟨u₁, -, hu₁⟩ := exists_dKoszulPoly_eq_of_proj_eq_zero n w hp
    (by rw [map_sub, hd, dKoszulPoly_dKoszulPoly, sub_zero])
  exact ⟨u₀ + u₁, by rw [map_add, hu₁, add_sub_cancel]⟩

/-- The part of the homology `H(H(C, d₊ + d₋), d_v*)` of the cube of resolutions of a braid word
on `m` strands in the parity other than that of `m` vanishes. -/
theorem subsingleton_iterHomology_parityProj (e : ZMod 2) (he : e ≠ (m : ZMod 2)) (i j : ℤ) :
    Subsingleton (iterHomology (dKoszulPoly n w) (dVertPoly w)
      (krPiece n w (i - 1) j ⊓ LinearMap.range (parityProj w e))
      (krPiece n w i j ⊓ LinearMap.range (parityProj w e))) := by
  refine Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun z _ => ?_)
  change (z : CubeSpace w (MvPolynomial (Mark w) ℚ)) ∈ iterBoundaries _ _ _ _
  obtain ⟨⟨hzP, y, hy⟩, hDz, -⟩ := mem_iterCycles.1 z.2
  obtain ⟨u, hu⟩ := exists_dKoszulPoly_eq_of_parity n w hzP hDz fun ε I hI => by
    rw [← hy, parityProj_apply, if_neg fun h => he (h.symm.trans hI)]
  refine mem_iterBoundaries.2 ⟨u, 0, ?_, zero_mem _, map_zero _, by rw [map_zero, add_zero, hu]⟩
  rw [hu]
  exact ⟨hzP, y, hy⟩

/-- **The `sl(n)` homology of a closed braid lives in the parity of the number of strands.** For
every `n` and every braid word `w` on `m` strands, the complex of graded rational vector spaces
of the closure diagram of `w`, formed with the cohomology of the factorizations in the parity
`e`, has no homology when `e` is not the parity of `m`. -/
theorem subsingleton_homology_linkComplex_closureDiagram (e : ZMod 2) (he : e ≠ (m : ZMod 2))
    (i j : ℤ) :
    Subsingleton ((linkComplex n (Braid.closureDiagram w) (Braid.closureOrientation w) e
      j).homology i) := by
  obtain ⟨a⟩ := nonempty_linkComplex_homology_linearEquiv n w e i j
  obtain ⟨b⟩ := nonempty_rowComplex_homology_linearEquiv n w e i j
  have := subsingleton_iterHomology_parityProj n w e he i j
  exact (a.trans b).toEquiv.subsingleton

end Rasmussen

end KhovanovRozansky
