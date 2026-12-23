/-
The τ-invariant of a grid diagram through the complex `Ĉ(G)`, with coefficients in a commutative
ring and the signs of a sign assignment: the condition on chains of the grid complex, its
independence of the sign assignment, and the diagram of the unknot of grid number two.
-/
import Canon.Grid.Complex
import Canon.Lemmas.Filtration.NonzeroLevel
import Canon.Lemmas.Grid.BlockedBoundary
import Canon.Lemmas.Grid.ComplexFiltered
import Canon.Lemmas.Grid.ComplexGauge
import Canon.Lemmas.Grid.DifferentialSq
import Canon.Lemmas.Grid.HatTau
import Canon.Lemmas.Grid.MonomialModel
import Canon.Lemmas.Grid.TwoGrid
import Canon.Lemmas.Grid.UnknotTwo
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The grid `τ`-invariant through `Ĉ(G)`, with signs: lemmas

Let `G` be a grid diagram, `k` a commutative ring, `S` signs for the empty rectangles and `i` a
column.  The grid complex `C⁻(G)` over `k[U_1, …, U_n]` carries the signed count of empty
rectangles `∂ = G.differential k S`, and `Ĉ(G) = C⁻(G) / U_i C⁻(G)`.  This file is the signed
companion of `Canon/Lemmas/Grid/HatTau.lean`, which treats the field with two elements.  It does
not import a definition of the `τ`-invariant, so that its results can be used to test one: the
statements are about chains of `C⁻(G)` and about the quotient of `C⁻(G)` by a submodule `N` whose
members are the multiples of `U_i`.

* `Grid.Diagram.HasSignedHatCycle G k S i m`: some chain `c` of the level `m` of the Alexander
  filtration with `∂c` a multiple of `U_i` is such that `c - ∂e` is a multiple of `U_i` for no
  chain `e`;
* `Grid.Diagram.inducedFiltration_mapQ_gridDifferential_ne_bot_iff`: for a sign assignment this
  says that the map from the homology of the image of the level `m` in `C⁻(G) / N` to the
  homology of `C⁻(G) / N` is non-zero; `Grid.Diagram.isLeast_inducedFiltration_mapQ_gridDifferential_iff`
  and its variants describe the least such level;
* `Grid.Diagram.hasSignedHatCycle_zmod_two_iff`: over the field with two elements the signs play
  no role;
* `Grid.Diagram.hasSignedHatCycle_signAssignment_iff`: two sign assignments give the same levels;
* `Grid.Diagram.hasSignedHatCycle_unknotTwo_iff`: for the diagram of the unknot of grid number
  two, a sign assignment, a domain of coefficients and either column, the levels are the
  integers `m ≥ 0`.
-/

namespace Grid

namespace Diagram

variable {n : ℕ}

/-- Some chain of the level `m` of the Alexander filtration of the grid complex over
`k[U_1, …, U_n]`, with the signed count of empty rectangles for the signs `S`, is a cycle and not
a boundary modulo the variable `U_i`: its differential is a multiple of `U_i`, and it differs
from every boundary by a chain that is not a multiple of `U_i`. -/
def HasSignedHatCycle (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
    (i : Fin n) (m : ℤ) : Prop :=
  ∃ c ∈ G.alexanderFiltration k fun _ => (m : ℚ),
    (∃ f, G.differential k S c = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) ∧
    ∀ e f, c - G.differential k S e ≠ (MvPolynomial.X i : MvPolynomial (Fin n) k) • f

section General

variable {G : Diagram n} {k : Type*} [CommRing k] {S : EmptyRectB n → ℤˣ} {i : Fin n}

/-- A chain that is a cycle and not a boundary modulo `U_i` in one level of the Alexander
filtration is one in every higher level. -/
theorem HasSignedHatCycle.mono {m m' : ℤ} (hm : G.HasSignedHatCycle k S i m) (h : m ≤ m') :
    G.HasSignedHatCycle k S i m' := by
  obtain ⟨c, hc, hdc, hce⟩ := hm
  exact ⟨c, G.alexanderFiltration_mono k (fun _ => Int.cast_le.2 h) hc, hdc, hce⟩

/-- If the level `a` of the Alexander filtration has a chain that is a cycle and not a boundary
modulo `U_i`, and the level `b = a - 1` has none, then the levels with such a chain are the
integers that are at least `a`. -/
theorem hasSignedHatCycle_iff_le {a b : ℤ} (h1 : G.HasSignedHatCycle k S i a)
    (h2 : ¬ G.HasSignedHatCycle k S i b) (hab : a = b + 1) (m : ℤ) :
    G.HasSignedHatCycle k S i m ↔ a ≤ m := by
  refine ⟨fun hm => ?_, fun hm => h1.mono hm⟩
  by_contra ham
  exact h2 (hm.mono (by omega))

/-- The coordinates of a multiple of the variable `U_i` are divisible by `U_i`, over any
commutative ring of coefficients. -/
theorem X_dvd_apply_of_eq_X_smul_of_commRing
    {c f : Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k}
    (hc : c = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) (x : Equiv.Perm (Fin n)) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ∣ c x :=
  ⟨f x, by rw [hc, Finsupp.smul_apply, smul_eq_mul]⟩

variable {N : Submodule (MvPolynomial (Fin n) k) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)}

/-- A multiple `p · x` of a grid state is a multiple of the variable `U_i` exactly when `U_i`
divides the polynomial `p`, over any commutative ring of coefficients. -/
theorem single_mem_iff_X_dvd_of_commRing
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c)
    {x : Equiv.Perm (Fin n)} {p : MvPolynomial (Fin n) k} :
    Finsupp.single x p ∈ N ↔ (MvPolynomial.X i : MvPolynomial (Fin n) k) ∣ p := by
  rw [hN]
  constructor
  · rintro ⟨e, he⟩
    simpa using X_dvd_apply_of_eq_X_smul_of_commRing he.symm x
  · rintro ⟨q, rfl⟩
    exact ⟨Finsupp.single x q, by rw [Finsupp.smul_single, smul_eq_mul]⟩

variable (G k S)

/-- The condition `Grid.Diagram.HasSignedHatCycle`, stated with a submodule `N` whose members
are the multiples of `U_i`. -/
theorem hasSignedHatCycle_iff_mem
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c) (m : ℤ) :
    G.HasSignedHatCycle k S i m ↔ ∃ c ∈ G.alexanderFiltration k fun _ => (m : ℚ),
      G.differential k S c ∈ N ∧ ∀ e, c - G.differential k S e ∉ N := by
  unfold HasSignedHatCycle
  refine exists_congr fun c => and_congr_right fun _ => and_congr ?_ (forall_congr' fun e => ?_)
  · rw [hN]
    exact exists_congr fun f => eq_comm
  · rw [hN, not_exists]
    exact forall_congr' fun f => not_congr eq_comm

end General

section SignAssignment

variable (G : Diagram n) (k : Type*) [CommRing k] {i : Fin n}
  {N : Submodule (MvPolynomial (Fin n) k) (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k)}

/-- For a sign assignment the differential of the grid complex is the signed count of empty
rectangles, over every commutative ring. -/
theorem gridDifferential_signAssignment (S : SignAssignment n) :
    G.gridDifferential k S.sign = G.differential k S.sign :=
  G.gridDifferential_sign k S

/-- **The condition of the grid `τ`-invariant on chains, for a sign assignment.**  Let `N` be
the submodule of the multiples of `U_i`.  The map from the homology of the image of the level
`m` of the Alexander filtration in `C⁻(G) / N` to the homology of `C⁻(G) / N` is non-zero exactly
when some chain `c` of the level `m`, whose differential is a multiple of `U_i`, differs from
every boundary `∂e` by a chain that is not a multiple of `U_i`. -/
theorem inducedFiltration_mapQ_gridDifferential_ne_bot_iff (S : SignAssignment n)
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c)
    (h : N ≤ N.comap (G.gridDifferential k S.sign)) (m : ℤ) :
    FilteredComplex.inducedFiltration (N.mapQ N (G.gridDifferential k S.sign) h)
        (fun j => (G.alexanderFiltration k fun _ => (j : ℚ)).map N.mkQ) m ≠ ⊥ ↔
      G.HasSignedHatCycle k S.sign i m := by
  rw [FilteredComplex.inducedFiltration_mapQ_ne_bot_iff, G.hasSignedHatCycle_iff_mem k S.sign hN,
    G.gridDifferential_sign k S]

/-- **The least level, through two consecutive levels.**  Let `N` be the submodule of the
multiples of `U_i` and `S` a sign assignment.  The integer `m` is the least `j` such that the
map from the homology of the image of the level `j` in `C⁻(G) / N` to the homology of
`C⁻(G) / N` is non-zero exactly when the level `m` has a chain that is a cycle and not a boundary
modulo `U_i` and the level `m - 1` has none. -/
theorem isLeast_inducedFiltration_mapQ_gridDifferential_iff (S : SignAssignment n)
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c)
    (h : N ≤ N.comap (G.gridDifferential k S.sign)) (m : ℤ) :
    IsLeast {j : ℤ | FilteredComplex.inducedFiltration
        (N.mapQ N (G.gridDifferential k S.sign) h)
        (fun j => (G.alexanderFiltration k fun _ => (j : ℚ)).map N.mkQ) j ≠ ⊥} m ↔
      G.HasSignedHatCycle k S.sign i m ∧ ¬ G.HasSignedHatCycle k S.sign i (m - 1) := by
  simp only [G.inducedFiltration_mapQ_gridDifferential_ne_bot_iff k S hN h]
  constructor
  · rintro ⟨hm, hlow⟩
    refine ⟨hm, fun hm' => ?_⟩
    have := hlow hm'
    omega
  · rintro ⟨hm, hlow⟩
    refine ⟨hm, fun j hj => ?_⟩
    by_contra hjm
    exact hlow (HasSignedHatCycle.mono hj (by omega))

/-- **The least level, from the set of the levels.**  Let `N` be the submodule of the multiples
of `U_i` and `S` a sign assignment, and suppose that the levels of the Alexander filtration with
a chain that is a cycle and not a boundary modulo `U_i` are the integers that are at least `a`.
Then `a` is the least `j` such that the map from the homology of the image of the level `j` in
`C⁻(G) / N` to the homology of `C⁻(G) / N` is non-zero, and no other integer is. -/
theorem isLeast_inducedFiltration_mapQ_gridDifferential_iff_eq (S : SignAssignment n)
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c)
    (h : N ≤ N.comap (G.gridDifferential k S.sign)) {a : ℤ}
    (ha : ∀ j, G.HasSignedHatCycle k S.sign i j ↔ a ≤ j) (m : ℤ) :
    IsLeast {j : ℤ | FilteredComplex.inducedFiltration
        (N.mapQ N (G.gridDifferential k S.sign) h)
        (fun j => (G.alexanderFiltration k fun _ => (j : ℚ)).map N.mkQ) j ≠ ⊥} m ↔
      m = a := by
  rw [G.isLeast_inducedFiltration_mapQ_gridDifferential_iff k S hN h, ha, ha]
  omega

/-- **The least level, on chains.**  Let `N` be the submodule of the multiples of `U_i` and `S`
a sign assignment, with signed count of empty rectangles `∂`.  The integer `m` is the least `j`
such that the map from the homology of the image of the level `j` in `C⁻(G) / N` to the homology
of `C⁻(G) / N` is non-zero exactly when some chain `c` of the level `m` of the Alexander
filtration, with `∂c` a multiple of `U_i`, differs from every boundary by a chain that is not a
multiple of `U_i`, while every chain of a lower level with `∂c` a multiple of `U_i` differs from
some boundary by a multiple of `U_i`. -/
theorem isLeast_inducedFiltration_mapQ_gridDifferential_iff_chains (S : SignAssignment n)
    (hN : ∀ c, c ∈ N ↔ ∃ e, (MvPolynomial.X i : MvPolynomial (Fin n) k) • e = c)
    (h : N ≤ N.comap (G.gridDifferential k S.sign)) (m : ℤ) :
    IsLeast {j : ℤ | FilteredComplex.inducedFiltration
        (N.mapQ N (G.gridDifferential k S.sign) h)
        (fun j => (G.alexanderFiltration k fun _ => (j : ℚ)).map N.mkQ) j ≠ ⊥} m ↔
      (∃ c ∈ G.alexanderFiltration k fun _ => (m : ℚ),
        (∃ f, G.differential k S.sign c = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) ∧
        ∀ e f, c - G.differential k S.sign e ≠
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) ∧
      ∀ j < m, ∀ c ∈ G.alexanderFiltration k fun _ => (j : ℚ),
        (∃ f, G.differential k S.sign c = (MvPolynomial.X i : MvPolynomial (Fin n) k) • f) →
        ∃ e f, c - G.differential k S.sign e =
          (MvPolynomial.X i : MvPolynomial (Fin n) k) • f := by
  rw [G.isLeast_inducedFiltration_mapQ_gridDifferential_iff k S hN h]
  refine and_congr_right fun hm => ⟨fun hlow j hj c hc hdc => ?_, fun hlow hm' => ?_⟩
  · by_contra hne
    exact hlow (HasSignedHatCycle.mono ⟨c, hc, hdc, fun e f hef => hne ⟨e, f, hef⟩⟩ (by omega))
  · obtain ⟨c, hc, hdc, hce⟩ := hm'
    obtain ⟨e, f, hef⟩ := hlow (m - 1) (by omega) c hc hdc
    exact hce e f hef

/-- For a sign assignment, the differential of the quotient of the grid complex by a submodule
that the differential maps into itself squares to zero. -/
theorem mapQ_gridDifferential_comp_self (S : SignAssignment n)
    (h : N ≤ N.comap (G.gridDifferential k S.sign)) :
    N.mapQ N (G.gridDifferential k S.sign) h ∘ₗ N.mapQ N (G.gridDifferential k S.sign) h = 0 := by
  refine LinearMap.ext fun q => ?_
  obtain ⟨c, rfl⟩ := Submodule.mkQ_surjective _ q
  have hd : G.gridDifferential k S.sign (G.gridDifferential k S.sign c) = 0 := by
    rw [G.gridDifferential_sign k S]
    exact LinearMap.congr_fun (G.differential_comp_differential k S) c
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, Submodule.mapQ_apply, hd,
    Submodule.Quotient.mk_zero, LinearMap.zero_apply]

/-- **The sign assignment does not matter.**  For two sign assignments the levels of the
Alexander filtration with a chain that is a cycle and not a boundary modulo `U_i` are the same:
an automorphism of the grid complex that multiplies every grid state by a sign carries the one
signed count of rectangles to the other and preserves the levels and the multiples of `U_i`. -/
theorem hasSignedHatCycle_signAssignment_iff (S₁ S₂ : SignAssignment n) (i : Fin n) (m : ℤ) :
    G.HasSignedHatCycle k S₁.sign i m ↔ G.HasSignedHatCycle k S₂.sign i m := by
  suffices key : ∀ S₁ S₂ : SignAssignment n,
      G.HasSignedHatCycle k S₁.sign i m → G.HasSignedHatCycle k S₂.sign i m from
    ⟨key S₁ S₂, key S₂ S₁⟩
  intro S₁ S₂ ⟨c, hc, ⟨f, hf⟩, hce⟩
  obtain ⟨Φ, hΦ, -, hΦF⟩ := G.exists_linearEquiv_differential (k := k) S₁ S₂
  refine ⟨Φ c, (hΦF _ c).2 hc, ⟨Φ f, by rw [← hΦ, hf, map_smul]⟩, fun e g heg => ?_⟩
  refine hce (Φ.symm e) (Φ.symm g) (Φ.injective ?_)
  rw [map_sub, hΦ, LinearEquiv.apply_symm_apply, map_smul, LinearEquiv.apply_symm_apply]
  exact heg

end SignAssignment

section ZModTwo

/-- Over the field with two elements the signed count of empty rectangles does not depend on
the signs. -/
theorem differential_zmod_two (G : Diagram n) (S : EmptyRectB n → ℤˣ) :
    G.differential (ZMod 2) S = G.differential (ZMod 2) fun _ => 1 := by
  have hε : ∀ ε : ℤˣ, (((ε : ℤˣ) : ℤ) : MvPolynomial (Fin n) (ZMod 2)) = 1 := by
    intro ε
    have h2 : (2 : MvPolynomial (Fin n) (ZMod 2)) = 0 := by
      rw [← map_ofNat (MvPolynomial.C (σ := Fin n) (R := ZMod 2)) 2]
      have h3 : (2 : ZMod 2) = 0 := by decide
      rw [h3, map_zero]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      linear_combination (-1 : MvPolynomial (Fin n) (ZMod 2)) * h2
  unfold differential
  simp only [hε]

/-- Over the field with two elements the levels with a chain that is a cycle and not a boundary
modulo `U_i` are those of `Grid.Diagram.HasHatCycle`, whatever the signs. -/
theorem hasSignedHatCycle_zmod_two_iff (G : Diagram n) (S : EmptyRectB n → ℤˣ) (i : Fin n)
    (m : ℤ) : G.HasSignedHatCycle (ZMod 2) S i m ↔ G.HasHatCycle i m := by
  unfold HasSignedHatCycle HasHatCycle
  rw [G.differential_zmod_two S]

end ZModTwo

section UnknotTwo

variable (k : Type*) [CommRing k]

/-- On the toroidal grid of size two, a sign assignment takes opposite values on the two
rectangles that leave the transposition: each of them forms a vertical annulus with one
rectangle leaving the identity state and a horizontal annulus with the other. -/
theorem sign_ofCols_swap_fin_two (S : SignAssignment 2) (h01 : (0 : Fin 2) ≠ 1)
    (h10 : (1 : Fin 2) ≠ 0) (he01 : EmptyAt (Equiv.swap (0 : Fin 2) 1) 0 1)
    (he10 : EmptyAt (Equiv.swap (0 : Fin 2) 1) 1 0) :
    S.sign (EmptyRectB.ofCols (Equiv.swap 0 1) 1 0 h10 he10) =
      -S.sign (EmptyRectB.ofCols (Equiv.swap 0 1) 0 1 h01 he01) := by
  have hi01 : EmptyAt (1 : Equiv.Perm (Fin 2)) 0 1 := by
    unfold EmptyAt
    decide
  have h1 := S.horiz (EmptyRectB.ofCols 1 0 1 h01 hi01)
    (EmptyRectB.ofCols (Equiv.swap 0 1) 1 0 h10 he10) (one_mul _)
    ⟨0, 1, h01, by
      funext p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;>
        simp [juxt, hAnnulus, RectB.chain, EmptyRectB.ofCols, InArc]⟩
  have h2 := S.vert (EmptyRectB.ofCols 1 0 1 h01 hi01)
    (EmptyRectB.ofCols (Equiv.swap 0 1) 0 1 h01 he01) (one_mul _)
    ⟨0, 1, h01, by
      funext p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;>
        simp [juxt, vAnnulus, RectB.chain, EmptyRectB.ofCols, InArc]⟩
  rcases Int.units_eq_one_or (S.sign (EmptyRectB.ofCols 1 0 1 h01 hi01)) with ha | ha <;>
    rcases Int.units_eq_one_or (S.sign (EmptyRectB.ofCols (Equiv.swap 0 1) 1 0 h10 he10))
      with hd | hd <;>
    rcases Int.units_eq_one_or (S.sign (EmptyRectB.ofCols (Equiv.swap 0 1) 0 1 h01 he01))
      with hb | hb <;>
    rw [ha, hd] at h1 <;> rw [ha, hb] at h2 <;> rw [hd, hb] <;> revert h1 h2 <;> decide

/-- The signed count of empty rectangles of `Grid.Diagram.unknotTwo` on a multiple of the
identity state, for any signs: the two empty rectangles leaving it are the cells of the two
`O`s, and both lead to the transposition. -/
theorem unknotTwo_differential_single_one_of_signs (S : EmptyRectB 2 → ℤˣ)
    (p : MvPolynomial (Fin 2) k) :
    unknotTwo.differential k S (Finsupp.single 1 p) =
      Finsupp.single (Equiv.swap 0 1)
        (((((S (TwoGrid.rect 1 0 1 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            MvPolynomial.X 0 +
          (((S (TwoGrid.rect 1 1 0 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
            MvPolynomial.X 1) * p) := by
  have c1 : (TwoGrid.rect 1 0 1 (by decide)).rect.chain (0, unknotTwo.O 0) = 1 := by decide
  have c2 : (TwoGrid.rect 1 0 1 (by decide)).rect.chain (1, unknotTwo.O 1) = 0 := by decide
  have c3 : (TwoGrid.rect 1 1 0 (by decide)).rect.chain (0, unknotTwo.O 0) = 0 := by decide
  have c4 : (TwoGrid.rect 1 1 0 (by decide)).rect.chain (1, unknotTwo.O 1) = 1 := by decide
  have t1 : (TwoGrid.rect 1 0 1 (by decide)).tgt = Equiv.swap 0 1 := by decide
  have t2 : (TwoGrid.rect 1 1 0 (by decide)).tgt = Equiv.swap 0 1 := by decide
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne 1), Fin.prod_univ_two, Fin.prod_univ_two, c1, c2, c3, c4,
    t1, t2, ← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
  congr 1
  simp
  ring

/-- The signed count of empty rectangles of `Grid.Diagram.unknotTwo` on a multiple of the
transposition, for any signs: the two empty rectangles leaving it are the cells of the two
`X`s, they contain no `O`, and both lead to the identity state. -/
theorem unknotTwo_differential_single_swap_of_signs (S : EmptyRectB 2 → ℤˣ)
    (p : MvPolynomial (Fin 2) k) :
    unknotTwo.differential k S (Finsupp.single (Equiv.swap 0 1) p) =
      Finsupp.single 1
        (((((S (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) k) +
          (((S (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) k)) * p) := by
  have c1 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).rect.chain (0, unknotTwo.O 0) = 0 := by
    decide
  have c2 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).rect.chain (1, unknotTwo.O 1) = 0 := by
    decide
  have c3 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).rect.chain (0, unknotTwo.O 0) = 0 := by
    decide
  have c4 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).rect.chain (1, unknotTwo.O 1) = 0 := by
    decide
  have t1 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).tgt = 1 := by decide
  have t2 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).tgt = 1 := by decide
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne (Equiv.swap 0 1)), Fin.prod_univ_two, Fin.prod_univ_two,
    c1, c2, c3, c4, t1, t2, ← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
  congr 1
  simp
  ring

/-- **The grid complex of the unknot of grid number two, for a sign assignment.**  There is a
sign `ε` such that the signed count of empty rectangles of `Grid.Diagram.unknotTwo` sends a
multiple `p · x` of the identity state `x` to `ε (U_0 - U_1) p · y`, with `y` the transposition,
and kills the multiples of `y`: the laws of a sign assignment for the horizontal and the
vertical annuli give opposite signs to the two rectangles leaving a state. -/
theorem unknotTwo_exists_differential_signAssignment (S : SignAssignment 2) :
    ∃ ε : ℤˣ, (∀ p : MvPolynomial (Fin 2) k,
        unknotTwo.differential k S.sign (Finsupp.single 1 p) =
          Finsupp.single (Equiv.swap 0 1)
            ((((ε : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) *
              (MvPolynomial.X 0 - MvPolynomial.X 1) * p)) ∧
      ∀ p : MvPolynomial (Fin 2) k,
        unknotTwo.differential k S.sign (Finsupp.single (Equiv.swap 0 1) p) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨S.sign (TwoGrid.rect 1 0 1 h01), fun p => ?_, fun p => ?_⟩
  · have hs : S.sign (TwoGrid.rect 1 1 0 h10) = -S.sign (TwoGrid.rect 1 0 1 h01) :=
      sign_ofCols_one_fin_two S h01 h10 _ _
    rw [unknotTwo_differential_single_one_of_signs, hs]
    congr 1
    push_cast
    ring
  · have hs : S.sign (TwoGrid.rect (Equiv.swap 0 1) 1 0 h10) =
        -S.sign (TwoGrid.rect (Equiv.swap 0 1) 0 1 h01) :=
      sign_ofCols_swap_fin_two S h01 h10 _ _
    rw [unknotTwo_differential_single_swap_of_signs, hs]
    simp

variable {k}

/-- Neither variable divides `U_0 - U_1`, over a non-zero ring. -/
theorem not_X_dvd_X_zero_sub_X_one [Nontrivial k] (i : Fin 2) :
    ¬ (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∣ MvPolynomial.X 0 - MvPolynomial.X 1 := by
  intro h
  have h' := map_dvd (MvPolynomial.eval fun j : Fin 2 => if j = i then (0 : k) else 1) h
  rw [MvPolynomial.eval_X, if_pos rfl, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_X,
    zero_dvd_iff] at h'
  revert h'
  fin_cases i <;> simp

/-- A monomial that is not constant is a combination of `U_0 - U_1` and of the variable of any
column. -/
theorem exists_monomial_eq_sub_mul_add (i : Fin 2) (m : Fin 2 →₀ ℕ) (hm : 1 ≤ m 0 + m 1) :
    ∃ q q' : MvPolynomial (Fin 2) k,
      MvPolynomial.monomial m 1 = (MvPolynomial.X 0 - MvPolynomial.X 1) * q +
        MvPolynomial.X i * q' := by
  by_cases hi : m i = 0
  · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with rfl | rfl
    · have h1 : m 1 ≠ 0 := by omega
      obtain ⟨q, hq⟩ := (MvPolynomial.X_dvd_monomial (r := (1 : k))).2 (Or.inr h1)
      exact ⟨-q, q, by rw [hq]; ring⟩
    · have h0 : m 0 ≠ 0 := by omega
      obtain ⟨q, hq⟩ := (MvPolynomial.X_dvd_monomial (r := (1 : k))).2 (Or.inr h0)
      exact ⟨q, q, by rw [hq]; ring⟩
  · obtain ⟨q', hq'⟩ := (MvPolynomial.X_dvd_monomial (r := (1 : k))).2 (Or.inr hi)
    exact ⟨0, q', by rw [hq', mul_zero, zero_add]⟩

/-- The value of a linear endomorphism of the grid complex of grid number two that sends the
multiples `p · x` of the identity state to `u p · y`, with `y` the transposition, and kills the
multiples of `y`: the coefficient of `y` in the image of a chain `e` is `u` times the
coefficient of `x` in `e`. -/
theorem apply_swap_of_single_one_of_single_swap
    {d : (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) →ₗ[MvPolynomial (Fin 2) k]
      (Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k)} {u : MvPolynomial (Fin 2) k}
    (h1 : ∀ p, d (Finsupp.single 1 p) = Finsupp.single (Equiv.swap 0 1) (u * p))
    (h2 : ∀ p, d (Finsupp.single (Equiv.swap 0 1) p) = 0)
    (e : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k) :
    d e (Equiv.swap 0 1) = u * e 1 := by
  have hne : (Equiv.swap 0 1 : Equiv.Perm (Fin 2)) ≠ 1 := by decide
  induction e using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, Finsupp.zero_apply, mul_zero]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hf, hg, mul_add]
  | single x p =>
    rcases perm_fin_two x with rfl | rfl
    · rw [h1, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [h2, Finsupp.zero_apply, Finsupp.single_eq_of_ne hne.symm, mul_zero]

/-- For the grid diagram `Grid.Diagram.unknotTwo`, a sign assignment, a non-zero ring of
coefficients and either column `i`, the transposition is a chain of the level `0` of the
Alexander filtration that is a cycle and not a boundary modulo `U_i`. -/
theorem unknotTwo_hasSignedHatCycle_zero [Nontrivial k] (S : SignAssignment 2) (i : Fin 2) :
    unknotTwo.HasSignedHatCycle k S.sign i 0 := by
  obtain ⟨ε, h1, h2⟩ := unknotTwo_exists_differential_signAssignment k S
  refine ⟨Finsupp.single (Equiv.swap 0 1) 1, ?_, ⟨0, ?_⟩, fun e f hef => ?_⟩
  · refine Submodule.subset_span ⟨Equiv.swap 0 1, 0, fun comp => ?_, by simp⟩
    rw [unknotTwo_alexander_swap]
    simp
  · rw [h2, smul_zero]
  · have h := map_dvd MvPolynomial.constantCoeff
      (X_dvd_apply_of_eq_X_smul_of_commRing hef (Equiv.swap 0 1))
    rw [Finsupp.sub_apply, Finsupp.single_eq_same,
      apply_swap_of_single_one_of_single_swap h1 h2, map_sub, map_mul, map_mul, map_sub,
      MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X,
      map_one, sub_self, mul_zero, zero_mul, sub_zero, zero_dvd_iff] at h
    exact one_ne_zero h

/-- For the grid diagram `Grid.Diagram.unknotTwo`, a sign assignment, a domain of coefficients
and either column `i`, every chain of the level `-1` of the Alexander filtration that is a cycle
modulo `U_i` is a boundary modulo `U_i`. -/
theorem unknotTwo_not_hasSignedHatCycle_neg_one [IsDomain k] (S : SignAssignment 2) (i : Fin 2) :
    ¬ unknotTwo.HasSignedHatCycle k S.sign i (-1) := by
  obtain ⟨ε, h1, h2⟩ := unknotTwo_exists_differential_signAssignment k S
  have hε : IsUnit (((ε : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) := by
    simpa using ε.isUnit.map (Int.castRingHom (MvPolynomial (Fin 2) k))
  obtain ⟨η, hη⟩ := hε.exists_right_inv
  rintro ⟨c, hc, ⟨f, hf⟩, hce⟩
  -- the coefficient of the identity state in `c` is a multiple of `U_i`
  have hc1 : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∣ c 1 := by
    have h3 := X_dvd_apply_of_eq_X_smul_of_commRing hf (Equiv.swap 0 1)
    rw [apply_swap_of_single_one_of_single_swap h1 h2, mul_assoc,
      MvPolynomial.X_dvd_mul_iff, MvPolynomial.X_dvd_mul_iff] at h3
    rcases h3 with h3 | h3 | h3
    · have h4 : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∣ 1 := by
        rw [← hη]
        exact h3.mul_right η
      have h5 := map_dvd MvPolynomial.constantCoeff h4
      rw [MvPolynomial.constantCoeff_X, map_one, zero_dvd_iff] at h5
      exact absurd h5 one_ne_zero
    · exact absurd h3 (not_X_dvd_X_zero_sub_X_one i)
    · exact h3
  -- the coefficient of the transposition in `c` is a combination of `U_0 - U_1` and `U_i`
  have hcs : ∃ q q' : MvPolynomial (Fin 2) k, c (Equiv.swap 0 1) =
      (MvPolynomial.X 0 - MvPolynomial.X 1) * q + MvPolynomial.X i * q' := by
    have hc' := (unknotTwo.mem_alexanderFiltration_iff k).1 hc (Equiv.swap 0 1)
    rw [← MvPolynomial.support_sum_monomial_coeff (c (Equiv.swap 0 1))]
    refine Finset.sum_induction _ (fun r => ∃ q q' : MvPolynomial (Fin 2) k,
      r = (MvPolynomial.X 0 - MvPolynomial.X 1) * q + MvPolynomial.X i * q') ?_ ?_ ?_
    · rintro a b ⟨q, q', rfl⟩ ⟨r, r', rfl⟩
      exact ⟨q + r, q' + r', by ring⟩
    · exact ⟨0, 0, by ring⟩
    · intro m hm
      have h4 := hc' m hm (unknotTwo.comp 0)
      rw [unknotTwo_alexander_swap, unknotTwo_columns, Fin.sum_univ_two] at h4
      have h5 : 1 ≤ m 0 + m 1 := by
        have h6 : ((1 : ℕ) : ℚ) ≤ ((m 0 + m 1 : ℕ) : ℚ) := by
          push_cast at h4 ⊢
          linarith
        exact_mod_cast h6
      obtain ⟨q, q', hq⟩ := exists_monomial_eq_sub_mul_add (k := k) i m h5
      refine ⟨MvPolynomial.C (MvPolynomial.coeff m (c (Equiv.swap 0 1))) * q,
        MvPolynomial.C (MvPolynomial.coeff m (c (Equiv.swap 0 1))) * q', ?_⟩
      have h7 : MvPolynomial.monomial m (MvPolynomial.coeff m (c (Equiv.swap 0 1))) =
          MvPolynomial.C (MvPolynomial.coeff m (c (Equiv.swap 0 1))) *
            MvPolynomial.monomial m (1 : k) := by
        rw [MvPolynomial.C_mul_monomial, mul_one]
      rw [h7, hq]
      ring
  obtain ⟨a, ha⟩ := hc1
  obtain ⟨q, q', hq⟩ := hcs
  refine hce (Finsupp.single 1 (η * q)) (Finsupp.single 1 a + Finsupp.single (Equiv.swap 0 1) q')
    ?_
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [h1]
  refine Finsupp.ext fun x => ?_
  rcases perm_fin_two x with rfl | rfl
  · rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne, sub_zero, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero,
      smul_eq_mul, ha]
  · rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.smul_apply, Finsupp.add_apply,
      Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add, smul_eq_mul, hq]
    linear_combination (-(MvPolynomial.X 0 - MvPolynomial.X 1) * q) * hη

/-- **The levels of the `2 × 2` diagram of the unknot, with signs.**  For the grid diagram
`Grid.Diagram.unknotTwo`, a sign assignment, a domain of coefficients such as the integers, and
either column `i`, the levels of the Alexander filtration with a chain that is a cycle and not a
boundary modulo `U_i` are the integers `m ≥ 0`. -/
theorem hasSignedHatCycle_unknotTwo_iff [IsDomain k] (S : SignAssignment 2) (i : Fin 2) (m : ℤ) :
    unknotTwo.HasSignedHatCycle k S.sign i m ↔ 0 ≤ m :=
  hasSignedHatCycle_iff_le (unknotTwo_hasSignedHatCycle_zero S i)
    (unknotTwo_not_hasSignedHatCycle_neg_one S i) (by decide) m

/-- The constant function `1` is not the sign function of a sign assignment of the grid of size
two, and `2 ≠ 0` in the integers: it cannot serve as signs of the grid complex over the
integers. -/
theorem not_isSignFunction_int_one_fin_two :
    ¬ IsSignFunction ℤ (fun _ : EmptyRectB 2 => (1 : ℤˣ)) := by
  rintro (h | ⟨T, hT⟩)
  · exact absurd h (by decide)
  · have he : ∀ a b : Fin 2, a ≠ b → EmptyAt (1 : Equiv.Perm (Fin 2)) a b := by
      unfold EmptyAt
      decide
    have h := sign_ofCols_one_fin_two T (by decide) (by decide) (he 0 1 (by decide))
      (he 1 0 (by decide))
    rw [hT] at h
    have h' : (1 : ℤˣ) = -1 := h
    exact absurd h' (by decide)

/-- Without the signs of a sign assignment the grid complex of `Grid.Diagram.unknotTwo` over the
integers has the zero differential: the constant function `1` cannot serve as signs there. -/
theorem unknotTwo_gridDifferential_int_one :
    unknotTwo.gridDifferential ℤ (fun _ => 1) = 0 := by
  unfold gridDifferential
  exact if_neg not_isSignFunction_int_one_fin_two

/-- The signed count of empty rectangles of the diagram `Grid.Diagram.unknotTwo` with its two
kinds of decorations exchanged, on a multiple of the identity state, for any signs: the two
empty rectangles leaving it are the cells of the two new `X`s, they contain no `O`, and both
lead to the transposition. -/
theorem unknotTwo_exchanged_differential_single_one_of_signs
    (h : ∀ i, unknotTwo.X i ≠ unknotTwo.O i) (S : EmptyRectB 2 → ℤˣ)
    (p : MvPolynomial (Fin 2) k) :
    (⟨unknotTwo.X, unknotTwo.O, h⟩ : Diagram 2).differential k S (Finsupp.single 1 p) =
      Finsupp.single (Equiv.swap 0 1)
        (((((S (TwoGrid.rect 1 0 1 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k) +
          (((S (TwoGrid.rect 1 1 0 (by decide)) : ℤˣ) : ℤ) : MvPolynomial (Fin 2) k)) * p) := by
  have c1 : (TwoGrid.rect 1 0 1 (by decide)).rect.chain (0, unknotTwo.X 0) = 0 := by decide
  have c2 : (TwoGrid.rect 1 0 1 (by decide)).rect.chain (1, unknotTwo.X 1) = 0 := by decide
  have c3 : (TwoGrid.rect 1 1 0 (by decide)).rect.chain (0, unknotTwo.X 0) = 0 := by decide
  have c4 : (TwoGrid.rect 1 1 0 (by decide)).rect.chain (1, unknotTwo.X 1) = 0 := by decide
  have t1 : (TwoGrid.rect 1 0 1 (by decide)).tgt = Equiv.swap 0 1 := by decide
  have t2 : (TwoGrid.rect 1 1 0 (by decide)).tgt = Equiv.swap 0 1 := by decide
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne 1), Fin.prod_univ_two, Fin.prod_univ_two, c1, c2, c3, c4,
    t1, t2, ← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
  congr 1
  simp
  ring

/-- The signed count of empty rectangles of the diagram `Grid.Diagram.unknotTwo` with its two
kinds of decorations exchanged, on a multiple of the transposition, for any signs: the two
empty rectangles leaving it are the cells of the two new `O`s, and both lead to the identity
state. -/
theorem unknotTwo_exchanged_differential_single_swap_of_signs
    (h : ∀ i, unknotTwo.X i ≠ unknotTwo.O i) (S : EmptyRectB 2 → ℤˣ)
    (p : MvPolynomial (Fin 2) k) :
    (⟨unknotTwo.X, unknotTwo.O, h⟩ : Diagram 2).differential k S
        (Finsupp.single (Equiv.swap 0 1) p) =
      Finsupp.single 1
        (((((S (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) k) * MvPolynomial.X 0 +
          (((S (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)) : ℤˣ) : ℤ) :
            MvPolynomial (Fin 2) k) * MvPolynomial.X 1) * p) := by
  have c1 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).rect.chain (0, unknotTwo.X 0) = 1 := by
    decide
  have c2 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).rect.chain (1, unknotTwo.X 1) = 0 := by
    decide
  have c3 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).rect.chain (0, unknotTwo.X 0) = 0 := by
    decide
  have c4 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).rect.chain (1, unknotTwo.X 1) = 1 := by
    decide
  have t1 : (TwoGrid.rect (Equiv.swap 0 1) 0 1 (by decide)).tgt = 1 := by decide
  have t2 : (TwoGrid.rect (Equiv.swap 0 1) 1 0 (by decide)).tgt = 1 := by decide
  unfold Diagram.differential
  rw [Finsupp.linearCombination_single, TwoGrid.filter_src_eq,
    Finset.sum_pair (TwoGrid.rect_ne (Equiv.swap 0 1)), Fin.prod_univ_two, Fin.prod_univ_two,
    c1, c2, c3, c4, t1, t2, ← Finsupp.single_add, Finsupp.smul_single, smul_eq_mul]
  congr 1
  simp
  ring

/-- **The grid complex of the unknot of grid number two with its decorations exchanged, for a
sign assignment.**  With the variables attached to the `X`s of `Grid.Diagram.unknotTwo`, the
signed count of empty rectangles kills the multiples of the identity state `x`, and the
coefficient of `x` in the image of any chain has no constant term. -/
theorem unknotTwo_exchanged_differential_signAssignment
    (h : ∀ i, unknotTwo.X i ≠ unknotTwo.O i) (S : SignAssignment 2) :
    (∀ p : MvPolynomial (Fin 2) k,
        (⟨unknotTwo.X, unknotTwo.O, h⟩ : Diagram 2).differential k S.sign
          (Finsupp.single 1 p) = 0) ∧
      ∀ e : Equiv.Perm (Fin 2) →₀ MvPolynomial (Fin 2) k,
        MvPolynomial.constantCoeff
          ((⟨unknotTwo.X, unknotTwo.O, h⟩ : Diagram 2).differential k S.sign e 1) = 0 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h1 : ∀ p : MvPolynomial (Fin 2) k,
      (⟨unknotTwo.X, unknotTwo.O, h⟩ : Diagram 2).differential k S.sign
        (Finsupp.single 1 p) = 0 := by
    intro p
    have hs : S.sign (TwoGrid.rect 1 1 0 h10) = -S.sign (TwoGrid.rect 1 0 1 h01) :=
      sign_ofCols_one_fin_two S h01 h10 _ _
    rw [unknotTwo_exchanged_differential_single_one_of_signs, hs]
    simp
  refine ⟨h1, fun e => ?_⟩
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  induction e using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.zero_apply, map_zero]
  | add f g hf hg => rw [map_add, Finsupp.add_apply, map_add, hf, hg, add_zero]
  | single x p =>
    rcases perm_fin_two x with rfl | rfl
    · rw [h1, Finsupp.zero_apply, map_zero]
    · rw [unknotTwo_exchanged_differential_single_swap_of_signs, Finsupp.single_eq_same, map_mul,
        map_add, map_mul, map_mul, MvPolynomial.constantCoeff_X, MvPolynomial.constantCoeff_X,
        mul_zero, mul_zero, add_zero, zero_mul]

end UnknotTwo

end Diagram

end Grid
