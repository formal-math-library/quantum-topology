import Canon.FoamCategories.CrossingWeb
import Canon.Lemmas.FoamCategories.ColouredKR.RootSubstitution
import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The differential of a positive crossing of two thin strands for `sl_2`

The morphism from the wide edge to the two parallel strands is written down on the Koszul
generators, and a cycle of the wide edge over the origin of the boundary ring shows that it is
not null-homotopic.
-/

open MvPolynomial
open scoped symmDiff

namespace FoamCat

namespace ThinCrossing

/-- The power sum in elementary symmetric polynomials is the only polynomial with its value. -/
theorem powerSumInElementary_eq (k : Type) [CommRing k] (r n : ℕ) (P : MvPolynomial (Fin r) k)
    (h : aeval (fun i : Fin r => esymm (Fin r) k ((i : ℕ) + 1)) P = psum (Fin r) k (n + 1)) :
    powerSumInElementary k r n = P := by
  rw [powerSumInElementary, AlgEquiv.symm_apply_eq]
  apply Subtype.ext
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply]
  exact h.symm

/-- The value of a difference quotient, from a factorization. -/
theorem differenceQuotient_of_eq {A : Type*} [CommRing A] {p q : Polynomial A} {a b : A}
    (h : p - Polynomial.C (p.eval b) = (Polynomial.X - Polynomial.C b) * q) :
    p.differenceQuotient a b = q.eval a := by
  rw [Polynomial.differenceQuotient, h,
    Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C _)]

variable (k : Type) [CommRing k]

/-- The sum of the cubes of two elements through their elementary symmetric polynomials. -/
theorem powerSumInElementary_two :
    powerSumInElementary k 2 2 = X 0 ^ 3 - 3 * X 0 * X 1 := by
  apply powerSumInElementary_eq
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  have he2 : esymm (Fin 2) k 2 = X 0 * X 1 := by
    rw [esymm, hpc, Finset.sum_singleton, Finset.prod_pair (by decide)]
  simp [esymm_one, he2, psum, Fin.sum_univ_two]
  ring

/-- The cube of one element. -/
theorem powerSumInElementary_one :
    powerSumInElementary k 1 2 = X 0 ^ 3 :=
  powerSumInElementary_eq k 1 2 (X 0 ^ 3) (by
    simp [esymm, psum, Finset.powersetCard_one])

variable {k} {A : Type*} [CommRing A] [Algebra k A]

/-- The quotient at a mark of colour `1`. -/
theorem telescopingQuotient_one {m : ℕ} (hm : m = 1) (a b : Fin m → A) (i : Fin m) :
    telescopingQuotient k (powerSumInElementary k m 2) a b i = a i ^ 2 + a i * b i + b i ^ 2 := by
  subst hm
  fin_cases i
  rw [telescopingQuotient, powerSumInElementary_one, differenceQuotient_of_eq
    (q := Polynomial.X ^ 2 + Polynomial.C (b 0) * Polynomial.X + Polynomial.C (b 0 ^ 2))]
  · simp; ring
  · simp; ring

/-- The quotient in the first slot at a vertex with a wide edge. -/
theorem telescopingQuotient_two_zero (a b : Fin 2 → A) :
    telescopingQuotient k (powerSumInElementary k 2 2) a b 0 =
      a 0 ^ 2 + a 0 * b 0 + b 0 ^ 2 - 3 * a 1 := by
  rw [telescopingQuotient, powerSumInElementary_two, differenceQuotient_of_eq
    (q := Polynomial.X ^ 2 + Polynomial.C (b 0) * Polynomial.X + Polynomial.C (b 0 ^ 2) -
      3 * Polynomial.C (a 1))]
  · simp; ring
  · simp [map_ofNat]; ring

/-- The quotient in the second slot at a vertex with a wide edge. -/
theorem telescopingQuotient_two_one (a b : Fin 2 → A) :
    telescopingQuotient k (powerSumInElementary k 2 2) a b 1 = -3 * b 0 := by
  rw [telescopingQuotient, powerSumInElementary_two, differenceQuotient_of_eq
    (q := -3 * Polynomial.C (b 0))]
  · simp
  · simp [map_ofNat]; ring

section Webs

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col)

/-- The only variable of a segment of colour `1`. -/
noncomputable def thinVariable (s : B ⊕ W.Inner) (h : W.colour s = 1) : MvPolynomial W.Var k :=
  X ⟨s, ⟨0, h ▸ Nat.one_pos⟩⟩

/-- `e_j` of a union of alphabets is a coefficient of the product of their polynomials. -/
theorem esymmUnion_eq (l : List (B ⊕ W.Inner)) (j : ℕ) :
    W.esymmUnion k l j = ((l.map (segmentPoly W.colour k)).prod).coeff j :=
  rfl

/-- A segment of colour `0` has the alphabet `1`. -/
theorem alphabet_zero (s : B ⊕ W.Inner) (h : W.colour s = 0) : segmentPoly W.colour k s = 1 := by
  rw [segmentPoly, add_eq_left]
  exact Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)

/-- The alphabet of a segment of colour `1`. -/
theorem alphabet_one (s : B ⊕ W.Inner) (h : W.colour s = 1) :
    segmentPoly W.colour k s = 1 + Polynomial.C (thinVariable W s h) * Polynomial.X := by
  rw [segmentPoly, ← Fin.sum_congr' _ h.symm, Fin.sum_univ_one]
  simp [thinVariable]
  rfl

/-- The alphabet of a segment of colour `2`. -/
theorem alphabet_two (s : B ⊕ W.Inner) (h : W.colour s = 2) :
    segmentPoly W.colour k s = 1 + Polynomial.C (X ⟨s, ⟨0, by omega⟩⟩) * Polynomial.X +
      Polynomial.C (X ⟨s, ⟨1, by omega⟩⟩) * Polynomial.X ^ 2 := by
  rw [segmentPoly, ← Fin.sum_congr' _ h.symm, Fin.sum_univ_two, add_assoc]
  simp only [Fin.val_cast, Fin.val_zero, Fin.val_one, zero_add, pow_one]
  rfl

/-- The coefficients of the alphabet of two thin segments. -/
theorem coeff_thin_mul_thin {R : Type*} [CommRing R] (u v : R) :
    ((1 + Polynomial.C u * Polynomial.X) * (1 + Polynomial.C v * Polynomial.X)).coeff 1 = u + v ∧
      ((1 + Polynomial.C u * Polynomial.X) * (1 + Polynomial.C v * Polynomial.X)).coeff 2 =
        u * v := by
  rw [show (1 + Polynomial.C u * Polynomial.X) * (1 + Polynomial.C v * Polynomial.X) =
    1 + Polynomial.C (u + v) * Polynomial.X + Polynomial.C (u * v) * Polynomial.X ^ 2 by
      simp only [Polynomial.C_add, Polynomial.C_mul]; ring]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num

/-- `e₁` of one thin segment. -/
theorem esymmUnion_thin (s : B ⊕ W.Inner) (h : W.colour s = 1) :
    W.esymmUnion k [s] 1 = thinVariable W s h := by
  simp [esymmUnion_eq, alphabet_one W s h, Polynomial.coeff_one]

/-- `e₁` of a thin segment and an empty one. -/
theorem esymmUnion_thin_empty (s t : B ⊕ W.Inner) (h : W.colour s = 1) (ht : W.colour t = 0) :
    W.esymmUnion k [s, t] 1 = thinVariable W s h := by
  simp [esymmUnion_eq, alphabet_one W s h, alphabet_zero W t ht, Polynomial.coeff_one]

/-- `e₁` of an empty segment and a thin one. -/
theorem esymmUnion_empty_thin (s t : B ⊕ W.Inner) (h : W.colour s = 0) (ht : W.colour t = 1) :
    W.esymmUnion k [s, t] 1 = thinVariable W t ht := by
  simp [esymmUnion_eq, alphabet_zero W s h, alphabet_one W t ht, Polynomial.coeff_one]

/-- The elementary symmetric polynomials of two thin segments. -/
theorem esymmUnion_thin_thin (s t : B ⊕ W.Inner) (hs : W.colour s = 1) (ht : W.colour t = 1) :
    W.esymmUnion k [s, t] 1 = thinVariable W s hs + thinVariable W t ht ∧
      W.esymmUnion k [s, t] 2 = thinVariable W s hs * thinVariable W t ht := by
  simp only [esymmUnion_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    alphabet_one W s hs, alphabet_one W t ht]
  exact coeff_thin_mul_thin _ _

/-- The elementary symmetric polynomials of one segment of colour `2`. -/
theorem esymmUnion_wide (s : B ⊕ W.Inner) (h : W.colour s = 2) :
    W.esymmUnion k [s] 1 = X ⟨s, ⟨0, by omega⟩⟩ ∧
      W.esymmUnion k [s] 2 = X ⟨s, ⟨1, by omega⟩⟩ := by
  simp only [esymmUnion_eq, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    alphabet_two W s h, Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  norm_num

/-- The entries of the row of a vertex between thin edges. -/
theorem row_thin {r : Fin W.numRows} {v : Fin W.numVertices} {i : Fin (W.size v)}
    (h : W.row r = ⟨v, i⟩) (hs : W.size v = 1) {u w : MvPolynomial W.Var k}
    {lo li : List (B ⊕ W.Inner)} (ho : W.outs v = lo) (hi : W.ins v = li)
    (hu : W.esymmUnion k lo 1 = u) (hw : W.esymmUnion k li 1 = w) :
    W.rowRight k r = u - w ∧ W.rowLeft k 2 r = u ^ 2 + u * w + w ^ 2 := by
  rw [MarkedWeb.rowRight, MarkedWeb.rowLeft, h]
  have h0 : (i : ℕ) = 0 := by omega
  simp only [telescopingQuotient_one hs, h0, ho, hi, zero_add, hu, hw, and_self]

/-- The entries of the two rows of a vertex with a wide edge. -/
theorem row_wide {r : Fin W.numRows} {v : Fin W.numVertices} {i : Fin (W.size v)}
    (h : W.row r = ⟨v, i⟩) (hs : W.size v = 2) {u₁ u₂ w₁ w₂ : MvPolynomial W.Var k}
    {lo li : List (B ⊕ W.Inner)} (ho : W.outs v = lo) (hi : W.ins v = li)
    (hu : W.esymmUnion k lo 1 = u₁ ∧ W.esymmUnion k lo 2 = u₂)
    (hw : W.esymmUnion k li 1 = w₁ ∧ W.esymmUnion k li 2 = w₂) :
    ((i : ℕ) = 0 → W.rowRight k r = u₁ - w₁ ∧
        W.rowLeft k 2 r = u₁ ^ 2 + u₁ * w₁ + w₁ ^ 2 - 3 * u₂) ∧
      ((i : ℕ) = 1 → W.rowRight k r = u₂ - w₂ ∧ W.rowLeft k 2 r = -3 * w₁) := by
  have key : ∀ (m : ℕ) (_ : m = 2) (o e : ℕ → MvPolynomial W.Var k) (j : Fin m),
      ((j : ℕ) = 0 → telescopingQuotient k (powerSumInElementary k m 2)
          (fun l : Fin m => o ((l : ℕ) + 1)) (fun l : Fin m => e ((l : ℕ) + 1)) j =
            o 1 ^ 2 + o 1 * e 1 + e 1 ^ 2 - 3 * o 2) ∧
        ((j : ℕ) = 1 → telescopingQuotient k (powerSumInElementary k m 2)
          (fun l : Fin m => o ((l : ℕ) + 1)) (fun l : Fin m => e ((l : ℕ) + 1)) j = -3 * e 1) := by
    rintro m rfl o e j
    fin_cases j <;> simp [telescopingQuotient_two_zero, telescopingQuotient_two_one]
  rw [MarkedWeb.rowRight, MarkedWeb.rowLeft, h]
  obtain ⟨k₀, k₁⟩ := key _ hs (W.esymmUnion k (W.outs v)) (W.esymmUnion k (W.ins v)) i
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · rw [k₀ h0, h0, ho, hi, Nat.zero_add, hu.1, hu.2, hw.1]
    exact ⟨rfl, rfl⟩
  · rw [k₁ h1, h1, ho, hi, hu.2, hw.1, hw.2]
    exact ⟨rfl, rfl⟩

end Webs

variable (k)

/-- The web with a wide edge. -/
abbrev wide : MarkedWeb (Fin 4) (cornerColour 1 1) :=
  crossingWeb 1 1 ⟨1, by decide⟩

/-- The web of two parallel strands. -/
abbrev parallel : MarkedWeb (Fin 4) (cornerColour 1 1) :=
  crossingWeb 1 1 ⟨0, by decide⟩

/-- The variable `i` of a segment of the wide edge, at the place `s`. -/
noncomputable def wideX (s : Fin 4 ⊕ Fin 4) (h : 0 < wide.colour s) : MvPolynomial wide.Var k :=
  X ⟨s, ⟨0, h⟩⟩

/-- The second variable of the middle of the wide edge. -/
noncomputable def wideSecond : MvPolynomial wide.Var k :=
  X ⟨Sum.inr (1 : Fin 4), ⟨1, Nat.one_lt_two⟩⟩

/-- The variable of a corner or a segment of two parallel strands. -/
noncomputable def parallelX (s : Fin 4 ⊕ Fin 4) (h : 0 < parallel.colour s) :
    MvPolynomial parallel.Var k :=
  X ⟨s, ⟨0, h⟩⟩

/-- The value at a corner of the wide edge. -/
noncomputable def wideCorner (i : Fin 4) : MvPolynomial wide.Var k :=
  wideX k (Sum.inl i) (by fin_cases i <;> decide)

/-- The value at a corner of two parallel strands. -/
noncomputable def parallelCorner (i : Fin 4) : MvPolynomial parallel.Var k :=
  parallelX k (Sum.inl i) (by fin_cases i <;> decide)

/-- The second entries of the six rows of the wide edge. -/
noncomputable def wideRight : Fin 6 → MvPolynomial wide.Var k :=
  ![wideX k (Sum.inr 1) (by decide) - (wideCorner k 0 + wideX k (Sum.inr 0) (by decide)),
    wideSecond k - wideCorner k 0 * wideX k (Sum.inr 0) (by decide),
    wideX k (Sum.inr 0) (by decide) - wideCorner k 1,
    wideCorner k 2 + wideX k (Sum.inr 3) (by decide) - wideX k (Sum.inr 1) (by decide),
    wideCorner k 2 * wideX k (Sum.inr 3) (by decide) - wideSecond k,
    wideCorner k 3 - wideX k (Sum.inr 3) (by decide)]

/-- The first entries of the six rows of the wide edge. -/
noncomputable def wideLeft : Fin 6 → MvPolynomial wide.Var k :=
  let a := wideCorner k 0
  let b := wideCorner k 1
  let c := wideCorner k 2
  let d := wideCorner k 3
  let x := wideX k (Sum.inr 0) (by decide)
  let z := wideX k (Sum.inr 3) (by decide)
  let l := wideX k (Sum.inr 1) (by decide)
  ![l ^ 2 + l * (a + x) + (a + x) ^ 2 - 3 * wideSecond k, -3 * (a + x), x ^ 2 + x * b + b ^ 2,
    (c + z) ^ 2 + (c + z) * l + l ^ 2 - 3 * (c * z), -3 * l, d ^ 2 + d * z + z ^ 2]

/-- The second entries of the four rows of two parallel strands. -/
noncomputable def parallelRight : Fin 4 → MvPolynomial parallel.Var k :=
  ![parallelX k (Sum.inr 1) (by decide) - parallelCorner k 0,
    parallelX k (Sum.inr 2) (by decide) - parallelCorner k 1,
    parallelCorner k 2 - parallelX k (Sum.inr 1) (by decide),
    parallelCorner k 3 - parallelX k (Sum.inr 2) (by decide)]

/-- The first entries of the four rows of two parallel strands. -/
noncomputable def parallelLeft : Fin 4 → MvPolynomial parallel.Var k :=
  let a := parallelCorner k 0
  let b := parallelCorner k 1
  let c := parallelCorner k 2
  let d := parallelCorner k 3
  let p := parallelX k (Sum.inr 1) (by decide)
  let q := parallelX k (Sum.inr 2) (by decide)
  ![p ^ 2 + p * a + a ^ 2, q ^ 2 + q * b + b ^ 2, c ^ 2 + c * p + p ^ 2, d ^ 2 + d * q + q ^ 2]

/-- The rows of the wide edge. -/
theorem wide_rows (r : Fin wide.numRows) :
    wide.rowRight k r = (wideRight k (r : Fin 6)) ∧
      wide.rowLeft k 2 r = (wideLeft k (r : Fin 6)) := by
  have c : ∀ i : Fin 4, wide.colour (Sum.inl i) = 1 := by decide
  have v0 : wide.esymmUnion k [Sum.inr (1 : Fin 4)] 1 = wideX k (Sum.inr 1) (by decide) ∧
      wide.esymmUnion k [Sum.inr (1 : Fin 4)] 2 = wideSecond k :=
    esymmUnion_wide wide _ rfl
  have v0' := esymmUnion_thin_thin (k := k) wide (Sum.inl (0 : Fin 4)) (Sum.inr (0 : Fin 4))
    (c 0) rfl
  have v1 := esymmUnion_thin_empty (k := k) wide (Sum.inr (0 : Fin 4)) (Sum.inr (2 : Fin 4))
    rfl rfl
  have v1' := esymmUnion_thin (k := k) wide (Sum.inl (1 : Fin 4)) (c 1)
  have v2 := esymmUnion_thin_thin (k := k) wide (Sum.inl (2 : Fin 4)) (Sum.inr (3 : Fin 4))
    (c 2) rfl
  have v3 := esymmUnion_thin (k := k) wide (Sum.inl (3 : Fin 4)) (c 3)
  have v3' := esymmUnion_thin_empty (k := k) wide (Sum.inr (3 : Fin 4)) (Sum.inr (2 : Fin 4))
    rfl rfl
  obtain ⟨i, hi⟩ := r
  have hi' : i < 6 := hi
  interval_cases i
  · show wide.rowRight k _ = wideRight k (0 : Fin 6) ∧ wide.rowLeft k 2 _ = wideLeft k (0 : Fin 6)
    simp only [wideRight, wideLeft, Matrix.cons_val]
    have h : wide.row ⟨0, by decide⟩ = ⟨⟨0, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact (row_wide wide h rfl rfl rfl v0 v0').1 rfl
  · show wide.rowRight k _ = wideRight k (1 : Fin 6) ∧ wide.rowLeft k 2 _ = wideLeft k (1 : Fin 6)
    simp only [wideRight, wideLeft, Matrix.cons_val]
    have h : wide.row ⟨1, by decide⟩ = ⟨⟨0, (by decide)⟩, ⟨1, (by decide)⟩⟩ := by
      decide +kernel
    exact (row_wide wide h rfl rfl rfl v0 v0').2 rfl
  · show wide.rowRight k _ = wideRight k (2 : Fin 6) ∧ wide.rowLeft k 2 _ = wideLeft k (2 : Fin 6)
    simp only [wideRight, wideLeft, Matrix.cons_val]
    have h : wide.row ⟨2, by decide⟩ = ⟨⟨1, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact row_thin wide h rfl rfl rfl v1 v1'
  · show wide.rowRight k _ = wideRight k (3 : Fin 6) ∧ wide.rowLeft k 2 _ = wideLeft k (3 : Fin 6)
    simp only [wideRight, wideLeft, Matrix.cons_val]
    have h : wide.row ⟨3, by decide⟩ = ⟨⟨2, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact (row_wide wide h rfl rfl rfl v2 v0).1 rfl
  · show wide.rowRight k _ = wideRight k (4 : Fin 6) ∧ wide.rowLeft k 2 _ = wideLeft k (4 : Fin 6)
    simp only [wideRight, wideLeft, Matrix.cons_val]
    have h : wide.row ⟨4, by decide⟩ = ⟨⟨2, (by decide)⟩, ⟨1, (by decide)⟩⟩ := by
      decide +kernel
    exact (row_wide wide h rfl rfl rfl v2 v0).2 rfl
  · show wide.rowRight k _ = wideRight k (5 : Fin 6) ∧ wide.rowLeft k 2 _ = wideLeft k (5 : Fin 6)
    simp only [wideRight, wideLeft, Matrix.cons_val]
    have h : wide.row ⟨5, by decide⟩ = ⟨⟨3, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact row_thin wide h rfl rfl rfl v3 v3'

/-- The rows of two parallel strands. -/
theorem parallel_rows (r : Fin parallel.numRows) :
    parallel.rowRight k r = (parallelRight k (r : Fin 4)) ∧
      parallel.rowLeft k 2 r = (parallelLeft k (r : Fin 4)) := by
  have c : ∀ i : Fin 4, parallel.colour (Sum.inl i) = 1 := by decide
  have v0 := esymmUnion_thin (k := k) parallel (Sum.inr (1 : Fin 4)) rfl
  have v0' := esymmUnion_thin_empty (k := k) parallel (Sum.inl (0 : Fin 4)) (Sum.inr (0 : Fin 4))
    (c 0) rfl
  have v1' := esymmUnion_thin (k := k) parallel (Sum.inl (1 : Fin 4)) (c 1)
  have v2 := esymmUnion_thin_empty (k := k) parallel (Sum.inl (2 : Fin 4)) (Sum.inr (3 : Fin 4))
    (c 2) rfl
  have v3 := esymmUnion_thin (k := k) parallel (Sum.inl (3 : Fin 4)) (c 3)
  have v1 := esymmUnion_empty_thin (k := k) parallel (Sum.inr (0 : Fin 4)) (Sum.inr (2 : Fin 4))
    rfl rfl
  have v3' := esymmUnion_empty_thin (k := k) parallel (Sum.inr (3 : Fin 4)) (Sum.inr (2 : Fin 4))
    rfl rfl
  obtain ⟨i, hi⟩ := r
  have hi' : i < 4 := hi
  interval_cases i
  · show parallel.rowRight k _ = parallelRight k (0 : Fin 4) ∧
      parallel.rowLeft k 2 _ = parallelLeft k (0 : Fin 4)
    simp only [parallelRight, parallelLeft, Matrix.cons_val]
    have h : parallel.row ⟨0, by decide⟩ = ⟨⟨0, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact row_thin parallel h rfl rfl rfl v0 v0'
  · show parallel.rowRight k _ = parallelRight k (1 : Fin 4) ∧
      parallel.rowLeft k 2 _ = parallelLeft k (1 : Fin 4)
    simp only [parallelRight, parallelLeft, Matrix.cons_val]
    have h : parallel.row ⟨1, by decide⟩ = ⟨⟨1, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact row_thin parallel h rfl rfl rfl v1 v1'
  · show parallel.rowRight k _ = parallelRight k (2 : Fin 4) ∧
      parallel.rowLeft k 2 _ = parallelLeft k (2 : Fin 4)
    simp only [parallelRight, parallelLeft, Matrix.cons_val]
    have h : parallel.row ⟨2, by decide⟩ = ⟨⟨2, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact row_thin parallel h rfl rfl rfl v2 v0
  · show parallel.rowRight k _ = parallelRight k (3 : Fin 4) ∧
      parallel.rowLeft k 2 _ = parallelLeft k (3 : Fin 4)
    simp only [parallelRight, parallelLeft, Matrix.cons_val]
    have h : parallel.row ⟨3, by decide⟩ = ⟨⟨3, (by decide)⟩, ⟨0, (by decide)⟩⟩ := by
      decide +kernel
    exact row_thin parallel h rfl rfl rfl v3 v3'

section Computation

variable {R : Type*} [CommRing R] (A B C D p q : R)

/-- The element whose coefficient at `e_T` is read in a table from the four memberships. -/
noncomputable def ofTable (t : Bool → Bool → Bool → Bool → R) : Finset (Fin 4) →₀ R :=
  Finsupp.equivFunOnFinite.symm fun T =>
    t (decide (0 ∈ T)) (decide (1 ∈ T)) (decide (2 ∈ T)) (decide (3 ∈ T))

/-- The table of the image of `e_∅`. -/
def tableZero : Bool → Bool → Bool → Bool → R
  | false, false, false, false => 1
  | true, true, false, false => C - D + 2 * A + B
  | true, false, true, false => -(p + C + A)
  | true, false, false, true => C - D + 2 * A + B
  | false, true, true, false => -(C - D + 2 * A + B)
  | false, true, false, true => -(q + D + B)
  | false, false, true, true => C - D + 2 * A + B
  | true, true, true, true => -((p + C + A) * (q + D + B))
  | _, _, _, _ => 0

/-- The table of the image of the generator of the first row of the upper vertex. -/
def tableFirst : Bool → Bool → Bool → Bool → R
  | true, false, false, false => 1
  | false, true, false, false => 1
  | false, false, true, false => 1
  | false, false, false, true => 1
  | true, true, true, false => p + C + A
  | true, true, false, true => -(q + D + B)
  | true, false, true, true => -(p + C + A)
  | false, true, true, true => q + D + B
  | _, _, _, _ => 0

/-- The table of the image of the generator of the second row of the upper vertex. -/
def tableSecond : Bool → Bool → Bool → Bool → R
  | true, false, false, false => D
  | false, true, false, false => A
  | false, false, true, false => D
  | false, false, false, true => A
  | true, true, true, false => A * (p + C + A)
  | true, true, false, true => -(D * (q + D + B))
  | true, false, true, true => -(A * (p + C + A))
  | false, true, true, true => D * (q + D + B)
  | _, _, _, _ => 0

/-- The table of the image of the generator of both rows of the upper vertex. -/
def tableBoth : Bool → Bool → Bool → Bool → R
  | true, true, false, false => A - D
  | true, false, false, true => A - D
  | false, true, true, false => D - A
  | false, false, true, true => A - D
  | _, _, _, _ => 0

/-- The second entries of two parallel strands. -/
def strandsRight : Fin 4 → R :=
  ![p - A, q - B, C - p, D - q]

/-- The first entries of two parallel strands. -/
def strandsLeft : Fin 4 → R :=
  ![p ^ 2 + p * A + A ^ 2, q ^ 2 + q * B + B ^ 2, C ^ 2 + C * p + p ^ 2, D ^ 2 + D * q + q ^ 2]

/-- A coefficient of a Koszul differential: the terms that toggle one index. -/
theorem koszul_apply {m : ℕ} (a b : Fin m → R) (F : Finset (Fin m) →₀ R) (T : Finset (Fin m)) :
    (Finsupp.linearCombination R (fun S => ∑ r, Finsupp.single (S ∆ {r})
        ((-1) ^ (S.filter (· < r)).card * if r ∈ S then b r else a r)) F) T =
      ∑ r, (-1) ^ (T.filter (· < r)).card * (if r ∈ T then a r else b r) * F (T ∆ {r}) := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  swap
  · intro S
    exact zero_smul R _
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hfil : ((T ∆ {r}).filter (· < r)) = T.filter (· < r) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_symmDiff, Finset.mem_singleton]
    grind
  rw [Finset.sum_eq_single (T ∆ {r})]
  · rw [symmDiff_assoc, symmDiff_self, symmDiff_bot, Finsupp.single_eq_same, hfil]
    by_cases hr : r ∈ T <;> simp [hr, Finset.mem_symmDiff] <;> ring
  · intro S _ hS
    rw [Finsupp.single_eq_of_ne, mul_zero]
    rintro rfl
    exact hS (by rw [symmDiff_assoc, symmDiff_self, symmDiff_bot])
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The differential of two parallel strands. -/
noncomputable def strands : (Finset (Fin 4) →₀ R) →ₗ[R] (Finset (Fin 4) →₀ R) :=
  Finsupp.linearCombination R fun S => ∑ r, Finsupp.single (S ∆ {r})
    ((-1) ^ (S.filter (· < r)).card *
      if r ∈ S then strandsRight A B C D p q r else strandsLeft A B C D p q r)

/-- A coefficient of the differential of two parallel strands on a table. -/
theorem strands_ofTable (t : Bool → Bool → Bool → Bool → R) (T : Finset (Fin 4)) :
    strands A B C D p q (ofTable t) T =
      (fun x y z w : Bool =>
        (if x then p ^ 2 + p * A + A ^ 2 else p - A) * t (!x) y z w +
        (if x then -1 else 1) * (if y then q ^ 2 + q * B + B ^ 2 else q - B) * t x (!y) z w +
        (if x then -1 else 1) * (if y then -1 else 1) *
          (if z then C ^ 2 + C * p + p ^ 2 else C - p) * t x y (!z) w +
        (if x then -1 else 1) * (if y then -1 else 1) * (if z then -1 else 1) *
          (if w then D ^ 2 + D * q + q ^ 2 else D - q) * t x y z (!w))
      (decide (0 ∈ T)) (decide (1 ∈ T)) (decide (2 ∈ T)) (decide (3 ∈ T)) := by
  rw [strands, koszul_apply, Fin.sum_univ_four]
  simp only [ofTable, Finsupp.equivFunOnFinite_symm_apply_apply,
    Finset.mem_symmDiff, Finset.mem_singleton, strandsRight, strandsLeft, Matrix.cons_val]
  have hc : ∀ r : Fin 4, ((-1 : R) ^ (T.filter (· < r)).card) =
      ∏ l ∈ Finset.univ.filter (· < r), if l ∈ T then (-1 : R) else 1 := by
    intro r
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext x
    simp [and_comm]
  rw [hc 0, hc 1, hc 2, hc 3]
  rw [show (Finset.univ : Finset (Fin 4)).filter (· < 0) = ∅ by decide,
    show (Finset.univ : Finset (Fin 4)).filter (· < 1) = {0} by decide,
    show (Finset.univ : Finset (Fin 4)).filter (· < 2) = {0, 1} by decide,
    show (Finset.univ : Finset (Fin 4)).filter (· < 3) = {0, 1, 2} by decide]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> ring

/-- The image of `e_∅`. -/
noncomputable def imageZero : Finset (Fin 4) →₀ R :=
  ofTable (tableZero A B C D p q)

/-- The image of the generator of the first row of the upper vertex. -/
noncomputable def imageFirst : Finset (Fin 4) →₀ R :=
  ofTable (tableFirst A B C D p q)

/-- The image of the generator of the second row of the upper vertex. -/
noncomputable def imageSecond : Finset (Fin 4) →₀ R :=
  ofTable (tableSecond A B C D p q)

/-- The image of the generator of both rows of the upper vertex. -/
noncomputable def imageBoth : Finset (Fin 4) →₀ R :=
  ofTable (tableBoth A D)

/-- The four images commute with the differentials. -/
theorem strands_image :
    strands A B C D p q (imageZero A B C D p q) =
        ((C + D) ^ 2 + (C + D) * (A + B) + (A + B) ^ 2 - 3 * (C * D)) •
            imageFirst A B C D p q +
          (-3 * (A + B)) • imageSecond A B C D p q ∧
      strands A B C D p q (imageFirst A B C D p q) =
        (C + D - (A + B)) • imageZero A B C D p q +
          (-(-3 * (A + B))) • imageBoth A D ∧
      strands A B C D p q (imageSecond A B C D p q) =
        (C * D - A * B) • imageZero A B C D p q +
          ((C + D) ^ 2 + (C + D) * (A + B) + (A + B) ^ 2 - 3 * (C * D)) • imageBoth A D ∧
      strands A B C D p q (imageBoth A D) =
        (C + D - (A + B)) • imageSecond A B C D p q +
          (-(C * D - A * B)) • imageFirst A B C D p q := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · refine Finsupp.ext fun T => ?_
    simp only [imageZero, imageFirst, imageSecond, imageBoth, strands_ofTable, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul]
    simp only [ofTable, Finsupp.coe_equivFunOnFinite_symm]
    generalize decide ((0 : Fin 4) ∈ T) = x
    generalize decide ((1 : Fin 4) ∈ T) = y
    generalize decide ((2 : Fin 4) ∈ T) = z
    generalize decide ((3 : Fin 4) ∈ T) = w
    cases x <;> cases y <;> cases z <;> cases w <;>
      simp [tableZero, tableFirst, tableSecond, tableBoth] <;> ring

end Computation

section Map

/-- The images of the variables of the wide edge: the corners stay, the rungs go to the strand
that they join, the middle to the alphabet of the two strands at the bottom. -/
noncomputable def substituteTable : Fin 4 ⊕ Fin 4 → ℕ → MvPolynomial parallel.Var k
  | Sum.inl i, _ => parallelCorner k i
  | Sum.inr 0, _ => parallelCorner k 1
  | Sum.inr 1, 0 => parallelCorner k 0 + parallelCorner k 1
  | Sum.inr 1, _ => parallelCorner k 0 * parallelCorner k 1
  | Sum.inr 2, _ => 0
  | Sum.inr 3, _ => parallelCorner k 3

/-- The map of the rings under the differential of the crossing. -/
noncomputable def substitute : MvPolynomial wide.Var k →ₐ[k] MvPolynomial parallel.Var k :=
  aeval fun v => substituteTable k v.1 (v.2 : ℕ)

/-- The map of rings on the variables. -/
theorem substitute_values :
    (∀ i, substitute k (wideCorner k i) = parallelCorner k i) ∧
      substitute k (wideX k (Sum.inr 0) (by decide)) = parallelCorner k 1 ∧
      substitute k (wideX k (Sum.inr 1) (by decide)) = parallelCorner k 0 + parallelCorner k 1 ∧
      substitute k (wideSecond k) = parallelCorner k 0 * parallelCorner k 1 ∧
      substitute k (wideX k (Sum.inr 3) (by decide)) = parallelCorner k 3 := by
  refine ⟨fun i => ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [substitute, wideCorner, wideX, wideSecond, aeval_X] <;> rfl

/-- The images of the generators: only those of the rows of the upper vertex are sent to
something non-zero. -/
noncomputable def imageAt (S : Finset (Fin 6)) :
    Finset (Fin 4) →₀ MvPolynomial parallel.Var k :=
  let A := parallelCorner k 0
  let B := parallelCorner k 1
  let C := parallelCorner k 2
  let D := parallelCorner k 3
  let p := parallelX k (Sum.inr 1) (by decide)
  let q := parallelX k (Sum.inr 2) (by decide)
  if S = ∅ then imageZero A B C D p q
  else if S = {3} then imageFirst A B C D p q
  else if S = {4} then imageSecond A B C D p q
  else if S = {3, 4} then imageBoth A D
  else 0

/-- The differential of the crossing. -/
noncomputable def map : wide.Space k →ₗ[k] parallel.Space k :=
  Finsupp.lsum k fun S => (LinearMap.toSpanSingleton (MvPolynomial parallel.Var k)
    (parallel.Space k) (imageAt k S : parallel.Space k)).restrictScalars k ∘ₗ
      (substitute k).toLinearMap

/-- The map on a term. -/
theorem map_single (S : Finset (Fin wide.numRows)) (p : MvPolynomial wide.Var k) :
    map k (Finsupp.single S p) = substitute k p • (imageAt k S : parallel.Space k) := by
  rw [map, Finsupp.lsum_single]
  rfl

/-- The differential of two parallel strands in the notation of the computation. -/
theorem differential_parallel (x : parallel.Space k) :
    parallel.differential k 2 x =
      strands (parallelCorner k 0) (parallelCorner k 1) (parallelCorner k 2) (parallelCorner k 3)
        (parallelX k (Sum.inr 1) (by decide)) (parallelX k (Sum.inr 2) (by decide)) x := by
  refine LinearMap.congr_fun (congrArg (Finsupp.linearCombination _) (funext fun S =>
    Finset.sum_congr rfl fun r _ => ?_)) x
  rw [(parallel_rows k r).1, (parallel_rows k r).2]
  rfl

/-- Only the subsets of the rows of the upper vertex have an image. -/
theorem imageAt_eq_zero {T : Finset (Fin 6)} (h : ¬ T ⊆ {3, 4}) : imageAt k T = 0 := by
  have key : ∀ T : Finset (Fin 6), ¬ T ⊆ {3, 4} →
      T ≠ ∅ ∧ T ≠ {3} ∧ T ≠ {4} ∧ T ≠ {3, 4} := by decide +kernel
  obtain ⟨h₀, h₁, h₂, h₃⟩ := key T h
  simp [imageAt, h₀, h₁, h₂, h₃]

/-- The images commute with the differentials on a generator. -/
theorem substitute_commutes (S : Finset (Fin 6)) :
    ∑ r, ((-1) ^ (S.filter (· < r)).card *
        substitute k (if r ∈ S then wideRight k r else wideLeft k r)) • imageAt k (S ∆ {r}) =
      strands (parallelCorner k 0) (parallelCorner k 1) (parallelCorner k 2) (parallelCorner k 3)
        (parallelX k (Sum.inr 1) (by decide)) (parallelX k (Sum.inr 2) (by decide))
        (imageAt k S) := by
  obtain ⟨vC, vx, vl, vm, vz⟩ := substitute_values k
  by_cases hS : S ⊆ {3, 4}
  · have hcases : ∀ T : Finset (Fin 6), T ⊆ {3, 4} → T = ∅ ∨ T = {3} ∨ T = {4} ∨ T = {3, 4} := by
      decide +kernel
    obtain ⟨e₀, e₁, e₂, e₃⟩ := strands_image (parallelCorner k 0) (parallelCorner k 1)
      (parallelCorner k 2) (parallelCorner k 3) (parallelX k (Sum.inr 1) (by decide))
      (parallelX k (Sum.inr 2) (by decide))
    rcases hcases S hS with rfl | rfl | rfl | rfl <;>
    · rw [Fin.sum_univ_six]
      simp +decide [imageAt, wideRight, wideLeft, vC, vx, vl, vm, vz, map_ofNat, e₀, e₁, e₂, e₃,
        Finset.filter_insert, Finset.filter_singleton] <;>
        abel
  · rw [imageAt_eq_zero k hS]
    refine Eq.trans ?_ (LinearMap.map_zero _).symm
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : S ∆ {r} ⊆ {3, 4}
    · have key : ∀ (T : Finset (Fin 6)) (r : Fin 6), T ∆ {r} ⊆ {3, 4} → ¬ T ⊆ {3, 4} →
          r ∈ T ∧ (r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 5) := by decide +kernel
      obtain ⟨hmem, hr'⟩ := key S r hr hS
      rw [if_pos hmem]
      rcases hr' with h | h | h | h <;> subst h <;> simp [wideRight, vC, vx, vl, vm, vz]
    · rw [imageAt_eq_zero k hr, smul_zero]

/-- The map commutes with the differentials. -/
theorem map_differential (x : wide.Space k) :
    map k (wide.differential k 2 x) = parallel.differential k 2 (map k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single S p =>
    rw [MarkedWeb.differential, Finsupp.linearCombination_single, Finset.smul_sum, map_single,
      map_sum]
    refine Eq.trans ?_ (LinearMap.map_smul _ _ _).symm
    refine Eq.trans ?_ (congrArg (substitute k p • ·)
      ((substitute_commutes k S).trans (differential_parallel k (imageAt k S)).symm))
    have pull : ∀ (c : MvPolynomial parallel.Var k) (g : Fin 6 → parallel.Space k),
        c • ∑ r, g r = ∑ r, c • g r := fun c g => Finset.smul_sum
    refine Eq.trans ?_ (pull _ _).symm
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, map_single, map_mul, map_mul, map_pow, map_neg, map_one,
      (wide_rows k r).1, (wide_rows k r).2, mul_smul]
    rfl

end Map

section Degrees

/-- The map of rings fixes the boundary. -/
theorem substitute_boundaryInclusion (u : MvPolynomial wide.BoundaryVar k) :
    substitute k (wide.boundaryInclusion k u) = parallel.boundaryInclusion k u := by
  refine AlgHom.congr_fun (show (substitute k).comp (wide.boundaryInclusion k) =
    parallel.boundaryInclusion k from MvPolynomial.algHom_ext fun v => ?_) u
  obtain ⟨b, i⟩ := v
  have hi : (i : ℕ) = 0 := by
    have := i.isLt
    have h1 : ∀ b, cornerColour 1 1 b = 1 := by decide
    have h2 := h1 b
    omega
  simp only [substitute, MarkedWeb.boundaryInclusion, AlgHom.comp_apply, rename_X, aeval_X]
  show substituteTable k (Sum.inl b) _ = X (R := k) (⟨Sum.inl b, i⟩ : parallel.Var)
  rw [show i = ⟨0, by omega⟩ from Fin.ext hi]
  rfl

/-- The map is linear over the ring of the boundary. -/
theorem map_isBoundaryLinear : MarkedWeb.IsBoundaryLinear (map k) := by
  intro u x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single S p =>
    rw [Finsupp.smul_single, smul_eq_mul, map_single, map_single, map_mul,
      substitute_boundaryInclusion, mul_smul]
    rfl

/-- The degree of a variable is preserved by the map of rings. -/
theorem substituteTable_homogeneous (v : wide.Var) :
    IsWeightedHomogeneous MarkedWeb.varDegree (substituteTable k v.1 (v.2 : ℕ))
      (MarkedWeb.varDegree v) := by
  have hX : ∀ i : Fin 4, IsWeightedHomogeneous (M := ℤ) MarkedWeb.varDegree
      (parallelCorner k i) 2 := fun i => by
    have hi : 0 < parallel.colour (Sum.inl i) := by fin_cases i <;> decide
    exact isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨Sum.inl i, ⟨0, hi⟩⟩ : parallel.Var)
  obtain ⟨s, i, hi⟩ := v
  rcases s with s | s
  · have : i = 0 := by
      have h1 : ∀ b, cornerColour 1 1 b = 1 := by decide
      have h2 : i < cornerColour 1 1 s := hi
      rw [h1] at h2
      omega
    subst this
    simpa [substituteTable, MarkedWeb.varDegree] using hX s
  · obtain ⟨s, hs⟩ := s
    change i < (![1, 2, 0, 1] : Fin 4 → ℕ) ⟨s, hs⟩ at hi
    interval_cases s <;> simp at hi
    · subst hi; simpa [substituteTable, MarkedWeb.varDegree] using hX 1
    · interval_cases i
      · exact (hX 0).add (hX 1)
      · exact (hX 0).mul (hX 1)
    · subst hi; simpa [substituteTable, MarkedWeb.varDegree] using hX 3

/-- The map of rings is homogeneous. -/
theorem substitute_homogeneous {p : MvPolynomial wide.Var k} {n : ℤ}
    (hp : IsWeightedHomogeneous MarkedWeb.varDegree p n) :
    IsWeightedHomogeneous MarkedWeb.varDegree (substitute k p) n := by
  rw [p.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun u hu => ?_
  rw [substitute, aeval_monomial]
  have hw := hp (mem_support_iff.mp hu)
  rw [← hw, ← zero_add ((Finsupp.weight MarkedWeb.varDegree) u)]
  refine (isWeightedHomogeneous_C _ _).mul ?_
  rw [Finsupp.weight_apply]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (substituteTable_homogeneous k v).pow _

/-- The degree of the image of a generator. -/
def imageDegree (S : Finset (Fin 6)) : ℤ :=
  if S = {3} then -1 else if S = {4} then 1 else 0

/-- The parity and degrees of an element given by a table. -/
theorem ofTable_homogeneous {t : Bool → Bool → Bool → Bool → MvPolynomial parallel.Var k} {e : ℕ}
    {c : ℤ}
    (ht : ∀ x y z w,
      ((((cond x 1 0 + cond y 1 0 + cond z 1 0 + cond w 1 0 : ℕ)) : ZMod 2) ≠ (e : ZMod 2) →
        t x y z w = 0) ∧
      t x y z w ∈ weightedHomogeneousSubmodule k MarkedWeb.varDegree
        (((cond x 1 0 + cond y 1 0 + cond z 1 0 + cond w 1 0 : ℕ) : ℤ) + c))
    (T : Finset (Fin 4)) :
    ((T.card : ZMod 2) ≠ (e : ZMod 2) → ofTable t T = 0) ∧
      IsWeightedHomogeneous MarkedWeb.varDegree (ofTable t T) ((T.card : ℤ) + c) := by
  have card4 : ∀ T : Finset (Fin 4), T.card = (if 0 ∈ T then 1 else 0) + (if 1 ∈ T then 1 else 0) +
      (if 2 ∈ T then 1 else 0) + (if 3 ∈ T then 1 else 0) := by decide +kernel
  have := ht (decide (0 ∈ T)) (decide (1 ∈ T)) (decide (2 ∈ T)) (decide (3 ∈ T))
  simp only [Bool.cond_decide] at this
  rw [← card4 T] at this
  exact this

/-- A variable of two parallel strands has degree `2`. -/
theorem parallelX_mem (s : Fin 4 ⊕ Fin 4) (h : 0 < parallel.colour s) :
    parallelX k s h ∈ weightedHomogeneousSubmodule k (MarkedWeb.varDegree (S := Fin 4 ⊕ Fin 4)
      (c := parallel.colour)) 2 :=
  isWeightedHomogeneous_X k MarkedWeb.varDegree (⟨s, ⟨0, h⟩⟩ : parallel.Var)

/-- The parities and degrees of the coefficients of the images. -/
theorem imageAt_homogeneous (S : Finset (Fin 6)) (T : Finset (Fin 4)) :
    ((T.card : ZMod 2) ≠ (S.card : ZMod 2) → imageAt k S T = 0) ∧
      IsWeightedHomogeneous MarkedWeb.varDegree (imageAt k S T)
        ((T.card : ℤ) + imageDegree S) := by
  let M : ℤ → Submodule k (MvPolynomial parallel.Var k) :=
    weightedHomogeneousSubmodule k MarkedWeb.varDegree
  by_cases hS : S ⊆ {3, 4}
  swap
  · rw [imageAt_eq_zero k hS]
    exact ⟨fun _ => rfl, isWeightedHomogeneous_zero k MarkedWeb.varDegree _⟩
  have hcases : ∀ T : Finset (Fin 6), T ⊆ {3, 4} → T = ∅ ∨ T = {3} ∨ T = {4} ∨ T = {3, 4} := by
    decide +kernel
  have hc : ∀ i, parallelCorner k i ∈ M 2 := fun i => parallelX_mem k _ _
  have hp : parallelX k (Sum.inr 1) (show 0 < parallel.colour (Sum.inr (1 : Fin 4)) by decide)
    ∈ M 2 := parallelX_mem k _ _
  have hq : parallelX k (Sum.inr 2) (show 0 < parallel.colour (Sum.inr (2 : Fin 4)) by decide)
    ∈ M 2 := parallelX_mem k _ _
  have one : (1 : MvPolynomial parallel.Var k) ∈ M 0 :=
    isWeightedHomogeneous_one k MarkedWeb.varDegree
  have hν := (M 2).add_mem ((M 2).add_mem ((M 2).sub_mem (hc 2) (hc 3))
    (show 2 * parallelCorner k 0 ∈ M 2 by rw [two_mul]; exact (M 2).add_mem (hc 0) (hc 0))) (hc 1)
  have hlam := (M 2).add_mem ((M 2).add_mem hp (hc 2)) (hc 0)
  have hμ := (M 2).add_mem ((M 2).add_mem hq (hc 3)) (hc 1)
  have hlm := IsWeightedHomogeneous.mul hlam hμ
  have hAl := IsWeightedHomogeneous.mul (hc 0) hlam
  have hDm := IsWeightedHomogeneous.mul (hc 3) hμ
  have hAD := (M 2).sub_mem (hc 0) (hc 3)
  have hDA := (M 2).sub_mem (hc 3) (hc 0)
  rcases hcases S hS with rfl | rfl | rfl | rfl <;> simp +decide only [imageAt, imageDegree,
    if_true, if_false]
  · exact ofTable_homogeneous k (fun x y z w => match x, y, z, w with
      | false, false, false, false => ⟨fun h => absurd rfl h, one⟩
      | false, false, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | false, false, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, false, true, true => ⟨fun h => absurd rfl h, hν⟩
      | false, true, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, false, true => ⟨fun h => absurd rfl h, (M 2).neg_mem hμ⟩
      | false, true, true, false => ⟨fun h => absurd rfl h, (M 2).neg_mem hν⟩
      | false, true, true, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, false, true => ⟨fun h => absurd rfl h, hν⟩
      | true, false, true, false => ⟨fun h => absurd rfl h, (M 2).neg_mem hlam⟩
      | true, false, true, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, false, false => ⟨fun h => absurd rfl h, hν⟩
      | true, true, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, true, true => ⟨fun h => absurd rfl h, (M 4).neg_mem hlm⟩) T
  · exact ofTable_homogeneous k (fun x y z w => match x, y, z, w with
      | false, false, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, false, false, true => ⟨fun h => absurd rfl h, one⟩
      | false, false, true, false => ⟨fun h => absurd rfl h, one⟩
      | false, false, true, true => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, false, false => ⟨fun h => absurd rfl h, one⟩
      | false, true, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, true, true => ⟨fun h => absurd rfl h, hμ⟩
      | true, false, false, false => ⟨fun h => absurd rfl h, one⟩
      | true, false, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, true, true => ⟨fun h => absurd rfl h, (M 2).neg_mem hlam⟩
      | true, true, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, false, true => ⟨fun h => absurd rfl h, (M 2).neg_mem hμ⟩
      | true, true, true, false => ⟨fun h => absurd rfl h, hlam⟩
      | true, true, true, true => ⟨fun _ => rfl, zero_mem _⟩) T
  · exact ofTable_homogeneous k (fun x y z w => match x, y, z, w with
      | false, false, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, false, false, true => ⟨fun h => absurd rfl h, hc 0⟩
      | false, false, true, false => ⟨fun h => absurd rfl h, hc 3⟩
      | false, false, true, true => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, false, false => ⟨fun h => absurd rfl h, hc 0⟩
      | false, true, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, true, true => ⟨fun h => absurd rfl h, hDm⟩
      | true, false, false, false => ⟨fun h => absurd rfl h, hc 3⟩
      | true, false, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, true, true => ⟨fun h => absurd rfl h, (M 4).neg_mem hAl⟩
      | true, true, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, false, true => ⟨fun h => absurd rfl h, (M 4).neg_mem hDm⟩
      | true, true, true, false => ⟨fun h => absurd rfl h, hAl⟩
      | true, true, true, true => ⟨fun _ => rfl, zero_mem _⟩) T
  · exact ofTable_homogeneous k (fun x y z w => match x, y, z, w with
      | false, false, false, false => ⟨fun h => absurd rfl h, zero_mem _⟩
      | false, false, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | false, false, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, false, true, true => ⟨fun h => absurd rfl h, hAD⟩
      | false, true, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | false, true, false, true => ⟨fun h => absurd rfl h, zero_mem _⟩
      | false, true, true, false => ⟨fun h => absurd rfl h, hDA⟩
      | false, true, true, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, false, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, false, false, true => ⟨fun h => absurd rfl h, hAD⟩
      | true, false, true, false => ⟨fun h => absurd rfl h, zero_mem _⟩
      | true, false, true, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, false, false => ⟨fun h => absurd rfl h, hAD⟩
      | true, true, false, true => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, true, false => ⟨fun _ => rfl, zero_mem _⟩
      | true, true, true, true => ⟨fun h => absurd rfl h, zero_mem _⟩) T

/-- The coefficients of the image of a homogeneous term. -/
theorem term_homogeneous (S : Finset (Fin 6)) (T : Finset (Fin 4)) (j : ℤ)
    (p : MvPolynomial wide.Var k)
    (hp : IsWeightedHomogeneous MarkedWeb.varDegree p (j - wide.genDegree 2 S)) :
    IsWeightedHomogeneous MarkedWeb.varDegree (substitute k p * imageAt k S T)
      (j + 1 - parallel.genDegree 2 T) := by
  by_cases hsub : S ⊆ {3, 4}
  · have hcases : ∀ T : Finset (Fin 6), T ⊆ {3, 4} →
        T = ∅ ∨ T = {3} ∨ T = {4} ∨ T = {3, 4} := by decide +kernel
    have h1 : wide.genDegree 2 S = imageDegree S - 1 := by
      rcases hcases S hsub with rfl | rfl | rfl | rfl <;> rfl
    have hrow : ∀ r : Fin 4, parallel.rowDegree 2 r = -1 := fun r => by
      obtain ⟨r, hr⟩ := r
      interval_cases r <;> rfl
    have h0 : parallel.genDegree 2 T = -(T.card : ℤ) := by
      show parallel.shift + ∑ r ∈ T, parallel.rowDegree 2 r = _
      rw [show parallel.shift = 0 from rfl, Finset.sum_congr rfl fun r _ => hrow r]
      simp
    have hd : (j + 1 : ℤ) - parallel.genDegree 2 T =
        j - wide.genDegree 2 S + ((T.card : ℤ) + imageDegree S) := by
      rw [h1, h0]
      ring
    rw [hd]
    exact (substitute_homogeneous k hp).mul (imageAt_homogeneous k S T).2
  · rw [imageAt_eq_zero k hsub]
    simpa using isWeightedHomogeneous_zero k MarkedWeb.varDegree _

/-- The map has parity `0` and degree `1`. -/
theorem map_isHomogeneous : MarkedWeb.IsHomogeneous 2 (map k) 0 1 := by
  intro ε j x hx
  rw [add_zero, ← Finsupp.univ_sum_single x, map_sum]
  refine Submodule.sum_mem _ fun S _ => ?_
  rw [map_single]
  intro T
  refine ⟨fun hT => ?_, term_homogeneous k S T j (x S) (hx S).2⟩
  by_cases hS : (S.card : ZMod 2) = ε
  · show substitute k (x S) * imageAt k S T = 0
    exact mul_eq_zero_of_right _ ((imageAt_homogeneous k S T).1 (hS.symm ▸ hT))
  · show substitute k (x S) * imageAt k S T = 0
    rw [(hx S).1 hS, map_zero]
    exact zero_mul _

end Degrees

section Cycle

/-- The table of a cycle of the wide edge over the origin of the ring of the boundary. -/
def cycleTable {R : Type*} [CommRing R] (x z l : R) :
    Bool → Bool → Bool → Bool → Bool → Bool → R
  | false, false, false, false, false, false => (1 : R)
  | true, false, true, false, false, false => (1 : R) * z + (1 : R) * x
  | true, false, false, true, false, false => (-1 : R) * l + (-1 : R) * z + (-1 : R) * x
  | true, false, false, false, true, false => (3 : R)
  | true, false, false, false, false, true => (-1 : R) * z
  | false, true, true, false, false, false => (-3 : R)
  | false, false, true, true, false, false => (-1 : R) * z + (-1 : R) * x
  | false, false, true, false, true, false => (3 : R)
  | false, false, true, false, false, true => (-1 : R) * z
  | false, false, false, true, false, true => (-1 : R) * z
  | true, true, true, true, false, false => (3 : R) * l + (3 : R) * z + (3 : R) * x
  | true, true, true, false, true, false => (-9 : R)
  | true, true, true, false, false, true => (3 : R) * z
  | true, false, true, true, true, false => (3 : R) * l
  | true, false, true, true, false, true => (-1 : R) * z * l + (-1 : R) * z ^ 2 + (-1 : R) * x * z
  | true, false, false, true, true, true => (3 : R) * z
  | false, true, true, true, false, true => (3 : R) * z
  | false, false, true, true, true, true => (3 : R) * z
  | true, true, true, true, true, true => (-9 : R) * z
  | _, _, _, _, _, _ => 0

/-- The table gives a cycle of the Koszul differential of the wide edge at the origin of the
boundary. -/
theorem koszul_cycleTable {R : Type*} [CommRing R] (x z l e : R) (u v w o p q : Bool) :
    (if u then l ^ 2 + l * x + x ^ 2 - 3 * e else l - x) * cycleTable x z l (!u) v w o p q +
    (if u then -1 else 1) * (if v then -3 * x else e) * cycleTable x z l u (!v) w o p q +
    (if u then -1 else 1) * (if v then -1 else 1) * (if w then x ^ 2 else x) *
      cycleTable x z l u v (!w) o p q +
    (if u then -1 else 1) * (if v then -1 else 1) * (if w then -1 else 1) *
      (if o then z ^ 2 + z * l + l ^ 2 else z - l) * cycleTable x z l u v w (!o) p q +
    (if u then -1 else 1) * (if v then -1 else 1) * (if w then -1 else 1) *
      (if o then -1 else 1) * (if p then -3 * l else -e) * cycleTable x z l u v w o (!p) q +
    (if u then -1 else 1) * (if v then -1 else 1) * (if w then -1 else 1) *
      (if o then -1 else 1) * (if p then -1 else 1) * (if q then z ^ 2 else -z) *
      cycleTable x z l u v w o p (!q) = 0 := by
  cases u <;> cases v <;> cases w <;> cases o <;> cases p <;> cases q <;>
    simp [cycleTable] <;> ring

/-- The origin of the ring of the boundary: the corners go to `0`, the inner variables stay. -/
noncomputable def atOrigin : MvPolynomial wide.Var k →ₐ[k] MvPolynomial wide.Var k :=
  aeval fun v => Sum.elim (fun _ => 0) (fun _ => X v) v.1

/-- The ideal of the corners. -/
noncomputable def cornerIdeal : Ideal (MvPolynomial wide.Var k) :=
  Ideal.span (Set.range fun v : wide.BoundaryVar => wide.boundaryInclusion k (X v))

/-- A polynomial that vanishes at the origin of the boundary lies in the ideal of the corners. -/
theorem mem_cornerIdeal {p : MvPolynomial wide.Var k} (hp : atOrigin k p = 0) :
    p ∈ cornerIdeal k := by
  suffices h : ∀ p, p - atOrigin k p ∈ cornerIdeal k by simpa [hp] using h p
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => simp [atOrigin]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact add_mem hp hq
  | mul_X p v hp =>
    obtain ⟨s | s, i⟩ := v
    · have hX : (X (⟨Sum.inl s, i⟩ : wide.Var) : MvPolynomial wide.Var k) ∈ cornerIdeal k :=
        Ideal.subset_span ⟨⟨s, i⟩, by simp [MarkedWeb.boundaryInclusion]⟩
      simpa [atOrigin] using Ideal.mul_mem_left _ p hX
    · have : atOrigin k (p * X (⟨Sum.inr s, i⟩ : wide.Var)) =
          atOrigin k p * X (⟨Sum.inr s, i⟩ : wide.Var) := by simp [atOrigin]
      rw [this, ← sub_mul]
      exact Ideal.mul_mem_right _ _ hp

/-- A map over the ring of the boundary takes elements in the ideal of the corners to elements
without constant coefficients. -/
theorem constantCoeff_of_mem_cornerIdeal {g : wide.Space k →ₗ[k] parallel.Space k}
    (hg : MarkedWeb.IsBoundaryLinear g) {y : wide.Space k} (hy : ∀ S, y S ∈ cornerIdeal k)
    (T : Finset (Fin parallel.numRows)) : constantCoeff (g y T) = 0 := by
  rw [← Finsupp.univ_sum_single y, map_sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  suffices h : ∀ p ∈ cornerIdeal k, ∀ q : MvPolynomial wide.Var k,
      constantCoeff (g (Finsupp.single S (q * p)) T) = 0 by simpa using h _ (hy S) 1
  intro p hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨v, rfl⟩ := hp
    intro q
    rw [show (Finsupp.single S (q * wide.boundaryInclusion k (X v)) : wide.Space k) =
        wide.boundaryInclusion k (X v) • Finsupp.single S q by
      rw [Finsupp.smul_single, smul_eq_mul, mul_comm], hg, Finsupp.smul_apply, smul_eq_mul,
      map_mul]
    exact mul_eq_zero_of_left (by simp [MarkedWeb.boundaryInclusion]) _
  | zero => simp
  | add p r _ _ hp hr => intro q; simp [mul_add, hp q, hr q]
  | smul c p _ hp => intro q; simpa [mul_assoc] using hp (q * c)

/-- The cycle of the wide edge. -/
noncomputable def cycle : Finset (Fin 6) →₀ MvPolynomial wide.Var k :=
  Finsupp.equivFunOnFinite.symm fun S =>
    cycleTable (wideX k (Sum.inr 0) (by decide)) (wideX k (Sum.inr 3) (by decide))
      (wideX k (Sum.inr 1) (by decide)) (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S))
      (decide (3 ∈ S)) (decide (4 ∈ S)) (decide (5 ∈ S))

/-- The differential of the cycle lies in the ideal of the corners. -/
theorem differential_cycle_mem (T : Finset (Fin 6)) :
    wide.differential k 2 (cycle k) T ∈ cornerIdeal k := by
  refine mem_cornerIdeal k ?_
  have hd : wide.differential k 2 (cycle k) T =
      ∑ r : Fin 6, (-1) ^ (T.filter (· < r)).card *
        (if r ∈ T then wideLeft k r else wideRight k r) * cycle k (T ∆ {r}) := by
    refine (koszul_apply (wide.rowLeft k 2) (wide.rowRight k) (cycle k) T).trans ?_
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(wide_rows k r).1, (wide_rows k r).2]
    rfl
  have hx : ∀ (s : Fin 4) (h : 0 < wide.colour (Sum.inr s : Fin 4 ⊕ Fin 4)),
      atOrigin k (wideX k (Sum.inr s : Fin 4 ⊕ Fin 4) h) =
        wideX k (Sum.inr s : Fin 4 ⊕ Fin 4) h := fun s h => by
    simp only [atOrigin, wideX, aeval_X]
    rfl
  have he : atOrigin k (wideSecond k) = wideSecond k := by
    simp only [atOrigin, wideSecond, aeval_X]
    rfl
  have hcor : ∀ i, atOrigin k (wideCorner k i) = 0 := fun i => by
    simp only [atOrigin, wideCorner, wideX, aeval_X]
    rfl
  have hz : ∀ S, atOrigin k (cycle k S) = cycle k S := fun S => by
    simp only [cycle, Finsupp.equivFunOnFinite_symm_apply_apply]
    generalize decide ((0 : Fin 6) ∈ S) = u
    generalize decide ((1 : Fin 6) ∈ S) = v
    generalize decide ((2 : Fin 6) ∈ S) = w
    generalize decide ((3 : Fin 6) ∈ S) = o
    generalize decide ((4 : Fin 6) ∈ S) = p
    generalize decide ((5 : Fin 6) ∈ S) = q
    cases u <;> cases v <;> cases w <;> cases o <;> cases p <;> cases q <;>
      simp [cycleTable, hx, map_ofNat]
  rw [hd, map_sum]
  simp only [map_mul, map_pow, map_neg, map_one, hz, apply_ite (atOrigin k)]
  rw [Fin.sum_univ_six]
  have hc : ∀ r : Fin 6, ((-1 : MvPolynomial wide.Var k) ^ (T.filter (· < r)).card) =
      ∏ l ∈ Finset.univ.filter (· < r), if l ∈ T then -1 else 1 := by
    intro r
    rw [← Finset.prod_filter, Finset.prod_const]
    congr 2
    ext x
    simp [and_comm]
  rw [hc 0, hc 1, hc 2, hc 3, hc 4, hc 5,
    show (Finset.univ : Finset (Fin 6)).filter (· < 0) = ∅ by decide,
    show (Finset.univ : Finset (Fin 6)).filter (· < 1) = {0} by decide,
    show (Finset.univ : Finset (Fin 6)).filter (· < 2) = {0, 1} by decide,
    show (Finset.univ : Finset (Fin 6)).filter (· < 3) = {0, 1, 2} by decide,
    show (Finset.univ : Finset (Fin 6)).filter (· < 4) = {0, 1, 2, 3} by decide,
    show (Finset.univ : Finset (Fin 6)).filter (· < 5) = {0, 1, 2, 3, 4} by decide]
  simp only [cycle, Finsupp.equivFunOnFinite_symm_apply_apply, wideLeft, wideRight,
    Matrix.cons_val, map_mul, map_add, map_sub, map_pow, map_neg, map_ofNat, hx, he, hcor]
  simp only [Finset.mem_symmDiff, Finset.mem_singleton]
  refine Eq.trans ?_ (koszul_cycleTable (wideX k (Sum.inr 0) (by decide))
    (wideX k (Sum.inr 3) (by decide)) (wideX k (Sum.inr 1) (by decide)) (wideSecond k)
    (decide (0 ∈ T)) (decide (1 ∈ T)) (decide (2 ∈ T)) (decide (3 ∈ T)) (decide (4 ∈ T))
    (decide (5 ∈ T)))
  have p2 : ∀ f : Fin 6 → MvPolynomial wide.Var k, ∏ x ∈ ({0, 1} : Finset (Fin 6)), f x =
      f 0 * f 1 := fun f => by simp
  have p3 : ∀ f : Fin 6 → MvPolynomial wide.Var k, ∏ x ∈ ({0, 1, 2} : Finset (Fin 6)), f x =
      f 0 * f 1 * f 2 := fun f => by simp +decide [Finset.prod_insert, mul_assoc]
  have p4 : ∀ f : Fin 6 → MvPolynomial wide.Var k, ∏ x ∈ ({0, 1, 2, 3} : Finset (Fin 6)), f x =
      f 0 * f 1 * f 2 * f 3 := fun f => by simp +decide [Finset.prod_insert, mul_assoc]
  have p5 : ∀ f : Fin 6 → MvPolynomial wide.Var k, ∏ x ∈ ({0, 1, 2, 3, 4} : Finset (Fin 6)), f x =
      f 0 * f 1 * f 2 * f 3 * f 4 := fun f => by simp +decide [Finset.prod_insert, mul_assoc]
  simp +decide only [p2, p3, p4, p5, Finset.prod_singleton, Finset.prod_empty,
    decide_eq_true_eq, true_and, false_and, and_false, and_true, or_false, false_or,
    decide_not]
  ring_nf


/-- The differential of two parallel strands has no constant coefficients. -/
theorem constantCoeff_differential_parallel (y : parallel.Space k)
    (T : Finset (Fin parallel.numRows)) :
    constantCoeff (parallel.differential k 2 y T) = 0 := by
  rw [MarkedWeb.differential, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply,
    map_sum]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul, map_mul, map_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => ?_)
  obtain ⟨hr, hl⟩ := parallel_rows k r
  rw [hr, hl, Finsupp.single_apply]
  have key : ∀ r : Fin 4, constantCoeff (parallelRight k r) = 0 ∧
      constantCoeff (parallelLeft k r) = 0 := by
    intro r
    fin_cases r <;> simp [parallelRight, parallelLeft, parallelCorner, parallelX]
  obtain ⟨k₁, k₂⟩ := key r
  split_ifs <;> simp [k₁, k₂]

/-- The map sends the cycle to an element with the constant coefficient `1` at `e_∅`. -/
theorem constantCoeff_map_cycle {z : wide.Space k} (hz : ∀ S : Finset (Fin 6), z S = cycle k S) :
    constantCoeff (map k z (∅ : Finset (Fin parallel.numRows))) = 1 := by
  have h0 : ∀ S : Finset (Fin 6), S ≠ ∅ → imageAt k S (∅ : Finset (Fin 4)) = 0 := by
    intro S hS
    by_cases hsub : S ⊆ {3, 4}
    · have hcases : ∀ T : Finset (Fin 6), T ⊆ {3, 4} →
          T = ∅ ∨ T = {3} ∨ T = {4} ∨ T = {3, 4} := by decide +kernel
      rcases hcases S hsub with rfl | rfl | rfl | rfl
      · exact absurd rfl hS
      all_goals simp +decide [imageAt, imageFirst, imageSecond, imageBoth, ofTable, tableFirst,
        tableSecond, tableBoth]
    · simp [imageAt_eq_zero k hsub]
  rw [← Finsupp.univ_sum_single z, map_sum, Finsupp.finsetSum_apply, map_sum,
    Finset.sum_eq_single (∅ : Finset (Fin wide.numRows))]
  · rw [map_single]
    show constantCoeff (substitute k (z (∅ : Finset (Fin 6))) * imageAt k ∅ ∅) = 1
    rw [hz]
    simp [cycle, cycleTable, imageAt, imageZero, ofTable, tableZero]
  · intro S _ hS
    rw [map_single]
    show constantCoeff (substitute k (z S) * imageAt k S ∅) = 0
    rw [h0 S hS]
    simp
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The map is not null-homotopic. -/
theorem not_isNullHomotopic_map [Nontrivial k] : ¬ MarkedWeb.IsNullHomotopic 2 (map k) 1 := by
  rintro ⟨g, hg, -, he⟩
  obtain ⟨z, hz⟩ : ∃ z : wide.Space k, z = cycle k := ⟨_, rfl⟩
  have hz' : ∀ S : Finset (Fin 6), z S = cycle k S := fun S => by subst hz; rfl
  have this := congrArg (fun y : parallel.Space k =>
    constantCoeff (y (∅ : Finset (Fin parallel.numRows)))) (LinearMap.congr_fun he z)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.add_apply, map_add,
    LinearMap.restrictScalars_apply, constantCoeff_map_cycle k hz',
    constantCoeff_differential_parallel, add_zero] at this
  rw [constantCoeff_of_mem_cornerIdeal k hg (y := wide.differential k 2 z)
    (fun S => by subst hz; exact differential_cycle_mem k S)] at this
  exact one_ne_zero this

end Cycle

/-- The family of the positive crossing of two thin strands: the map from the wide edge to the
two parallel strands, and zero elsewhere. -/
noncomputable def differential :
    ∀ t t' : CrossingState 1 1, (crossingWeb 1 1 t).Space k →ₗ[k] (crossingWeb 1 1 t').Space k
  | ⟨⟨1, _⟩, _⟩, ⟨⟨0, _⟩, _⟩ => map k
  | _, _ => 0

/-- The family is the differential of a positive crossing of two thin strands for `sl_2`. -/
theorem isCrossingDifferential (K : Type) [Field K] [CharZero K] :
    IsCrossingDifferential K 2 1 1 true (differential K) := by
  refine ⟨fun t t' h => ?_, fun t t' t'' h h' => ?_⟩
  · obtain ⟨⟨t, ht⟩, ht₂⟩ := t
    obtain ⟨⟨t', ht'⟩, ht₂'⟩ := t'
    simp only [CrossingStep, if_true] at h
    obtain rfl : t = 1 := by omega
    obtain rfl : t' = 0 := by omega
    exact ⟨⟨map_isBoundaryLinear K, map_isHomogeneous K,
      LinearMap.ext fun x => map_differential K x⟩, fun _ _ => not_isNullHomotopic_map K⟩
  · simp only [CrossingStep, if_true] at h h'
    have := t.1.isLt
    omega

end ThinCrossing

end FoamCat
