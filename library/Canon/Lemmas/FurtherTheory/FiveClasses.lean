/-
The space of the torus for two variables at level one with t = q².
-/
import Canon.FieldTheory.RationalFunctionValue
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Basis
import Canon.Lemmas.DAHA.TypeA.RootOfUnity.Eigenvectors
import Canon.Lemmas.DAHA.TypeA.Stable.Parameters
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases

/-!
# Two variables at level one with `t = q²`

For `q = r²` a primitive fifth root of unity and `t = q²` the classes of the five polynomials `1`,
`X_1 + X_2`, `X_1 X_2`, `X_1² X_2 + X_1 X_2²` and `X_1² X_2²` are a basis of the space of the torus.
They are the Macdonald polynomials of `∅`, `(1)`, `(1, 1)`, `(2, 1)` and `(2, 2)` at all parameters.

## Main results

* `FurtherTheory.FiveClasses.exists_torusBasis`: the basis, indexed by the five partitions.
* `FurtherTheory.FiveClasses.evalSpectrum_poly`, `FurtherTheory.FiveClasses.evalRho_poly`: the
  values of the polynomials at the spectral points.
* `FurtherTheory.FiveClasses.norm_product`: their norms.
* `FurtherTheory.FiveClasses.isUnit_fourier`: the Fourier matrix of the five classes is invertible.
-/

noncomputable section

namespace FurtherTheory.FiveClasses

open DAHA.TypeA Finset

/-- The rows of the five partitions. -/
def rows : Fin 5 → List ℕ := ![[0, 0], [1, 0], [1, 1], [2, 1], [2, 2]]

/-- The five partitions. -/
def label (i : Fin 5) : YoungDiagram :=
  YoungDiagram.ofRowLens (rows i) (by fin_cases i <;> simp [rows, List.sortedGE_iff_pairwise])

/-- Their rows. -/
theorem label_rowLen (i : Fin 5) :
    (label i).rowLen 0 = ![0, 1, 1, 2, 2] i ∧ (label i).rowLen 1 = ![0, 0, 1, 1, 2] i := by
  fin_cases i <;> exact ⟨YoungDiagram.rowLen_ofRowLens ⟨0, by simp [rows]⟩,
    YoungDiagram.rowLen_ofRowLens ⟨1, by simp [rows]⟩⟩

/-- They have at most two rows. -/
theorem label_colLen (i : Fin 5) : (label i).colLen 0 ≤ 2 := by
  by_contra h
  have hm : (2, 0) ∈ label i := YoungDiagram.mem_iff_lt_colLen.2 (not_le.1 h)
  have := (YoungDiagram.mem_ofRowLens.1 hm).1
  fin_cases i <;> simp [rows] at this

/-- A symmetric monic polynomial, triangular for a partition whose two rows differ by at most one,
is the sum of the monomials of that partition. -/
theorem eq_monomialOrbitSum {K : Type*} [Field K] {μ : YoungDiagram}
    (hμ : μ.rowLen 0 ≤ μ.rowLen 1 + 1) {f : Laurent K 1} (hs : ∀ i, simpleSwap i f = f)
    (hlead : f.coeff (partitionExponent 1 μ) = 1)
    (htri : ∀ a, f.coeff a ≠ 0 → (∀ j, 0 ≤ a j) ∧ IsDominated a μ) :
    f = monomialOrbitSum K 1 (partitionExponent 1 μ) := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun a => ?_)
  rw [coeff_monomialOrbitSum]
  split_ifs with h
  · obtain ⟨σ, -, rfl⟩ := mem_image.1 h
    rw [coeff_comp_perm hs, hlead]
  · by_contra hne
    obtain ⟨-, h1, h2⟩ := htri a hne
    have e0 := h1 {0}
    have e1 := h1 {1}
    have h01 := μ.rowLen_anti 0 1 zero_le_one
    rw [show ∑ j, a j = a 0 + a 1 from Fin.sum_univ_two a] at h2
    simp only [sum_singleton, card_singleton, partialSum, sum_range_succ, sum_range_zero,
      zero_add] at e0 e1 h2
    refine h (mem_image.2 ?_)
    by_cases hc : a 0 = μ.rowLen 0
    · refine ⟨1, mem_univ _, funext fun j => ?_⟩
      fin_cases j <;> simp [partitionExponent] <;> omega
    · refine ⟨Equiv.swap 0 1, mem_univ _, funext fun j => ?_⟩
      fin_cases j <;> simp [partitionExponent] <;> omega

/-- The Macdonald polynomials of the five partitions. -/
def poly (K : Type*) [Field K] (i : Fin 5) : Laurent K 1 :=
  monomialOrbitSum K 1 (partitionExponent 1 (label i))

/-- The five polynomials. -/
theorem poly_eq (K : Type*) [Field K] (i : Fin 5) :
    poly K i = ![1, mon ![1, 0] + mon ![0, 1], mon ![1, 1], mon ![2, 1] + mon ![1, 2],
      mon ![2, 2]] i := by
  have h : partitionExponent 1 (label i) = ![![0, 0], ![1, 0], ![1, 1], ![2, 1], ![2, 2]] i := by
    obtain ⟨h0, h1⟩ := label_rowLen i
    funext j
    fin_cases j <;> simp [partitionExponent, h0, h1] <;> fin_cases i <;> rfl
  have hs : ∀ s : Finset (Exponent 1), (univ.image fun σ : Equiv.Perm (Fin 2) =>
      (![![0, 0], ![1, 0], ![1, 1], ![2, 1], ![2, 2]] i : Exponent 1) ∘ σ) = s →
      poly K i = ∑ a ∈ s, mon a := fun s hs => by
    rw [poly, h, monomialOrbitSum, ← hs]
  fin_cases i
  · refine (hs {![0, 0]} (by decide)).trans ?_
    rw [sum_singleton, show (![0, 0] : Exponent 1) = 0 from funext fun j => by fin_cases j <;> rfl,
      mon_zero]
    rfl
  · refine (hs {![1, 0], ![0, 1]} (by decide)).trans ?_
    simp
  · refine (hs {![1, 1]} (by decide)).trans ?_
    simp
  · refine (hs {![2, 1], ![1, 2]} (by decide)).trans ?_
    simp
  · refine (hs {![2, 2]} (by decide)).trans ?_
    simp

/-- The variables of the field of rational functions are units. -/
theorem exists_variables : ∃ R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ,
    (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
      (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
        algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) := by
  have hne : ∀ j : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ)
      (FractionRing (MvPolynomial (Fin 2) ℚ)) (MvPolynomial.X j) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero j)
  exact ⟨Units.mk0 _ (hne 0), Units.mk0 _ (hne 1), rfl, rfl⟩

/-- The five polynomials are eigenvectors at the points of their partitions and the values of the
generic Macdonald polynomials. -/
theorem poly_spec {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (i : Fin 5) :
    IsPointEigenvector (r ^ 2) (r ^ 2) (partitionPoint 1 5 2 (label i)) (poly ℂ i) ∧
      ∃ (R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ)
        (G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) 1),
        (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
            algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
          (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
            algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) ∧
          IsMacdonaldPolynomial (R ^ 2) V (label i) G ∧
          ∀ a, MvPolynomial.IsRationalValue ![(r : ℂ), ((r ^ 2 : ℂˣ) : ℂ)] (G.coeff a)
            ((poly ℂ i).coeff a) := by
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  obtain ⟨h0, h1⟩ := label_rowLen i
  have hμ : (label i).rowLen 0 ≤ (label i).rowLen 1 + 1 := by
    rw [h0, h1]
    fin_cases i <;> simp
  obtain ⟨G, P, -, -, hG, -, -, -, hs, hlead, htri, hval, hY⟩ := exists_specialised_macdonald
    (n := 1) (c := r) (v := r ^ 2) (M := 5) (independentParameters_variables hR hV) two_pos hr rfl
    (label i) (label_colLen i) (by omega)
  obtain rfl : P = poly ℂ i := eq_monomialOrbitSum hμ hs hlead htri
  obtain rfl : G = poly _ i := eq_monomialOrbitSum hμ hG.symmetric hG.monic hG.triangular
  refine ⟨⟨hs, hval, fun b hb => by rw [hY b hb, evalPoint_partitionPoint hr.pow_eq_one rfl]⟩,
    R, V, _, hR, hV, hG, fun a => ?_⟩
  rw [poly, poly, coeff_monomialOrbitSum, coeff_monomialOrbitSum]
  split_ifs
  · exact ⟨1, 1, by simp, by simp, by simp⟩
  · exact ⟨0, 1, by simp, by simp, by simp⟩

/-- The points of the five partitions, in admissible order. -/
def point : Fin 5 → Fin 2 → ZMod 5 := ![![0, 2], ![2, 4], ![4, 1], ![1, 3], ![3, 0]]

/-- They are those of the partitions up to order. -/
theorem exists_perm_point (i : Fin 5) :
    ∃ σ : Equiv.Perm (Fin 2), partitionPoint 1 5 2 (label i) ∘ σ = point i := by
  obtain ⟨h0, h1⟩ := label_rowLen i
  have h : partitionPoint 1 5 2 (label i) =
      ![![0, 2], ![4, 2], ![4, 1], ![3, 1], ![3, 0]] i := by
    funext j
    fin_cases j <;> simp [partitionPoint, h0, h1] <;> fin_cases i <;> rfl
  rw [h]
  clear h h0 h1
  revert i
  decide

/-- They are admissible. -/
theorem isAdmissiblePoint_point (i : Fin 5) : IsAdmissiblePoint 2 (point i) := fun a b hab => by
  revert i a b
  decide

/-- Every admissible set is the set of exactly one of them. -/
theorem point_bijective : Function.Bijective fun i =>
    (⟨univ.image (point i), image_mem_admissibleSets (isAdmissiblePoint_point i)⟩ :
      {S // S ∈ admissibleSets 1 5 2}) := by
  classical
  refine ⟨fun i j h => ?_, fun S => ?_⟩
  · have h' := congrArg Subtype.val h
    revert i j
    decide
  · obtain ⟨p, hp, hpS⟩ := mem_image.1 S.2
    have h := (mem_filter.1 hp).2 0 1 Fin.zero_lt_one
    have key : ∀ a b : ZMod 5, 2 ≤ (b - a).val ∧ (b - a).val + 2 < 5 →
        ∃ i, univ.image (point i) = {a, b} := by decide
    obtain ⟨i, hi⟩ := key _ _ h
    refine ⟨i, Subtype.ext (hi.trans ?_)⟩
    rw [← hpS]
    ext x
    simp [Fin.exists_fin_two, eq_comm]

/-- The polynomials as symmetric polynomials. -/
def sym (i : Fin 5) : symmetricLaurent ℂ 1 :=
  ⟨poly ℂ i, mem_symmetricLaurent.2 fun j => simpleSwap_monomialOrbitSum _ j⟩

/-- Every admissible point has an eigenvector. -/
theorem exists_eigenvectors {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) :
    ∃ P : (Fin 2 → ZMod 5) → Laurent ℂ 1,
      ∀ p, IsAdmissiblePoint 2 p → IsPointEigenvector (r ^ 2) (r ^ 2) p (P p) := by
  obtain ⟨R, V, hR, hV⟩ := exists_variables
  choose! P hP using fun (p : Fin 2 → ZMod 5) (hp : IsAdmissiblePoint 2 p) =>
    exists_isPointEigenvector (n := 1) (c := r) (v := r ^ 2)
      (independentParameters_variables hR hV) two_pos hr rfl (by norm_num) hp
  exact ⟨P, hP⟩

/-- **Their classes are a basis of the space of the torus.** -/
theorem exists_classBasis {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) :
    ∃ b : Module.Basis (Fin 5) ℂ (TorusSpace 1 r (r ^ 2)),
      ∀ i, b i = Submodule.Quotient.mk (sym i) := by
  obtain ⟨P, hP⟩ := exists_eigenvectors hr
  refine exists_torus_basis two_pos (by norm_num) hr rfl hP isAdmissiblePoint_point (fun i => ?_)
    point_bijective
  obtain ⟨σ, hσ⟩ := exists_perm_point i
  rw [← hσ]
  exact (poly_spec hr i).1.comp_perm σ

/-- The exponents of the five classes as powers of `X_1 X_2`. -/
def index : Fin 5 → ℕ := ![0, 3, 1, 4, 2]

/-- The values of the five polynomials at `t^ρ`, with `q + q⁻¹` for those of odd degree. -/
def weight (r : ℂˣ) : Fin 5 → ℂ :=
  ![1, (r : ℂ) ^ 2 + (r : ℂ) ^ 8, 1, (r : ℂ) ^ 2 + (r : ℂ) ^ 8, 1]

/-- The last two polynomials as products. -/
theorem poly_mul (j : Fin 5) : poly ℂ j = ![1, poly ℂ 1, poly ℂ 2, poly ℂ 2 * poly ℂ 1,
    poly ℂ 2 * poly ℂ 2] j := by
  have h : ∀ a b : ℤ, (mon ![1, 1] : Laurent ℂ 1) * mon ![a, b] = mon ![1 + a, 1 + b] :=
    fun a b => by
      rw [mon_mul]
      congr 1
      funext k
      fin_cases k <;> rfl
  fin_cases j <;> simp [poly_eq, mul_add, h]

/-- There are such roots `r` of order `5` and of order `10`. -/
theorem exists_root : (∃ r : ℂˣ, r ^ 5 = 1 ∧ IsPrimitiveRoot (r ^ 2) 5) ∧
    ∃ r : ℂˣ, r ^ 5 = -1 ∧ IsPrimitiveRoot (r ^ 2) 5 := by
  have h := Complex.isPrimitiveRoot_exp 5 (by norm_num)
  have h' : IsPrimitiveRoot (Units.mk0 _ (h.ne_zero (by norm_num))) 5 :=
    IsPrimitiveRoot.coe_units_iff.1 h
  have h2 := h'.pow_of_coprime 2 (by norm_num)
  refine ⟨⟨_, h'.pow_eq_one, h2⟩, -Units.mk0 _ (h.ne_zero (by norm_num)), ?_, ?_⟩
  · rw [Odd.neg_pow (by decide), h'.pow_eq_one]
  · rwa [neg_sq]

/-- The tenth power of `r` is `1`. -/
theorem root_pow_ten {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) : (r : ℂ) ^ 10 = 1 := by
  have := congrArg Units.val hr.pow_eq_one
  rw [← pow_mul] at this
  simpa using this

/-- The powers of `q = r²` add up to `0`. -/
theorem root_geom_sum {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) :
    (r : ℂ) ^ 8 + (r : ℂ) ^ 6 + (r : ℂ) ^ 4 + (r : ℂ) ^ 2 + 1 = 0 := by
  have h := (IsPrimitiveRoot.coe_units_iff.2 hr).geom_sum_eq_zero (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Units.val_pow_eq_pow_val, ← pow_mul] at h
  linear_combination h

/-- The values of the five polynomials at the five spectral points. -/
theorem evalSpectrum_poly {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (i j : Fin 5) :
    evalSpectrum 1 (r ^ 2) ((r ^ 2) ^ 2) (label i) (degreeScale ((r ^ 2) ^ 1)⁻¹ (poly ℂ j)) =
      weight r j * ((r : ℂ) ^ 2) ^ (2 * index i * index j) := by
  obtain ⟨h0, h1⟩ := label_rowLen i
  have h10 := root_pow_ten hr
  have hi : ((r : ℂ) ^ 2)⁻¹ = (r : ℂ) ^ 8 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, h10])
  have e1 : evalSpectrum 1 (r ^ 2) ((r ^ 2) ^ 2) (label i)
      (degreeScale ((r ^ 2) ^ 1)⁻¹ (poly ℂ 1)) =
      ((r : ℂ) ^ 2 + (r : ℂ) ^ 8) * ((r : ℂ) ^ 2) ^ (6 * index i) := by
    rw [poly_eq]
    simp [evalSpectrum, degreeScale, degreeScaleHom, mon, h0, h1]
    fin_cases i <;> simp [index] <;> grind
  have e2 : evalSpectrum 1 (r ^ 2) ((r ^ 2) ^ 2) (label i)
      (degreeScale ((r ^ 2) ^ 1)⁻¹ (poly ℂ 2)) =
      ((r : ℂ) ^ 2) ^ (2 * index i) := by
    rw [poly_eq]
    simp [evalSpectrum, degreeScale, degreeScaleHom, mon, h0, h1]
    fin_cases i <;> simp [index] <;> grind
  generalize index i = m at e1 e2 ⊢
  rw [pow_one] at e1 e2 ⊢
  rw [poly_mul]
  fin_cases j <;> simp [e1, e2, weight, index, -mul_eq_mul_left_iff] <;> ring

/-- The values of the five polynomials at `t^(-ρ)`. -/
theorem evalRho_poly {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (j : Fin 5) :
    evalRho (r ^ 2) (poly ℂ j) = weight r j := by
  have hi : ((r : ℂ) ^ 2)⁻¹ = (r : ℂ) ^ 8 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, root_pow_ten hr])
  have f1 : evalRho (r ^ 2) (poly ℂ 1) = (r : ℂ) ^ 2 + (r : ℂ) ^ 8 := by
    rw [poly_eq]
    simp [evalRho, rhoScalar, mon, Fin.sum_univ_two]
    grind
  have f2 : evalRho (r ^ 2) (poly ℂ 2) = 1 := by
    rw [poly_eq]
    simp [evalRho, rhoScalar, mon, Fin.sum_univ_two]
  rw [poly_mul]
  fin_cases j <;> simp [f1, f2, weight]

/-- The values do not vanish. -/
theorem weight_ne_zero {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (i : Fin 5) : weight r i ≠ 0 := by
  have := root_pow_ten hr
  have := root_geom_sum hr
  fin_cases i <;> simp [weight] <;> grind

/-- The norms of the five polynomials over that of `1` are the squares of their values. -/
theorem norm_product {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (i : Fin 5) :
    (∏ a : Fin 2, ∏ c ∈ Ioi a, ∏ m ∈ range 2,
      let d : ℤ := ((label i).rowLen a : ℤ) - (label i).rowLen c
      let e : ℤ := ((2 : ℕ) : ℤ) * ((c : ℤ) - a)
      ((1 - (((r ^ 2) ^ (d + e + m) : ℂˣ) : ℂ)) * (1 - (((r ^ 2) ^ (e - m) : ℂˣ) : ℂ))) /
        ((1 - (((r ^ 2) ^ (d + e - m) : ℂˣ) : ℂ)) * (1 - (((r ^ 2) ^ (e + m) : ℂˣ) : ℂ)))) =
      weight r i ^ 2 := by
  obtain ⟨h0, h1⟩ := label_rowLen i
  have h10 := root_pow_ten hr
  have hs := root_geom_sum hr
  simp [Fin.prod_univ_two, prod_range_succ, h0, h1, show Ioi (0 : Fin 2) = {1} by decide,
    show Ioi (1 : Fin 2) = ∅ by decide]
  have hne : ∀ m, 0 < m → m < 5 → 1 - ((r : ℂ) ^ 2) ^ m ≠ 0 := fun m h h' =>
    sub_ne_zero.2 fun e => hr.pow_ne_one_of_pos_of_lt (Nat.pos_iff_ne_zero.1 h) h'
      (Units.ext (by simpa using e.symm))
  have a1 : 1 - (r : ℂ) ^ 2 ≠ 0 := by simpa using hne 1 (by norm_num) (by norm_num)
  have a2 := hne 2 (by norm_num) (by norm_num)
  have a3 := hne 3 (by norm_num) (by norm_num)
  fin_cases i <;> simp [weight] <;> rw [div_eq_iff (by simp [a1, a2, a3])] <;>
    clear a1 a2 a3 hne <;> grind

/-- The five partitions, without repetition. -/
def labels : Fin 5 ↪ YoungDiagram :=
  ⟨label, fun i j h => by
    have h0 := congrArg (YoungDiagram.rowLen · 0) h
    have h1 := congrArg (YoungDiagram.rowLen · 1) h
    simp only [label_rowLen] at h0 h1
    clear h
    revert i j
    decide⟩

/-- The five are the partitions with at most two rows, shorter than three, which differ by at most
one. -/
theorem mem_labels_iff (μ : YoungDiagram) : μ ∈ univ.map labels ↔
    μ.colLen 0 ≤ 1 + 1 ∧ μ.rowLen 0 ≤ μ.rowLen 1 + 1 ∧ μ.rowLen 0 < 1 + 2 := by
  constructor
  · intro hμ
    obtain ⟨i, -, rfl⟩ := mem_map.1 hμ
    obtain ⟨e0, e1⟩ := label_rowLen i
    refine ⟨label_colLen i, ?_⟩
    rw [show labels i = label i from rfl, e0, e1]
    fin_cases i <;> decide
  · rintro ⟨h2, h, h1⟩
    have h01 := μ.rowLen_anti 0 1 zero_le_one
    obtain ⟨i, hi0, hi1⟩ : ∃ i, (label i).rowLen 0 = μ.rowLen 0 ∧
        (label i).rowLen 1 = μ.rowLen 1 := by
      simp only [label_rowLen]
      generalize μ.rowLen 0 = a at *
      generalize μ.rowLen 1 = c at *
      clear h2
      have hc : c < 1 + 2 := h01.trans_lt h1
      interval_cases a <;> interval_cases c <;> first | omega | decide
    refine mem_map.2 ⟨i, mem_univ i, YoungDiagram.ext_rowLen fun j => ?_⟩
    match j with
    | 0 => exact hi0
    | 1 => exact hi1
    | j + 2 =>
      rw [YoungDiagram.rowLen_eq_zero_of_colLen_zero_le (h2.trans (by omega))]
      exact YoungDiagram.rowLen_eq_zero_of_colLen_zero_le ((label_colLen i).trans (by omega))

/-- A set of partitions among the five that indexes a basis of the space of the torus contains each
of them. -/
theorem label_mem {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) {B : Finset YoungDiagram}
    (b : Module.Basis B ℂ (TorusSpace 1 r (r ^ 2))) (hB : B ⊆ univ.map labels) (i : Fin 5) :
    label i ∈ B := by
  obtain ⟨b', -⟩ := exists_classBasis hr
  rw [Finset.eq_of_subset_of_card_le hB (by
    rw [card_map, card_univ, ← Module.finrank_eq_card_basis b', Module.finrank_eq_card_basis b,
      Fintype.card_coe])]
  exact mem_map_of_mem labels (mem_univ i)

/-- The numbering of their set. -/
def numbering : Fin 5 ≃ (univ.map labels : Finset YoungDiagram) :=
  Equiv.ofBijective (fun i => ⟨label i, mem_map.2 ⟨i, mem_univ i, rfl⟩⟩)
    ⟨fun i j h => labels.injective (congrArg Subtype.val h), fun ⟨μ, hμ⟩ => by
      obtain ⟨i, -, rfl⟩ := mem_map.1 hμ
      exact ⟨i, rfl⟩⟩

/-- The polynomials of their set. -/
def torusPoly (μ : (univ.map labels : Finset YoungDiagram)) : Laurent ℂ 1 :=
  poly ℂ (numbering.symm μ)

/-- The partition and the polynomial of a number. -/
theorem numbering_apply (i : Fin 5) :
    (numbering i : YoungDiagram) = label i ∧ torusPoly (numbering i) = poly ℂ i :=
  ⟨rfl, by rw [torusPoly, Equiv.symm_apply_apply]⟩

/-- The first partition is empty. -/
theorem label_zero : label 0 = ⊥ :=
  eq_bot_iff.2 fun c hc => by
    have h := YoungDiagram.mem_iff_lt_rowLen.1 (show (c.1, c.2) ∈ label 0 from hc)
    have h0 := (label 0).rowLen_anti 0 c.1 (Nat.zero_le _)
    rw [(label_rowLen 0).1] at h0
    simp at h0
    omega

/-- **The basis, indexed by the five partitions**: the polynomials are the values of their generic
Macdonald polynomials, and the basis consists of the classes. -/
theorem exists_torusBasis {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) :
    ∃ b : Module.Basis (univ.map labels : Finset YoungDiagram) ℂ (TorusSpace 1 r (r ^ 2)),
      (∀ i, b (numbering i) = Submodule.Quotient.mk (sym i)) ∧
      (∀ μ : (univ.map labels : Finset YoungDiagram),
        ∃ (R V : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ)
          (G : Laurent (FractionRing (MvPolynomial (Fin 2) ℚ)) 1),
          (R : FractionRing (MvPolynomial (Fin 2) ℚ)) =
              algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0) ∧
            (V : FractionRing (MvPolynomial (Fin 2) ℚ)) =
              algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1) ∧
            IsMacdonaldPolynomial (R ^ 2) V μ G ∧
            ∀ a, MvPolynomial.IsRationalValue ![(r : ℂ), ((r ^ 2 : ℂˣ) : ℂ)] (G.coeff a)
              ((torusPoly μ).coeff a)) ∧
      ∀ μ : (univ.map labels : Finset YoungDiagram), ∃ g : symmetricLaurent ℂ 1,
        (g : Laurent ℂ 1) = torusPoly μ ∧ b μ = Submodule.Quotient.mk g := by
  obtain ⟨b, hb⟩ := exists_classBasis hr
  refine ⟨b.reindex numbering, fun i => by simp [hb], fun μ => ?_,
    fun μ => ⟨sym (numbering.symm μ), rfl, ?_⟩⟩
  · obtain ⟨i, rfl⟩ := numbering.surjective μ
    rw [torusPoly, Equiv.symm_apply_apply]
    exact (poly_spec hr i).2
  · rw [Module.Basis.reindex_apply, hb]

/-- The first polynomial is `1`. -/
theorem sym_zero : sym 0 = 1 := Subtype.ext (poly_eq ℂ 0)

/-- The coordinates of an image under the endomorphism of a matrix. -/
theorem repr_constr {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (E : ι → ι → ℂ) (z : V) (ν : ι) :
    b.repr (b.constr ℂ (fun μ => ∑ κ, E μ κ • b κ) z) ν = ∑ μ, b.repr z μ * E μ ν := by
  rw [Module.Basis.constr_apply_fintype, map_sum, Finsupp.finsetSum_apply]
  exact sum_congr rfl fun μ _ => by
    rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_sum_self, smul_eq_mul]
    rfl

/-- The coordinates of an image under a diagonal endomorphism. -/
theorem repr_constr_smul {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis ι ℂ V) (c : ι → ℂ) (z : V) (ν : ι) :
    b.repr (b.constr ℂ (fun μ => c μ • b μ) z) ν = b.repr z ν * c ν := by
  classical
  have h := repr_constr b (fun μ κ => if μ = κ then c μ else 0) z ν
  simpa using h

/-- An exponential sum over the five classes. -/
theorem sum_root_pow {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (d : ℕ) :
    ∑ l : Fin 5, ((r : ℂ) ^ 2) ^ (d * index l) = if 5 ∣ d then 5 else 0 := by
  have h5 : ((r : ℂ) ^ 2) ^ 5 = 1 := by rw [← pow_mul, root_pow_ten hr]
  have hs := root_geom_sum hr
  have h10 := root_pow_ten hr
  have hd := Nat.mod_lt d (show 5 > 0 by norm_num)
  have e : ∀ l, ((r : ℂ) ^ 2) ^ (d * index l) = ((r : ℂ) ^ 2) ^ (d % 5 * index l) := fun l => by
    rw [pow_mul, pow_eq_pow_mod d h5, ← pow_mul]
  simp only [e, Nat.dvd_iff_mod_eq_zero]
  generalize d % 5 = m at hd
  interval_cases m <;> simp [Fin.sum_univ_five, index] <;> grind

/-- The endomorphism with the Fourier matrix of the five classes is invertible. -/
theorem isUnit_fourier {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module ℂ W] (b : Module.Basis ι ℂ W) (e : Fin 5 ≃ ι) (E : ι → ι → ℂ)
    (hE : ∀ i j, E (e i) (e j) =
      weight r i * ((r : ℂ) ^ 2) ^ (2 * index j * index i) * weight r j / weight r j ^ 2) :
    IsUnit (b.constr ℂ fun μ => ∑ κ, E μ κ • b κ) := by
  classical
  have : FiniteDimensional ℂ W := Module.Finite.of_basis b
  set F : ι → ι → ℂ := fun μ κ => weight r (e.symm μ) * ((r : ℂ) ^ 2) ^
    (8 * index (e.symm κ) * index (e.symm μ)) / (5 * weight r (e.symm κ))
  have h : b.constr ℂ (fun μ => ∑ κ, F μ κ • b κ) * b.constr ℂ (fun μ => ∑ κ, E μ κ • b κ) = 1 := by
    refine b.ext fun μ => b.ext_elem fun ν => ?_
    obtain ⟨i, rfl⟩ := e.surjective μ
    obtain ⟨j, rfl⟩ := e.surjective ν
    rw [Module.End.mul_apply, repr_constr, Module.End.one_apply, Module.Basis.repr_self,
      Module.Basis.constr_basis, ← e.sum_comp]
    simp only [Module.Basis.repr_sum_self, hE, F, Equiv.symm_apply_apply]
    have hi := weight_ne_zero hr i
    have hj := weight_ne_zero hr j
    have key : ∀ l, weight r i * ((r : ℂ) ^ 2) ^ (2 * index l * index i) * weight r l /
        weight r l ^ 2 * (weight r l * ((r : ℂ) ^ 2) ^ (8 * index j * index l) / (5 * weight r j)) =
        weight r i / (5 * weight r j) * ((r : ℂ) ^ 2) ^ ((2 * index i + 8 * index j) * index l) :=
      fun l => by
        have hl := weight_ne_zero hr l
        rw [add_mul, pow_add, mul_right_comm 2 (index l)]
        field_simp
    simp only [key, ← mul_sum, sum_root_pow hr]
    have hij : 5 ∣ 2 * index i + 8 * index j ↔ i = j := by
      clear * -
      revert i j
      decide
    by_cases hc : i = j
    · subst hc
      rw [if_pos (hij.2 rfl), Finsupp.single_eq_same]
      field_simp
    · rw [if_neg fun h => hc (hij.1 h), mul_zero,
        Finsupp.single_eq_of_ne fun h => hc (e.injective h).symm]
  exact ⟨⟨_, _, mul_eq_one_comm.1 h, h⟩, rfl⟩

/-- If the Fourier matrix `S` and a diagonal `T` with `T v₀ = v₀` satisfy `S T⁻¹ S = c T S T`, the
exponential sums of the inverse eigenvalues are `c` times the eigenvalues. -/
theorem sum_inv_eigenvalue {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) {ι W : Type*} [Fintype ι]
    [AddCommGroup W] [Module ℂ W] {b : Module.Basis ι ℂ W} {e : Fin 5 ≃ ι} {E : ι → ι → ℂ}
    (hE : ∀ i j, E (e i) (e j) =
      weight r i * ((r : ℂ) ^ 2) ^ (2 * index j * index i) * weight r j / weight r j ^ 2)
    {d : ι → ℂˣ} (hd : d (e 0) = 1) {S T : (Module.End ℂ W)ˣ}
    (hS : S.val = b.constr ℂ fun μ => ∑ κ, E μ κ • b κ)
    (hT : T.val = b.constr ℂ fun μ => (d μ : ℂ) • b μ) {c : ℂ}
    (h : (S * T⁻¹ * S).val = c • (T * S * T).val) (j : Fin 5) :
    ∑ i, ((r : ℂ) ^ 2) ^ (2 * index j * index i) * ((d (e i))⁻¹ : ℂˣ) = c * d (e j) := by
  classical
  have hTr : ∀ z ν, b.repr (T.val z) ν = b.repr z ν * d ν := fun z ν => by
    rw [hT, repr_constr_smul]
  have hTi : ∀ z ν, b.repr ((T⁻¹).val z) ν = b.repr z ν * ((d ν)⁻¹ : ℂˣ) := fun z ν => by
    rw [(Units.eq_mul_inv_iff_mul_eq _).2 (hTr ((T⁻¹).val z) ν).symm, ← Module.End.mul_apply,
      Units.mul_inv, Module.End.one_apply]
  have hSr : ∀ z j, b.repr (S.val z) (e j) = ∑ i, b.repr z (e i) *
      (weight r i * ((r : ℂ) ^ 2) ^ (2 * index j * index i) * weight r j / weight r j ^ 2) :=
    fun z j => by
      rw [hS, repr_constr, ← e.sum_comp]
      simp only [hE]
  have h' := congrArg (fun X => b.repr (X (b (e 0))) (e j)) h
  simp only [Units.val_mul, Module.End.mul_apply, LinearMap.smul_apply, map_smul,
    Finsupp.smul_apply, hTr, hTi, hSr, Module.Basis.repr_self, Finsupp.single_apply,
    e.injective.eq_iff] at h'
  simp only [ite_mul, zero_mul, one_mul, sum_ite_eq, mem_univ, if_true, hd, Units.val_one,
    show index 0 = 0 from rfl, show weight r 0 = 1 from rfl, mul_zero, pow_zero, smul_eq_mul] at h'
  have hw := weight_ne_zero hr
  have hj := hw j
  refine mul_left_cancel₀ (inv_ne_zero hj) ?_
  rw [mul_sum]
  refine (sum_congr rfl fun i _ => ?_).trans (h'.trans ?_)
  · have := hw i
    field_simp
  · field_simp

/-- A diagonal endomorphism without zeros is invertible. -/
theorem isUnit_diagonal {ι W : Type*} [AddCommGroup W] [Module ℂ W] (b : Module.Basis ι ℂ W)
    (c : ι → ℂˣ) : IsUnit (b.constr ℂ fun μ => (c μ : ℂ) • b μ) := by
  have h : ∀ c d : ι → ℂˣ, (∀ μ, c μ * d μ = 1) → b.constr ℂ (fun μ => (c μ : ℂ) • b μ) *
      b.constr ℂ (fun μ => (d μ : ℂ) • b μ) = 1 := fun c d h => b.ext fun μ => by
    rw [Module.End.mul_apply, Module.Basis.constr_basis, map_smul, Module.Basis.constr_basis,
      smul_smul, ← Units.val_mul, mul_comm, h, Units.val_one, one_smul, Module.End.one_apply]
  exact ⟨⟨_, _, h c (fun μ => (c μ)⁻¹) fun μ => mul_inv_cancel _,
    h (fun μ => (c μ)⁻¹) c fun μ => inv_mul_cancel _⟩, rfl⟩

/-- The multiplication by one of the five polynomials on the space of the torus. -/
theorem exists_multiplication {r : ℂˣ} (hr : IsPrimitiveRoot (r ^ 2) 5) (i : Fin 5) :
    ∃ A : Module.End ℂ (TorusSpace 1 r (r ^ 2)), ActsOnTorusSpace (ofLaurent (poly ℂ i)) A ∧
      A (Submodule.Quotient.mk 1) = Submodule.Quotient.mk (sym i) := by
  obtain ⟨P, hP⟩ := exists_eigenvectors hr
  obtain ⟨A, hA⟩ := exists_actsOnTorusSpace two_pos (by norm_num) hr rfl hP
    (ofLaurent_mem_finiteHeckeCentralizer (sym i).2)
  refine ⟨A, hA, ?_⟩
  obtain ⟨g, hg, hAg⟩ := hA 1
  rw [hAg]
  congr 1
  exact Subtype.ext (hg.trans (by rw [polynomialRep_ofLaurent]; exact mul_one _))

end FurtherTheory.FiveClasses

end
