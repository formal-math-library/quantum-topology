import Canon.Lemmas.JonesRep.SuGenerate
import Canon.Lemmas.JonesRep.SpectralFilter

/-!
# Entrywise multipliers of a Lie algebra of block matrices

Let `𝔥` be a real subspace, closed under commutators, of a product of matrix algebras, all of
whose components are skew-Hermitian. A family `μ i a b` of complex numbers is a *multiplier* of
`𝔥` when multiplying every entry `X i a b` of an element of `𝔥` by `μ i a b` gives an element
of `𝔥` again. Multipliers are closed under products and real linear combinations, and there
are two sources of them:

* a diagonal element `H` of `𝔥`, with the entries `η i a`, gives the multiplier
  `η i a - η i b` (the commutator with `H`): `JonesRep.isMultiplier_of_diagonal`;
* a diagonal unitary family `S` whose conjugation preserves `𝔥`, with the entries `s i a`,
  gives for every complex number `ρ` the indicator of the entries with
  `s i a / s i b ∈ {ρ, ρ⁻¹}`: `JonesRep.isMultiplier_ratio`.

A multiplier that vanishes on one factor `j` and not at an entry `(p, q)` of another factor `i`
separates the two factors as soon as some element of `𝔥` has a nonzero entry at `(p, q)`:
`JonesRep.exists_ne_zero_eq_zero_of_isMultiplier`. This is the form in which
`JonesRep.single_mem_of_separated` asks for separation, and it applies to two factors whose
difference is invisible to the traceless matrices of the blocks, for instance when they differ
by a block of dimension one.
-/

namespace JonesRep

open Matrix Polynomial

variable {ι : Type*} {N : ι → Type*} [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

/-- The family of matrices whose entries are those of `X` multiplied by the numbers `μ`. -/
def entryMul (μ : ∀ i, N i → N i → ℂ) (X : ∀ i, Matrix (N i) (N i) ℂ) :
    ∀ i, Matrix (N i) (N i) ℂ :=
  fun i => Matrix.of fun a b => μ i a b * X i a b

omit [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] in
/-- The entry of `entryMul μ X i` at `a`, `b` is the product of `μ i a b` and the entry of `X i` at
`a`, `b`. -/
theorem entryMul_apply (μ : ∀ i, N i → N i → ℂ) (X : ∀ i, Matrix (N i) (N i) ℂ) (i : ι)
    (a b : N i) : entryMul μ X i a b = μ i a b * X i a b :=
  rfl

/-- The numbers `μ i a b` are a multiplier of the space `𝔥` of families of matrices when
multiplying the entries of an element of `𝔥` by them gives an element of `𝔥`. -/
def IsMultiplier (𝔥 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)) (μ : ∀ i, N i → N i → ℂ) :
    Prop :=
  ∀ X ∈ 𝔥, entryMul μ X ∈ 𝔥

variable {𝔥 : Submodule ℝ (∀ i, Matrix (N i) (N i) ℂ)}

omit [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] in
/-- The constant `1` is a multiplier. -/
theorem isMultiplier_one : IsMultiplier 𝔥 fun _ _ _ => 1 := by
  intro X hX
  have h : entryMul (fun _ _ _ => 1) X = X := by
    funext i; ext a b; simp [entryMul_apply]
  rwa [h]

omit [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] in
/-- The product of two multipliers is a multiplier. -/
theorem IsMultiplier.mul {μ ν : ∀ i, N i → N i → ℂ} (hμ : IsMultiplier 𝔥 μ)
    (hν : IsMultiplier 𝔥 ν) : IsMultiplier 𝔥 fun i a b => μ i a b * ν i a b := by
  intro X hX
  have h : entryMul (fun i a b => μ i a b * ν i a b) X = entryMul μ (entryMul ν X) := by
    funext i; ext a b; simp [entryMul_apply, mul_assoc]
  rw [h]
  exact hμ _ (hν X hX)

omit [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] in
/-- The sum of two multipliers is a multiplier. -/
theorem IsMultiplier.add {μ ν : ∀ i, N i → N i → ℂ} (hμ : IsMultiplier 𝔥 μ)
    (hν : IsMultiplier 𝔥 ν) : IsMultiplier 𝔥 fun i a b => μ i a b + ν i a b := by
  intro X hX
  have h : entryMul (fun i a b => μ i a b + ν i a b) X = entryMul μ X + entryMul ν X := by
    funext i; ext a b; simp [entryMul_apply, add_mul]
  rw [h]
  exact 𝔥.add_mem (hμ X hX) (hν X hX)

/-- A diagonal element of a space closed under commutators, with the entries `η i a`, gives
the multiplier `η i a - η i b`. -/
theorem isMultiplier_of_diagonal (hLie : ∀ X ∈ 𝔥, ∀ Y ∈ 𝔥, X * Y - Y * X ∈ 𝔥)
    {η : ∀ i, N i → ℂ} (hH : (fun i => diagonal (η i)) ∈ 𝔥) :
    IsMultiplier 𝔥 fun i a b => η i a - η i b := by
  intro X hX
  have h : entryMul (fun i a b => η i a - η i b) X =
      (fun i => diagonal (η i)) * X - X * fun i => diagonal (η i) := by
    funext i; ext a b
    simp only [entryMul_apply, Pi.sub_apply, Pi.mul_apply, Matrix.sub_apply, diagonal_mul,
      mul_diagonal]
    ring
  rw [h]
  exact hLie _ hH X hX

omit [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] in
/-- A multiplier that vanishes on the factor `j` and not at the entry `(p, q)` of the factor
`i` separates the two factors, given an element with a nonzero entry at `(p, q)`. -/
theorem exists_ne_zero_eq_zero_of_isMultiplier {μ : ∀ i, N i → N i → ℂ}
    (hμ : IsMultiplier 𝔥 μ) {i j : ι} (hj : ∀ a b, μ j a b = 0) {p q : N i}
    (hpq : μ i p q ≠ 0) {X : ∀ i, Matrix (N i) (N i) ℂ} (hX : X ∈ 𝔥) (hXpq : X i p q ≠ 0) :
    ∃ Y ∈ 𝔥, Y i ≠ 0 ∧ Y j = 0 := by
  refine ⟨entryMul μ X, hμ X hX, fun h => ?_, ?_⟩
  · have h1 := congrFun (congrFun h p) q
    rw [entryMul_apply] at h1
    exact mul_ne_zero hpq hXpq h1
  · ext a b
    simp [entryMul_apply, hj]

section Ratio

variable {s : ∀ i, N i → ℂ}

/-- Conjugation by the diagonal family `s`, with the inverse diagonal family `star s`,
multiplies the entry `(a, b)` by `s a * star (s b)`. -/
theorem conjMap_diagonal_apply (X : ∀ i, Matrix (N i) (N i) ℂ) (i : ι) (a b : N i) :
    conjMap (fun i => diagonal (s i)) (fun i => diagonal fun a => star (s i a)) X i a b =
      s i a * star (s i b) * X i a b := by
  rw [conjMap_apply]
  simp only [Pi.mul_apply, diagonal_mul, mul_diagonal]
  ring

/-- A polynomial in the conjugation by a diagonal family multiplies the entry `(a, b)` by its
value at `s a * star (s b)`. -/
theorem aeval_conjMap_diagonal_apply (P : ℂ[X]) (X : ∀ i, Matrix (N i) (N i) ℂ) (i : ι)
    (a b : N i) :
    aeval (conjMap (fun i => diagonal (s i)) (fun i => diagonal fun a => star (s i a))) P X
        i a b = P.eval (s i a * star (s i b)) * X i a b := by
  have hn : ∀ (n : ℕ) (Y : ∀ i, Matrix (N i) (N i) ℂ),
      ((conjMap (fun i => diagonal (s i)) (fun i => diagonal fun a => star (s i a))) ^ n) Y
        i a b = (s i a * star (s i b)) ^ n * Y i a b := by
    intro n
    induction n with
    | zero => intro Y; simp
    | succ n ih =>
      intro Y
      rw [pow_succ, Module.End.mul_apply, ih, conjMap_diagonal_apply, pow_succ]
      ring
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply, Pi.add_apply, Matrix.add_apply, hp, hq, eval_add, add_mul]
  | monomial n c =>
    rw [aeval_monomial, eval_monomial, Module.algebraMap_end_eq_smul_id, Module.End.mul_apply,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, Matrix.smul_apply, hn,
      smul_eq_mul, mul_assoc]

/-- **Ratio filter.** Let `𝔥` consist of families of skew-Hermitian matrices and be stable
under the conjugation by a diagonal family with entries `s i a` of modulus one. Then for every
complex number `ρ` the indicator of the entries `(a, b)` with `s i a * star (s i b)` equal to
`ρ` or to its conjugate is a multiplier of `𝔥`. -/
theorem isMultiplier_ratio [Fintype ι] (hskew : ∀ X ∈ 𝔥, ∀ i, (X i)ᴴ = -X i)
    (hS : ∀ X ∈ 𝔥,
      (fun i => diagonal (s i) * X i * diagonal fun a => star (s i a)) ∈ 𝔥) (ρ : ℂ) :
    IsMultiplier 𝔥 fun i a b =>
      if s i a * star (s i b) = ρ ∨ s i a * star (s i b) = star ρ then 1 else 0 := by
  classical
  intro X hX
  -- the finitely many ratios and the interpolation polynomial
  let R : Finset ℂ :=
    (Finset.univ : Finset (Σ i, N i × N i)).image fun x => s x.1 x.2.1 * star (s x.1 x.2.2)
  have hR : ∀ i a b, s i a * star (s i b) ∈ R := fun i a b =>
    Finset.mem_image.mpr ⟨⟨i, a, b⟩, Finset.mem_univ _, rfl⟩
  let P : ℂ[X] := ∑ v ∈ R.filter (fun v => v = ρ ∨ v = star ρ), Lagrange.basis R id v
  have hP : ∀ w ∈ R, P.eval w = if w = ρ ∨ w = star ρ then 1 else 0 := by
    intro w hw
    simp only [P, eval_finsetSum]
    by_cases hc : w = ρ ∨ w = star ρ
    · rw [if_pos hc, Finset.sum_eq_single w]
      · exact Lagrange.eval_basis_self (v := id) (fun _ _ _ _ h => h) hw
      · intro v hv hvw
        exact Lagrange.eval_basis_of_ne (v := id) hvw hw
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨hw, hc⟩) h
    · rw [if_neg hc]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hvw : v ≠ w := fun h => hc (h ▸ (Finset.mem_filter.mp hv).2)
      exact Lagrange.eval_basis_of_ne (v := id) hvw hw
  set T := conjMap (fun i => diagonal (s i)) (fun i => diagonal fun a => star (s i a)) with hT
  -- the filtered element is the value of the polynomial
  have hZ : entryMul (fun i a b =>
      if s i a * star (s i b) = ρ ∨ s i a * star (s i b) = star ρ then 1 else 0) X =
      aeval T P X := by
    funext i; ext a b
    rw [entryMul_apply, aeval_conjMap_diagonal_apply, hP _ (hR i a b)]
  rw [hZ]
  have hskew' : ∀ Y ∈ 𝔥, star Y = -Y := by
    intro Y hY
    funext i
    rw [Pi.star_apply, Pi.neg_apply, star_eq_conjTranspose, hskew Y hY i]
  refine mem_of_mem_span_of_star_eq_neg hskew' ?_ ?_
  · refine aeval_apply_mem (M := Submodule.span ℂ (𝔥 : Set (∀ i, Matrix (N i) (N i) ℂ)))
      (fun Y hY => ?_) P (Submodule.subset_span hX)
    induction hY using Submodule.span_induction with
    | mem Y hY =>
      refine Submodule.subset_span ?_
      have h1 : T Y = fun i => diagonal (s i) * Y i * diagonal fun a => star (s i a) := by
        rw [hT, conjMap_apply]; rfl
      rw [h1]
      exact hS Y hY
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  · rw [← hZ]
    funext i; ext a b
    have h1 : star (X i b a) = -X i a b := by
      have h2 := congrFun (congrFun (hskew X hX i) a) b
      rwa [conjTranspose_apply, Matrix.neg_apply] at h2
    have h3 : s i b * star (s i a) = star (s i a * star (s i b)) := by
      rw [star_mul', star_star, mul_comm]
    rw [Pi.star_apply, star_eq_conjTranspose, conjTranspose_apply, Pi.neg_apply,
      Matrix.neg_apply, entryMul_apply, entryMul_apply, star_mul', h1, h3]
    by_cases hc : s i a * star (s i b) = ρ ∨ s i a * star (s i b) = star ρ
    · have hc' : star (s i a * star (s i b)) = ρ ∨ star (s i a * star (s i b)) = star ρ := by
        rcases hc with h | h
        · right; rw [h]
        · left; rw [h, star_star]
      rw [if_pos hc, if_pos hc']
      simp
    · have hc' : ¬(star (s i a * star (s i b)) = ρ ∨ star (s i a * star (s i b)) = star ρ) := by
        rintro (h | h)
        · exact hc (Or.inr (by rw [← h, star_star]))
        · exact hc (Or.inl (star_injective h))
      rw [if_neg hc, if_neg hc']
      simp

end Ratio

end JonesRep
