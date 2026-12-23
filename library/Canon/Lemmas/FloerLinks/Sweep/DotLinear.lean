/-
Diagonal endomorphisms of degree two of the state space of a resolution.
-/
import Canon.Lemmas.FloerLinks.ClassCyclic.Resolution
import Canon.Lemmas.FloerLinks.Sweep.ComponentMatrices
import Canon.Lemmas.FloerLinks.Sweep.DotScalar
import Canon.Lemmas.LinkPoly.FoamEvaluation.LatticeRoundTrip

/-!
# Diagonal endomorphisms of degree two

An endomorphism of the state space of a resolution that is diagonal on colourings and of degree two
has linear polynomials as values.  Since the lattice is cyclic on classes, the values at two
colourings that differ by an exchange of the pigments `a` and `b` are congruent modulo `x_a - x_b`,
and the second difference over a square of two exchanges is divisible by `(x_a - x_b) ^ 2`.  So a
value is zero when two of its neighbours have value zero.

## Main results

* `GlFoam.PairsInDegree.exists_polynomial_diagonal`: the degree of the values.
* `FloerLinks.ClassCyclic.classAlgebra_square`: second differences.
* `FloerLinks.Sweep.mapEntries_eq_zero_of_two`: **two exchanges of different pigments.**
* `FloerLinks.Sweep.mapEntries_eq_zero_of_square`: **two exchanges of the same pigments.**
-/

open GlFoam GlFoam.FoamBetween LinkPoly.FoamEvaluation FloerLinks.ClassCyclic
  FloerLinks.RootValue FloerLinks.Monochrome FoamCat MvPolynomial

noncomputable section

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace GlFoam

/-- A symmetric polynomial of a degree has at most half of it as a polynomial. -/
theorem IsSymDegree.totalDegree_le {N : ℕ} {p : SymPoly N ℤ} {e : ℤ} (h : IsSymDegree p e)
    {m : ℕ} (he : e ≤ 2 * m) : p.1.totalDegree ≤ m :=
  Finset.sup_le fun s hs => by
    have := h s hs
    rw [Finsupp.degree_apply] at this
    rw [Finsupp.sum]
    omega

variable {N : ℕ} {Γ : PlaneWeb}

/-- **The values of a diagonal endomorphism of degree `2 * m` are polynomials of degree at most
`m`.** -/
theorem PairsInDegree.exists_polynomial_diagonal [DecidableEq {γ // γ ∈ Γ.colourings N}]
    {e : {γ // γ ∈ Γ.colourings N} → RatFunInt N} {m : ℕ}
    (hM : PairsInDegree (Matrix.diagonal e) (2 * m)) (h : HasIntegralSplitting N Γ)
    (γ : {γ // γ ∈ Γ.colourings N}) :
    ∃ p : MvPolynomial (Fin N) ℤ, p.totalDegree ≤ m ∧
      algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) p = e γ := by
  obtain ⟨p, hp⟩ := hM.eigenvalue_mem_range h (s := e γ) (v := Pi.single γ 1)
    (fun h' => one_ne_zero (α := RatFunInt N) (by simpa using congrFun h' γ))
    (funext fun γ' => by
      by_cases hγ : γ' = γ <;> simp [Matrix.vecMul_diagonal, hγ, mul_comm])
  refine ⟨p, ?_, hp⟩
  by_contra hlt
  have hp0 : p ≠ 0 := fun h0 => hlt (by simp [h0])
  obtain ⟨n, w, C, X, hC, hX, hCX₀⟩ := h
  have hCX : C * X = 1 := by convert hCX₀
  choose P hP hPe using fun a b => hM _ _ _ (hX a) _ (hC b)
  have hXMC : X * Matrix.diagonal e * C =
      (Matrix.of P).map (algebraMap (SymPoly N ℤ) (RatFunInt N)) :=
    Matrix.ext fun a b => (hPe a b).symm
  have hpow : ∀ k : ℕ, Matrix.diagonal e ^ k = C *
      ((Matrix.of P) ^ k).map (algebraMap (SymPoly N ℤ) (RatFunInt N)) * X := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one,
        hCX]
    | succ k ih =>
      rw [pow_succ (Matrix.of P), Matrix.map_mul, ← hXMC, pow_succ, ih]
      simp only [Matrix.mul_assoc, hCX, Matrix.mul_one]
  have hdeg : ∀ (k : ℕ) a b, IsSymDegree (((Matrix.of P) ^ k) a b) (w a - w b + k * (2 * m)) := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs with hab
      · subst hab
        simpa using IsSymDegree.one
      · exact IsSymDegree.zero _
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine IsSymDegree.sum _ _ fun c _ => ?_
      rw [show w a - w b + ((k + 1 : ℕ) : ℤ) * (2 * m) =
        w a - w c + k * (2 * m) + (w c + 2 * m + -w b) by push_cast; ring]
      exact (ih a c).mul (hP c b)
  obtain ⟨⟨q, hq⟩, hqC⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) (fun a => C γ a)
  obtain ⟨⟨q', hq'⟩, hqX⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (MvPolynomial (Fin N) ℤ)) (fun a => X a γ)
  choose u hu using hqC
  choose v hv using hqX
  have key : ∀ k : ℕ, q * q' * p ^ k = ∑ a, ∑ b, u a * (((Matrix.of P) ^ k) a b).1 * v b := by
    intro k
    apply IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
    have e₁ := congrFun (congrFun (hpow k) γ) γ
    rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Pi.pow_apply] at e₁
    rw [map_mul, map_mul, map_pow, hp, e₁, Matrix.mul_apply]
    simp only [Matrix.mul_apply, map_sum, map_mul, hu, hv, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_def, Matrix.map_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [show algebraMap (SymPoly N ℤ) (RatFunInt N) (((Matrix.of P) ^ k) a b) =
      algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) (((Matrix.of P) ^ k) a b).1 from rfl]
    ring
  set c : ℕ := ∑ a, (u a).totalDegree + ∑ b, (v b).totalDegree + ∑ a, (w a).natAbs +
    ∑ b, (w b).natAbs with hc
  have hle : ∀ k : ℕ, (q * q' * p ^ k).totalDegree ≤ c + k * m := by
    intro k
    rw [key]
    refine MvPolynomial.totalDegree_finsetSum_le fun a _ =>
      MvPolynomial.totalDegree_finsetSum_le fun b _ => ?_
    have ha := Finset.single_le_sum (fun x _ => Nat.zero_le (u x).totalDegree) (Finset.mem_univ a)
    have hb := Finset.single_le_sum (fun x _ => Nat.zero_le (v x).totalDegree) (Finset.mem_univ b)
    have hwa := Finset.single_le_sum (fun x _ => Nat.zero_le (w x).natAbs) (Finset.mem_univ a)
    have hwb := Finset.single_le_sum (fun x _ => Nat.zero_le (w x).natAbs) (Finset.mem_univ b)
    have hd := (hdeg k a b).totalDegree_le (m := (w a).natAbs + (w b).natAbs + k * m)
      (by push_cast; nlinarith [le_abs_self (w a), neg_abs_le (w b), abs_nonneg (w a),
        abs_nonneg (w b)])
    refine (MvPolynomial.totalDegree_mul _ _).trans
      ((add_le_add_left (MvPolynomial.totalDegree_mul _ _) _).trans ?_)
    omega
  have hq0 : q * q' ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero hq) (nonZeroDivisors.ne_zero hq')
  have hk := hle (c + 1)
  rw [MvPolynomial.totalDegree_mul_of_isDomain hq0 (pow_ne_zero _ hp0)] at hk
  have hpd : ∀ k : ℕ, (p ^ k).totalDegree = k * p.totalDegree := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero k hp0) hp0, ih]
      ring
  rw [hpd] at hk
  nlinarith [not_le.1 hlt]

end GlFoam

namespace FloerLinks.ClassCyclic

variable {N : ℕ} {Γ : PlaneWeb} {a b : Fin N} {𝓐 : FunctionRing N}

/-- **Second differences.**  Where two exchanges of `a` and `b` take place on different segments,
the second difference of a function of the algebra is divisible by the square of `x_a - x_b`. -/
theorem classAlgebra_square (hab : a ≠ b) {S : Set (Fin Γ.numEdges → Finset (Fin N))}
    {f : S → RatFunInt N} (hf : f ∈ classAlgebra 𝓐 a b S) {γ γ₁ γ₂ γ₃ : S}
    (h : ∀ e, γ₁.1 e = γ.1 e ∧ γ₃.1 e = γ₂.1 e ∨ γ₂.1 e = γ.1 e ∧ γ₃.1 e = γ₁.1 e) :
    (f γ - f γ₁ - f γ₂ + f γ₃) * (diagonal ℤ a b)⁻¹ ^ 2 ∈ 𝓐 := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨e, rfl⟩ := hf
    have h0 : swapCoordinate a b S e γ - swapCoordinate a b S e γ₁ - swapCoordinate a b S e γ₂ +
        swapCoordinate a b S e γ₃ = 0 := by
      unfold swapCoordinate
      rcases h e with ⟨h₁, h₃⟩ | ⟨h₁, h₃⟩ <;> rw [h₁, h₃] <;> ring
    rw [h0, zero_mul]
    exact zero_mem _
  | algebraMap c =>
    show (c.1 - c.1 - c.1 + c.1) * _ ∈ 𝓐
    rw [show c.1 - c.1 - c.1 + c.1 = (0 : RatFunInt N) by ring, zero_mul]
    exact zero_mem _
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    simp only [Pi.add_apply]
    ring
  | mul f g hf₀ hg₀ hf hg =>
    have f₁ := (classAlgebra_congruent hab hf₀ γ γ₁).2
    have f₂ := (classAlgebra_congruent hab hf₀ γ γ₂).2
    have g₁ := (classAlgebra_congruent hab hg₀ γ γ₁).2
    have g₂ := (classAlgebra_congruent hab hg₀ γ γ₂).2
    convert add_mem (add_mem (mul_mem f₁ g₂) (mul_mem f₂ g₁))
      (add_mem (mul_mem hf (classAlgebra_congruent hab hg₀ γ₃ γ).1)
        (mul_mem hg (sub_mem (add_mem (classAlgebra_congruent hab hf₀ γ₁ γ).1
          (classAlgebra_congruent hab hf₀ γ₂ γ).1) (classAlgebra_congruent hab hf₀ γ γ).1))) using 1
    simp only [Pi.mul_apply]
    ring

/-- A polynomial that is regular after division by a power of `x_a - x_b` is divisible by it. -/
theorem pow_dvd_of_mem (hab : a ≠ b) {p : MvPolynomial (Fin N) ℤ} {n : ℕ}
    (h : algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) p * (diagonal ℤ a b)⁻¹ ^ n ∈
      regularRing a b) : (X a - X b) ^ n ∣ p := by
  obtain ⟨A, B, hB, e⟩ := h hab
  refine (prime_diagonal hab).pow_dvd_of_dvd_mul_right n hB ⟨A, ?_⟩
  apply IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
  rw [map_mul, map_mul, map_pow, ← e, inv_pow]
  have := pow_ne_zero n (diagonal_ne_zero (R := ℤ) hab)
  show _ = diagonal ℤ a b ^ n * _
  field_simp

end FloerLinks.ClassCyclic

namespace FloerLinks.Sweep

variable {N : ℕ} {D : DrawnDiagram} {r : D.State} {d : ℤ}
  {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)}

open Classical in
/-- An endomorphism that is diagonal on colourings is given by a function of the colourings.  Its
matrix carries the lattice and pairs in the degree of the map. -/
theorem exists_colourFunction (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + d)) :
    ∃ g : ColourFunction N (D.resolution r), CarriesLattice (Matrix.diagonal g) ∧
      PairsInDegree (colourBlock (Matrix.diagonal g)) d ∧ ∀ γ, mapEntries φ γ γ = g γ.1 := by
  let g : ColourFunction N (D.resolution r) := fun γ =>
    if hγ : γ ∈ (D.resolution r).colourings N then mapEntries φ ⟨γ, hγ⟩ ⟨γ, hγ⟩ else 0
  have val : ∀ (v : StateSpace N ℤ (D.resolution r)) γ,
      stateVector N D r (φ v) γ = stateVector N D r v γ * g γ := by
    intro v γ
    by_cases hγ : γ ∈ (D.resolution r).colourings N
    · rw [stateVector_map φ v ⟨γ, hγ⟩, Finset.sum_eq_single ⟨γ, hγ⟩
        (fun δ _ hδ => by rw [by_contra fun q => hδ (h _ _ q), mul_zero]) (by simp)]
      simp [g, hγ]
    · have hc : ¬(D.resolution r).IsColouring γ := fun hc =>
        hγ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
      rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hc,
        eq_zero_of_mem_colourLattice (stateVector_mem _) hc, zero_mul]
  have class_val : ∀ F : FoamBetween PlaneWeb.empty (D.resolution r),
      stateVector N D r (φ (StateSpace.foamClass N ℤ F)) =
        Matrix.vecMul (colourVector N F) (Matrix.diagonal g) := fun F => funext fun γ => by
    rw [val, ← classOfVector_colourVector, stateVector_classOfVector, Matrix.vecMul_diagonal]
  refine ⟨g, fun F => class_val F ▸ stateVector_mem _, ?_, fun γ => by simp [g]⟩
  refine pairsInDegree_colourBlock fun F G hF hG =>
    ⟨StateSpace.pairingWith N ℤ G (φ (StateSpace.foamClass N ℤ F)), ?_, fun s hs => ?_⟩
  · obtain ⟨y, hy⟩ := classOfVector_surjective (φ (StateSpace.foamClass N ℤ F))
    rw [← hy, pairingWith_classOfVector, ← class_val, ← hy, stateVector_classOfVector]
  · rw [StateSpace.two_mul_degree_eq_of_mem_part N ℤ (hdeg (F.toDecoratedFoam.degree N) _
      (Submodule.subset_span ⟨1, 0, F, MvPolynomial.isHomogeneous_one _ _, hF, by simp,
        one_smul _ _⟩)) G hG (MvPolynomial.mem_support_iff.1 hs)]

/-- The value of a diagonal endomorphism of degree two at a colouring is a linear polynomial.  If it
vanishes at a colouring of the class for `a` and `b`, then `x_a - x_b` divides the polynomial, and
if it vanishes at three colourings that form a square with the first, so does its square. -/
theorem exists_linear (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + 2))
    (γ : {γ // γ ∈ (D.resolution r).colourings N}) :
    ∃ p : MvPolynomial (Fin N) ℤ, p.totalDegree ≤ 1 ∧
      algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) p = mapEntries φ γ γ ∧
      ∀ a b : Fin N, a ≠ b → ∀ γ₁, SameClass a b γ.1 γ₁.1 → mapEntries φ γ₁ γ₁ = 0 →
        (X a - X b ∣ p) ∧ ∀ γ₂ γ₃, SameClass a b γ.1 γ₂.1 → mapEntries φ γ₂ γ₂ = 0 →
          mapEntries φ γ₃ γ₃ = 0 →
          (∀ e, γ₁.1 e = γ.1 e ∧ γ₃.1 e = γ₂.1 e ∨ γ₂.1 e = γ.1 e ∧ γ₃.1 e = γ₁.1 e) →
          (X a - X b) ^ 2 ∣ p := by
  classical
  obtain ⟨g, hg, hM, hval⟩ := exists_colourFunction h hdeg
  rw [colourBlock, Matrix.submatrix_diagonal _ _ Subtype.val_injective] at hM
  obtain ⟨p, hp, e⟩ := PairsInDegree.exists_polynomial_diagonal (m := 1) (by simpa using hM)
    (D.hasIntegralSplitting_resolution N r) γ
  have col : ∀ δ : {γ // γ ∈ (D.resolution r).colourings N}, (D.resolution r).IsColouring δ.1 :=
    fun δ => (Finset.mem_filter.1 δ.2).2
  refine ⟨p, hp, e.trans (hval γ).symm, fun a b hab γ₁ h₁ z₁ => ?_⟩
  have hmem := (isClassCyclic_resolution D N r).mem_classAlgebra hab (col γ) (g := g)
    fun F => mem_colourSpan_of_mem_colourLattice (hg F)
  let s : classOf a b γ.1 := ⟨γ.1, col γ, fun e x _ _ => Iff.rfl⟩
  let s₁ : classOf a b γ.1 := ⟨γ₁.1, col γ₁, h₁⟩
  rw [hval] at z₁
  refine ⟨?_, fun γ₂ γ₃ h₂ z₂ z₃ hs => ?_⟩
  · have := (classAlgebra_congruent hab hmem s s₁).2
    rw [← pow_one (X a - X b)]
    refine pow_dvd_of_mem hab ?_
    rw [e, pow_one]
    simpa [s, s₁, z₁] using this
  · let s₂ : classOf a b γ.1 := ⟨γ₂.1, col γ₂, h₂⟩
    let s₃ : classOf a b γ.1 := ⟨γ₃.1, col γ₃, fun e x hxa hxb => by
      rcases hs e with ⟨-, h₃⟩ | ⟨-, h₃⟩ <;> rw [h₃]
      exacts [h₂ e x hxa hxb, h₁ e x hxa hxb]⟩
    rw [hval] at z₂ z₃
    have := classAlgebra_square hab hmem (γ := s) (γ₁ := s₁) (γ₂ := s₂) (γ₃ := s₃) hs
    refine pow_dvd_of_mem hab ?_
    rw [e]
    simpa [s, s₁, s₂, s₃, z₁, z₂, z₃] using this

/-- A linear polynomial that is divisible by two differences of variables is zero. -/
theorem eq_zero_of_totalDegree_le_one {a b a' b' : Fin N} (hab : a ≠ b) (hab' : a' ≠ b')
    {q : MvPolynomial (Fin N) ℤ} (h : ((X a - X b) * ((X a' - X b') * q)).totalDegree ≤ 1) :
    (X a - X b) * ((X a' - X b') * q) = 0 := by
  have one : ∀ {i j : Fin N}, i ≠ j → (X i - X j : MvPolynomial (Fin N) ℤ).totalDegree = 1 :=
    fun {i j} hij => ((isHomogeneous_X ℤ i).sub (isHomogeneous_X ℤ j)).totalDegree
      (prime_diagonal hij).ne_zero
  by_contra h0
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨h₃, h₄⟩ := mul_ne_zero_iff.1 h₂
  rw [totalDegree_mul_of_isDomain h₁ h₂, totalDegree_mul_of_isDomain h₃ h₄] at h
  rw [one hab, one hab'] at h
  omega

/-- **Two exchanges.**  A diagonal endomorphism of degree two vanishes at a colouring if it does so
after an exchange of two pigments somewhere and after one of two other pigments. -/
theorem mapEntries_eq_zero_of_two (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + 2))
    {γ γ₁ γ₂ : {γ // γ ∈ (D.resolution r).colourings N}} {a b a' b' : Fin N} (hab : a ≠ b)
    (hab' : a' ≠ b') (hne : (a', b') ≠ (a, b)) (hne' : (a', b') ≠ (b, a))
    (h₁ : SameClass a b γ.1 γ₁.1) (z₁ : mapEntries φ γ₁ γ₁ = 0) (h₂ : SameClass a' b' γ.1 γ₂.1)
    (z₂ : mapEntries φ γ₂ γ₂ = 0) : mapEntries φ γ γ = 0 := by
  obtain ⟨p, hp, e, hdvd⟩ := exists_linear h hdeg γ
  obtain ⟨q, rfl⟩ := (hdvd a b hab γ₁ h₁ z₁).1
  obtain ⟨q', rfl⟩ := ((prime_diagonal hab').dvd_mul.1
    (hdvd a' b' hab' γ₂ h₂ z₂).1).resolve_left (not_X_sub_X_dvd_X_sub_X hab
      (fun e => hne e.symm) fun e => hne' (Prod.ext (congrArg Prod.snd e).symm
        (congrArg Prod.fst e).symm))
  rw [← e, eq_zero_of_totalDegree_le_one hab hab' hp, map_zero]

/-- **A square of exchanges.**  A diagonal endomorphism of degree two vanishes at a colouring if it
does so after two exchanges of the same pigments in different places and after both. -/
theorem mapEntries_eq_zero_of_square (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ x ∈ StateSpace.part N ℤ (D.resolution r) j,
      φ x ∈ StateSpace.part N ℤ (D.resolution r) (j + 2))
    {γ γ₁ γ₂ γ₃ : {γ // γ ∈ (D.resolution r).colourings N}} {a b : Fin N} (hab : a ≠ b)
    (h₁ : SameClass a b γ.1 γ₁.1) (h₂ : SameClass a b γ.1 γ₂.1)
    (hs : ∀ e, γ₁.1 e = γ.1 e ∧ γ₃.1 e = γ₂.1 e ∨ γ₂.1 e = γ.1 e ∧ γ₃.1 e = γ₁.1 e)
    (z₁ : mapEntries φ γ₁ γ₁ = 0) (z₂ : mapEntries φ γ₂ γ₂ = 0) (z₃ : mapEntries φ γ₃ γ₃ = 0) :
    mapEntries φ γ γ = 0 := by
  obtain ⟨p, hp, e, hdvd⟩ := exists_linear h hdeg γ
  obtain ⟨q, rfl⟩ := (hdvd a b hab γ₁ h₁ z₁).2 γ₂ γ₃ h₂ z₂ z₃ hs
  rw [pow_two, mul_assoc] at hp e
  rw [← e, eq_zero_of_totalDegree_le_one hab hab hp, map_zero]

end FloerLinks.Sweep

end
