/-
The closed middle ring satisfies the hypotheses of the concentration of cochains.
-/
import Canon.Lemmas.FoamCategories.CrossingLine.ClosedColours
import Canon.Lemmas.FoamCategories.CrossingLine.CochainTranspose
import Canon.Lemmas.FoamCategories.CrossingLine.CutSource
import Canon.Lemmas.FoamCategories.CrossingLine.Middle
import Canon.Lemmas.FoamCategories.CrossingLine.NilpotentAlphabet
import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# The closed middle ring

In the ring of `l`, `m`, `m'`, `P₁`, `P₂` let `L = l + P₁` and `L' = l + P₂`.  The rows `m' - m`
and the first rows `L' - L`, as many as `P` has variables, are regular and generate the kernel of
the substitution of `m`, `P₁` for `m'`, `P₂`, which contains all rows of `L`, `L'` and the closed
rows.  Modulo this kernel the left entries are the derivatives of the power sums at `L` and `m`,
so high powers of `l`, `m`, `P₁` lie in their ideal.  Hence cochains with values in copies of the
quotient of the ring by the closed rows are concentrated at the empty set.

* `FoamCat.mem_span_sub_iff`: the kernel of a substitution.
* `FoamCat.isExact_closedRow`: the closed rows are exact.
* `FoamCat.hasConcentratedCochains_of_closedRing`: **the concentration.**
-/

noncomputable section

namespace FoamCat

open MvPolynomial

section Generic

variable {k σ : Type*} [CommRing k]

/-- **The kernel of a substitution.**  If `φ` replaces the variables in `D` by values that it
fixes and fixes the others, the differences in `D` generate its kernel. -/
theorem mem_span_sub_iff (D : Set σ) (θ : σ → MvPolynomial σ k) (hfix : ∀ x ∉ D, θ x = X x)
    (hval : ∀ x ∈ D, aeval θ (θ x) = θ x) (p : MvPolynomial σ k) :
    p ∈ Ideal.span ((fun x => X x - θ x) '' D) ↔ aeval θ p = 0 := by
  constructor
  · intro hp
    have hle : Ideal.span ((fun x => X x - θ x) '' D) ≤ RingHom.ker (aeval θ).toRingHom :=
      Ideal.span_le.2 <| by
        rintro _ ⟨x, hx, rfl⟩
        simp [hval x hx]
    exact hle hp
  · intro hp
    have key : ∀ f : MvPolynomial σ k,
        f - aeval θ f ∈ Ideal.span ((fun x => X x - θ x) '' D) := fun f => by
      induction f using MvPolynomial.induction_on with
      | C c => simp
      | add f g hf hg =>
        rw [map_add, add_sub_add_comm]
        exact add_mem hf hg
      | mul_X f x hf =>
        rw [map_mul, aeval_X, show f * X x - aeval θ f * θ x =
          (f - aeval θ f) * X x + aeval θ f * (X x - θ x) by ring]
        refine add_mem (Ideal.mul_mem_right _ _ hf) (Ideal.mul_mem_left _ _ ?_)
        by_cases hx : x ∈ D
        · exact Ideal.subset_span ⟨x, hx, rfl⟩
        · simp [hfix x hx]
    simpa [hp] using key p

variable {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}

/-- A map with dual bases keeps rows exact. -/
theorem HasDualBases.isExact {φ : R →+* S} (hφ : HasDualBases φ) {b : Fin m → R}
    (hb : Koszul.IsExact b) : Koszul.IsExact (φ ∘ b) := by
  obtain ⟨ι, _, _, ε, u, v, hlin, hrec, -⟩ := hφ
  intro x hx hlow
  let part : ι → Finset (Fin m) →₀ R := fun i =>
    Finsupp.equivFunOnFinite.symm fun T => ε (x T * u i)
  have hpart : ∀ i, Koszul.lowering b (part i) = 0 := fun i => Finsupp.ext fun T => by
    have e := congrArg (fun s => ε (s * u i)) (DFunLike.congr_fun hlow T)
    simp only [Finsupp.zero_apply, zero_mul, map_zero, Koszul.lowering_apply,
      Finset.sum_mul, map_sum] at e
    rw [Koszul.lowering_apply, Finsupp.zero_apply]
    refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) e
    rw [Function.comp_apply, mul_assoc, hlin]
    congr 1
    simp only [part, Finsupp.equivFunOnFinite_symm_apply_apply, Koszul.placeSign]
    rcases Nat.even_or_odd ((insert r T).filter (· < r)).card with h | h <;>
      simp [h.neg_one_pow]
  choose y hy using fun i => hb (part i) (by simp [part, hx]) (hpart i)
  refine ⟨∑ i, v i • (y i).mapRange φ (map_zero φ), ?_⟩
  have hmap : ∀ i, Koszul.lowering (φ ∘ b) ((y i).mapRange φ (map_zero φ)) =
      (part i).mapRange φ (map_zero φ) := fun i => Finsupp.ext fun T => by
    rw [← hy i, Finsupp.mapRange_apply, Koszul.lowering_apply, Koszul.lowering_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, Function.comp_apply]
    simp [Koszul.placeSign]
  ext T
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hrec (x T))
  rw [map_smul, hmap, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, mul_comm]
  rfl

end Generic

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
/-- Variables minus polynomials in other variables are exact. -/
theorem isExact_X_inr_sub {τ : Type*} {m : ℕ} (c : Fin m → MvPolynomial (τ ⊕ Fin m) k)
    (hc : ∀ j, ∃ c' : MvPolynomial τ k, rename Sum.inl c' = c j) :
    Koszul.IsExact fun j => X (.inr j) - c j := by
  classical
  intro x hx hlow
  have hfix : ∀ (θ : τ ⊕ Fin m → MvPolynomial (τ ⊕ Fin m) k),
      (∀ y, θ (.inl y) = X (.inl y)) → ∀ j, aeval θ (c j) = c j := fun θ hθ j => by
    obtain ⟨c', e⟩ := hc j
    rw [← e, aeval_rename, show θ ∘ Sum.inl = X ∘ Sum.inl from funext hθ]
    exact (AlgHom.congr_fun (rename_eq_aeval Sum.inl) c').symm
  refine ((Koszul.isExactOn_of_regular (fun j : Fin m =>
      (X (.inr j) : MvPolynomial (τ ⊕ Fin m) k) - c j) Finset.univ (fun j => (j : ℕ))
      Fin.val_injective fun r _ f hf => ?_) x (fun S hS => absurd (Finset.subset_univ S) hS)
      hx hlow).imp fun _ h => h.2
  let θ : τ ⊕ Fin m → MvPolynomial (τ ⊕ Fin m) k :=
    Sum.elim (fun y => X (.inl y)) fun j => if (j : ℕ) < r then c j else X (.inr j)
  have hker : ∀ g, g ∈ Ideal.span ((fun j => X (.inr j) - c j) ''
      {s | s ∈ Finset.univ ∧ (s : ℕ) < r}) ↔ aeval θ g = 0 := fun g => by
    rw [show (fun j => (X (.inr j) : MvPolynomial (τ ⊕ Fin m) k) - c j) ''
        {s | s ∈ Finset.univ ∧ (s : ℕ) < r} =
        (fun z => X z - θ z) '' (Sum.inr '' {s : Fin m | (s : ℕ) < r}) by
      rw [Set.image_image]
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_univ, true_and]
      refine exists_congr fun s => and_congr_right fun hs => ?_
      simp [θ, show s < r from hs]]
    refine mem_span_sub_iff _ _ (fun z hz => ?_) (fun z hz => ?_) g
    · rcases z with y | j
      · rfl
      · simp only [θ, Sum.elim_inr]
        exact if_neg fun hj => hz ⟨j, hj, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := hz
      simp only [θ, Sum.elim_inr, if_pos (show (j : ℕ) < r from hj)]
      exact hfix θ (fun _ => rfl) j
  rw [hker] at hf ⊢
  rw [map_mul, mul_eq_zero, map_sub, hfix θ (fun _ => rfl) r] at hf
  refine hf.resolve_left fun h0 => ?_
  simp only [aeval_X, θ, Sum.elim_inr, lt_irrefl, if_false, sub_eq_zero] at h0
  obtain ⟨c', e⟩ := hc r
  have h1 := congrArg (aeval (Sum.elim (fun _ => (0 : k)) fun _ => (1 : k))) h0
  rw [← e, aeval_X, aeval_rename] at h1
  have h2 := congrArg (aeval (Sum.elim (fun _ => (0 : k)) fun _ => (2 : k))) h0
  rw [← e, aeval_X, aeval_rename] at h2
  simp [Function.comp_def] at h1 h2
  rw [← h1] at h2
  exact one_ne_zero (show (1 : k) = 0 by linear_combination h2)

omit [CharZero k] in
/-- A multiple of a power of a variable lies in an ideal of powers of other variables only with
its cofactor. -/
theorem mem_span_pow_of_X_pow_mul {σ ι : Type*} (s : Set ι) (v : ι → σ) (e : ι → ℕ) {x : σ}
    (hx : ∀ i ∈ s, v i ≠ x) (d : ℕ) {f : MvPolynomial σ k}
    (h : X x ^ d * f ∈ Ideal.span ((fun i => X (R := k) (v i) ^ e i) '' s)) :
    f ∈ Ideal.span ((fun i => X (R := k) (v i) ^ e i) '' s) := by
  classical
  have himage : (fun i => X (R := k) (v i) ^ e i) '' s =
      (fun μ => monomial μ (1 : k)) '' ((fun i => Finsupp.single (v i) (e i)) '' s) := by
    rw [Set.image_image]
    simp only [X_pow_eq_monomial]
  rw [himage, mem_ideal_span_monomial_image] at h ⊢
  intro μ hμ
  obtain ⟨_, ⟨i, hi, rfl⟩, hle⟩ := h (Finsupp.single x d + μ) <| by
    rw [mem_support_iff, X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hμ
  refine ⟨_, ⟨i, hi, rfl⟩, Finsupp.single_le_iff.2 ?_⟩
  simpa [Finsupp.single_apply, (hx i hi).symm] using Finsupp.single_le_iff.1 hle

omit [CharZero k] in
/-- The power sums of a union are the sums of those of its parts. -/
theorem aeval_powerSum_unionAlphabet {T : Type*} [CommRing T] [Algebra k T] {α β M : ℕ}
    (hM : α + β ≤ M) (u : Fin α → T) (w : Fin β → T) (N : ℕ) :
    aeval (unionAlphabet M u w) (powerSumInElementary k M N) =
      aeval u (powerSumInElementary k α N) + aeval w (powerSumInElementary k β N) := by
  let Q : ∀ {r : ℕ}, (Fin r → T) → PowerSeries T := fun {r} x =>
    PowerSeries.mk fun l => (-1) ^ l * aeval x (powerSumInElementary k r l)
  have hQ : ∀ {r : ℕ} (x : Fin r → T), (alphabetPoly x : PowerSeries T) * Q x =
      PowerSeries.derivative T (alphabetPoly x : PowerSeries T) := fun {r} x => by
    have e := congrArg (PowerSeries.map (aeval x : MvPolynomial (Fin r) k →ₐ[k] T).toRingHom)
      (alphabetPoly_mul_powerSums k r)
    have hE : PowerSeries.map (aeval x : MvPolynomial (Fin r) k →ₐ[k] T).toRingHom
        (alphabetPoly (X : Fin r → MvPolynomial (Fin r) k) :
          PowerSeries (MvPolynomial (Fin r) k)) = (alphabetPoly x : PowerSeries T) := by
      rw [← Polynomial.polynomial_map_coe, map_alphabetPoly]
      congr 2
      funext l
      simp
    rw [map_mul, hE] at e
    refine Eq.trans ?_ (e.trans ?_)
    · refine congrArg _ (PowerSeries.ext fun l => ?_)
      simp [Q, PowerSeries.coeff_map]
    · ext1 l
      rw [← hE]
      simp [PowerSeries.coeff_map, PowerSeries.coeff_derivative]
  have hunit : IsUnit (alphabetPoly (unionAlphabet M u w) : PowerSeries T) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp [coeff_zero_alphabetPoly])
  have hsum : Q (unionAlphabet M u w) = Q u + Q w := by
    refine hunit.mul_left_cancel ?_
    rw [hQ, alphabetPoly_unionAlphabet u w hM, Polynomial.coe_mul, Derivation.leibniz, smul_eq_mul,
      smul_eq_mul, ← hQ u, ← hQ w]
    ring
  have e := congrArg (PowerSeries.coeff N) hsum
  simp only [Q, map_add, PowerSeries.coeff_mk, ← mul_add] at e
  exact ((isUnit_one.neg).pow N).mul_left_cancel e

/-- The rows and left entries of the middles in the closed ring. -/
def closedMiddle (k : Type) [CommRing k] (q n p : ℕ) :
    MiddleRing k (q + p) n →ₐ[k] ClosedRing k q n p :=
  middleHom
    (unionAlphabet (q + p) (fun i : Fin q => X ⟨0, i⟩) fun i : Fin p => X ⟨3, i⟩)
    (unionAlphabet (q + p) (fun i : Fin q => X ⟨0, i⟩) fun i : Fin p => X ⟨4, i⟩)
    (fun i : Fin n => X ⟨1, i⟩) fun i : Fin n => X ⟨2, i⟩

variable {q n p : ℕ}

/-- The substituted variables before the `i`th of `m'` and the `j`th of `P₂`. -/
def closedDomain (i j : ℕ) : Set (Σ x, Fin (closedColour q n p x)) :=
  {z | z.1 = 2 ∧ (z.2 : ℕ) < i ∨ z.1 = 4 ∧ (z.2 : ℕ) < j}

/-- The substitution of `m`, `P₁` for the first variables of `m'`, `P₂`. -/
def closedSubst (k : Type) [CommRing k] (i j : ℕ) :
    (Σ x, Fin (closedColour q n p x)) → ClosedRing k q n p
  | ⟨2, l⟩ => if (l : ℕ) < i then X ⟨1, l⟩ else X ⟨2, l⟩
  | ⟨4, l⟩ => if (l : ℕ) < j then X ⟨3, l⟩ else X ⟨4, l⟩
  | z => X z

omit [CharZero k] in
/-- The values of a substitution. -/
theorem closedSubst_apply (i j : ℕ) :
    (∀ l : Fin q, closedSubst (q := q) (n := n) (p := p) k i j ⟨0, l⟩ = X ⟨0, l⟩) ∧
    (∀ l : Fin n, closedSubst (q := q) (n := n) (p := p) k i j ⟨1, l⟩ = X ⟨1, l⟩) ∧
    (∀ l : Fin n, closedSubst (q := q) (n := n) (p := p) k i j ⟨2, l⟩ =
      if (l : ℕ) < i then X ⟨1, l⟩ else X ⟨2, l⟩) ∧
    (∀ l : Fin p, closedSubst (q := q) (n := n) (p := p) k i j ⟨3, l⟩ = X ⟨3, l⟩) ∧
    ∀ l : Fin p, closedSubst (q := q) (n := n) (p := p) k i j ⟨4, l⟩ =
      if (l : ℕ) < j then X ⟨3, l⟩ else X ⟨4, l⟩ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

omit [CharZero k] in
/-- The images of the alphabets under a substitution. -/
theorem aeval_closedSubst_alphabets (i j : ℕ) :
    let φ : ClosedRing k q n p →ₐ[k] ClosedRing k q n p := aeval (closedSubst k i j)
    (φ ∘ fun l : Fin q => X ⟨0, l⟩) = (fun l => X ⟨0, l⟩) ∧
    (φ ∘ fun l : Fin n => X ⟨1, l⟩) = (fun l => X ⟨1, l⟩) ∧
    (φ ∘ fun l : Fin n => X ⟨2, l⟩) =
      (fun l : Fin n => if (l : ℕ) < i then (X ⟨1, l⟩ : ClosedRing k q n p) else X ⟨2, l⟩) ∧
    (φ ∘ fun l : Fin p => X ⟨3, l⟩) = (fun l => X ⟨3, l⟩) ∧
    (φ ∘ fun l : Fin p => X ⟨4, l⟩) =
      fun l : Fin p => if (l : ℕ) < j then (X ⟨3, l⟩ : ClosedRing k q n p) else X ⟨4, l⟩ :=
  ⟨funext fun l => (aeval_X _ _).trans ((closedSubst_apply i j).1 l),
    funext fun l => (aeval_X _ _).trans ((closedSubst_apply i j).2.1 l),
    funext fun l => (aeval_X _ _).trans ((closedSubst_apply i j).2.2.1 l),
    funext fun l => (aeval_X _ _).trans ((closedSubst_apply i j).2.2.2.1 l),
    funext fun l => (aeval_X _ _).trans ((closedSubst_apply i j).2.2.2.2 l)⟩

omit [CharZero k] in
/-- The kernel of a substitution. -/
theorem mem_closedSpan_iff (i j : ℕ) (f : ClosedRing k q n p) :
    f ∈ Ideal.span ((fun z => X z - closedSubst k i j z) '' closedDomain i j) ↔
      aeval (closedSubst k i j) f = 0 := by
  refine mem_span_sub_iff _ _ (fun ⟨x, l⟩ hz => ?_) (fun ⟨x, l⟩ hz => ?_) f <;> fin_cases x <;>
    simp_all [closedDomain, closedSubst]

omit [CharZero k] in
/-- The kernels of the substitutions increase. -/
theorem closedSpan_mono {i j i' j' : ℕ} (hi : i' ≤ i) (hj : j' ≤ j) :
    Ideal.span ((fun z => (X z : ClosedRing k q n p) - closedSubst k i' j' z) ''
        closedDomain i' j') ≤
      Ideal.span ((fun z => X z - closedSubst k i j z) '' closedDomain i j) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨x, l⟩, hz, rfl⟩
  refine Ideal.subset_span ⟨⟨x, l⟩, ?_, ?_⟩ <;> fin_cases x <;>
    simp_all [closedDomain, closedSubst] <;> omega

omit [CharZero k] in
/-- The images of the right entries. -/
theorem closedMiddle_middleRight (r : Fin ((q + p) + n)) :
    closedMiddle k q n p (middleRight k (q + p) n r) = Fin.append
      (fun j => unionAlphabet (q + p) (fun i : Fin q => (X ⟨0, i⟩ : ClosedRing k q n p))
          (fun i : Fin p => X ⟨4, i⟩) j -
        unionAlphabet (q + p) (fun i : Fin q => (X ⟨0, i⟩ : ClosedRing k q n p))
          (fun i : Fin p => X ⟨3, i⟩) j)
      (fun j => X ⟨2, j⟩ - X ⟨1, j⟩) r :=
  middleHom_middleRight _ _ _ _ r

omit [CharZero k] in
/-- A row of `L`, `L'` is its own difference of `P₂`, `P₁` up to the earlier ones. -/
theorem closedMiddle_castAdd_sub_mem (j : Fin (q + p)) :
    closedMiddle k q n p (middleRight k (q + p) n (Fin.castAdd n j)) -
        (if h : (j : ℕ) < p then
          (X ⟨4, (⟨j, h⟩ : Fin p)⟩ - X ⟨3, (⟨j, h⟩ : Fin p)⟩ : ClosedRing k q n p) else 0) ∈
      Ideal.span ((fun z => X z - closedSubst k 0 j z) '' closedDomain 0 j) := by
  rw [closedMiddle_middleRight, Fin.append_left, mem_closedSpan_iff]
  obtain ⟨h₀, -, -, h₃, h₄⟩ := aeval_closedSubst_alphabets (k := k) (q := q) (n := n) (p := p) 0 j
  rw [map_sub, map_sub, unionAlphabet, unionAlphabet, ← AlgHom.coe_toRingHom,
    ← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
    map_alphabetPoly, map_alphabetPoly, map_alphabetPoly, AlgHom.coe_toRingHom, h₀, h₃, h₄,
    ← Polynomial.coeff_sub, ← mul_sub, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    Finset.sum_eq_zero fun l hl => ?_, zero_add, coeff_zero_alphabetPoly, one_mul, Nat.sub_zero,
    Polynomial.coeff_sub, coeff_succ_alphabetPoly, coeff_succ_alphabetPoly]
  · by_cases h : (j : ℕ) < p
    · simp only [dif_pos h, map_sub]
      refine sub_eq_zero.2 (congrArg₂ (· - ·) ?_ ?_)
      · exact (congrFun h₄ ⟨j, h⟩).symm
      · exact (congrFun h₃ ⟨j, h⟩).symm
    · simp [h]
  · simp only [Polynomial.coeff_sub]
    rw [show (j : ℕ) + 1 - (l + 1) = j - l by omega]
    rcases hjl : (j : ℕ) - l with _ | i
    · rw [coeff_zero_alphabetPoly, coeff_zero_alphabetPoly, sub_self, mul_zero]
    · simp only [Finset.mem_range] at hl
      simp only [coeff_succ_alphabetPoly, show i < (j : ℕ) by omega, if_true, sub_self, mul_zero]

/-- The rows of `m'` before the `i`th and those of `L` before the `j`th. -/
def closedBefore (q n p i j : ℕ) : Set (Fin ((q + p) + n)) :=
  {r | (r : ℕ) < j ∨ q + p ≤ r ∧ (r : ℕ) < q + p + i}

/-- The rows of the middles that are substituted. -/
def closedFirst (q n p : ℕ) : Finset (Fin ((q + p) + n)) :=
  Finset.univ.filter fun r => (r : ℕ) < p ∨ q + p ≤ r

/-- The order of the rows: those of `m'` first. -/
def closedOrder (q n p : ℕ) : Fin ((q + p) + n) → ℕ :=
  Fin.addCases (fun j : Fin (q + p) => n + (j : ℕ)) fun i => (i : ℕ)

omit [CharZero k] in
/-- The ideal of the substituted rows before a point is the kernel of the substitution there. -/
theorem span_closedMiddle_before (i j : ℕ) (hj : j ≤ p) :
    Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) ''
      closedBefore q n p i j) =
      Ideal.span ((fun z => X z - closedSubst k i j z) '' closedDomain i j) := by
  apply le_antisymm
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨r, hr, rfl⟩
    induction r using Fin.addCases with
    | left l =>
      replace hr : (l : ℕ) < j := by simp [closedBefore] at hr; omega
      have e := closedSpan_mono (Nat.zero_le i) hr.le
        (closedMiddle_castAdd_sub_mem (k := k) (n := n) l)
      rw [dif_pos (lt_of_lt_of_le hr hj)] at e
      refine (Submodule.sub_mem_iff_left _ ?_).1 e
      refine Ideal.subset_span ⟨⟨4, (⟨l, lt_of_lt_of_le hr hj⟩ : Fin p)⟩, Or.inr ⟨rfl, hr⟩, ?_⟩
      simp [closedSubst_apply, hr]
    | right l =>
      replace hr : (l : ℕ) < i := by simp [closedBefore] at hr; omega
      refine Ideal.subset_span ⟨⟨2, l⟩, Or.inl ⟨rfl, hr⟩, ?_⟩
      simp [closedMiddle_middleRight, closedSubst_apply, hr]
  · suffices h : ∀ l, l ≤ j → Ideal.span
        ((fun z => (X z : ClosedRing k q n p) - closedSubst k i l z) '' closedDomain i l) ≤
          Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) ''
            closedBefore q n p i j) from h j le_rfl
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro hl
      refine Ideal.span_le.2 ?_
      rintro _ ⟨⟨x, z⟩, hz, rfl⟩
      rcases hz with ⟨hx, hz⟩ | ⟨hx, hz⟩ <;> dsimp only at hx hz <;> subst hx
      · obtain ⟨z, hzn⟩ := z
        refine Ideal.subset_span ⟨Fin.natAdd (q + p) ⟨z, hzn⟩, Or.inr ?_, ?_⟩
        · simp at hz ⊢
          omega
        · simp [closedMiddle_middleRight]
          exact congrArg _
            (((closedSubst_apply (k := k) i l).2.2.1 ⟨z, hzn⟩).trans (if_pos hz)).symm
      · have hz' : (z : ℕ) < p := z.isLt
        have e := closedMiddle_castAdd_sub_mem (k := k) (q := q) (n := n) (p := p)
          ⟨(z : ℕ), by omega⟩
        rw [dif_pos hz'] at e
        have e' : _ ∈ Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) ''
            closedBefore q n p i j) :=
          ih z hz (by omega) (closedSpan_mono (Nat.zero_le i) le_rfl e)
        have hsub : closedSubst k i l ⟨4, z⟩ = X ⟨3, (⟨z, hz'⟩ : Fin p)⟩ :=
          ((closedSubst_apply i l).2.2.2.2 ⟨z, hz'⟩).trans (if_pos hz)
        show X ⟨4, (⟨z, hz'⟩ : Fin p)⟩ - closedSubst k i l ⟨4, z⟩ ∈ _
        rw [hsub]
        refine (Submodule.sub_mem_iff_right _ ?_).1 e'
        exact Ideal.subset_span ⟨Fin.castAdd n ⟨(z : ℕ), by omega⟩, by simp [closedBefore]; omega,
          rfl⟩

omit [CharZero k] in
/-- The ideal of all substituted rows. -/
theorem span_closedFirst :
    Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) '' closedFirst q n p) =
      Ideal.span ((fun z => X z - closedSubst k n p z) '' closedDomain n p) := by
  rw [← span_closedMiddle_before n p le_rfl]
  congr 2
  ext r
  induction r using Fin.addCases <;> simp [closedFirst, closedBefore]

omit [CharZero k] in
/-- Every row of the middles is killed by the substitution. -/
theorem aeval_closedSubst_middleRight (r : Fin ((q + p) + n)) :
    aeval (closedSubst k n p) (closedMiddle k q n p (middleRight k (q + p) n r)) = 0 := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := aeval_closedSubst_alphabets (k := k) (q := q) (n := n) (p := p) n p
  simp only [Fin.is_lt, if_true] at h₂ h₄
  rw [closedMiddle_middleRight]
  induction r using Fin.addCases with
  | left j =>
    rw [Fin.append_left, map_sub, unionAlphabet, unionAlphabet, ← AlgHom.coe_toRingHom,
      ← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
      map_alphabetPoly, map_alphabetPoly, map_alphabetPoly, AlgHom.coe_toRingHom, h₀, h₃, h₄,
      sub_self]
  | right j =>
    rw [Fin.append_right, map_sub]
    exact sub_eq_zero.2 ((congrFun h₂ j).trans (congrFun h₁ j).symm)

omit [CharZero k] in
/-- Every closed row is killed by the substitution. -/
theorem aeval_closedSubst_closedRow (j : Fin (p + n)) :
    aeval (closedSubst k n p) (closedRow k q n p j) = 0 := by
  obtain ⟨-, h₁, h₂, h₃, h₄⟩ := aeval_closedSubst_alphabets (k := k) (q := q) (n := n) (p := p) n p
  simp only [Fin.is_lt, if_true] at h₂ h₄
  rw [closedRow, map_sub, unionAlphabet, unionAlphabet, ← AlgHom.coe_toRingHom,
    ← Polynomial.coeff_map, ← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_mul,
    map_alphabetPoly, map_alphabetPoly, map_alphabetPoly, map_alphabetPoly, AlgHom.coe_toRingHom,
    h₁, h₂, h₃, h₄, sub_self]

omit [CharZero k] in
/-- The substituted rows are regular in their order. -/
theorem regular_closedFirst : ∀ r ∈ closedFirst q n p, ∀ f,
    closedMiddle k q n p (middleRight k (q + p) n r) * f ∈
      Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) ''
        {s | s ∈ closedFirst q n p ∧ closedOrder q n p s < closedOrder q n p r}) →
    f ∈ Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) ''
      {s | s ∈ closedFirst q n p ∧ closedOrder q n p s < closedOrder q n p r}) := by
  intro r hr f hf
  induction r using Fin.addCases with
  | left j =>
    have hj : (j : ℕ) < p := by simp [closedFirst] at hr; omega
    have hset : {s | s ∈ closedFirst q n p ∧ closedOrder q n p s <
        closedOrder q n p (Fin.castAdd n j)} =
        closedBefore q n p n j :=
      Set.ext fun s => by
        induction s using Fin.addCases <;> simp [closedFirst, closedOrder, closedBefore] <;> omega
    rw [hset, span_closedMiddle_before _ _ hj.le, mem_closedSpan_iff] at hf ⊢
    rw [map_mul, mul_eq_zero] at hf
    refine hf.resolve_left fun h0 => ?_
    have e := closedMiddle_castAdd_sub_mem (k := k) (q := q) (n := n) j
    have e' : closedMiddle k q n p (middleRight k (q + p) n (Fin.castAdd n j)) -
        (X ⟨4, (⟨j, hj⟩ : Fin p)⟩ - X ⟨3, (⟨j, hj⟩ : Fin p)⟩) ∈
          Ideal.span ((fun z => X z - closedSubst k n j z) '' closedDomain n j) := by
      rw [dif_pos hj] at e
      exact closedSpan_mono (Nat.zero_le n) le_rfl e
    rw [mem_closedSpan_iff, map_sub, h0, zero_sub, neg_eq_zero, map_sub, sub_eq_zero] at e'
    obtain ⟨-, -, -, h₃, h₄⟩ :=
      aeval_closedSubst_alphabets (k := k) (q := q) (n := n) (p := p) n j
    have e'' := ((congrFun h₄ ⟨j, hj⟩).symm.trans e').trans (congrFun h₃ ⟨j, hj⟩)
    rw [if_neg (lt_irrefl _)] at e''
    exact absurd (congrArg (fun z => ((Sigma.fst z : Fin 5) : ℕ)) (X_injective e'')) (by norm_num)
  | right i =>
    have hset : {s | s ∈ closedFirst q n p ∧ closedOrder q n p s <
        closedOrder q n p (Fin.natAdd (q + p) i)} =
        closedBefore q n p i 0 :=
      Set.ext fun s => by
        induction s using Fin.addCases <;> simp [closedFirst, closedOrder, closedBefore]
        omega
    rw [hset, span_closedMiddle_before _ _ (Nat.zero_le p), mem_closedSpan_iff] at hf ⊢
    rw [map_mul, mul_eq_zero] at hf
    refine hf.resolve_left fun h0 => ?_
    obtain ⟨-, h₁, h₂, -, -⟩ :=
      aeval_closedSubst_alphabets (k := k) (q := q) (n := n) (p := p) i 0
    rw [closedMiddle_middleRight, Fin.append_right, map_sub, sub_eq_zero] at h0
    have e := ((congrFun h₂ i).symm.trans h0).trans (congrFun h₁ i)
    rw [if_neg (lt_irrefl _)] at e
    exact absurd (congrArg (fun z => ((Sigma.fst z : Fin 5) : ℕ)) (X_injective e)) (by norm_num)

variable (k) in
/-- The closed rows are exact. -/
theorem isExact_closedRow : Koszul.IsExact (closedRow k q n p) := by
  classical
  let ρ := Fin q ⊕ Fin n ⊕ Fin p
  let h : ρ ⊕ (Fin p ⊕ Fin n) → Σ x, Fin (closedColour q n p x) :=
    Sum.elim (Sum.elim (fun i => ⟨0, i⟩) (Sum.elim (fun i => ⟨1, i⟩) fun i => ⟨3, i⟩))
      (Sum.elim (fun i => ⟨4, i⟩) fun i => ⟨2, i⟩)
  have hh : Function.Bijective h := by
    refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun ⟨x, i⟩ => ?_, ?_⟩
    · fin_cases x
      exacts [⟨.inl (.inl i), rfl⟩, ⟨.inl (.inr (.inl i)), rfl⟩, ⟨.inr (.inr i), rfl⟩,
        ⟨.inl (.inr (.inr i)), rfl⟩, ⟨.inr (.inl i), rfl⟩]
    · simp only [ρ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
      simp [Fin.sum_univ_five, closedColour]
      omega
  let φ := (rename h (R := k)).comp (unionLast k ρ p n)
  have hψ : HasDualBases (unionLast k ρ p n).toRingHom :=
    (hasDualBases_unionHom p n).adjoin unionLast_X_inl fun x => by simp [unionLast]
  have hren : HasDualBases (rename h (R := k)).toRingHom :=
    HasDualBases.of_bijective ⟨rename_injective _ hh.1, rename_surjective _ hh.2⟩
  have hφ : HasDualBases φ.toRingHom := hren.comp hψ
  let c : Fin (p + n) → MvPolynomial (ρ ⊕ Fin (p + n)) k :=
    unionAlphabet (p + n) (fun i : Fin p => X (.inl (.inr (.inr i))))
      fun i : Fin n => X (.inl (.inr (.inl i)))
  have hrow : closedRow k q n p = φ.toRingHom ∘ fun j => X (.inr j) - c j := funext fun j => by
    simp only [Function.comp_apply, map_sub, closedRow]
    refine congrArg₂ (· - ·) (rename_unionLast_X_inr h j).symm ?_
    refine Eq.trans ?_ (congrFun (map_unionAlphabet φ.toRingHom _ _) j).symm
    simp [φ, h, Function.comp_def, unionLast_X_inl]
  rw [hrow]
  refine hφ.isExact (isExact_X_inr_sub _ fun j => ?_)
  exact ⟨unionAlphabet (p + n) (fun i : Fin p => X (.inr (.inr i)))
      (fun i : Fin n => X (.inr (.inl i))) j,
    (congrFun (map_unionAlphabet (rename Sum.inl : MvPolynomial ρ k →ₐ[k]
      MvPolynomial (ρ ⊕ Fin (p + n)) k).toRingHom _ _) j).trans (by simp [c, Function.comp_def])⟩

/-- The variables of `l`, `m` and `P₁`. -/
def closedFree (q n p : ℕ) : Fin ((q + p) + n) → Σ x, Fin (closedColour q n p x) :=
  Fin.addCases (Fin.addCases (fun i => ⟨0, i⟩) fun i => ⟨3, i⟩) fun i => ⟨1, i⟩

/-- Different free variables. -/
theorem closedFree_injective : Function.Injective (closedFree q n p) := by
  intro x y e
  induction x using Fin.addCases with
  | left x => induction x using Fin.addCases <;> induction y using Fin.addCases with
    | left y => induction y using Fin.addCases <;>
        simp only [closedFree, Fin.addCases_left, Fin.addCases_right] at e <;>
        obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 e <;>
        first | exact absurd h₁ (by decide) | exact congrArg _ (congrArg _ (eq_of_heq h₂))
    | right y =>
        simp only [closedFree, Fin.addCases_left, Fin.addCases_right] at e
        exact absurd (congrArg (fun z => ((Sigma.fst z : Fin 5) : ℕ)) e) (by norm_num)
  | right x => induction y using Fin.addCases with
    | left y => induction y using Fin.addCases <;>
        simp only [closedFree, Fin.addCases_left, Fin.addCases_right] at e <;>
        exact absurd (congrArg (fun z => ((Sigma.fst z : Fin 5) : ℕ)) e) (by norm_num)
    | right y =>
        simp only [closedFree, Fin.addCases_right] at e
        exact congrArg _ (eq_of_heq (Sigma.mk.inj_iff.1 e).2)

/-- Modulo the substituted rows high powers of the free variables lie in the ideal of the left
entries. -/
theorem exists_pow_mem_closedLeft (N : ℕ) (r : Fin ((q + p) + n)) :
    ∃ e : ℕ, (X (closedFree q n p r) : ClosedRing k q n p) ^ e ∈
      Ideal.span (Set.range fun s => closedMiddle k q n p (middleLeft k (q + p) n N s)) ⊔
        Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) ''
          closedFirst q n p) := by
  set I := Ideal.span (Set.range fun s => closedMiddle k q n p (middleLeft k (q + p) n N s)) ⊔
    Ideal.span ((fun r => closedMiddle k q n p (middleRight k (q + p) n r)) '' closedFirst q n p)
  let π := Ideal.Quotient.mkₐ k I
  have hN : IsUnit ((N + 1 : ℕ) : k) := isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 N.succ_ne_zero)
  have hV : ∀ s, π (closedMiddle k q n p (middleRight k (q + p) n s)) = 0 := fun s =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (by
      rw [span_closedFirst, mem_closedSpan_iff]
      exact aeval_closedSubst_middleRight s))
  let L := π ∘ unionAlphabet (q + p) (fun i : Fin q => (X ⟨0, i⟩ : ClosedRing k q n p))
    (fun i : Fin p => X ⟨3, i⟩)
  have hL : L = π ∘ unionAlphabet (q + p) (fun i : Fin q => (X ⟨0, i⟩ : ClosedRing k q n p))
      (fun i : Fin p => X ⟨4, i⟩) := funext fun j => by
    have e := hV (Fin.castAdd n j)
    rw [closedMiddle_middleRight, Fin.append_left, map_sub, sub_eq_zero] at e
    exact e.symm
  have hm : (π ∘ fun i : Fin n => (X ⟨2, i⟩ : ClosedRing k q n p)) =
      π ∘ fun i : Fin n => X ⟨1, i⟩ := funext fun j => by
    have e := hV (Fin.natAdd (q + p) j)
    rwa [closedMiddle_middleRight, Fin.append_right, map_sub, sub_eq_zero] at e
  have hU : ∀ s, π (closedMiddle k q n p (middleLeft k (q + p) n N s)) = 0 := fun s =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left (Ideal.subset_span ⟨s, rfl⟩))
  have hLn : ∀ j, IsNilpotent (L j) := isNilpotent_of_telescopingQuotient_eq_zero hN L fun j => by
    have e := hU (Fin.castAdd n j)
    rw [middleLeft, Fin.append_left, map_telescopingQuotient, map_telescopingQuotient] at e
    simp only [Function.comp_def, closedMiddle, middleHom, aeval_X] at e
    exact (congrArg (fun a => telescopingQuotient k _ a L j) hL).trans e
  have hmn : ∀ j, IsNilpotent (π (X ⟨1, j⟩ : ClosedRing k q n p)) := fun j =>
    isNilpotent_of_telescopingQuotient_eq_zero hN (π ∘ fun i : Fin n => X ⟨1, i⟩) (fun i => by
      have e := hU (Fin.natAdd (q + p) i)
      rw [middleLeft, Fin.append_right, map_telescopingQuotient, map_telescopingQuotient] at e
      simp only [Function.comp_def, closedMiddle, middleHom, aeval_X] at e
      exact (congrArg (fun a => telescopingQuotient k _ a _ i) hm.symm).trans e) j
  obtain ⟨hl, hP⟩ := isNilpotent_of_unionAlphabet (A := ClosedRing k q n p ⧸ I) (rfl : q + p = _)
    (π ∘ fun i : Fin q => X ⟨0, i⟩) (π ∘ fun i : Fin p => X ⟨3, i⟩) fun j => by
      have e := congrFun (map_unionAlphabet (n := q + p) π.toRingHom
        (fun i : Fin q => (X ⟨0, i⟩ : ClosedRing k q n p)) fun i : Fin p => X ⟨3, i⟩) j
      exact e ▸ hLn j
  have hnil : IsNilpotent (π (X (closedFree q n p r) : ClosedRing k q n p)) := by
    induction r using Fin.addCases with
    | left r => induction r using Fin.addCases with
      | left i => simpa [closedFree] using hl i
      | right i => simpa [closedFree] using hP i
    | right i => simpa [closedFree] using hmn i
  obtain ⟨e, he⟩ := hnil
  exact ⟨e, Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [π] using he)⟩

omit [CharZero k] in
/-- The potential of the middles in the closed ring is a combination of the closed rows. -/
theorem sum_closedMiddle_add_sum_closedRow (N : ℕ) :
    ∑ r, closedMiddle k q n p (middleLeft k (q + p) n N r) *
        closedMiddle k q n p (middleRight k (q + p) n r) +
      ∑ j, -telescopingQuotient k (powerSumInElementary k (p + n) N)
          (unionAlphabet (p + n) (fun i : Fin p => (X ⟨4, i⟩ : ClosedRing k q n p))
            fun i : Fin n => X ⟨2, i⟩)
          (unionAlphabet (p + n) (fun i : Fin p => (X ⟨3, i⟩ : ClosedRing k q n p))
            fun i : Fin n => X ⟨1, i⟩) j * closedRow k q n p j = 0 := by
  simp only [neg_mul, Finset.sum_neg_distrib, closedRow, ← map_mul, ← map_sum,
    sum_middleLeft_mul_middleRight, sum_telescopingQuotient_mul_eq, map_add, map_sub]
  simp only [closedMiddle, middleHom, ← AlgHom.comp_apply, comp_aeval, aeval_X,
    aeval_powerSum_unionAlphabet le_rfl]
  ring

/-- **Cochains with values in copies of the closed ring modulo its rows are concentrated at the
empty set**, the rows of the source being those of the middles in the order `σ`. -/
theorem hasConcentratedCochains_of_closedRing {R Q M κ : Type*} [CommRing R] [CommRing Q]
    [Algebra R Q] [AddCommGroup M] [Module R M] {l : ℕ} (N : ℕ) (σ : Fin l ≃ Fin ((q + p) + n))
    (u v : Fin l → Q)
    (e : (Q →ₗ[R] M) ≃+ (κ → ClosedRing k q n p ⧸ Ideal.span (Set.range (closedRow k q n p))))
    (hu : ∀ r ψ, e (ψ ∘ₗ LinearMap.mulLeft R (u r)) = fun i =>
      Ideal.Quotient.mk _ (closedMiddle k q n p (middleLeft k (q + p) n N (σ r))) * e ψ i)
    (hv : ∀ r ψ, e (ψ ∘ₗ LinearMap.mulLeft R (v r)) = fun i =>
      Ideal.Quotient.mk _ (closedMiddle k q n p (middleRight k (q + p) n (σ r))) * e ψ i) :
    Koszul.HasConcentratedCochains R u v M := by
  classical
  choose ex hex using exists_pow_mem_closedLeft (k := k) (q := q) (n := n) (p := p) N
  let V := fun r => closedMiddle k q n p (middleRight k (q + p) n r)
  have hset : ∀ s : Set (Fin ((q + p) + n)), (fun r => V (σ r)) '' (σ ⁻¹' s) = V '' s := fun s => by
    rw [← Set.image_image V σ, Set.image_preimage_eq _ σ.surjective]
  let T₀ := (closedFirst q n p).map σ.symm.toEmbedding
  have hT₀ : (T₀ : Set (Fin l)) = σ ⁻¹' closedFirst q n p := Set.ext fun r => by simp [T₀]
  have hI : Ideal.span ((fun r => V (σ r)) '' T₀) =
      Ideal.span ((fun z => X z - closedSubst k n p z) '' closedDomain n p) := by
    rw [hT₀, hset, span_closedFirst]
  refine Koszul.hasConcentratedCochains_of_regular
    (fun r => closedMiddle k q n p (middleLeft k (q + p) n N (σ r))) (fun r => V (σ r)) _ _
    ((congrArg (· + _) (Equiv.sum_comp σ fun r =>
      closedMiddle k q n p (middleLeft k (q + p) n N r) * V r)).trans
        (sum_closedMiddle_add_sum_closedRow N))
    (isExact_closedRow k) T₀ (closedOrder q n p ∘ σ) ?_ (fun r hr f hf => ?_) (fun r => ?_)
    (fun j => ?_) (fun r => (X (closedFree q n p r) : ClosedRing k q n p) ^ ex r)
    (by simpa using Fintype.card_le_of_injective σ σ.injective) (fun r => ?_) (fun r f hf => ?_)
    u v e hu hv
  · refine Function.Injective.comp (fun x y h => ?_) σ.injective
    induction x using Fin.addCases <;> induction y using Fin.addCases <;>
      simp_all [closedOrder, Fin.ext_iff] <;> omega
  · have hs : {s | s ∈ T₀ ∧ (closedOrder q n p ∘ σ) s < (closedOrder q n p ∘ σ) r} =
        σ ⁻¹' {s | s ∈ closedFirst q n p ∧ closedOrder q n p s < closedOrder q n p (σ r)} :=
      Set.ext fun s => by simp [T₀]
    rw [hs, hset] at hf ⊢
    exact regular_closedFirst _ (by simpa [T₀] using hr) f hf
  · rw [hI, mem_closedSpan_iff]
    exact aeval_closedSubst_middleRight _
  · rw [hI, mem_closedSpan_iff]
    exact aeval_closedSubst_closedRow j
  · rw [hT₀, hset]
    refine SetLike.le_def.1 (sup_le_sup_right (Ideal.span_mono ?_) _) (hex r)
    rintro _ ⟨s, rfl⟩
    exact ⟨σ.symm s, by simp⟩
  · rw [hI] at hf ⊢
    set G := fun r => (X (closedFree q n p r) : ClosedRing k q n p) ^ ex r
    let θ := aeval (R := k) (closedSubst (q := q) (n := n) (p := p) k n p)
    have hfix : ∀ r, θ (X (closedFree q n p r)) = X (closedFree q n p r) := fun r => by
      induction r using Fin.addCases with
      | left r => induction r using Fin.addCases <;> simp [θ, closedFree, closedSubst_apply]
      | right i => simp [θ, closedFree, closedSubst_apply]
    have hmap : θ (G r * f) ∈ Ideal.span (G '' {s | s < r}) := by
      obtain ⟨f₁, h₁, f₂, h₂, e⟩ := Submodule.mem_sup.1 hf
      rw [← e, map_add, (mem_closedSpan_iff n p f₁).1 h₁, zero_add]
      have hle : Ideal.span (G '' {s | s < r}) ≤ (Ideal.span (G '' {s | s < r})).comap θ :=
        Ideal.span_le.2 <| by
          rintro _ ⟨s, hs, rfl⟩
          rw [SetLike.mem_coe, Ideal.mem_comap, map_pow, hfix]
          exact Ideal.subset_span ⟨s, hs, rfl⟩
      exact hle h₂
    rw [map_mul, map_pow, hfix] at hmap
    have key := mem_span_pow_of_X_pow_mul {s | s < r} (closedFree q n p) ex
      (fun s hs h => ne_of_lt (show s < r from hs) (closedFree_injective h)) _ hmap
    rw [← sub_add_cancel f (θ f)]
    refine Submodule.add_mem_sup ((mem_closedSpan_iff n p _).2 ?_) key
    rw [map_sub, sub_eq_zero]
    show θ f = θ (θ f)
    rw [← AlgHom.comp_apply]
    refine congrArg (fun ψ : _ →ₐ[k] _ => ψ f) (algHom_ext fun z => ?_)
    obtain ⟨x, i⟩ := z
    fin_cases x <;> simp [θ, closedSubst]
    · simp [if_pos (show (i : ℕ) < n from i.isLt), closedSubst]
    · simp [if_pos (show (i : ℕ) < p from i.isLt), closedSubst]

end FoamCat

end
