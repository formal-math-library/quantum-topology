import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.Blocks
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Classes.HeightOne

/-!
# The one-operator complex of rows over a quotient of `U(gl)`

The polynomials of degree `q * p` in the variables `x(i, a)`, `a < p`, are sliced by the weight
`∑ a` in the degrees `0, 1, p, p + 1, 2p, …`; `gl` acts on the first index and the shift
derivation and its `(p - 1)`th iterate connect the slices.

## Main definitions

* `GarsideBaxter.FiniteGeneration.RowComplex`: short exact sequences of modules realising the
  slices and the maps.

## Main statements

* `RowComplex.exists_cocycle`: the cocycles given by `p`th powers.
* `RowComplex.inc_zero_eq_sum`: the cocycles in degree zero for `q = 1`.
-/

noncomputable section

universe u

open MvPolynomial CategoryTheory Abelian Limits CentralRegular
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace GarsideBaxter.FiniteGeneration

/-- The number of derivatives leaving the `n`th slice. -/
def rowStep (p n : ℕ) : ℕ :=
  if n % 2 = 0 then 1 else p - 1

variable {k : Type u} [Field k] {m : Type} [Fintype m] [DecidableEq m]
  {H : Type u} [Ring H] [HopfAlgebra k H] {p : ℕ} [Fact p.Prime] [CharP k p]

variable (k m p) in
/-- The `n`th slice in degree `q * p`. -/
def rowPiece (q n : ℕ) : Submodule k (MvPolynomial (m × Fin p) k) :=
  homogeneousSubmodule (m × Fin p) k (q * p) ⊓
    weightedHomogeneousSubmodule k (fun z : m × Fin p => (z.2 : ℕ)) (position p n)

variable (p) in
/-- Short exact sequences `0 → Z n → T n → Z (n + 1) → 0` realising the slices of degree `q * p`,
the action by rows and the maps by the shift. -/
structure RowComplex (π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H) (q : ℕ) where
  /-- The terms. -/
  T : ℕ → ModuleCat.{u} H
  /-- The cycles. -/
  Z : ℕ → ModuleCat.{u} H
  /-- The inclusion of the cycles. -/
  i : ∀ n, Z n ⟶ T n
  /-- The map onto the next cycles. -/
  d : ∀ n, T n ⟶ Z (n + 1)
  /-- The composite is zero. -/
  w : ∀ n, i n ≫ d n = 0
  /-- The sequences are exact. -/
  shortExact : ∀ n, (ShortComplex.mk (i n) (d n) (w n)).ShortExact
  /-- The terms as polynomials. -/
  inc : ∀ n, T n →ₗ[k] MvPolynomial (m × Fin p) k
  /-- The polynomials determine the elements. -/
  inc_injective : ∀ n, Function.Injective (inc n)
  /-- The polynomials are those of the slice. -/
  range_inc : ∀ n, LinearMap.range (inc n) = rowPiece k m p q n
  /-- The Lie algebra acts by rows. -/
  inc_smul : ∀ n A x, inc n (π (UniversalEnvelopingAlgebra.ι k A) • x) =
    rowAction k m (Fin p) A (inc n x)
  /-- The maps are iterates of the shift. -/
  inc_d : ∀ n x, inc (n + 1) (i (n + 1) (d n x)) =
    (shiftDerivation k p m)^[rowStep p n] (inc n x)

variable {π : UniversalEnvelopingAlgebra k (Matrix m m k) →ₐ[k] H}

omit [Fintype m] [DecidableEq m] [Fact p.Prime] [CharP k p] in
/-- A product of an even slice and a slice is in a later slice. -/
theorem mul_mem_rowPiece {q q' j n : ℕ} {P f : MvPolynomial (m × Fin p) k}
    (hP : P ∈ rowPiece k m p q' (2 * j)) (hf : f ∈ rowPiece k m p q n) :
    P * f ∈ rowPiece k m p (q' + q) (2 * j + n) := by
  refine ⟨?_, ?_⟩
  · rw [add_mul]
    exact IsWeightedHomogeneous.mul hP.1 hf.1
  · have h := IsWeightedHomogeneous.mul hP.2 hf.2
    rw [position_two_mul_add, show j * p + position p n = position p (2 * j) + position p n by
      rw [position, position, Nat.mul_div_cancel_left j two_pos, Nat.mul_mod_right, add_zero]]
    exact h

/-- A linear map commuting with the Lie algebra is linear over a quotient of the enveloping
algebra. -/
theorem exists_hom_of_commute (hπ : Function.Surjective π) {J J' : ModuleCat.{u} H}
    (f : J →ₗ[k] J') (hf : ∀ A x, f (π (UniversalEnvelopingAlgebra.ι k A) • x) =
      π (UniversalEnvelopingAlgebra.ι k A) • f x) :
    ∃ φ : J ⟶ J', ∀ x, φ x = f x := by
  refine ⟨ModuleCat.ofHom { toFun := f, map_add' := map_add f, map_smul' := fun h x => ?_ },
    fun x => rfl⟩
  obtain ⟨a, rfl⟩ := hπ h
  show f (π a • x) = π a • f x
  rw [← lift_quotientRep π J, ← lift_quotientRep π J']
  exact lift_apply_map _ _ f (fun A y => by rw [quotientRep_apply, quotientRep_apply, hf]) a x

namespace RowComplex

variable {q : ℕ} (R : RowComplex p π q)

omit [CharP k p] in
/-- A cycle is determined by its polynomial. -/
theorem inc_i_injective (n : ℕ) : Function.Injective fun c : R.Z n => R.inc n (R.i n c) :=
  (R.inc_injective n).comp ((ModuleCat.mono_iff_injective _).1 (R.shortExact n).mono_f)

omit [CharP k p] in
/-- An element of a slice killed by the shift is a cycle. -/
theorem exists_eq_i {n : ℕ} (x : R.T n)
    (hx : (shiftDerivation k p m)^[rowStep p n] (R.inc n x) = 0) : ∃ c, R.i n c = x := by
  refine ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (R.shortExact n).exact x).1 ?_
  refine R.inc_i_injective (n + 1) ?_
  show R.inc (n + 1) (R.i (n + 1) (R.d n x)) = R.inc (n + 1) (R.i (n + 1) 0)
  rw [R.inc_d, hx, map_zero, map_zero]

omit [Fintype m] [DecidableEq m] [Fact p.Prime] in
/-- A derivation of characteristic `p` kills `p`th powers, and so do its iterates. -/
theorem iterate_pow_char_eq_zero (D : Derivation k (MvPolynomial (m × Fin p) k)
    (MvPolynomial (m × Fin p) k)) (n : ℕ) (y : MvPolynomial (m × Fin p) k) :
    D^[n + 1] (y ^ p) = 0 := by
  induction n with
  | zero => exact derivation_pow_eq_zero p D y dvd_rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- **The cocycle of a `p`th power** in an even slice. -/
theorem exists_cocycle (hπ : Function.Surjective π)
    (hι : ∀ A, Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) = 0) (j : ℕ)
    (y : MvPolynomial (m × Fin p) k) (hy : y ^ p ∈ rowPiece k m p q (2 * j)) :
    ∃ z : Bialgebra.trivialModule k H ⟶ R.Z (2 * j),
      R.inc _ (R.i _ (z (counitHom (k := k) (1 : H)))) = y ^ p := by
  obtain ⟨x, hx⟩ : ∃ x, R.inc (2 * j) x = y ^ p := by rwa [← R.range_inc] at hy
  obtain ⟨c, rfl⟩ := R.exists_eq_i x (by
    rw [hx, rowStep, if_pos (Nat.mul_mod_right 2 j)]
    exact iterate_pow_char_eq_zero _ 0 y)
  have hinv : ∀ A, π (UniversalEnvelopingAlgebra.ι k A) • c = 0 := fun A => R.inc_i_injective _ (by
    show R.inc _ (R.i _ _) = R.inc _ (R.i _ 0)
    rw [map_smul, R.inc_smul, hx, map_zero, map_zero]
    exact derivation_pow_eq_zero p _ y dvd_rfl)
  let f : Bialgebra.trivialModule k H →ₗ[k] R.Z (2 * j) :=
    (LinearMap.toSpanSingleton k _ c).comp (Bialgebra.trivialModuleEquiv k H).toLinearMap
  obtain ⟨z, hz⟩ := exists_hom_of_commute hπ f fun A t => by
    have ht : π (UniversalEnvelopingAlgebra.ι k A) • t = 0 :=
      (Bialgebra.trivialModuleEquiv k H).injective (by
        show Bialgebra.counitAlgHom k H (π (UniversalEnvelopingAlgebra.ι k A)) *
          Bialgebra.trivialModuleEquiv k H t = Bialgebra.trivialModuleEquiv k H 0
        rw [hι, zero_mul, map_zero])
    rw [ht, map_zero]
    show 0 = π (UniversalEnvelopingAlgebra.ι k A) • (Bialgebra.trivialModuleEquiv k H t • c)
    rw [smul_comm, hinv, smul_zero]
  refine ⟨z, ?_⟩
  rw [hz]
  show R.inc _ (R.i _ (Bialgebra.counitAlgHom k H 1 • c)) = _
  rw [map_one, one_smul, hx]

/-- **Multiplication by a `p`th power** maps the slices of smaller degree to later ones. -/
theorem exists_mul_hom (hπ : Function.Surjective π) {q' : ℕ} (R' : RowComplex p π q') {q'' : ℕ}
    (hq : q'' + q' = q) (j : ℕ) (y : MvPolynomial (m × Fin p) k)
    (hy : y ^ p ∈ rowPiece k m p q'' (2 * j)) (n : ℕ) :
    ∃ φ : R'.T n ⟶ R.T (2 * j + n), ∀ x, R.inc _ (φ x) = y ^ p * R'.inc n x := by
  have hmem : ∀ x, ∃ z, R.inc (2 * j + n) z = y ^ p * R'.inc n x := fun x => by
    rw [← LinearMap.mem_range, R.range_inc, ← hq]
    exact mul_mem_rowPiece hy (R'.range_inc n ▸ LinearMap.mem_range_self _ x)
  choose f hf using hmem
  let f' : R'.T n →ₗ[k] R.T (2 * j + n) :=
    { toFun := f
      map_add' := fun a b => R.inc_injective _ (by
        rw [map_add (R.inc _), hf, hf, hf, map_add, mul_add])
      map_smul' := fun c a => R.inc_injective _ (by
        rw [map_smul (R.inc _), hf, hf, RingHom.id_apply, map_smul, mul_smul_comm]) }
  obtain ⟨φ, hφ⟩ := exists_hom_of_commute hπ f' fun A x => R.inc_injective _ (by
    show R.inc _ (f _) = R.inc _ (_ • f x)
    rw [R.inc_smul, hf, hf, R'.inc_smul, Derivation.leibniz, derivation_pow_eq_zero p _ y dvd_rfl,
      smul_zero, add_zero, smul_eq_mul])
  exact ⟨φ, fun x => by rw [hφ]; exact hf x⟩

omit [CharP k p] in
/-- A monomial of a cycle in degree zero uses only the variables of index zero. -/
theorem apply_snd_eq_zero_of_mem_support (c : R.Z 0) {d : m × Fin p →₀ ℕ}
    (hd : coeff d (R.inc 0 (R.i 0 c)) ≠ 0) {z : m × Fin p} (hz : z ∈ d.support) :
    (z.2 : ℕ) = 0 := by
  have hmem : R.inc 0 (R.i 0 c) ∈ rowPiece k m p q 0 :=
    R.range_inc 0 ▸ LinearMap.mem_range_self _ _
  have h := hmem.2 hd
  rw [position, Nat.zero_div, Nat.zero_mod, zero_mul, add_zero, Finsupp.weight_apply,
    Finsupp.sum, Finset.sum_eq_zero_iff] at h
  exact (mul_eq_zero.1 (h z hz)).resolve_left (Finsupp.mem_support_iff.1 hz)

/-- **The cocycles of degree zero** are the polynomials in the `x(a, 0) ^ p`. -/
theorem exists_eq_frobeniusZero (c : R.Z 0) :
    ∃ g, R.inc 0 (R.i 0 c) = frobeniusZero k p m g := by
  classical
  set f := R.inc 0 (R.i 0 c) with hf
  have h0 : shiftDerivation k p m f = 0 := by
    have h := R.inc_d 0 (R.i 0 c)
    rw [show R.d 0 (R.i 0 c) = 0 from ConcreteCategory.congr_hom (R.w 0) c, map_zero,
      map_zero] at h
    exact h.symm
  obtain ⟨u, g, hug⟩ := exists_eq_shiftDerivation_iterate_add p h0
  have hfix : restrictVars (fun z : m × Fin p => (z.2 : ℕ) = 0) f = f :=
    MvPolynomial.ext _ _ fun d => by
      rw [coeff_restrictVars]
      split_ifs with h
      · rfl
      · exact not_not.1 fun hd =>
          h fun z hz => R.apply_snd_eq_zero_of_mem_support c (Ne.symm hd) hz
  -- the derivatives of positive order vanish without the variables of positive index
  have hD : ∀ v, restrictVars (fun z : m × Fin p => (z.2 : ℕ) = 0) (shiftDerivation k p m v) = 0 :=
    fun v => by
      rw [restrictVars_comm (fun z : m × Fin p => (z.2 : ℕ) = 0) _ 0 (fun x => ?_) v]
      · rfl
      · rw [shiftDerivation_X]
        split_ifs with h
        · simp [restrictVars]
        · exact map_zero _
  refine ⟨g, ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, p - 1 = N + 1 := ⟨p - 2, by
    have := (Fact.out : p.Prime).two_le; omega⟩
  have h := congrArg (restrictVars (fun z : m × Fin p => (z.2 : ℕ) = 0)) hug
  rw [hfix, map_add, hN, Function.iterate_succ_apply', hD, zero_add] at h
  have e : (restrictVars (fun z : m × Fin p => (z.2 : ℕ) = 0)).comp (frobeniusZero k p m) =
      frobeniusZero k p m :=
    MvPolynomial.algHom_ext fun a => by simp [frobeniusZero, restrictVars]
  rw [h]
  exact DFunLike.congr_fun e g

/-- **The cocycles of degree zero** for `q = 1` are combinations of the `x(a, 0) ^ p`. -/
theorem inc_zero_eq_sum (R₁ : RowComplex p π 1) (c : R₁.Z 0) :
    R₁.inc 0 (R₁.i 0 c) = ∑ a, coeff (Finsupp.single (a, ⟨0, (Fact.out : p.Prime).pos⟩) p)
        (R₁.inc 0 (R₁.i 0 c)) • X (a, ⟨0, (Fact.out : p.Prime).pos⟩) ^ p := by
  classical
  set f := R₁.inc 0 (R₁.i 0 c) with hf
  have hmem : f ∈ rowPiece k m p 1 0 := R₁.range_inc 0 ▸ LinearMap.mem_range_self _ _
  let z₀ : m → m × Fin p := fun a => (a, ⟨0, (Fact.out : p.Prime).pos⟩)
  obtain ⟨g, hfrob⟩ := R₁.exists_eq_frobeniusZero c
  rw [← hf] at hfrob
  refine MvPolynomial.ext _ _ fun d => ?_
  simp only [coeff_sum, coeff_smul, X_pow_eq_monomial, coeff_monomial, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hd : ∃ a, Finsupp.single (z₀ a) p = d
  · obtain ⟨a, rfl⟩ := hd
    rw [Finset.sum_eq_single a (fun b _ hb => if_neg fun h => hb
      (congrArg Prod.fst (Finsupp.single_left_injective (Fact.out : p.Prime).ne_zero h)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun a _ => if_neg fun h => hd ⟨a, h⟩]
    by_contra hcd
    apply hd
    -- a monomial of `frobeniusZero g` of degree `p` is a pure power
    have hdvd : ∀ z, p ∣ d z := by
      intro z
      have hrange : frobeniusZero k p m g ∈ (expand p :
          MvPolynomial (m × Fin p) k →ₐ[k] MvPolynomial (m × Fin p) k).range := by
        refine ⟨rename z₀ g, ?_⟩
        have e : (expand p).comp (rename z₀) = frobeniusZero k p m :=
          MvPolynomial.algHom_ext fun a => by simp [frobeniusZero, z₀]
        exact DFunLike.congr_fun e g
      obtain ⟨e, he⟩ := hrange
      by_contra hz
      exact hcd (by rw [hfrob, ← he]; exact coeff_expand_of_not_dvd (i := z) e hz)
    have hdeg : d.degree = p := by
      have h := hmem.1 hcd
      rw [one_mul] at h
      rw [Finsupp.degree_eq_weight_one]
      exact h
    obtain ⟨z, hz⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 fun h => by
      rw [h, map_zero] at hdeg
      exact (Fact.out : p.Prime).ne_zero hdeg.symm
    have hle : p ≤ d z := Nat.le_of_dvd (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hz)) (hdvd z)
    have hle' : d z ≤ p := (Finsupp.le_degree z d).trans hdeg.le
    have hz₀ : z = z₀ z.1 :=
      Prod.ext rfl (Fin.ext (R₁.apply_snd_eq_zero_of_mem_support c hcd hz))
    refine ⟨z.1, ?_⟩
    rw [← hz₀]
    ext w
    rw [Finsupp.single_apply]
    split_ifs with hw
    · subst hw; omega
    · by_contra hdw
      have h2 := Finset.sum_le_sum_of_subset (f := fun w => d w)
        (show ({z, w} : Finset (m × Fin p)) ⊆ d.support from Finset.insert_subset hz
          (Finset.singleton_subset_iff.2 (Finsupp.mem_support_iff.2 (Ne.symm hdw))))
      rw [Finset.sum_pair hw, show (∑ w ∈ d.support, d w) = d.degree from rfl, hdeg] at h2
      have := Nat.pos_of_ne_zero (Ne.symm hdw)
      omega

end RowComplex

end GarsideBaxter.FiniteGeneration
