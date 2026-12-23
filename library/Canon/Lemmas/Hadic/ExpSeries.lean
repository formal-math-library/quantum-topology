/-
Sums of families in the h-adic topology: the chosen sum, and series in the variable itself.
-/
import Canon.Hadic.Convergent
import Canon.Lemmas.Hadic.Sum
import Canon.Lemmas.Hadic.PowerSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# The chosen sum `Hadic.tsum`, and the series `∑ aₘ Xᵐ` in `k⟦X⟧`

* `Hadic.tsum_eq_finsum`: a finitely supported family has its finite sum as its chosen sum.
* `Hadic.tsum_eq_of_hasSum`: in a separated module the chosen sum of a family is its sum.
* `Hadic.tsum_eq_zero_of_forall_not_hasSum`: a family without a sum has chosen sum `0`.
* `Hadic.tsum_eq_of_eq_zero`: a family that vanishes off one index has that member as its sum.
* `Hadic.hasSum_finsum`, `Hadic.ite_finsum_tsum_eq_of_hasSum`: a finitely supported family has
  its finite sum as a sum; in a separated module, the finite sum of a finitely supported family
  and the chosen sum of any other one are the sum of the family.
* `Hadic.hasSum_C_smul_X_pow`, `Hadic.tsum_C_smul_X_pow`: in the module `k⟦X⟧` over itself the
  family `m ↦ aₘ Xᵐ`, for constants `aₘ`, has the sum `∑ aₘ Xᵐ = PowerSeries.mk a`.
* `Hadic.ringInverse_C`: the inverse-or-zero of a constant power series is the constant
  power series of the inverse-or-zero.
* `Hadic.isHausdorff_powerSeries_of_algebra`, `Hadic.hasSum_C_mul_X_pow`,
  `Hadic.hasSum_ringInverse_algebraMap_C_mul_X_pow`: for a `k`-algebra `k'` the module `k'⟦X⟧`
  over `k⟦X⟧` is separated, the family `m ↦ aₘ Xᵐ` has the sum `∑ aₘ Xᵐ` in it, and so has the
  family `m ↦ (bₘ)⁻¹ Xᵐ` of the inverses of the images of constants of `k`.
* `Hadic.hasSum_subst`: for a series `b` without constant term the family `m ↦ fₘ bᵐ` has the
  sum `f(b)`, the substitution of `b` in `f`.
* `Hadic.hasSum_matrix`: sums of families of matrices over `k⟦X⟧` are computed entrywise.
* `Hadic.hasSum_tsum_smul_pow`, `Hadic.map_tsum_smul_pow`: in a complete algebra the power
  series `∑ cₘ xᵐ` in a multiple `x` of `h` have a sum, and algebra maps commute with them.
* `Hadic.isZeroConvergent_of_X_pow_sum_smul`: a family indexed by the families `n` of natural
  numbers on a finite set whose member at `n` is a multiple of `h ^ (∑ r, n r)` tends to `0`.
* `Hadic.isUnit_one_sub_smul`, `Hadic.isUnit_of_hasSum_of_X_pow_sum_smul`: in a complete algebra
  `1 - h y` is a unit, and so is the sum of such a family that starts with `1`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k]

section Module

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- A finitely supported family has its finite sum as a sum. -/
theorem hasSum_finsum {x : ι → V} (hx : (Function.support x).Finite) :
    HasSum k x (∑ᶠ i, x i) := by
  rw [finsum_eq_sum_of_support_subset x (s := hx.toFinset) (by simp)]
  exact hasSum_of_eq_zero k hx.toFinset fun i hi => by simpa using hi

/-- A finitely supported family has its finite sum as its chosen sum. -/
theorem tsum_eq_finsum {x : ι → V} (hx : (Function.support x).Finite) :
    tsum k x = ∑ᶠ i, x i :=
  if_pos hx

/-- In a separated module, a family that has the sum `s` has `s` as its chosen sum. -/
theorem tsum_eq_of_hasSum [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V} {s : V}
    (h : HasSum k x s) : tsum k x = s := by
  by_cases hf : (Function.support x).Finite
  · exact (tsum_eq_finsum k hf).trans ((hasSum_finsum k hf).unique k h)
  · have hx : ∃! s : V, HasSum k x s := ⟨s, h, fun t ht => ht.unique k h⟩
    rw [tsum, if_neg hf, dif_pos hx]
    exact hx.exists.choose_spec.unique k h

/-- A family that has no sum has chosen sum `0`. -/
theorem tsum_eq_zero_of_forall_not_hasSum {x : ι → V} (h : ∀ s : V, ¬ HasSum k x s) :
    tsum k x = 0 := by
  rw [tsum, if_neg fun hf => h _ (hasSum_finsum k hf), dif_neg fun hx => h _ hx.exists.choose_spec]

/-- The chosen sum of a family indexed by `ℕ` that vanishes from the index `N` on is the sum
of its first `N` members. -/
theorem tsum_eq_sum_range {x : ℕ → V} (N : ℕ) (h : ∀ m, N ≤ m → x m = 0) :
    tsum k x = ∑ m ∈ Finset.range N, x m := by
  have hs : Function.support x ⊆ ↑(Finset.range N) := fun m hm => by
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hcon
    exact hm (h m (not_lt.1 hcon))
  rw [tsum_eq_finsum k ((Finset.finite_toSet _).subset hs), finsum_eq_sum_of_support_subset _ hs]

open Classical in
/-- In a separated module, a family with the sum `s` has `s` as its finite sum when it is
finitely supported, and as its chosen sum otherwise. -/
theorem ite_finsum_tsum_eq_of_hasSum [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V}
    {s : V} (h : HasSum k x s) :
    (if (Function.support x).Finite then ∑ᶠ i, x i else tsum k x) = s := by
  split_ifs with hx
  · exact (hasSum_finsum k hx).unique k h
  · exact tsum_eq_of_hasSum k h

/-- A family that vanishes off the index `i` has chosen sum `x i`. -/
theorem tsum_eq_of_eq_zero {x : ι → V} (i : ι) (h : ∀ j, j ≠ i → x j = 0) : tsum k x = x i := by
  rw [tsum_eq_finsum k ((Set.finite_singleton i).subset fun j hj => by_contra fun e => hj (h j e)),
    finsum_eq_single x i h]

end Module

section Series

section ScalarExtension

variable (k' : Type*) [CommRing k'] [Algebra k k']

/-- The multiple of a power series over a `k`-algebra `k'` by a power of the variable of `k⟦X⟧`
is its product with that power of the variable of `k'⟦X⟧`. -/
theorem X_pow_smul_eq_mul (n : ℕ) (y : k'⟦X⟧) :
    (X ^ n : k⟦X⟧) • y = (X : k'⟦X⟧) ^ n * y := by
  rw [Algebra.smul_def, map_pow]
  congr 2
  exact map_X _

/-- The power series ring over a `k`-algebra `k'` is separated in the `h`-adic topology of the
`k⟦X⟧`-modules. -/
theorem isHausdorff_powerSeries_of_algebra : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) k'⟦X⟧ :=
  (isHausdorff_span_iff (X : k⟦X⟧)).2 fun f hf => by
    ext m
    obtain ⟨y, hy⟩ := hf (m + 1)
    rw [hy, X_pow_smul_eq_mul, coeff_X_pow_mul', if_neg (Nat.not_succ_le_self m), map_zero]

/-- In `k'⟦X⟧`, as a module over `k⟦X⟧` for a `k`-algebra `k'`, the family `m ↦ aₘ Xᵐ` with
constant coefficients has the sum `∑ aₘ Xᵐ`. -/
theorem hasSum_C_mul_X_pow (a : ℕ → k') :
    HasSum k (fun m : ℕ => (C (a m) : k'⟦X⟧) * (X : k'⟦X⟧) ^ m) (PowerSeries.mk a) := by
  intro n
  refine ⟨Finset.range n, fun G hG => ?_⟩
  obtain ⟨y, hy⟩ := (exists_eq_X_pow_smul_iff
    (f := PowerSeries.mk a - ∑ m ∈ G, (C (a m) : k'⟦X⟧) * (X : k'⟦X⟧) ^ m) (n := n)).2
    fun j hj => by
      have hjG : j ∈ G := hG (Finset.mem_range.2 hj)
      simp only [map_sub, coeff_mk, map_sum, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd hjG h)]
      simp
  exact ⟨y, by rw [X_pow_smul_eq_mul]; exact hy⟩

end ScalarExtension

/-- In `k⟦X⟧`, the family `m ↦ aₘ Xᵐ` with constant coefficients has the sum `∑ aₘ Xᵐ`. -/
theorem hasSum_C_smul_X_pow (a : ℕ → k) :
    HasSum k (fun m : ℕ => (C (a m) : k⟦X⟧) • (X : k⟦X⟧) ^ m) (PowerSeries.mk a) :=
  hasSum_C_mul_X_pow k k a

/-- In `k⟦X⟧`, the chosen sum of the family `m ↦ aₘ Xᵐ` is the power series `∑ aₘ Xᵐ`. -/
theorem tsum_C_smul_X_pow (a : ℕ → k) :
    tsum k (fun m : ℕ => (C (a m) : k⟦X⟧) • (X : k⟦X⟧) ^ m) = PowerSeries.mk a :=
  tsum_eq_of_hasSum k (hasSum_C_smul_X_pow k a)

/-- The inverse-or-zero of a constant power series is the constant series of the
inverse-or-zero of the constant. -/
theorem ringInverse_C (a : k) : Ring.inverse (C a : k⟦X⟧) = C (Ring.inverse a) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h1 : (C (u : k) : k⟦X⟧) =
        ((Units.map (C : k →+* k⟦X⟧).toMonoidHom u : k⟦X⟧ˣ) : k⟦X⟧) := rfl
    rw [Ring.inverse_unit, h1, Ring.inverse_unit, ← map_inv]
    rfl
  · rw [Ring.inverse_non_unit _ ha, map_zero]
    refine Ring.inverse_non_unit _ fun h => ha ?_
    have := isUnit_iff_constantCoeff.1 h
    simpa using this

/-- In `k'⟦X⟧`, as a module over `k⟦X⟧` for a `k`-algebra `k'`, the family `m ↦ (bₘ)⁻¹ Xᵐ`, with
the inverse-or-zero of the images in `k'⟦X⟧` of the constants `bₘ` of `k`, has as its sum the
power series whose coefficients are the inverse-or-zero of the images of the `bₘ` in `k'`. -/
theorem hasSum_ringInverse_algebraMap_C_mul_X_pow (k' : Type*) [CommRing k'] [Algebra k k']
    (b : ℕ → k) :
    HasSum k (fun m : ℕ => Ring.inverse (algebraMap k⟦X⟧ k'⟦X⟧ (C (b m))) * (X : k'⟦X⟧) ^ m)
      (PowerSeries.mk fun m => Ring.inverse (algebraMap k k' (b m))) := by
  have h : ∀ m : ℕ, Ring.inverse (algebraMap k⟦X⟧ k'⟦X⟧ (C (b m))) =
      C (Ring.inverse (algebraMap k k' (b m))) := fun m => by
    rw [← ringInverse_C]
    congr 1
    exact map_C _ _
  simp only [h]
  exact hasSum_C_mul_X_pow k k' _

/-- The coefficients of the powers of a series without constant term vanish below the
exponent. -/
theorem coeff_pow_eq_zero_of_lt {b : k⟦X⟧} (hb : constantCoeff b = 0) {j d : ℕ} (h : j < d) :
    coeff j (b ^ d) = 0 := by
  obtain ⟨c, rfl⟩ := X_dvd_iff.2 hb
  rw [mul_pow, coeff_X_pow_mul']
  simp [Nat.not_le.2 h]

/-- In `k⟦X⟧`, for a series `b` without constant term, the family `m ↦ fₘ bᵐ` has the sum
`f(b)`, the series `f` with `b` substituted for the variable. -/
theorem hasSum_subst (f : k⟦X⟧) {b : k⟦X⟧} (hb : constantCoeff b = 0) :
    HasSum k (fun m : ℕ => (C (coeff m f) : k⟦X⟧) • b ^ m) (f.subst b) := by
  intro n
  refine ⟨Finset.range n, fun G hG => ?_⟩
  refine exists_eq_X_pow_smul_iff.2 fun j hj => ?_
  rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' hb), map_sum, sub_eq_zero]
  rw [finsum_eq_sum_of_support_subset (s := G)]
  · refine Finset.sum_congr rfl fun d _ => ?_
    simp [coeff_C_mul]
  · intro d hd
    by_contra hdG
    refine hd ?_
    have hjd : j < d := by
      by_contra hcon
      exact hdG (hG (Finset.mem_range.2 (by omega)))
    simp [coeff_pow_eq_zero_of_lt k hb hjd]

end Series

section Matrix

variable {n : Type*} [Fintype n]

/-- A family of matrices over `k⟦X⟧` has the sum `s` as soon as every family of entries has
the entry of `s` as a sum. -/
theorem hasSum_matrix {ι : Type*} {x : ι → Matrix n n k⟦X⟧} {s : Matrix n n k⟦X⟧}
    (h : ∀ i j, HasSum k (fun a => x a i j) (s i j)) : HasSum k x s := by
  classical
  intro N
  choose F hF using fun i j => h i j N
  refine ⟨Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => F i j, fun G hG => ?_⟩
  have hsub : ∀ i j, F i j ⊆ G := fun i j => by
    refine Finset.Subset.trans ?_ hG
    intro a ha
    exact Finset.mem_biUnion.2
      ⟨i, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, ha⟩⟩
  choose y hy using fun i j => hF i j G (hsub i j)
  refine ⟨Matrix.of y, ?_⟩
  ext i j
  rw [Matrix.sub_apply, Matrix.sum_apply, hy i j]
  rfl

end Matrix

section Powers

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- A power series family `m ↦ cₘ xᵐ` in a multiple `x` of `h` is `0`-convergent. -/
theorem isZeroConvergent_smul_pow (c : ℕ → k⟦X⟧) {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    IsZeroConvergent k fun m : ℕ => c m • x ^ m := by
  obtain ⟨y, rfl⟩ := hx
  rw [isZeroConvergent_iff]
  intro n
  refine ⟨Finset.range n, fun m hm => ?_⟩
  have hnm : n ≤ m := by simpa using hm
  refine ⟨((X : k⟦X⟧) ^ (m - n) * c m) • y ^ m, ?_⟩
  rw [smul_pow, smul_smul, smul_smul, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hnm, mul_comm]

/-- In a complete algebra, a power series family `m ↦ cₘ xᵐ` in a multiple `x` of `h` has its
chosen sum as a sum. -/
theorem hasSum_tsum_smul_pow [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (c : ℕ → k⟦X⟧)
    {x : A} (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    HasSum k (fun m : ℕ => c m • x ^ m) (tsum k fun m : ℕ => c m • x ^ m) := by
  obtain ⟨s, hs⟩ := (isZeroConvergent_smul_pow k c hx).exists_hasSum k
  rwa [tsum_eq_of_hasSum k hs]

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B]

/-- An algebra map from a complete algebra to a separated one commutes with the sums of power
series in a multiple of `h`. -/
theorem map_tsum_smul_pow [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] (φ : A →ₐ[k⟦X⟧] B) (c : ℕ → k⟦X⟧) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    φ (tsum k fun m : ℕ => c m • x ^ m) = tsum k fun m : ℕ => c m • φ x ^ m := by
  have h := (hasSum_tsum_smul_pow k c hx).map k φ.toLinearMap
  simp only [AlgHom.toLinearMap_apply, map_smul, map_pow] at h
  exact (tsum_eq_of_hasSum k h).symm

end Powers

section MultiIndex

variable {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- In a complete module a `0`-convergent family has its chosen sum as a sum. -/
theorem IsZeroConvergent.hasSum_tsum [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V] {x : ι → V}
    (hx : IsZeroConvergent k x) : HasSum k x (tsum k x) := by
  obtain ⟨s, hs⟩ := hx.exists_hasSum k
  rwa [tsum_eq_of_hasSum k hs]

/-- A family indexed by the families `n` of natural numbers on `Fin l` whose member at `n` is a
multiple of `h ^ (∑ r, n r)` is `0`-convergent. -/
theorem isZeroConvergent_of_X_pow_sum_smul {l : ℕ} {x : (Fin l → ℕ) → V}
    (h : ∀ n, ∃ y : V, x n = (X ^ (∑ r, n r) : k⟦X⟧) • y) : IsZeroConvergent k x := by
  intro N
  have hfin : {n : Fin l → ℕ | ∀ r, n r < N}.Finite :=
    (Fintype.piFinset fun _ : Fin l => Finset.range N).finite_toSet.subset fun n hn => by
      simpa using hn
  refine hfin.subset fun n hn => ?_
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_forall, not_lt] at hcon
  obtain ⟨r, hr⟩ := hcon
  obtain ⟨y, hy⟩ := h n
  have hle : N ≤ ∑ r, n r :=
    hr.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  refine hn ⟨(X ^ (∑ r, n r - N) : k⟦X⟧) • y, ?_⟩
  rw [hy, smul_smul, ← pow_add, Nat.add_sub_cancel' hle]

/-- A linear map to a separated module sends the sum of a family indexed by `ℕ` whose images
vanish from the index `N` on to the sum of the first `N` images. -/
theorem HasSum.map_eq_sum_range {W : Type*} [AddCommGroup W] [Module k⟦X⟧ W]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) W] {x : ℕ → V} {s : V} (hx : HasSum k x s)
    (f : V →ₗ[k⟦X⟧] W) (N : ℕ) (h : ∀ m, N ≤ m → f (x m) = 0) :
    f s = ∑ m ∈ Finset.range N, f (x m) :=
  (hx.map k f).unique k
    (hasSum_of_eq_zero k (Finset.range N) fun m hm => h m (by simpa using hm))

end MultiIndex

section Units

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The product of a list of multiples `a • b` is the product of the scalars times the product
of the elements. -/
theorem list_prod_map_smul (l : List (k⟦X⟧ × A)) :
    (l.map fun p => p.1 • p.2).prod = (l.map Prod.fst).prod • (l.map Prod.snd).prod := by
  induction l with
  | nil => simp
  | cons p l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, smul_mul_smul_comm]

/-- The product, in reverse order, of a family of multiples `a r • b r` is the product of the
scalars times the product of the elements in reverse order. -/
theorem prod_reverse_ofFn_smul {l : ℕ} (a : Fin l → k⟦X⟧) (b : Fin l → A) :
    (List.ofFn fun r => a r • b r).reverse.prod = (∏ r, a r) • (List.ofFn b).reverse.prod := by
  have h := list_prod_map_smul k ((List.ofFn fun r => (a r, b r)).reverse)
  simp only [List.map_reverse, List.map_ofFn] at h
  have h1 : ((fun p : k⟦X⟧ × A => p.1 • p.2) ∘ fun r => (a r, b r)) = fun r => a r • b r := rfl
  have h2 : (Prod.fst ∘ fun r => (a r, b r)) = a := rfl
  have h3 : (Prod.snd ∘ fun r => (a r, b r)) = b := rfl
  have hR : (List.ofFn a).reverse.prod = ∏ r, a r := by rw [List.prod_reverse, List.prod_ofFn]
  rw [h1, h2, h3, hR] at h
  exact h

/-- In a complete algebra `1 - h y` is a unit: its inverse is the geometric series. -/
theorem isUnit_one_sub_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (y : A) :
    IsUnit (1 - (X : k⟦X⟧) • y) := by
  obtain ⟨s, hs⟩ := (isZeroConvergent_smul_pow k (fun _ => (1 : k⟦X⟧))
    (x := (X : k⟦X⟧) • y) ⟨y, rfl⟩).exists_hasSum k
  simp only [one_smul] at hs
  have htel : HasSum k (fun m : ℕ => ((X : k⟦X⟧) • y) ^ m - ((X : k⟦X⟧) • y) ^ (m + 1)) 1 := by
    intro N
    refine ⟨Finset.range N, fun G hG => ?_⟩
    obtain ⟨u, hu⟩ := exists_sum_eq_smul k (n := N)
      (x := fun m : ℕ => ((X : k⟦X⟧) • y) ^ m - ((X : k⟦X⟧) • y) ^ (m + 1)) (G \ Finset.range N)
      fun m hm => by
        have hNm : N ≤ m := by simpa using (Finset.mem_sdiff.1 hm).2
        refine ⟨(X ^ (m - N) : k⟦X⟧) • y ^ m - (X ^ (m + 1 - N) : k⟦X⟧) • y ^ (m + 1), ?_⟩
        rw [smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add, Nat.add_sub_cancel' hNm,
          Nat.add_sub_cancel' (hNm.trans (Nat.le_succ m)), smul_pow, smul_pow]
    refine ⟨y ^ N - u, ?_⟩
    rw [← Finset.sum_sdiff hG, hu, Finset.sum_range_sub', pow_zero, smul_sub, ← smul_pow]
    abel
  have h1 := hs.sub k (hs.map k (LinearMap.mulLeft k⟦X⟧ ((X : k⟦X⟧) • y)))
  have h2 := hs.sub k (hs.map k (LinearMap.mulRight k⟦X⟧ ((X : k⟦X⟧) • y)))
  have e1 : (1 - (X : k⟦X⟧) • y) * s = 1 := by
    rw [sub_mul, one_mul]
    refine HasSum.unique k ?_ htel
    convert h1 using 2 <;> simp [pow_succ']
  have e2 : s * (1 - (X : k⟦X⟧) • y) = 1 := by
    rw [mul_sub, mul_one]
    refine HasSum.unique k ?_ htel
    convert h2 using 2 <;> simp [pow_succ]
  exact ⟨⟨1 - (X : k⟦X⟧) • y, s, e1, e2⟩, rfl⟩

/-- In a complete algebra, the sum of a family indexed by the families `n` of natural numbers
on `Fin l`, whose member at `n = 0` is `1` and whose member at `n` is a multiple of
`h ^ (∑ r, n r)`, is a unit. -/
theorem isUnit_of_hasSum_of_X_pow_sum_smul [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {l : ℕ}
    {x : (Fin l → ℕ) → A} {s : A} (hs : HasSum k x s) (h0 : x 0 = 1)
    (h : ∀ n, ∃ y : A, x n = (X ^ (∑ r, n r) : k⟦X⟧) • y) : IsUnit s := by
  classical
  obtain ⟨F, hF⟩ := hs 1
  obtain ⟨y, hy⟩ := hF (insert 0 F) (Finset.subset_insert 0 F)
  obtain ⟨u, hu⟩ := exists_sum_eq_smul k (n := 1) (x := x) ((insert 0 F).erase 0) fun n hn => by
    have hn0 : n ≠ 0 := (Finset.mem_erase.1 hn).1
    obtain ⟨r, hr⟩ : ∃ r, n r ≠ 0 := by
      by_contra hcon
      exact hn0 (funext fun r => not_not.1 fun hr => hcon ⟨r, hr⟩)
    refine exists_eq_smul_of_le k (n := ∑ r, n r) ?_ (h n)
    exact (Nat.one_le_iff_ne_zero.2 hr).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 F), h0, hu, pow_one] at hy
  have hs' : s = 1 - (X : k⟦X⟧) • (-(u + y)) := by
    rw [smul_neg, sub_neg_eq_add, smul_add, ← hy]
    abel
  rw [hs']
  exact isUnit_one_sub_smul k _

end Units

end Hadic
