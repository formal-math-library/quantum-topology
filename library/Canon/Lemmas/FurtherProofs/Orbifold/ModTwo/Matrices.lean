/-
Matrices of functions of the generators at two ends.
-/
import Canon.Lemmas.Algebra.HomotopicInvolution
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.Boundary

/-!
# Matrices modulo two

A function modulo two of the generators at all ends is a matrix if all ends but two have a single
generator.  Its boundary is given by products with the differentials of these two ends.  Boundaries
of functions of three ends are paired with a cycle at the third one.

## Main definition

* `FurtherProofs.Orbifold.ModTwoSlice.IsHomotopic τ m m'`: homotopic matrices.

## Main results

* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.of_boundary`: **boundaries of matrices**.
* `FurtherProofs.Orbifold.ModTwoSlice.EndFunction.isHomotopic_sum`: functions of three ends.
* `FurtherProofs.Orbifold.ModTwoSlice.IsExact.of_isHomotopic`: **exactness** from homotopies.
-/

open Finsupp Function Matrix

noncomputable section

namespace FurtherProofs.Orbifold.ModTwoSlice

open QuaternionBundle.Ends (lossParity)

variable {A A' K : ModTwoSlice} {τ : Equiv.Perm A.Generator}

/-- The matrices `m` and `m'` are homotopic, by a homotopy which does not see the permutation `τ` of
the source. -/
def IsHomotopic (τ : Equiv.Perm A.Generator) (m m' : Matrix A.Generator A.Generator (ZMod 2)) :
    Prop :=
  ∃ b : Matrix A.Generator A.Generator (ZMod 2), b.submatrix τ id = b ∧
    m + m' = A.differential * b + b * A.differential

theorem IsHomotopic.trans {m m' m'' : Matrix A.Generator A.Generator (ZMod 2)}
    (h : IsHomotopic τ m m') (h' : IsHomotopic τ m' m'') : IsHomotopic τ m m'' := by
  obtain ⟨b, hb, h1⟩ := h
  obtain ⟨b', hb', h2⟩ := h'
  refine ⟨b + b', congrArg₂ (· + ·) hb hb', ?_⟩
  rw [mul_add, add_mul, add_add_add_comm, ← h1, ← h2, add_assoc, ← add_assoc m',
    ZModModule.add_self, zero_add]

/-- The linear map with the given matrix. -/
private def linear {X Y : Type*} [Fintype X] [Finite Y] (m : Matrix X Y (ZMod 2)) :
    (X →₀ ZMod 2) →ₗ[ZMod 2] Y →₀ ZMod 2 :=
  (linearEquivFunOnFinite (ZMod 2) (ZMod 2) Y).symm.toLinearMap ∘ₗ vecMulLinear m ∘ₗ lcoeFun

/-- **Exactness** from a factorisation of `l + l τ`, where the identity is homotopic to a
combination of `l` and `l τ`. -/
theorem IsExact.of_isHomotopic (hA' : A'.IsExact) (hτ : Involutive τ) (hτ' : ∀ s, τ s ≠ s)
    (hd : ∀ s t, A.differential (τ s) (τ t) = A.differential s t)
    (hdd : ∀ s, ∃ c : ZMod 2, A.boundary (A.boundary (single s 1)) = single s c)
    {f : Matrix A.Generator A'.Generator (ZMod 2)} {g : Matrix A'.Generator A.Generator (ZMod 2)}
    {l : Matrix A.Generator A.Generator (ZMod 2)}
    (hf : A.differential * f + f * A'.differential = 0)
    (hg : A'.differential * g + g * A.differential = 0) (hfτ : f.submatrix τ id = f)
    (hgf : IsHomotopic τ (f * g) (l + l.submatrix τ id)) {c c' : ZMod 2}
    (hl : IsHomotopic 1 (c • l + c' • l.submatrix τ id) 1) : A.IsExact := by
  obtain ⟨h, hhτ, hh⟩ := hgf
  obtain ⟨k, -, hk⟩ := hl
  replace hf := eq_of_sub_eq_zero ((ZModModule.sub_eq_add _ _).trans hf)
  replace hg := eq_of_sub_eq_zero ((ZModModule.sub_eq_add _ _).trans hg)
  replace hh : f * g = l + l.submatrix τ id + (h * A.differential + A.differential * h) := by
    rw [add_comm (h * _), ← hh, add_comm, add_assoc, ZModModule.add_self, add_zero]
  have h1 {X Y : Type} [Fintype X] [Finite Y] (m : Matrix X Y (ZMod 2)) (v) :
      ⇑(linear m v) = v ᵥ* m := rfl
  have h2 (N : ModTwoSlice) (v : N.Generator →₀ ZMod 2) :
      ⇑(N.boundary v) = v ᵥ* N.differential := by
    ext t
    simp [boundary, linearCombination_apply, Finsupp.sum_fintype, vecMul, dotProduct]
  have h3 (v : A.Generator →₀ ZMod 2) : ⇑(v.mapDomain τ) = v ∘ τ.symm :=
    funext fun s => mapDomain_equiv_apply ..
  have h4 {Z : Type} (m : Matrix A.Generator Z (ZMod 2)) (v : A.Generator → ZMod 2) :
      (v ∘ τ.symm) ᵥ* m = v ᵥ* m.submatrix τ id := (submatrix_vecMul_equiv m v τ id).symm
  have h5 : A.differential.submatrix τ id = A.differential.submatrix id τ.symm := by
    ext s t
    simpa using hd s (τ.symm t)
  refine FreeTwoGroup.ker_le_range_of_homotopic (e := A'.boundary) (f := linear f) (g := linear g)
    (h := linear h) (k := linear k) (l := linear l) (c := c) (c' := c') hτ hτ' (fun v => ?_) hdd
    (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) (fun v => ?_) hA' <;>
      refine DFunLike.coe_injective ?_ <;>
        simp only [h1, h2, h3, h4, coe_add, coe_smul, vecMul_vecMul, hf, hg, hfτ, hhτ, hh,
          ← vecMul_smul, ← vecMul_add]
  · rw [h5]
    rfl
  · rw [add_comm (k * _), ← hk, add_comm, vecMul_add _ 1, vecMul_one, add_comm]

variable {κ : Type*} {N : κ → ModTwoSlice} {ε : κ → ℝ} {i j k : κ}

/-- The part of the boundary at one end.  The generators are `q s` if that at this end is `s`. -/
private theorem lossParity_apply (hA : N i = A) {q : A.Generator → ∀ e, (N e).Generator}
    (h : ∀ s, q s i ≍ s) (h' : ∀ e, e = i ∨ ∀ s u, q s e = q u e) (b : EndFunction N)
    (s : A.Generator) : lossParity ε (fun k => (N k).differential) b (q s) i =
      ∑ u, (if 0 < ε i then A.differential u s else A.differential s u) * b (q u) := by
  classical
  subst hA
  simp only [heq_eq_eq] at h
  refine (finsum_eq_sum_of_fintype _).trans (Finset.sum_congr rfl fun u _ => ?_)
  rw [h, show update (q s) i u = q u from
    update_eq_iff.2 ⟨(h u).symm, fun e he => (h' e).resolve_left he _ _⟩]

namespace EndFunction

variable [Fintype κ]

/-- **Boundaries of matrices.**  All ends but `i` and `k` have a single generator, and `p s t` are
the generators at all ends if those at `i` and `k` are `s` and `t`. -/
theorem of_boundary (hi : ε i = -1) (hk : ε k = 1) (hA : N i = A) (hA' : N k = A')
    (h : ∀ e, e = i ∨ e = k ∨ Subsingleton (N e).Generator)
    {p : A.Generator → A'.Generator → ∀ e, (N e).Generator} (hpi : ∀ s t, p s t i ≍ s)
    (hpk : ∀ s t, p s t k ≍ t) (b : EndFunction N) :
    of (fun s t => boundary ε b (p s t)) =
      A.differential * of (fun s t => b (p s t)) + of (fun s t => b (p s t)) * A'.differential := by
  have hik : i ≠ k := fun h => by norm_num [h ▸ hk] at hi
  ext s t
  refine (Fintype.sum_eq_add i k hik fun e he => ?_).trans (congrArg₂ (· + ·) ?_ ?_)
  · have := ((h e).resolve_left he.1).resolve_left he.2
    refine (finsum_congr fun u => ?_).trans finsum_zero
    simp [Subsingleton.elim u (p s t e), differential_self]
  · refine (lossParity_apply (q := fun s => p s t) hA (hpi · t) (fun e => ?_) b s).trans ?_
    · rcases h e with h | rfl | _
      exacts [.inl h, .inr fun s u => eq_of_heq ((hpk s t).trans (hpk u t).symm),
        .inr fun s u => Subsingleton.elim _ _]
    · simp [hi, Matrix.mul_apply]
  · refine (lossParity_apply (q := p s) hA' (hpk s) (fun e => ?_) b t).trans ?_
    · rcases h e with rfl | h | _
      exacts [.inr fun t u => eq_of_heq ((hpi s t).trans (hpi s u).symm), .inl h,
        .inr fun s u => Subsingleton.elim _ _]
    · simp [hk, Matrix.mul_apply, mul_comm]

/-- Functions whose sum is the boundary of a function of two ends are **homotopic**. -/
theorem isHomotopic (hi : ε i = -1) (hk : ε k = 1) (hA : N i = A) (hA' : N k = A)
    (h : ∀ e, e = i ∨ e = k ∨ Subsingleton (N e).Generator)
    {p : A.Generator → A.Generator → ∀ e, (N e).Generator} (hpi : ∀ s t, p s t i ≍ s)
    (hpk : ∀ s t, p s t k ≍ t) {c c' b : EndFunction N} (hb : c + c' = boundary ε b)
    (hτ : ∀ s t, b (p (τ s) t) = b (p s t)) :
    IsHomotopic τ (of fun s t => c (p s t)) (of fun s t => c' (p s t)) :=
  ⟨of fun s t => b (p s t), Matrix.ext hτ, (of_boundary hi hk hA hA' h hpi hpk b).symm ▸ hb ▸ rfl⟩

/-- Functions of three ends whose sum is a boundary, paired with a cycle `c` at the end `j`. -/
theorem isHomotopic_sum (hi : ε i = -1) (hk : ε k = 1) (hA : N i = A) (hA' : N k = A) (hK : N j = K)
    (hij : i ≠ j) (hkj : k ≠ j) (h : ∀ e, e = i ∨ e = k ∨ e = j)
    {p : A.Generator → A.Generator → K.Generator → ∀ e, (N e).Generator}
    (hpi : ∀ s t n, p s t n i ≍ s) (hpk : ∀ s t n, p s t n k ≍ t) (hpj : ∀ s t n, p s t n j ≍ n)
    {l l' b : EndFunction N} (hb : l + l' = boundary ε b) {c : K.Generator → ZMod 2}
    (hc : ∀ m, ∑ n, (if 0 < ε j then K.differential m n else K.differential n m) * c n = 0) :
    IsHomotopic 1 (∑ n, c n • of fun s t => l (p s t n))
      (∑ n, c n • of fun s t => l' (p s t n)) := by
  classical
  have hik : i ≠ k := fun h => by norm_num [h ▸ hk] at hi
  have h0 : (Finset.univ : Finset κ) = {i, k, j} := by
    ext e
    simpa using h e
  have h1 (s t n) : l (p s t n) + l' (p s t n) = ∑ u, A.differential s u * b (p u t n) +
      (∑ u, A.differential u t * b (p s u n) +
        ∑ m, (if 0 < ε j then K.differential m n else K.differential n m) * b (p s t m)) := by
    refine (congrFun hb _).trans ((Finset.sum_congr h0 fun _ _ => rfl).trans ?_)
    rw [Finset.sum_insert (by simp [hik, hij]), Finset.sum_pair hkj]
    refine congrArg₂ (· + ·) ?_ (congrArg₂ (· + ·) ?_ ?_)
    · refine (lossParity_apply (q := fun s => p s t n) hA (hpi · t n) (fun e => ?_) b s).trans
        (by simp [hi])
      rcases h e with h | rfl | rfl
      exacts [.inl h, .inr fun s u => eq_of_heq ((hpk s t n).trans (hpk u t n).symm),
        .inr fun s u => eq_of_heq ((hpj s t n).trans (hpj u t n).symm)]
    · refine (lossParity_apply (q := fun t => p s t n) hA' (hpk s · n) (fun e => ?_) b t).trans
        (by simp [hk])
      rcases h e with rfl | h | rfl
      exacts [.inr fun t u => eq_of_heq ((hpi s t n).trans (hpi s u n).symm), .inl h,
        .inr fun t u => eq_of_heq ((hpj s t n).trans (hpj s u n).symm)]
    · refine lossParity_apply (q := p s t) hK (hpj s t) (fun e => ?_) b n
      rcases h e with rfl | rfl | h
      exacts [.inr fun n u => eq_of_heq ((hpi s t n).trans (hpi s t u).symm),
        .inr fun n u => eq_of_heq ((hpk s t n).trans (hpk s t u).symm), .inl h]
  refine ⟨∑ n, c n • of fun s t => b (p s t n), rfl, ?_⟩
  ext s t
  have h2 : ∑ n, ∑ m, c n * ((if 0 < ε j then K.differential m n else K.differential n m) *
      b (p s t m)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← zero_mul (b (p s t m)), ← hc m, Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, of_apply,
    smul_eq_mul, ← Finset.sum_add_distrib, ← mul_add, h1]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, h2, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_ <;> rw [Finset.sum_comm] <;>
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun n _ => by ring

/-- Cycles at a single end. -/
theorem sum_eq_zero (hK : N j = K) (h : ∀ e, e = j) {q : K.Generator → ∀ e, (N e).Generator}
    (hq : ∀ n, q n j ≍ n) {c : EndFunction N} (hc : boundary ε c = 0) (m : K.Generator) :
    ∑ n, (if 0 < ε j then K.differential n m else K.differential m n) * c (q n) = 0 :=
  (lossParity_apply hK hq (fun e => .inl (h e)) c m).symm.trans
    ((Fintype.sum_eq_single j fun e he => absurd (h e) he).symm.trans (congrFun hc (q m)))

end EndFunction

end FurtherProofs.Orbifold.ModTwoSlice
