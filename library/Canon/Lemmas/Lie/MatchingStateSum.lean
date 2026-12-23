import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# State sums over a perfect matching

A perfect matching of the slots of a multilinear map `m` gives a state sum: colour the matched
pairs by an index set, put `u i` in one slot and `v i` in the other slot of a pair of colour `i`,
and sum the values of `m` over the colourings. The sum depends on the families `u`, `v` through
the tensor `∑ i, u i ⊗ v i` only (`MultilinearMap.sum_filter_matching` expands it in a basis).

For a basis and its dual basis with respect to a nondegenerate bilinear form, that tensor does
not depend on the basis. Hence the ordered products of Kontsevich's construction of the weight
of a chord diagram, summed over the colourings of the chords, do not depend on the basis
(`LinearMap.BilinForm.sum_filter_prod_ofFn_dualBasis_eq`).

`Finset.sum_filter_pair_eq_sum_comp` rewrites a sum over the colourings of the points that are
constant on the pairs as a sum over the colourings of a set of names of the pairs.
`Finset.sum_filter_pair_prod_ofFn_add` is the multiplicativity of the state sum of ordered
products: a matching followed by another one gives the product of the two sums.
`LinearMap.BilinForm.sum_filter_prod_ofFn_dualBasis_smul` is the effect of rescaling the form.
-/

open Finset

namespace MultilinearMap

variable {K L M P ι ι' : Type*} [Field K] [AddCommGroup L] [Module K L] [AddCommGroup M]
  [Module K M] [Fintype P] [DecidableEq P] [Fintype ι] [Fintype ι'] [DecidableEq ι']

/-- The state sum of a multilinear map over a perfect matching `σ` of its slots: a colour `i`
per matched pair, `u i` in the slot chosen by `first` and `v i` in the other one, summed over
the colourings. Expanded in a basis `b`, it is the sum over all colourings `h` of the slots of
the values on basis vectors, with coefficient the product over the pairs of the coefficients of
`∑ i, u i ⊗ v i`. -/
theorem sum_filter_matching (m : MultilinearMap K (fun _ : P => L) M) (b : Module.Basis ι K L)
    (u v : ι' → L) (σ : P → P) (hσ : Function.Involutive σ) (first : P → Prop)
    [DecidablePred first] (hfirst : ∀ p, first (σ p) ↔ ¬ first p) :
    ∑ f ∈ univ.filter (fun f : P → ι' => ∀ p, f (σ p) = f p),
        m (fun p => if first p then u (f p) else v (f p)) =
      ∑ h : P → ι, (∏ p ∈ univ.filter first,
        ∑ i, b.repr (u i) (h p) * b.repr (v i) (h (σ p))) • m (fun p => b (h p)) := by
  classical
  -- expand every value in the basis
  have hexp : ∀ f : P → ι', m (fun p => if first p then u (f p) else v (f p)) =
      ∑ h : P → ι, (∏ p, b.repr (if first p then u (f p) else v (f p)) (h p)) •
        m (fun p => b (h p)) := by
    intro f
    conv_lhs => rw [show (fun p => if first p then u (f p) else v (f p)) =
      fun p => ∑ j, b.repr (if first p then u (f p) else v (f p)) j • b j from
        funext fun p => (b.sum_repr _).symm]
    rw [m.map_sum]
    exact Finset.sum_congr rfl fun h _ => m.map_smul_univ _ _
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  have hfirst' : ∀ p, ¬ first p → first (σ p) := fun p hp => by
    by_contra hcon
    exact hp (by rw [← hσ p]; exact (hfirst (σ p)).mpr hcon)
  -- the coefficient of a colouring `h` of the slots, as a product over the pairs
  have hprod : ∀ f ∈ univ.filter (fun f : P → ι' => ∀ p, f (σ p) = f p),
      ∏ p, b.repr (if first p then u (f p) else v (f p)) (h p) =
        ∏ p : {p // first p}, b.repr (u (f p)) (h p) * b.repr (v (f p)) (h (σ p)) := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [← Finset.prod_filter_mul_prod_filter_not univ first, Finset.prod_mul_distrib,
      ← Finset.prod_subtype (univ.filter first) (by simp)
        (fun p => b.repr (u (f p)) (h p)),
      ← Finset.prod_subtype (univ.filter first) (by simp)
        (fun p => b.repr (v (f p)) (h (σ p)))]
    congr 1
    · exact Finset.prod_congr rfl fun p hp => by rw [if_pos (Finset.mem_filter.mp hp).2]
    · refine Finset.prod_nbij' σ σ ?_ ?_ (fun p _ => hσ p) (fun p _ => hσ p) ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hfirst' p hp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact fun h' => (hfirst p).mp h' hp
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [if_neg hp, hf.2 p, hσ p]
  rw [Finset.sum_congr rfl hprod, Finset.prod_subtype (p := first) (univ.filter first) (by simp)
    (fun p => ∑ i, b.repr (u i) (h p) * b.repr (v i) (h (σ p))), Finset.prod_univ_sum]
  -- colourings constant on the pairs are colourings of the first slots
  refine Finset.sum_nbij' (fun f (p : {p // first p}) => f p)
    (fun g p => if hp : first p then g ⟨p, hp⟩ else g ⟨σ p, hfirst' p hp⟩) ?_ ?_ ?_ ?_ ?_
  · intro f _
    simp
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p
    by_cases hp : first p
    · rw [dif_neg (fun h' => (hfirst p).mp h' hp), dif_pos hp]
      exact congrArg g (Subtype.ext (hσ p))
    · rw [dif_pos (hfirst' p hp), dif_neg hp]
  · intro f hf
    rw [Finset.mem_filter] at hf
    funext p
    by_cases hp : first p
    · simp [hp]
    · simp [hp, hf.2 p]
  · intro g _
    funext p
    simp [p.2]
  · intro f _
    rfl

end MultilinearMap

namespace LinearMap.BilinForm

variable {K L A ι ι' : Type*} [Field K] [AddCommGroup L] [Module K L] [Ring A] [Algebra K A]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The coordinates of a vector in a basis are its pairings with the dual basis. -/
theorem repr_eq_apply_dualBasis (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (b : Module.Basis ι K L) (x : L) (j : ι) : b.repr x j = B (B.dualBasis hB b j) x := by
  conv_rhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, smul_eq_mul, apply_dualBasis_left, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The coefficients, in a basis `b`, of the tensor `∑ i, b' i ⊗ b'ⁱ` of another basis `b'` and
its dual: they are the pairings of the dual basis of `b`, whatever `b'` is. -/
theorem sum_repr_mul_repr_dualBasis (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) (j k : ι) :
    ∑ i, b.repr (b' i) j * b.repr (B.dualBasis hB b' i) k =
      B (B.dualBasis hB b k) (B.dualBasis hB b j) := by
  conv_rhs => rw [← (B.dualBasis hB b').sum_repr (B.dualBasis hB b j)]
  simp only [map_sum, map_smul, smul_eq_mul, dualBasis_repr_apply, repr_eq_apply_dualBasis B hB b]

/-- Kontsevich's state sum over a matching `pair` of `Fin N` for a basis `b'` and its dual,
expanded in a basis `b`: the sum over all colourings `h` of the points of the ordered product of
the `φ (b (h p))`, with coefficient the product over the matched pairs of the pairings of the
dual basis of `b`. The right-hand side does not mention `b'`. -/
theorem sum_filter_prod_ofFn_dualBasis (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) (φ : L →ₗ[K] A) {N : ℕ} (pair : ℕ → ℕ)
    (hpp : ∀ i, pair (pair i) = i) (hlt : ∀ i < N, pair i < N) (hne : ∀ i < N, pair i ≠ i) :
    ∑ f ∈ univ.filter (fun f : Fin N → ι' => ∀ p q : Fin N, (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin N =>
          φ (if (p : ℕ) < pair p then b' (f p) else B.dualBasis hB b' (f p))).prod =
      ∑ h : Fin N → ι, (∏ p ∈ univ.filter (fun p : Fin N => (p : ℕ) < pair p),
        B (B.dualBasis hB b (h ⟨pair p, hlt p p.2⟩)) (B.dualBasis hB b (h p))) •
          (List.ofFn fun p : Fin N => φ (b (h p))).prod := by
  set σ : Fin N → Fin N := fun p => ⟨pair p, hlt p p.2⟩ with hσdef
  have hσ : Function.Involutive σ := fun p => Fin.ext (hpp p)
  have hfirst : ∀ p : Fin N, ((σ p : Fin N) : ℕ) < pair (σ p) ↔ ¬ (p : ℕ) < pair p := by
    intro p
    have := hne p p.2
    simp only [hσdef, hpp]
    omega
  set m : MultilinearMap K (fun _ : Fin N => L) A :=
    (MultilinearMap.mkPiAlgebraFin K N A).compLinearMap (fun _ => φ) with hm
  have hmv : ∀ v : Fin N → L, (List.ofFn fun p => φ (v p)).prod = m v := fun v => by
    simp [hm]
  have h := MultilinearMap.sum_filter_matching m b b' (B.dualBasis hB b') σ hσ
    (fun p : Fin N => (p : ℕ) < pair p) hfirst
  simp_rw [sum_repr_mul_repr_dualBasis] at h
  simp_rw [hmv]
  rw [← h]
  refine Finset.sum_congr (Finset.ext fun f => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h p => h p (σ p) rfl, fun h p q hq => ?_⟩
  rw [← h p]
  exact congrArg f (Fin.ext hq)

/-- Kontsevich's state sum over a matching of `Fin N` does not depend on the basis: colour the
matched pairs by basis indices, put the basis vector at the first and the dual basis vector at
the second point of each pair, multiply the images under `φ` in order, and sum. -/
theorem sum_filter_prod_ofFn_dualBasis_eq (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    (b : Module.Basis ι K L) (b' : Module.Basis ι' K L) (φ : L →ₗ[K] A) {N : ℕ} (pair : ℕ → ℕ)
    (hpp : ∀ i, pair (pair i) = i) (hlt : ∀ i < N, pair i < N) (hne : ∀ i < N, pair i ≠ i) :
    ∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ p q : Fin N, (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin N =>
          φ (if (p : ℕ) < pair p then b (f p) else B.dualBasis hB b (f p))).prod =
      ∑ f ∈ univ.filter (fun f : Fin N → ι' => ∀ p q : Fin N, (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin N =>
          φ (if (p : ℕ) < pair p then b' (f p) else B.dualBasis hB b' (f p))).prod := by
  rw [sum_filter_prod_ofFn_dualBasis B hB b b φ pair hpp hlt hne,
    sum_filter_prod_ofFn_dualBasis B hB b b' φ pair hpp hlt hne]

end LinearMap.BilinForm

/-- Colourings of the points `Fin N` that are constant on the pairs of a matching `pair` are
colourings of the pairs: if `c` names the pair of each point, two points having the same name
exactly when they are equal or matched, and every name is used, then a sum over the former is
a sum over the colourings of the names. -/
theorem Finset.sum_filter_pair_eq_sum_comp {ι κ M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [AddCommMonoid M] {N : ℕ} (pair : ℕ → ℕ) (c : Fin N → κ)
    (s : κ → Fin N) (hcs : ∀ k, c (s k) = k)
    (hc : ∀ p q : Fin N, c p = c q ↔ q = p ∨ (q : ℕ) = pair p) (F : (Fin N → ι) → M) :
    ∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ p q : Fin N, (q : ℕ) = pair p → f q = f p), F f =
      ∑ g : κ → ι, F (fun p => g (c p)) := by
  refine Finset.sum_nbij' (fun f k => f (s k)) (fun g p => g (c p)) ?_ ?_ ?_ ?_ ?_
  · intro f _
    exact Finset.mem_univ _
  · intro g _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro p q hq
    rw [(hc p q).mpr (Or.inr hq)]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    funext p
    rcases (hc (s (c p)) p).mp (hcs (c p)) with h | h
    · exact (congrArg f h).symm
    · exact (hf (s (c p)) p h).symm
  · intro g _
    funext k
    simp only [hcs]
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    congr 1
    funext p
    rcases (hc (s (c p)) p).mp (hcs (c p)) with h | h
    · exact congrArg f h
    · exact hf (s (c p)) p h

/-- The state sum of ordered products over a matching of `Fin K` that is a matching `pair₁` of
the first `M` points followed by a matching `pair₂` of the last `N` points, shifted by `M`, is
the product of the two state sums. -/
theorem Finset.sum_filter_pair_prod_ofFn_add {A ι : Type*} [Semiring A] [Fintype ι]
    [DecidableEq ι] {M N K : ℕ} (hK : K = M + N) (pair₁ pair₂ : ℕ → ℕ)
    (h₁ : ∀ i < M, pair₁ i < M) (u v : ι → A) :
    ∑ f ∈ univ.filter (fun f : Fin K → ι => ∀ p q : Fin K,
          (q : ℕ) = (if (p : ℕ) < M then pair₁ p else pair₂ (p - M) + M) → f q = f p),
        (List.ofFn fun p : Fin K =>
          if (p : ℕ) < (if (p : ℕ) < M then pair₁ p else pair₂ (p - M) + M) then u (f p)
          else v (f p)).prod =
      (∑ f ∈ univ.filter (fun f : Fin M → ι => ∀ p q : Fin M, (q : ℕ) = pair₁ p → f q = f p),
          (List.ofFn fun p : Fin M => if (p : ℕ) < pair₁ p then u (f p) else v (f p)).prod) *
        ∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ p q : Fin N, (q : ℕ) = pair₂ p → f q = f p),
          (List.ofFn fun p : Fin N => if (p : ℕ) < pair₂ p then u (f p) else v (f p)).prod := by
  subst hK
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (fun i => f (Fin.castAdd N i), fun j => f (Fin.natAdd M j)))
    (fun x => Fin.append x.1 x.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hf ⊢
    refine ⟨fun p q hq => hf (Fin.castAdd N p) (Fin.castAdd N q) ?_,
      fun p q hq => hf (Fin.natAdd M p) (Fin.natAdd M q) ?_⟩
    · simp only [Fin.val_castAdd, p.2, if_true, hq]
    · have hn : ¬ (M + (p : ℕ) < M) := by omega
      simp only [Fin.val_natAdd, hq, hn, ↓reduceIte, Nat.add_sub_cancel_left]
      omega
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hx ⊢
    intro p q hq
    induction p using Fin.addCases with
    | left p =>
      simp only [Fin.val_castAdd, p.2, if_true] at hq
      have hq' : (q : ℕ) < M := hq ▸ h₁ p p.2
      have hqe : q = Fin.castAdd N ⟨q, hq'⟩ := Fin.ext rfl
      rw [hqe, Fin.append_left, Fin.append_left]
      exact hx.1 p ⟨q, hq'⟩ hq
    | right p =>
      have hn : ¬ (M + (p : ℕ) < M) := by omega
      simp only [Fin.val_natAdd, hn, ↓reduceIte, Nat.add_sub_cancel_left] at hq
      have hq' : M ≤ (q : ℕ) := by omega
      have hqe : q = Fin.natAdd M ⟨q - M, by have := q.2; omega⟩ := Fin.ext (by simp; omega)
      rw [hqe, Fin.append_right, Fin.append_right]
      refine hx.2 p ⟨q - M, by have := q.2; omega⟩ ?_
      simp only
      omega
  · intro f _
    exact Fin.append_castAdd_natAdd
  · intro x _
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
  · intro f _
    rw [List.ofFn_add, List.prod_append]
    congr 2
    · congr 1
      funext i
      have hi : Fin.castLE (Nat.le_add_right M N) i = Fin.castAdd N i := rfl
      simp only [hi, Fin.val_castAdd, i.2, if_true]
    · congr 1
      funext j
      have hn : ¬ (M + (j : ℕ) < M) := by omega
      have h : (M + (j : ℕ) < pair₂ j + M) ↔ ((j : ℕ) < pair₂ j) := by omega
      simp only [Fin.val_natAdd, hn, ↓reduceIte, Nat.add_sub_cancel_left, h]

namespace LinearMap.BilinForm

variable {K L A ι : Type*} [Field K] [AddCommGroup L] [Module K L] [Ring A] [Algebra K A]
  [Fintype ι] [DecidableEq ι]

/-- The dual basis for a nonzero multiple `c • B` of a form is `c⁻¹` times the dual basis for
`B`. -/
theorem dualBasis_smul (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate) {c : K} (hc : c ≠ 0)
    (hcB : (c • B).Nondegenerate) (b : Module.Basis ι K L) :
    ((c • B).dualBasis hcB b : ι → L) = fun i => c⁻¹ • B.dualBasis hB b i :=
  (dualBasis_eq_iff hcB b _).2 fun i j => by
    simp only [smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, apply_dualBasis_left,
      mul_ite, mul_one, mul_zero, inv_mul_cancel₀ hc]

/-- Kontsevich's state sum over a matching of `Fin (2 * n)` for the form `c • B` is `c⁻¹ ^ n`
times the state sum for `B`: each of the `n` pairs carries one vector of the dual basis. -/
theorem sum_filter_prod_ofFn_dualBasis_smul (B : LinearMap.BilinForm K L) (hB : B.Nondegenerate)
    {c : K} (hc : c ≠ 0) (hcB : (c • B).Nondegenerate) (b : Module.Basis ι K L) (φ : L →ₗ[K] A)
    {n : ℕ} (pair : ℕ → ℕ) (hpp : ∀ i, pair (pair i) = i) (hlt : ∀ i < 2 * n, pair i < 2 * n)
    (hne : ∀ i < 2 * n, pair i ≠ i) :
    ∑ f ∈ univ.filter (fun f : Fin (2 * n) → ι =>
          ∀ p q : Fin (2 * n), (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin (2 * n) =>
          φ (if (p : ℕ) < pair p then b (f p) else (c • B).dualBasis hcB b (f p))).prod =
      c⁻¹ ^ n • ∑ f ∈ univ.filter (fun f : Fin (2 * n) → ι =>
          ∀ p q : Fin (2 * n), (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin (2 * n) =>
          φ (if (p : ℕ) < pair p then b (f p) else B.dualBasis hB b (f p))).prod := by
  set σ : Fin (2 * n) → Fin (2 * n) := fun p => ⟨pair p, hlt p p.2⟩ with hσdef
  have hσ : Function.Involutive σ := fun p => Fin.ext (hpp p)
  -- half of the points are second points of their pairs
  have hcard : (univ.filter fun p : Fin (2 * n) => ¬ (p : ℕ) < pair p).card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n))))
      (fun p : Fin (2 * n) => (p : ℕ) < pair p)
    have h2 : (univ.filter fun p : Fin (2 * n) => (p : ℕ) < pair p).card =
        (univ.filter fun p : Fin (2 * n) => ¬ (p : ℕ) < pair p).card := by
      refine Finset.card_nbij' σ σ ?_ ?_ (fun p _ => hσ p) (fun p _ => hσ p)
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hσdef, hpp] at hp ⊢
        omega
      · intro p hp
        have := hne p p.2
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hσdef, hpp] at hp ⊢
        omega
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  set m : MultilinearMap K (fun _ : Fin (2 * n) => L) A :=
    (MultilinearMap.mkPiAlgebraFin K (2 * n) A).compLinearMap (fun _ => φ) with hm
  have hmv : ∀ v : Fin (2 * n) → L, (List.ofFn fun p => φ (v p)).prod = m v := fun v => by
    simp [hm]
  have hprod : ∏ p : Fin (2 * n), (if ¬ (p : ℕ) < pair p then c⁻¹ else 1) = c⁻¹ ^ n := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hmv, hmv, ← hprod, ← m.map_smul_univ]
  congr 1
  funext p
  by_cases hp : (p : ℕ) < pair p
  · simp only [hp, if_true, not_true_eq_false, if_false, one_smul]
  · simp only [hp, if_false, not_false_eq_true, if_true]
    exact congrFun (dualBasis_smul B hB hc hcB b) (f p)

end LinearMap.BilinForm
