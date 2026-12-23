import Canon.Lemmas.Lie.MatchingCentral
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Kontsevich's state sum does not depend on the base point

For an invariant symmetric nondegenerate form on a Lie algebra, the sum over the colourings of a
matching of finitely many points of the ordered products of basis and dual basis vectors, mapped to an
algebra by a linear map `φ` that turns brackets into commutators, does not change when the first
point is moved to the end (`LinearMap.BilinForm.sum_filter_prod_ofFn_dualBasis_rotate`).

The first point and its partner carry `∑ i, b i ⊗ bⁱ`. Moving the first vector to the end past
the other factors costs a commutator with the product of the other factors. That product is a
state sum over a partial matching with one unmatched slot, the slot of the partner
(`LinearMap.BilinForm.sum_filter_mul_prod_ofFn_eq_prod_ofFn_mul`): the commutator is a sum of
derivations in the matched slots, which vanishes by invariance, and of the term
`∑ i, ⁅b i, bⁱ⁆ = 0` in the unmatched slot.
-/

open Finset

namespace LinearMap.BilinForm

variable {K L A ι : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Ring A] [Algebra K A]
  [Fintype ι] [DecidableEq ι]

/-- A partial matching `τ` of `Fin N` with one unmatched slot `q₀`; the matched slots carry a
basis `b` (the slots chosen by `first`) and its dual basis, coloured along the pairs. The sum
over the colourings of `φ (b i)` times the ordered product with the dual vector `bⁱ` at `q₀`
equals the sum of the ordered products with `b i` at `q₀` times `φ (bⁱ)`, `i` being the colour
of `q₀`. -/
theorem sum_filter_mul_prod_ofFn_eq_prod_ofFn_mul (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hBs : B.IsSymm) (hBi : ∀ z x y : L, B ⁅z, x⁆ y = -B x ⁅z, y⁆)
    (b : Module.Basis ι K L) (φ : L →ₗ[K] A) (hφ : ∀ x y, φ x * φ y - φ y * φ x = φ ⁅x, y⁆)
    {N : ℕ} (τ : Fin N → Fin N) (hτ : Function.Involutive τ) (first : Fin N → Prop)
    [DecidablePred first] (hfirst : ∀ q, τ q ≠ q → (first (τ q) ↔ ¬ first q)) (q₀ : Fin N)
    (hq₀ : ∀ q, τ q = q ↔ q = q₀) :
    ∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ q, f (τ q) = f q),
        φ (b (f q₀)) * (List.ofFn fun q => φ (if τ q = q then B.dualBasis hB b (f q) else
          if first q then b (f q) else B.dualBasis hB b (f q))).prod =
      ∑ f ∈ univ.filter (fun f : Fin N → ι => ∀ q, f (τ q) = f q),
        (List.ofFn fun q => φ (Function.update (fun q => if τ q = q then B.dualBasis hB b (f q)
          else if first q then b (f q) else B.dualBasis hB b (f q)) q₀ (b (f q₀)) q)).prod *
            φ (B.dualBasis hB b (f q₀)) := by
  set C := univ.filter (fun f : Fin N → ι => ∀ q, f (τ q) = f q) with hC
  set w : (Fin N → ι) → Fin N → L := fun f q => if τ q = q then B.dualBasis hB b (f q) else
    if first q then b (f q) else B.dualBasis hB b (f q) with hw
  set m : MultilinearMap K (fun _ : Fin N => L) A :=
    (MultilinearMap.mkPiAlgebraFin K N A).compLinearMap (fun _ => φ) with hm
  have hmv : ∀ v : Fin N → L, (List.ofFn fun q => φ (v q)).prod = m v := fun v => by
    simp [hm]
  have hmemC : ∀ f, f ∈ C ↔ ∀ q, f (τ q) = f q := fun f => by
    simp only [hC, Finset.mem_filter, Finset.mem_univ, true_and]
  have hτq₀ : τ q₀ = q₀ := (hq₀ q₀).2 rfl
  -- recolouring the unmatched slot
  have hupC : ∀ f ∈ C, ∀ j, Function.update f q₀ j ∈ C := by
    intro f hf j
    rw [hmemC] at hf ⊢
    intro q
    by_cases hq : q = q₀
    · rw [hq, hτq₀]
    · have hq' : τ q ≠ q₀ := fun h => hq (by rw [← hτ q, h, hτq₀])
      rw [Function.update_of_ne hq', Function.update_of_ne hq, hf q]
  have hwup : ∀ f j (v : L), Function.update (w (Function.update f q₀ j)) q₀ v =
      Function.update (w f) q₀ v := by
    intro f j v
    funext q
    by_cases hq : q = q₀
    · rw [hq, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hq, Function.update_of_ne hq]
      simp only [hw]
      rw [Function.update_of_ne hq]
  have hwq₀ : ∀ f, w f q₀ = B.dualBasis hB b (f q₀) := fun f => by
    simp only [hw]
    rw [if_pos hτq₀]
  have hwself : ∀ f, Function.update (w f) q₀ (B.dualBasis hB b (f q₀)) = w f := fun f => by
    rw [← hwq₀ f, Function.update_eq_self]
  -- the coefficients of the dual basis in the basis: a symmetric matrix
  have hdual : ∀ i, B.dualBasis hB b i = ∑ j, B (B.dualBasis hB b j) (B.dualBasis hB b i) • b j :=
    fun i => by
      conv_lhs => rw [← b.sum_repr (B.dualBasis hB b i)]
      exact Finset.sum_congr rfl fun j _ => by rw [repr_eq_apply_dualBasis B hB b]
  have hG : ∀ i j, B (B.dualBasis hB b j) (B.dualBasis hB b i) =
      B (B.dualBasis hB b i) (B.dualBasis hB b j) := fun i j => hBs.eq _ _
  change ∑ f ∈ C, φ (b (f q₀)) * (List.ofFn fun q => φ (w f q)).prod =
    ∑ f ∈ C, (List.ofFn fun q => φ (Function.update (w f) q₀ (b (f q₀)) q)).prod *
      φ (B.dualBasis hB b (f q₀))
  simp_rw [hmv]
  -- first the right-hand side: the two vectors of the pair of `q₀` change places
  have hswap : ∑ f ∈ C, m (Function.update (w f) q₀ (b (f q₀))) * φ (B.dualBasis hB b (f q₀)) =
      ∑ f ∈ C, m (w f) * φ (b (f q₀)) := by
    have hl : ∀ f, m (Function.update (w f) q₀ (b (f q₀))) * φ (B.dualBasis hB b (f q₀)) =
        ∑ j, B (B.dualBasis hB b j) (B.dualBasis hB b (f q₀)) •
          (m (Function.update (w f) q₀ (b (f q₀))) * φ (b j)) := by
      intro f
      conv_lhs => rw [hdual (f q₀)]
      rw [map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, mul_smul_comm]
    have hr : ∀ f, m (w f) * φ (b (f q₀)) =
        ∑ j, B (B.dualBasis hB b j) (B.dualBasis hB b (f q₀)) •
          (m (Function.update (w f) q₀ (b j)) * φ (b (f q₀))) := by
      intro f
      conv_lhs => rw [← hwself f, hdual (f q₀)]
      rw [m.map_update_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [m.map_update_smul, smul_mul_assoc]
    simp_rw [hl, hr]
    rw [← Finset.sum_product', ← Finset.sum_product']
    refine Finset.sum_nbij' (fun x => (Function.update x.1 q₀ x.2, x.1 q₀))
      (fun x => (Function.update x.1 q₀ x.2, x.1 q₀)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx ⊢
      exact ⟨hupC x.1 hx.1 x.2, Finset.mem_univ _⟩
    · intro x hx
      rw [Finset.mem_product] at hx ⊢
      exact ⟨hupC x.1 hx.1 x.2, Finset.mem_univ _⟩
    · intro x _
      refine Prod.ext ?_ ?_
      · simp only [Function.update_idem, Function.update_eq_self]
      · simp only [Function.update_self]
    · intro x _
      refine Prod.ext ?_ ?_
      · simp only [Function.update_idem, Function.update_eq_self]
      · simp only [Function.update_self]
    · intro x _
      simp only [Function.update_self]
      rw [hwup, hG]
  rw [hswap, ← sub_eq_zero, ← Finset.sum_sub_distrib]
  -- the commutators
  have hcomm : ∀ f, φ (b (f q₀)) * m (w f) - m (w f) * φ (b (f q₀)) =
      ∑ q, m (Function.update (w f) q ⁅b (f q₀), w f q⁆) := by
    intro f
    have h := List.mul_prod_ofFn_sub_prod_ofFn_mul (fun y => φ y) (fun y => ⁅b (f q₀), y⁆)
      (φ (b (f q₀))) (fun y => hφ _ y) (w f)
    simp_rw [hmv] at h
    exact h
  simp_rw [hcomm]
  have hsplit : ∀ f, ∑ q, m (Function.update (w f) q ⁅b (f q₀), w f q⁆) =
      ∑ q ∈ univ.filter (fun q => τ q ≠ q), m (Function.update (w f) q ⁅b (f q₀),
        if first q then b (f q) else B.dualBasis hB b (f q)⁆) +
      m (Function.update (w f) q₀ ⁅b (f q₀), B.dualBasis hB b (f q₀)⁆) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun q => τ q ≠ q)]
    congr 1
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hq' : τ q ≠ q := (Finset.mem_filter.mp hq).2
      simp only [hw]
      rw [if_neg hq']
    · have hfil : univ.filter (fun q => ¬ τ q ≠ q) = {q₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_singleton]
        exact hq₀ q
      rw [hfil, Finset.sum_singleton, hwq₀]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  -- the matched slots: invariance of the form
  have hA := MultilinearMap.sum_filter_partialMatching_update_dualBasis m B hB b τ hτ first hfirst
    (fun _ i => B.dualBasis hB b i) (fun f => LieAlgebra.ad K L (b (f q₀)))
    (fun f u v => hBi (b (f q₀)) u v)
    (fun f g h => by rw [h q₀ hτq₀])
  simp only [LieAlgebra.ad_apply] at hA
  have hA' : ∑ f ∈ C, ∑ q ∈ univ.filter (fun q => τ q ≠ q), m (Function.update (w f) q
      ⁅b (f q₀), if first q then b (f q) else B.dualBasis hB b (f q)⁆) = 0 := by
    convert hA using 6
  rw [hA', zero_add]
  -- the unmatched slot: `∑ i, ⁅b i, bⁱ⁆ = 0`
  have hexp : ∀ f, m (Function.update (w f) q₀ ⁅b (f q₀), B.dualBasis hB b (f q₀)⁆) =
      ∑ j, B (B.dualBasis hB b j) (B.dualBasis hB b (f q₀)) •
        m (Function.update (w f) q₀ ⁅b (f q₀), b j⁆) := by
    intro f
    conv_lhs => rw [hdual (f q₀)]
    rw [lie_sum, m.map_update_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [lie_smul, m.map_update_smul]
  simp_rw [hexp]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => (Function.update x.1 q₀ x.2, x.1 q₀)) ?_ ?_ ?_ ?_
  · intro x _
    simp only [Function.update_self]
    rw [hwup, hG, ← lie_skew (b x.2) (b (x.1 q₀)), m.map_update_neg, smul_neg, add_neg_cancel]
  · intro x _ hx hfix
    apply hx
    have h2 : x.1 q₀ = x.2 := congrArg Prod.snd hfix
    rw [h2, lie_self, m.map_update_zero, smul_zero]
  · intro x hx
    rw [Finset.mem_product] at hx ⊢
    exact ⟨hupC x.1 hx.1 x.2, Finset.mem_univ _⟩
  · intro x _
    refine Prod.ext ?_ ?_
    · simp only [Function.update_idem, Function.update_eq_self]
    · simp only [Function.update_self]

/-- Kontsevich's state sum over a matching of `M > 0` points, for an invariant symmetric form
and a linear map `φ` to an algebra that turns brackets into commutators, does not depend on the
base point: the matching `pair'`, which is `pair` with the first point moved to the end, has the
same state sum. -/
theorem sum_filter_prod_ofFn_dualBasis_rotate (B : LinearMap.BilinForm K L)
    (hB : B.Nondegenerate) (hBs : B.IsSymm) (hBi : ∀ z x y : L, B ⁅z, x⁆ y = -B x ⁅z, y⁆)
    (b : Module.Basis ι K L) (φ : L →ₗ[K] A) (hφ : ∀ x y, φ x * φ y - φ y * φ x = φ ⁅x, y⁆)
    {M : ℕ} (hM : 0 < M) (pair pair' : ℕ → ℕ) (hpp : ∀ i, pair (pair i) = i)
    (hlt : ∀ i < M, pair i < M) (hne : ∀ i < M, pair i ≠ i)
    (hrot : ∀ i < M, pair' i = (pair ((i + 1) % M) + (M - 1)) % M) :
    ∑ f ∈ univ.filter (fun f : Fin M → ι => ∀ p q : Fin M, (q : ℕ) = pair p → f q = f p),
        (List.ofFn fun p : Fin M =>
          φ (if (p : ℕ) < pair p then b (f p) else B.dualBasis hB b (f p))).prod =
      ∑ f ∈ univ.filter (fun f : Fin M → ι => ∀ p q : Fin M, (q : ℕ) = pair' p → f q = f p),
        (List.ofFn fun p : Fin M =>
          φ (if (p : ℕ) < pair' p then b (f p) else B.dualBasis hB b (f p))).prod := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hM.ne'
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hrot hlt hne ⊢
  -- the partner `k` of the first point
  set k := pair 0 with hk
  have hk0 : k ≠ 0 := hne 0 (Nat.succ_pos N)
  have hkN : k < N + 1 := hlt 0 (Nat.succ_pos N)
  have hpk : pair k = 0 := hpp 0
  have hpos : ∀ i, i ≠ k → pair i ≠ 0 := fun i hi h => hi (by rw [← hpp i, h])
  -- the matching after the move
  have hp1 : ∀ i < N, i + 1 ≠ k → pair' i = pair (i + 1) - 1 := by
    intro i hi hik
    have h1 := hlt (i + 1) (by omega)
    have h2 := hpos (i + 1) hik
    have h3 : pair (i + 1) + N = N + 1 + (pair (i + 1) - 1) := by omega
    rw [hrot i (by omega), Nat.mod_eq_of_lt (by omega : i + 1 < N + 1), h3, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  have hp2 : ∀ i < N, i + 1 = k → pair' i = N := by
    intro i hi hik
    rw [hrot i (by omega), Nat.mod_eq_of_lt (by omega : i + 1 < N + 1), hik, hpk, Nat.zero_add,
      Nat.mod_eq_of_lt (Nat.lt_succ_self N)]
  have hp3 : pair' N = k - 1 := by
    have h3 : pair 0 + N = N + 1 + (k - 1) := by omega
    rw [hrot N (Nat.lt_succ_self N), Nat.mod_self, h3, Nat.add_mod_left,
      Nat.mod_eq_of_lt (by omega)]
  -- the partial matching of the other points
  have hN : k - 1 < N := by omega
  set q₀ : Fin N := ⟨k - 1, hN⟩ with hq₀def
  have hq₀k : (q₀ : ℕ) + 1 = k := by simp only [hq₀def]; omega
  have hτlt : ∀ q : Fin N, (q : ℕ) + 1 ≠ k → pair (q + 1) - 1 < N := fun q hq => by
    have h1 := hlt (q + 1) (by omega)
    have h2 := hpos (q + 1) hq
    omega
  set τ : Fin N → Fin N := fun q =>
    if h : (q : ℕ) + 1 = k then q else ⟨pair (q + 1) - 1, hτlt q h⟩ with hτdef
  have hτ1 : ∀ q : Fin N, (q : ℕ) + 1 = k → τ q = q := fun q h => by
    simp only [hτdef]
    rw [dif_pos h]
  have hτ2 : ∀ q : Fin N, (q : ℕ) + 1 ≠ k → ((τ q : Fin N) : ℕ) + 1 = pair (q + 1) := fun q h => by
    have := hpos (q + 1) h
    simp only [hτdef]
    rw [dif_neg h]
    simp only
    omega
  have hτk : ∀ q : Fin N, (q : ℕ) + 1 ≠ k → ((τ q : Fin N) : ℕ) + 1 ≠ k := fun q h h' => by
    rw [hτ2 q h] at h'
    have h1 := hpp (q + 1)
    rw [h', hpk] at h1
    omega
  have hτ : Function.Involutive τ := by
    intro q
    by_cases h : (q : ℕ) + 1 = k
    · rw [hτ1 q h, hτ1 q h]
    · apply Fin.ext
      have h1 := hτ2 (τ q) (hτk q h)
      rw [hτ2 q h, hpp] at h1
      omega
  have hq₀ : ∀ q, τ q = q ↔ q = q₀ := by
    intro q
    constructor
    · intro h
      by_contra hq
      have hk' : (q : ℕ) + 1 ≠ k := fun h' => hq (Fin.ext (by omega))
      have h1 := hτ2 q hk'
      rw [h] at h1
      exact hne (q + 1) (by omega) h1.symm
    · intro h
      exact hτ1 q (by rw [h]; exact hq₀k)
  have hfirst : ∀ q : Fin N, τ q ≠ q →
      ((((τ q : Fin N) : ℕ) + 1 < pair (((τ q : Fin N) : ℕ) + 1)) ↔
        ¬ ((q : ℕ) + 1 < pair ((q : ℕ) + 1))) := by
    intro q hq
    have hk' : (q : ℕ) + 1 ≠ k := fun h' => hq (hτ1 q h')
    rw [hτ2 q hk', hpp]
    have := hne (q + 1) (by omega)
    omega
  have key := sum_filter_mul_prod_ofFn_eq_prod_ofFn_mul B hB hBs hBi b φ hφ τ hτ
    (fun q : Fin N => (q : ℕ) + 1 < pair ((q : ℕ) + 1)) hfirst q₀ hq₀
  refine Eq.trans ?_ (Eq.trans key ?_)
  · -- the colourings of the first matching are the colourings of the other points
    refine Finset.sum_nbij' (fun f q => f q.succ) (fun f' => Fin.cons (f' q₀) f') ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
      intro q
      by_cases h : (q : ℕ) + 1 = k
      · rw [hτ1 q h]
      · exact hf q.succ (τ q).succ (by simp only [Fin.val_succ]; exact hτ2 q h)
    · intro f' hf'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf' ⊢
      intro p q hq
      induction p using Fin.cases with
      | zero =>
        induction q using Fin.cases with
        | zero => rfl
        | succ q =>
          simp only [Fin.val_zero, Fin.val_succ] at hq
          rw [Fin.cons_succ, Fin.cons_zero]
          exact congrArg f' (Fin.ext (by omega))
      | succ p =>
        simp only [Fin.val_succ] at hq
        induction q using Fin.cases with
        | zero =>
          simp only [Fin.val_zero] at hq
          have hpk' : (p : ℕ) + 1 = k := by
            by_contra h
            exact hpos _ h hq.symm
          rw [Fin.cons_succ, Fin.cons_zero]
          exact congrArg f' (Fin.ext (by omega))
        | succ q =>
          simp only [Fin.val_succ] at hq
          have hpk' : (p : ℕ) + 1 ≠ k := fun h => by
            rw [h, hpk] at hq
            omega
          rw [Fin.cons_succ, Fin.cons_succ, ← hf' p]
          exact congrArg f' (Fin.ext (by have := hτ2 p hpk'; omega))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      funext p
      induction p using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact hf 0 q₀.succ (by simp only [Fin.val_succ, Fin.val_zero]; exact hq₀k)
      | succ p => rw [Fin.cons_succ]
    · intro f' _
      funext q
      rw [Fin.cons_succ]
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have h0 : f q₀.succ = f 0 :=
        hf 0 q₀.succ (by simp only [Fin.val_succ, Fin.val_zero]; exact hq₀k)
      rw [List.ofFn_succ, List.prod_cons]
      congr 1
      · have hc : ((0 : Fin (N + 1)) : ℕ) < pair ((0 : Fin (N + 1)) : ℕ) := by
          rw [Fin.val_zero]
          exact Nat.pos_of_ne_zero hk0
        rw [if_pos hc]
        exact congrArg (fun i => φ (b i)) h0.symm
      · congr 2
        funext q
        by_cases h : τ q = q
        · have hq : (q : ℕ) + 1 = k := by rw [(hq₀ q).1 h]; exact hq₀k
          have hnot : ¬ ((q : ℕ) + 1 < pair ((q : ℕ) + 1)) := by rw [hq, hpk]; omega
          simp only [Fin.val_succ, if_pos h, if_neg hnot]
        · simp only [Fin.val_succ, if_neg h]
  · -- the colourings of the moved matching are the colourings of the other points
    refine (Finset.sum_nbij' (fun (g : Fin (N + 1) → ι) (q : Fin N) => g q.castSucc)
      (fun f' => Fin.snoc f' (f' q₀)) ?_ ?_ ?_ ?_ ?_).symm
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
      intro q
      by_cases h : (q : ℕ) + 1 = k
      · rw [hτ1 q h]
      · refine hg q.castSucc (τ q).castSucc ?_
        simp only [Fin.val_castSucc]
        rw [hp1 q q.2 h]
        have := hτ2 q h
        omega
    · intro f' hf'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf' ⊢
      intro p q hq
      induction p using Fin.lastCases with
      | last =>
        simp only [Fin.val_last] at hq
        rw [hp3] at hq
        induction q using Fin.lastCases with
        | last => rfl
        | cast q =>
          simp only [Fin.val_castSucc] at hq
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact congrArg f' (Fin.ext (by simp only [hq₀def]; omega))
      | cast p =>
        simp only [Fin.val_castSucc] at hq
        induction q using Fin.lastCases with
        | last =>
          simp only [Fin.val_last] at hq
          have hpk' : (p : ℕ) + 1 = k := by
            by_contra h
            rw [hp1 p p.2 h] at hq
            have := hτlt p h
            omega
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          exact congrArg f' (Fin.ext (by simp only [hq₀def]; omega))
        | cast q =>
          simp only [Fin.val_castSucc] at hq
          have hpk' : (p : ℕ) + 1 ≠ k := fun h => by
            rw [hp2 p p.2 h] at hq
            omega
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← hf' p]
          exact congrArg f' (Fin.ext (by
            have := hτ2 p hpk'
            rw [hp1 p p.2 hpk'] at hq
            omega))
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      funext p
      induction p using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact hg (Fin.last N) q₀.castSucc (by
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [hp3])
      | cast p => rw [Fin.snoc_castSucc]
    · intro f' _
      funext q
      rw [Fin.snoc_castSucc]
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
      have h0 : g q₀.castSucc = g (Fin.last N) :=
        hg (Fin.last N) q₀.castSucc (by
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [hp3])
      rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      congr 1
      · congr 2
        funext q
        by_cases h : q = q₀
        · have hc : ((q.castSucc : Fin (N + 1)) : ℕ) < pair' ((q.castSucc : Fin (N + 1)) : ℕ) := by
            rw [Fin.val_castSucc, h, hp2 q₀ q₀.2 hq₀k]
            exact q₀.2
          rw [if_pos hc, h, Function.update_self]
        · have hτq : τ q ≠ q := fun h' => h ((hq₀ q).1 h')
          have hqk : (q : ℕ) + 1 ≠ k := fun h' => hτq (hτ1 q h')
          have hposq := hpos _ hqk
          have hiff : (((q.castSucc : Fin (N + 1)) : ℕ) < pair' ((q.castSucc : Fin (N + 1)) : ℕ)) ↔
              ((q : ℕ) + 1 < pair ((q : ℕ) + 1)) := by
            rw [Fin.val_castSucc, hp1 q q.2 hqk]
            omega
          rw [Function.update_of_ne h, if_neg hτq]
          simp only [hiff]
      · have hc : ¬ (((Fin.last N : Fin (N + 1)) : ℕ) < pair' ((Fin.last N : Fin (N + 1)) : ℕ)) := by
          rw [Fin.val_last, hp3]
          omega
        rw [if_neg hc]
        exact congrArg (fun i => φ (B.dualBasis hB b i)) h0.symm

end LinearMap.BilinForm
