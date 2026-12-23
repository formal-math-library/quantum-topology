/-
Graphs of matrices of Laurent series between two windows.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan

/-!
# Graphs of loops of the general linear group between two windows

Let `A` be an invertible matrix of Laurent series such that `A` and its inverse have poles of
order at most `M`.  The pairs of the truncations of `u` and `A u`, for `u` without terms below
degree `-N`, span a subspace of the sum of the windows of radius `N` and `N + M`.  It is stable
under `t`, maps onto the first window and meets it in zero, and these properties characterise
such subspaces; two matrices have the same graph exactly when they differ on the right by a
matrix congruent to the identity modulo `t ^ (2 N)`.

## Main definitions

* `LanglandsSatake.truncatePair`: the truncations of `u` and of `A u`.
* `LanglandsSatake.loopGraph`: the graph, cut out by the inverse matrix.

## Main results

* `LanglandsSatake.span_graphColumn_eq`: the graph is spanned by the columns.
* `LanglandsSatake.exists_loopGraph_eq`: the characterisation of graphs.
* `LanglandsSatake.loopGraph_eq_iff`: equality of graphs.
-/

noncomputable section

open Matrix LaurentSeries

namespace LanglandsSatake

variable {k : Type*} [Field k] {n : ℕ}

/-- The truncations of a vector and of its image under a matrix. -/
def truncatePair (N N' : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) :
    (Fin n → LaurentSeries k) →ₗ[k] (Fin n × Fin (2 * N) ⊕ Fin n × Fin (2 * N') → k) where
  toFun u := Sum.elim (truncate N u) (truncate N' (mulVecLinear A u))
  map_add' u v := by funext p; rcases p with p | p <;> simp
  map_smul' c u := by funext p; rcases p with p | p <;> simp

theorem truncatePair_apply (N N' : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k))
    (u : Fin n → LaurentSeries k) :
    truncatePair N N' A u = Sum.elim (truncate N u) (truncate N' (A *ᵥ u)) :=
  rfl

/-- The truncations of `t ^ (i - N) e_b` and of its image. -/
def graphColumn (N N' : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k)) (bi : Fin n × ℕ) :
    Fin n × Fin (2 * N) ⊕ Fin n × Fin (2 * N') → k :=
  truncatePair N N' A (Pi.single bi.1 (HahnSeries.single ((bi.2 : ℤ) - N) 1))

theorem graphColumn_inl (N N' : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k))
    (bi : Fin n × ℕ) (p : Fin n × Fin (2 * N)) :
    graphColumn N N' A bi (.inl p) = if p.1 = bi.1 ∧ (p.2 : ℕ) = bi.2 then 1 else 0 := by
  simp only [graphColumn, truncatePair_apply, Sum.elim_inl, truncate, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hb : p.1 = bi.1
  · rw [hb, Pi.single_eq_same]
    by_cases hs : (p.2 : ℕ) = bi.2
    · rw [if_pos ⟨rfl, hs⟩, hs, HahnSeries.coeff_single_same]
    · rw [if_neg fun h => hs h.2, HahnSeries.coeff_single_of_ne]
      omega
  · rw [Pi.single_eq_of_ne hb, if_neg fun h => hb h.1, HahnSeries.coeff_zero]

theorem graphColumn_inr (N N' : ℕ) (A : Matrix (Fin n) (Fin n) (LaurentSeries k))
    (bi : Fin n × ℕ) (p : Fin n × Fin (2 * N')) :
    graphColumn N N' A bi (.inr p) =
      (A p.1 bi.1).coeff ((p.2 : ℤ) - N' - ((bi.2 : ℤ) - N)) := by
  simp [graphColumn, truncatePair_apply, truncate, Matrix.mulVec_single,
    HahnSeries.coeff_single_mul]

/-- The graph of a loop with inverse matrix `A'`: the pairs `(v, w)` with `A' w ≡ v` modulo
`t ^ N`. -/
def loopGraph (N N' : ℕ) (A' : Matrix (Fin n) (Fin n) (LaurentSeries k)) :
    Submodule k (Fin n × Fin (2 * N) ⊕ Fin n × Fin (2 * N') → k) :=
  (bound (N : ℤ)).comap
    ((mulVecLinear A').comp ((windowVec N').comp (LinearMap.funLeft k k Sum.inr)) -
      (windowVec N).comp (LinearMap.funLeft k k Sum.inl))

theorem mem_loopGraph_iff {N N' : ℕ} {A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    {x : Fin n × Fin (2 * N) ⊕ Fin n × Fin (2 * N') → k} :
    x ∈ loopGraph N N' A' ↔
      A' *ᵥ windowVec N' (x ∘ Sum.inr) - windowVec N (x ∘ Sum.inl) ∈ bound (N : ℤ) :=
  Iff.rfl

/-- A vector in the lower bound with zero truncation lies in the upper bound. -/
theorem mem_bound_of_truncate_eq_zero {N : ℕ} {v : Fin n → LaurentSeries k}
    (hv : v ∈ bound (-N : ℤ)) (h : truncate N v = 0) : v ∈ bound (N : ℤ) := by
  simpa [h] using sub_windowVec_truncate_mem hv

/-- The truncation of a vector in the upper bound is zero. -/
theorem truncate_eq_zero_of_mem_bound {N : ℕ} {v : Fin n → LaurentSeries k}
    (hv : v ∈ bound (N : ℤ)) : truncate N v = 0 :=
  funext fun p => hv p.1 _ (by omega)

variable {N N' M : ℕ} {A A' : Matrix (Fin n) (Fin n) (LaurentSeries k)}

/-- Truncated pairs are combinations of the columns. -/
theorem truncatePair_mem_span (hN : N' = N + M) (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ))
    {u : Fin n → LaurentSeries k} (hu : u ∈ bound (-N : ℤ)) :
    truncatePair N N' A u ∈ Submodule.span k (Set.range (graphColumn N N' A)) := by
  classical
  set R := N' + M with hR
  have hu' : u ∈ bound (-R : ℤ) := bound_anti (by omega) hu
  have htail : truncatePair N N' A (u - windowVec R (truncate R u)) = 0 := by
    have h1 : u - windowVec R (truncate R u) ∈ bound (R : ℤ) := sub_windowVec_truncate_mem hu'
    rw [truncatePair_apply, truncate_eq_zero_of_mem_bound (bound_anti (by omega) h1),
      truncate_eq_zero_of_mem_bound (mulVec_mem_bound hA (by omega) h1)]
    funext p
    rcases p with p | p <;> rfl
  rw [map_sub, sub_eq_zero] at htail
  rw [htail]
  have hsum : windowVec R (truncate R u) = ∑ q : Fin n × Fin (2 * R),
      Pi.single q.1 (HahnSeries.single ((q.2 : ℤ) - R) (truncate R u q)) := by
    funext i
    simp [windowVec, Finset.sum_apply, Pi.single_apply, Fintype.sum_prod_type]
  rw [hsum, map_sum]
  refine sum_mem fun q _ => ?_
  rcases lt_or_ge ((q.2 : ℤ) - R) (-N : ℤ) with hq | hq
  · have h0 : truncate R u q = 0 := hu q.1 _ hq
    simp [h0]
  · have hi : (((q.2 : ℤ) - R + N).toNat : ℤ) - N = (q.2 : ℤ) - R := by omega
    have h2 : (Pi.single q.1 (HahnSeries.single ((q.2 : ℤ) - R) (truncate R u q)) :
        Fin n → LaurentSeries k) =
        truncate R u q • Pi.single q.1 (HahnSeries.single ((q.2 : ℤ) - R) 1) := by
      rw [← Pi.single_smul]
      congr 1
      exact HahnSeries.ext (funext fun m => by simp [HahnSeries.coeff_single])
    rw [h2, map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q.1, ((q.2 : ℤ) - R + N).toNat), ?_⟩)
    simp only [graphColumn, hi]

/-- Truncated pairs lie in the graph. -/
theorem truncatePair_mem_loopGraph (hN : N' = N + M) (h' : A' * A = 1)
    (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ)) (hA' : ∀ i j, A' i j ∈ degreeGE (-M : ℤ))
    {u : Fin n → LaurentSeries k} (hu : u ∈ bound (-N : ℤ)) :
    truncatePair N N' A u ∈ loopGraph N N' A' := by
  rw [mem_loopGraph_iff, truncatePair_apply]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  have h1 : A *ᵥ u - windowVec N' (truncate N' (A *ᵥ u)) ∈ bound (N' : ℤ) :=
    sub_windowVec_truncate_mem (mulVec_mem_bound hA (by omega) hu)
  have h2 := mulVec_mem_bound hA' (q := (N : ℤ)) (by omega) h1
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, h', Matrix.one_mulVec] at h2
  have h3 := sub_mem (sub_windowVec_truncate_mem hu) h2
  convert h3 using 1
  abel

/-- A member of a graph is a truncated pair, of the image of its second part under the inverse. -/
theorem exists_truncatePair_of_mem_loopGraph (h : A * A' = 1)
    {x : Fin n × Fin (2 * N) ⊕ Fin n × Fin (2 * N') → k} (hx : x ∈ loopGraph N N' A') :
    ∃ u ∈ bound (-N : ℤ), u = A' *ᵥ windowVec N' (x ∘ Sum.inr) ∧
      x = truncatePair N N' A u := by
  have hx' := mem_loopGraph_iff.1 hx
  refine ⟨_, ?_, rfl, ?_⟩
  · simpa using add_mem (bound_anti (by omega) hx') (windowVec_mem_bound (x ∘ Sum.inl))
  · rw [truncatePair_apply, Matrix.mulVec_mulVec, h, Matrix.one_mulVec, truncate_windowVec]
    have h2 := truncate_eq_zero_of_mem_bound hx'
    rw [map_sub, truncate_windowVec, sub_eq_zero] at h2
    rw [h2, Sum.elim_comp_inl_inr]

/-- The graph is the span of the columns. -/
theorem span_graphColumn_eq (hN : N' = N + M) (h : A * A' = 1) (h' : A' * A = 1)
    (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ)) (hA' : ∀ i j, A' i j ∈ degreeGE (-M : ℤ)) :
    Submodule.span k (Set.range (graphColumn N N' A)) = loopGraph N N' A' := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun x hx => ?_
  · rintro _ ⟨⟨b, i⟩, rfl⟩
    refine truncatePair_mem_loopGraph hN h' hA hA' fun l m hm => ?_
    rcases eq_or_ne l b with rfl | hl
    · rw [Pi.single_eq_same]
      exact HahnSeries.coeff_single_of_ne (by omega)
    · simp [Pi.single_eq_of_ne hl]
  · obtain ⟨u, hu, -, rfl⟩ := exists_truncatePair_of_mem_loopGraph h hx
    exact truncatePair_mem_span hN hA hu

/-- The graph maps onto the first window. -/
theorem exists_mem_loopGraph_inl (hN : N' = N + M) (h' : A' * A = 1)
    (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ)) (hA' : ∀ i j, A' i j ∈ degreeGE (-M : ℤ))
    (v : Fin n × Fin (2 * N) → k) : ∃ w, Sum.elim v w ∈ loopGraph N N' A' := by
  refine ⟨truncate N' (A *ᵥ windowVec N v), ?_⟩
  have h := truncatePair_mem_loopGraph hN h' hA hA' (windowVec_mem_bound (N := N) v)
  rwa [truncatePair_apply, truncate_windowVec] at h

/-- The graph meets the first window in zero. -/
theorem eq_zero_of_elim_zero_mem_loopGraph {v : Fin n × Fin (2 * N) → k}
    (hv : Sum.elim v (0 : Fin n × Fin (2 * N') → k) ∈ loopGraph N N' A') : v = 0 := by
  rw [mem_loopGraph_iff, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, Matrix.mulVec_zero,
    zero_sub, neg_mem_iff] at hv
  simpa [truncate_windowVec] using truncate_eq_zero_of_mem_bound hv

/-- Truncation commutes with multiplication by `t`. -/
theorem windowShift_truncate {v : Fin n → LaurentSeries k} (hv : v ∈ bound (-N : ℤ)) :
    windowShift n N (truncate N v) = truncate N (shift v) := by
  have h := truncate_eq_zero_of_mem_bound (N := N)
    (bound_anti (by omega) (shift_mem_bound (sub_windowVec_truncate_mem hv)))
  rw [map_sub, map_sub, sub_eq_zero] at h
  exact h.symm

/-- The vector `t ^ m e_b` times `t`. -/
theorem shift_single (b : Fin n) (m : ℤ) :
    shift (Pi.single b (HahnSeries.single m (1 : k))) =
      (Pi.single b (HahnSeries.single (m + 1) 1) : Fin n → LaurentSeries k) := by
  funext l
  rw [shift_apply]
  rcases eq_or_ne l b with rfl | hl
  · rw [Pi.single_eq_same, Pi.single_eq_same, HahnSeries.single_mul_single, add_comm, one_mul]
  · simp [Pi.single_eq_of_ne hl]

/-- A vector sent into a stable subspace of the upper bound by `A` whose lattice pulls back to
that bound lies in the bound. -/
theorem mem_bound_of_mulVec_mem (hN : 0 < N) {L : Submodule k (Fin n → LaurentSeries k)}
    (hL : L ≤ L.comap shift)
    (hker : ∀ u ∈ bound (-N : ℤ), A *ᵥ u ∈ L → u ∈ bound (N : ℤ))
    {v : Fin n → LaurentSeries k} {R : ℕ} (hR : v ∈ bound (-(N + R : ℕ) : ℤ))
    (hv : A *ᵥ v ∈ L) : v ∈ bound (N : ℤ) := by
  induction R generalizing v with
  | zero => exact hker v (by simpa using hR) hv
  | succ R ih =>
    have h1 : shift v ∈ bound (N : ℤ) := by
      refine ih (bound_anti (by omega) (shift_mem_bound hR)) ?_
      have := hL hv
      rw [Submodule.mem_comap] at this
      rwa [← mulVecLinear_apply, mulVecLinear_shift]
    refine hker v ?_ hv
    intro l m hm
    have h2 := h1 l (m + 1) (by omega)
    rwa [shift_apply, HahnSeries.coeff_single_mul, add_sub_cancel_right, one_mul] at h2

/-- Every Laurent vector has poles of bounded order. -/
theorem exists_nat_mem_bound (v : Fin n → LaurentSeries k) :
    ∃ R : ℕ, v ∈ bound (-R : ℤ) := by
  refine ⟨Finset.univ.sup fun i => (-(v i).order).toNat, fun i m hm => ?_⟩
  have h : (-(v i).order).toNat ≤ Finset.univ.sup fun i => (-(v i).order).toNat :=
    Finset.le_sup (f := fun i => (-(v i).order).toNat) (Finset.mem_univ i)
  exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)

/-- A matrix of Laurent series that pulls a lattice back to a bound is injective. -/
theorem det_ne_zero_of_mem_bound (hN : 0 < N)
    (hker : ∀ u ∈ bound (-N : ℤ), A *ᵥ u = 0 → u ∈ bound (N : ℤ)) : A.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  obtain ⟨l, hl⟩ := Function.ne_iff.1 hv0
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := ⟨l, by simpa using hl⟩
  obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ (fun i => (v i).order) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hmin
  set c : ℤ := -(N : ℤ) - (v i₀).order with hc
  set v' : Fin n → LaurentSeries k := HahnSeries.single c (1 : k) • v with hv'
  have hv'A : A *ᵥ v' = 0 := by rw [hv', Matrix.mulVec_smul, hv, smul_zero]
  have hmem : v' ∈ bound (-N : ℤ) := fun i m hm => by
    rw [hv', Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul]
    by_cases hi : v i = 0
    · simp [hi]
    · exact HahnSeries.coeff_eq_zero_of_lt_order (by have := hmin i hi; omega)
  have h := hker v' hmem hv'A i₀ (-(N : ℤ)) (by omega)
  rw [hv', Pi.smul_apply, smul_eq_mul, HahnSeries.coeff_single_mul, one_mul,
    show -(N : ℤ) - c = (v i₀).order by omega] at h
  exact hi₀ (HahnSeries.coeff_order_eq_zero.1 h)

/-- A matrix whose inverse maps the bound of radius `N'` into that of radius `N` has inverse with
poles of order at most `N' - N`. -/
theorem mem_degreeGE_of_mulVec_mem_bound (hN : N' = N + M)
    (h : ∀ v ∈ bound (N' : ℤ), A' *ᵥ v ∈ bound (N : ℤ)) (i j : Fin n) :
    A' i j ∈ degreeGE (-M : ℤ) := by
  intro m hm
  have hmem : (Pi.single j (HahnSeries.single (N' : ℤ) (1 : k)) : Fin n → LaurentSeries k) ∈
      bound (N' : ℤ) := fun l q hq => by
    rcases eq_or_ne l j with rfl | hl
    · rw [Pi.single_eq_same]
      exact HahnSeries.coeff_single_of_ne (by omega)
    · simp [Pi.single_eq_of_ne hl]
  have h1 := h _ hmem i (m + N') (by omega)
  simpa [Matrix.mulVec_single, HahnSeries.coeff_mul_single] using h1

/-- **Stable subspaces transversal to the first window are graphs of loops.** -/
theorem exists_loopGraph_eq (hN : N' = N + M) (hN₀ : 0 < N)
    {W : Submodule k (Fin n × Fin (2 * N) ⊕ Fin n × Fin (2 * N') → k)}
    (hstab : ∀ x ∈ W,
      Sum.elim (windowShift n N (x ∘ Sum.inl)) (windowShift n N' (x ∘ Sum.inr)) ∈ W)
    (honto : ∀ v, ∃ w, Sum.elim v w ∈ W)
    (hinj : ∀ v, Sum.elim v (0 : Fin n × Fin (2 * N') → k) ∈ W → v = 0) :
    ∃ A A' : Matrix (Fin n) (Fin n) (LaurentSeries k), A * A' = 1 ∧ A' * A = 1 ∧
      (∀ i j, A i j ∈ degreeGE (-M : ℤ)) ∧ (∀ i j, A' i j ∈ degreeGE (-M : ℤ)) ∧
      W = loopGraph N N' A' := by
  classical
  choose w hw using honto
  let u : Fin n → Fin n → LaurentSeries k := fun b =>
    windowVec N' (w fun p => if p.1 = b ∧ (p.2 : ℕ) = 0 then 1 else 0)
  let A : Matrix (Fin n) (Fin n) (LaurentSeries k) :=
    Matrix.of fun a b => HahnSeries.single (N : ℤ) (1 : k) * u b a
  have hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ) := fun i j => degreeGE_anti (by omega)
    (mul_mem_degreeGE (single_mem_degreeGE (N : ℤ) 1) (windowVec_mem_bound _ i))
  have hbase : ∀ b, truncatePair N N' A (Pi.single b (HahnSeries.single (-(N : ℤ)) 1)) ∈ W := by
    intro b
    have h1 : A *ᵥ Pi.single b (HahnSeries.single (-(N : ℤ)) (1 : k)) = u b := funext fun a => by
      simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul,
        A, Matrix.of_apply]
      rw [mul_right_comm, HahnSeries.single_mul_single, one_mul, add_neg_cancel,
        HahnSeries.single_zero_one, one_mul]
    rw [truncatePair_apply, h1, truncate_windowVec]
    have h2 : truncate N (Pi.single b (HahnSeries.single (-(N : ℤ)) (1 : k))) =
        fun p => if p.1 = b ∧ (p.2 : ℕ) = 0 then 1 else 0 := funext fun p => by
      have := graphColumn_inl N N' A (b, 0) p
      rw [graphColumn, truncatePair_apply, Sum.elim_inl] at this
      simpa using this
    rw [h2]
    exact hw _
  have hcol : ∀ bi, graphColumn N N' A bi ∈ W := by
    rintro ⟨b, i⟩
    induction i with
    | zero => simpa [graphColumn] using hbase b
    | succ i ih =>
      have hmem : (Pi.single b (HahnSeries.single ((i : ℤ) - N) (1 : k)) :
          Fin n → LaurentSeries k) ∈ bound (-N : ℤ) := fun l q hq => by
        rcases eq_or_ne l b with rfl | hl
        · rw [Pi.single_eq_same]
          exact HahnSeries.coeff_single_of_ne (by omega)
        · simp [Pi.single_eq_of_ne hl]
      have h1 := hstab _ ih
      simp only [graphColumn, truncatePair_apply, Sum.elim_comp_inl, Sum.elim_comp_inr] at h1 ⊢
      rw [windowShift_truncate hmem,
        windowShift_truncate (N := N') (mulVec_mem_bound hA (by omega) hmem), shift_single,
        ← mulVecLinear_apply, ← mulVecLinear_shift, shift_single, mulVecLinear_apply] at h1
      rwa [show (((i + 1 : ℕ) : ℤ) - N) = (i : ℤ) - N + 1 by push_cast; ring]
  have hpair : ∀ v ∈ bound (-N : ℤ), truncatePair N N' A v ∈ W := fun v hv =>
    (Submodule.span_le.2 (Set.range_subset_iff.2 hcol)) (truncatePair_mem_span hN hA hv)
  let Wc : Submodule k (Fin n × Fin (2 * N') → k) :=
    { carrier := {y | Sum.elim (0 : Fin n × Fin (2 * N) → k) y ∈ W}
      zero_mem' := by simp [Sum.elim_zero_zero]
      add_mem' := fun {a b} ha hb => by
        simpa [← Sum.elim_add_add] using W.add_mem ha hb
      smul_mem' := fun c a ha => by
        have h := W.smul_mem c ha
        have he : c • Sum.elim (0 : Fin n × Fin (2 * N) → k) a =
            Sum.elim (0 : Fin n × Fin (2 * N) → k) (c • a) := by
          funext p; rcases p with p | p <;> simp
        rw [he] at h
        exact h }
  let L := ofWindow N' Wc
  have hL : L ≤ L.comap shift := ofWindow_le_comap fun y hy => by
    have h := hstab _ (show Sum.elim (0 : Fin n × Fin (2 * N) → k) y ∈ W from hy)
    rw [Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero] at h
    exact h
  have hker : ∀ v ∈ bound (-N : ℤ), A *ᵥ v ∈ L → v ∈ bound (N : ℤ) := fun v hv hAv => by
    refine mem_bound_of_truncate_eq_zero hv (hinj _ ?_)
    have h1 := W.sub_mem (hpair v hv)
      (show Sum.elim (0 : Fin n × Fin (2 * N) → k) (truncate N' (A *ᵥ v)) ∈ W from hAv.2)
    convert h1 using 1
    funext p
    rcases p with p | p <;> simp [truncatePair_apply]
  have hdet : A.det ≠ 0 := det_ne_zero_of_mem_bound hN₀ fun v hv h0 =>
    hker v hv (h0 ▸ L.zero_mem)
  have hu : IsUnit A.det := hdet.isUnit
  have hpull : ∀ y ∈ L, A⁻¹ *ᵥ y ∈ bound (N : ℤ) := by
    intro y hy
    obtain ⟨R, hR⟩ := exists_nat_mem_bound (A⁻¹ *ᵥ y)
    refine mem_bound_of_mulVec_mem (A := A) (R := R) hN₀ hL hker
      (bound_anti (by omega) hR) ?_
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hu, Matrix.one_mulVec]
  have hA' := mem_degreeGE_of_mulVec_mem_bound hN fun v hv =>
    hpull v ((inBand_ofWindow Wc).1 hv)
  refine ⟨A, A⁻¹, Matrix.mul_nonsing_inv A hu, Matrix.nonsing_inv_mul A hu, hA, hA',
    le_antisymm (fun x hx => ?_) ?_⟩
  · set v := x ∘ Sum.inl with hv
    set y := x ∘ Sum.inr - truncate N' (A *ᵥ windowVec N v) with hy
    have h2 := W.sub_mem hx (hpair _ (windowVec_mem_bound v))
    rw [truncatePair_apply, truncate_windowVec] at h2
    have h3 : Sum.elim (0 : Fin n × Fin (2 * N) → k) y ∈ W := by
      convert h2 using 1
      funext p
      rcases p with p | p <;> simp [hv, hy]
    have h4 : windowVec N' y ∈ L :=
      ⟨windowVec_mem_bound y, by rw [SetLike.mem_coe, Submodule.mem_comap, truncate_windowVec]
                                 exact h3⟩
    have h5 : Sum.elim (0 : Fin n × Fin (2 * N) → k) y ∈ loopGraph N N' A⁻¹ := by
      rw [mem_loopGraph_iff, Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero, sub_zero]
      exact hpull _ h4
    have h6 := (loopGraph N N' A⁻¹).add_mem (truncatePair_mem_loopGraph hN
      (Matrix.nonsing_inv_mul A hu) hA hA' (windowVec_mem_bound v)) h5
    convert h6 using 1
    funext p
    rcases p with p | p <;>
      simp [truncatePair_apply, truncate_windowVec, hv, hy]
  · rw [← span_graphColumn_eq hN (Matrix.mul_nonsing_inv A hu) (Matrix.nonsing_inv_mul A hu)
      hA hA']
    exact Submodule.span_le.2 (Set.range_subset_iff.2 hcol)

/-- One direction of equality of graphs. -/
theorem loopGraph_le {B B' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (h : B * B' = 1) (hcong : ∀ i j, (A' * B - 1 : Matrix _ _ _) i j ∈ degreeGE ((2 * N : ℕ) : ℤ)) :
    loopGraph N N' B' ≤ loopGraph N N' A' := by
  intro x hx
  obtain ⟨u, hu, hu', -⟩ := exists_truncatePair_of_mem_loopGraph h hx
  rw [mem_loopGraph_iff] at hx ⊢
  have h1 := mulVec_mem_bound hcong (q := (N : ℤ)) (by omega) hu
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
  nth_rw 1 [hu'] at h1
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.mul_one] at h1
  have h2 := add_mem h1 hx
  rw [← hu'] at h2
  convert h2 using 1
  abel

/-- Matrices with the same graph are congruent modulo `t ^ (2 N)`. -/
theorem sub_one_mem_degreeGE (hN : N' = N + M) {B B' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (h' : B' * B = 1) (hB : ∀ i j, B i j ∈ degreeGE (-M : ℤ))
    (hB' : ∀ i j, B' i j ∈ degreeGE (-M : ℤ)) (hA' : ∀ i j, A' i j ∈ degreeGE (-M : ℤ))
    (heq : loopGraph N N' B' ≤ loopGraph N N' A') (i j : Fin n) :
    (A' * B - 1 : Matrix _ _ _) i j ∈ degreeGE ((2 * N : ℕ) : ℤ) := by
  classical
  set u : Fin n → LaurentSeries k := Pi.single j (HahnSeries.single (-(N : ℤ)) 1) with hu'
  have hu : u ∈ bound (-N : ℤ) := fun l q hq => by
    rcases eq_or_ne l j with rfl | hl
    · rw [hu', Pi.single_eq_same]
      exact HahnSeries.coeff_single_of_ne (by omega)
    · simp [hu', Pi.single_eq_of_ne hl]
  have h1 := mem_loopGraph_iff.1 (heq (truncatePair_mem_loopGraph hN h' hB hB' hu))
  rw [truncatePair_apply, Sum.elim_comp_inl, Sum.elim_comp_inr] at h1
  have h2 := mulVec_mem_bound hA' (q := (N : ℤ)) (by omega)
    (sub_windowVec_truncate_mem (mulVec_mem_bound hB (q := (-N' : ℤ)) (by omega) hu))
  have h3 := sub_mem (add_mem h1 h2) (sub_windowVec_truncate_mem hu)
  have h4 : (A' * B - 1) *ᵥ u ∈ bound (N : ℤ) := by
    convert h3 using 1
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  intro m hm
  have h5 := h4 i (m - N) (by omega)
  rw [hu', Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, op_smul_eq_mul,
    HahnSeries.coeff_mul_single, mul_one, sub_neg_eq_add, sub_add_cancel] at h5
  exact h5

/-- **Equality of graphs.** -/
theorem loopGraph_eq_iff (hN : N' = N + M) {B B' : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hAA : A * A' = 1) (hAA' : A' * A = 1) (hBB : B * B' = 1) (hBB' : B' * B = 1)
    (hA : ∀ i j, A i j ∈ degreeGE (-M : ℤ)) (hA' : ∀ i j, A' i j ∈ degreeGE (-M : ℤ))
    (hB : ∀ i j, B i j ∈ degreeGE (-M : ℤ)) (hB' : ∀ i j, B' i j ∈ degreeGE (-M : ℤ)) :
    loopGraph N N' A' = loopGraph N N' B' ↔
      (∀ i j, (A' * B - 1 : Matrix _ _ _) i j ∈ degreeGE ((2 * N : ℕ) : ℤ)) ∧
        ∀ i j, (B' * A - 1 : Matrix _ _ _) i j ∈ degreeGE ((2 * N : ℕ) : ℤ) :=
  ⟨fun h => ⟨sub_one_mem_degreeGE hN hBB' hB hB' hA' h.ge,
      sub_one_mem_degreeGE hN hAA' hA hA' hB' h.le⟩,
    fun h => le_antisymm (loopGraph_le hAA h.2) (loopGraph_le hBB h.1)⟩

end LanglandsSatake

end
