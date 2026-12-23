/-
Two turns that share their backward edge.
-/
import Canon.Lemmas.FoamCategories.ColouredKR.RowWeights
import Canon.Lemmas.FoamCategories.ColouredKR.TriangularRegular
import Canon.Lemmas.FoamCategories.ColouredKR.UnionPolynomial
import Canon.Lemmas.FoamCategories.Comparison.PowerSumDerivative
import Canon.Lemmas.FoamCategories.Comparison.TwistReduction
import Canon.Lemmas.FoamCategories.Comparison.VertexWeb

/-!
# Two turns that share their backward edge

Two vertices, one from an `n`-edge to the alphabets `X`, `B` and one from `X'`, `B` to an
`n`-edge, with both `n`-edges set to `0`: their `2 n` rows are twisted to the rows of an arc from
`X'` to `X`, to rows `(0, e_j(X ∪ B))`, `j ≤ c`, that eliminate the `c` variables of `B`, and to
rows `(0, 0)`.  With `c = 0` this is the cut of an `n`-edge.

* `FoamCat.aeval_powerSum_mul`: power sums of two alphabets add.
* `FoamCat.TurnPair.twistsTo_normal`: the twist in the universal ring.
-/

open MvPolynomial

namespace FoamCat

/-- A telescoping quotient of a homogeneous polynomial is homogeneous. -/
theorem isWeightedHomogeneous_telescopingQuotient {k : Type*} [CommRing k] {σ : Type*}
    {w : σ → ℤ} {m : ℕ} {h : MvPolynomial (Fin m) k} {D : ℤ}
    (hh : IsWeightedHomogeneous (fun i : Fin m => 2 * (((i : ℕ) : ℤ) + 1)) h D)
    {a b : Fin m → MvPolynomial σ k}
    (ha : ∀ i, IsWeightedHomogeneous w (a i) (2 * (((i : ℕ) : ℤ) + 1)))
    (hb : ∀ i, IsWeightedHomogeneous w (b i) (2 * (((i : ℕ) : ℤ) + 1))) (i : Fin m) :
    IsWeightedHomogeneous w (telescopingQuotient k h a b i)
      (D - 2 * (((i : ℕ) : ℤ) + 1)) := by
  refine isWeightedHomogeneous_differenceQuotient (isGradedPoly_aeval (fun j => ?_) hh)
    (ha i) (hb i)
  split_ifs with h₁ h₂
  · exact isGradedPoly_C (hb j)
  · subst h₂
    exact isGradedPoly_X
  · exact isGradedPoly_C (ha j)

/-- The power sum of two alphabets is the sum of their power sums. -/
theorem aeval_powerSum_mul {K : Type} [Field K] [CharZero K] {A : Type*} [CommRing A] [Algebra K A]
    {a c n : ℕ} (hn : a + c = n) (N : ℕ) {P Q : Polynomial A} (hP0 : P.coeff 0 = 1)
    (hP : P.natDegree ≤ a) (hQ0 : Q.coeff 0 = 1) (hQ : Q.natDegree ≤ c) :
    aeval (fun i : Fin n => (P * Q).coeff ((i : ℕ) + 1)) (powerSumInElementary K n N) =
      aeval (fun i : Fin a => P.coeff ((i : ℕ) + 1)) (powerSumInElementary K a N) +
        aeval (fun i : Fin c => Q.coeff ((i : ℕ) + 1)) (powerSumInElementary K c N) := by
  classical
  subst hn
  let W := vertexWeb a c true
  let φ : MvPolynomial W.Var K →ₐ[K] A :=
    aeval fun v => (Sum.elim ![P, Q, 1] Empty.elim v.1).coeff ((v.2 : ℕ) + 1)
  have h₀ : (segmentPoly W.colour K (Sum.inl 0)).map φ.toRingHom = P :=
    map_segmentPoly _ _ hP0 hP fun i => by simp [φ]
  have h₁ : (segmentPoly W.colour K (Sum.inl 1)).map φ.toRingHom = Q :=
    map_segmentPoly _ _ hQ0 hQ fun i => by simp [φ]
  have h := congrArg φ (W.aeval_powerSum_unionPoly (K := K) N (l := W.outs 0) (by simp [W])
    (m := a + c) (by simp [W, MarkedWeb.colour]))
  rw [← AlgHom.comp_apply, comp_aeval, map_list_sum] at h
  have hu : (fun i : Fin (a + c) => φ (W.esymmUnion K (W.outs 0) ((i : ℕ) + 1))) =
      fun i : Fin (a + c) => (P * Q).coeff ((i : ℕ) + 1) := funext fun i => by
    rw [MarkedWeb.esymmUnion_eq, ← AlgHom.coe_toRingHom, ← Polynomial.coeff_map,
      show W.outs 0 = [Sum.inl 0, Sum.inl 1] from rfl, MarkedWeb.unionPoly_pair,
      Polynomial.map_mul, ← AlgHom.toRingHom_eq_coe, h₀, h₁]
  rw [hu] at h
  rw [h, show W.outs 0 = [Sum.inl 0, Sum.inl 1] from rfl]
  simp only [W, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    MarkedWeb.segmentPower, ← AlgHom.comp_apply, comp_aeval]
  simp [φ]
  rfl

namespace TurnPair

variable (k : Type) [Field k] [CharZero k] (a c n : ℕ)

/-- The colours of `X`, `X'` and `B`. -/
abbrev colour : Fin 3 → ℕ := ![a, a, c]

/-- The variables of the three alphabets. -/
abbrev Var : Type := Σ s : Fin 3, Fin (colour a c s)

/-- The union of `X` and `B`. -/
noncomputable def outsPoly : Polynomial (MvPolynomial (Var a c) k) :=
  segmentPoly (colour a c) k 0 * segmentPoly (colour a c) k 2

/-- The union of `X'` and `B`. -/
noncomputable def insPoly : Polynomial (MvPolynomial (Var a c) k) :=
  segmentPoly (colour a c) k 1 * segmentPoly (colour a c) k 2

/-- The degree of the right entry of a row. -/
def rowDeg (r : Fin n ⊕ Fin n) : ℤ :=
  2 * (((Sum.elim id id r : Fin n) : ℕ) + 1)

/-- The rows of the two turns with the `n`-edges set to `0`. -/
noncomputable def entries :
    (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → MvPolynomial (Var a c) k :=
  Sum.elim
    (Sum.elim
      (telescopingQuotient k (powerSumInElementary k n n)
        (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)) 0)
      (telescopingQuotient k (powerSumInElementary k n n)
        0 fun j => (insPoly k a c).coeff ((j : ℕ) + 1)))
    (Sum.elim (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1))
      fun j => -(insPoly k a c).coeff ((j : ℕ) + 1))

/-- The differences of the variables of `X` and `X'`. -/
noncomputable def arcRight (j : Fin n) : MvPolynomial (Var a c) k :=
  if h : (j : ℕ) < a then X ⟨0, ⟨j, h⟩⟩ - X ⟨1, ⟨j, h⟩⟩ else 0

/-- The left entries of the arc from `X'` to `X`. -/
noncomputable def arcLeft (j : Fin n) : MvPolynomial (Var a c) k :=
  if h : (j : ℕ) < a then telescopingQuotient k (powerSumInElementary k a n)
    (fun i => X ⟨0, i⟩) (fun i => X ⟨1, i⟩) ⟨j, h⟩ else 0

/-- The rows of the arc, those that eliminate `B` and zero rows. -/
noncomputable def normal :
    (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → MvPolynomial (Var a c) k :=
  Sum.elim
    (Sum.elim 0 (arcLeft k a c n))
    (Sum.elim (fun j => if (j : ℕ) < c then (outsPoly k a c).coeff ((j : ℕ) + 1) else 0)
      (arcRight k a c n))

variable {k a c n}

omit [CharZero k] in
/-- The coefficients of the union of two alphabets are homogeneous. -/
theorem isWeightedHomogeneous_coeff_mul (s t : Fin 3) (j : ℕ) :
    IsWeightedHomogeneous MarkedWeb.varDegree
      ((segmentPoly (colour a c) k s * segmentPoly (colour a c) k t).coeff (j + 1))
      (2 * ((j : ℤ) + 1)) := by
  have h := ((isGradedPoly_segmentPoly (colour a c) k s).mul
    (isGradedPoly_segmentPoly (colour a c) k t)) (j + 1)
  convert h using 1
  push_cast
  ring

omit [CharZero k] in
/-- Two alphabets of two free `n`-edges: their rows are those of one difference and of one
alphabet. -/
theorem twistsTo_free :
    TwistsTo (MarkedWeb.varDegree (c := fun _ : Fin 2 => n)) (2 * ((n : ℤ) + 1)) (rowDeg n)
      (Sum.elim
        (Sum.elim
          (telescopingQuotient k (powerSumInElementary k n n) (fun j => X ⟨0, j⟩) 0)
          (telescopingQuotient k (powerSumInElementary k n n) 0 fun j => X ⟨1, j⟩))
        (Sum.elim (fun j => X ⟨0, j⟩) fun j => -X ⟨1, j⟩) :
          _ → MvPolynomial (Σ _ : Fin 2, Fin n) k)
      (Sum.elim
        (Sum.elim 0 (telescopingQuotient k (powerSumInElementary k n n)
          (fun j => X ⟨0, j⟩) fun j => X ⟨1, j⟩))
        (Sum.elim (fun j => X ⟨0, j⟩) fun j => X ⟨0, j⟩ - X ⟨1, j⟩)) := by
  classical
  set w := MarkedWeb.varDegree (c := fun _ : Fin 2 => n)
  set P := powerSumInElementary k n n
  set u : Fin n → MvPolynomial (Σ _ : Fin 2, Fin n) k := fun j => X ⟨0, j⟩
  set v : Fin n → MvPolynomial (Σ _ : Fin 2, Fin n) k := fun j => X ⟨1, j⟩
  set f := Sum.elim (Sum.elim (telescopingQuotient k P u 0) (telescopingQuotient k P 0 v))
    (Sum.elim u fun j => -v j)
  have hP := isWeightedHomogeneous_powerSumInElementary k n n
  have hX : ∀ (s : Fin 2) (j : Fin n),
      IsWeightedHomogeneous w (X ⟨s, j⟩ : MvPolynomial (Σ _ : Fin 2, Fin n) k)
        (2 * (((j : ℕ) : ℤ) + 1)) := fun s j => isWeightedHomogeneous_X k w _
  have h0 : ∀ j : Fin n, IsWeightedHomogeneous w (0 : MvPolynomial (Σ _ : Fin 2, Fin n) k)
      (2 * (((j : ℕ) : ℤ) + 1)) := fun j => isWeightedHomogeneous_zero k w _
  have hf : ∀ z, IsWeightedHomogeneous w (f z) (entryDegree (2 * ((n : ℤ) + 1)) (rowDeg n) z) := by
    rintro ((j | j) | (j | j))
    · exact isWeightedHomogeneous_telescopingQuotient hP (hX 0) h0 j
    · exact isWeightedHomogeneous_telescopingQuotient hP h0 (hX 1) j
    · exact hX 0 j
    · exact (hX 1 j).neg
  set c' : Fin n ⊕ Fin n → MvPolynomial (Σ _ : Fin 2, Fin n) k :=
    Sum.elim u fun j => u j - v j with hc'
  obtain ⟨g, hg, hgr, -⟩ := TwistsTo.exists_rows hf (fun _ => 0) c'
    (Sum.rec (hX 0) fun j => (hX 0 j).sub (hX 1 j))
    (Finset.univ.filter fun r => r.isRight)
    (by rintro (j | j) hj <;> simp [hc', f] at hj ⊢)
    (by
      rintro (j | j) hj
      · simp at hj
      · refine (congrArg (· ∈ Ideal.span _) (show -v j - c' (Sum.inr j) = -c' (Sum.inl j) by
          simp [hc']; ring)).mpr (neg_mem (Ideal.subset_span ⟨Sum.inl j, by simp, rfl⟩)))
  have hgh := hg.isWeightedHomogeneous hf
  refine hg.trans (Eq.subst (motive := TwistsTo w _ _ g) ?_ (TwistsTo.exists_left hgh
    (Sum.elim 0 (telescopingQuotient k P u v)) ?_ Finset.univ
    (Sum.elim (fun j : Fin n => (j : ℕ)) fun j : Fin n => n + (j : ℕ)) ?_ ?_
    (fun i hi => absurd (by simp) hi)
    ?_))
  · funext z
    rcases z with r | r
    · rfl
    · simp [hgr, hc']
  · rintro (j | j)
    · exact isWeightedHomogeneous_zero k w _
    · exact isWeightedHomogeneous_telescopingQuotient hP (hX 0) (hX 1) j
  · rintro (i | i) - (j | j) - h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  · intro r _ p hp
    simp only [hgr] at hp ⊢
    have hsupp : ∀ (s t : Fin 2) (i : Fin n), s ≠ t →
        (X ⟨s, i⟩ : MvPolynomial (Σ _ : Fin 2, Fin n) k) ∈
          supported k (Set.range fun l : Fin n => (⟨t, l⟩ : Σ _ : Fin 2, Fin n))ᶜ :=
      fun s t i h => Algebra.subset_adjoin
        ⟨⟨s, i⟩, fun ⟨l, e⟩ => h (congrArg Sigma.fst e).symm, rfl⟩
    rcases r with j | j
    · have e : c' '' {s | s ∈ Finset.univ ∧
          Sum.elim (fun j : Fin n => (j : ℕ)) (fun j : Fin n => n + (j : ℕ)) s <
          (j : ℕ)} = (fun i : Fin n => X (⟨0, i⟩ : Σ _ : Fin 2, Fin n) - 0) '' {i | i < j} := by
        ext q
        constructor
        · rintro ⟨(i | i), ⟨-, hi⟩, rfl⟩
          · exact ⟨i, hi, by simp [hc', u]⟩
          · simp at hi; omega
        · rintro ⟨i, hi, rfl⟩
          exact ⟨Sum.inl i, ⟨Finset.mem_univ _, hi⟩, by simp [hc', u]⟩
      simp only [Sum.elim_inl] at hp ⊢
      rw [e] at hp ⊢
      have h := mem_span_of_linear (z := fun i : Fin n => (⟨0, i⟩ : Σ _ : Fin 2, Fin n))
        (fun i i' h => by simpa using h) (g := fun _ => (0 : MvPolynomial _ k))
        (fun _ => zero_mem _) (G := ∅) (Set.empty_subset _) j p
      rw [Set.empty_union] at h
      exact h (by simpa [hc', u] using hp)
    · have e : Ideal.span (c' '' {s | s ∈ Finset.univ ∧
          Sum.elim (fun j : Fin n => (j : ℕ)) (fun j : Fin n => n + (j : ℕ)) s < n + (j : ℕ)}) =
          Ideal.span (Set.range u ∪ (fun i => v i - u i) '' {i | i < j}) := by
        refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
        · rintro _ ⟨(i | i), ⟨-, hi⟩, rfl⟩
          · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
          · rw [show c' (Sum.inr i) = -(v i - u i) by simp [hc']]
            exact neg_mem (Ideal.subset_span (Or.inr ⟨i, by simpa using hi, rfl⟩))
        · rintro _ (⟨i, rfl⟩ | ⟨i, hi, rfl⟩)
          · exact Ideal.subset_span ⟨Sum.inl i, ⟨Finset.mem_univ _, by
              simp only [Sum.elim_inl]; omega⟩, rfl⟩
          · show v i - u i ∈ _
            rw [show v i - u i = -c' (Sum.inr i) by simp [hc']]
            exact neg_mem (Ideal.subset_span ⟨Sum.inr i, ⟨Finset.mem_univ _, by
              simpa using Fin.lt_def.1 hi⟩, rfl⟩)
      simp only [Sum.elim_inr] at hp ⊢
      rw [e] at hp ⊢
      refine mem_span_of_linear (z := fun i : Fin n => (⟨1, i⟩ : Σ _ : Fin 2, Fin n))
        (fun i i' h => by simpa using h) (fun i => hsupp 0 1 i (by decide))
        (by rintro _ ⟨i, rfl⟩; exact hsupp 0 1 i (by decide)) j p ?_
      rw [← neg_sub (u j) (v j), neg_mul]
      exact neg_mem (by simpa [hc'] using hp)
  · have hpot : ∑ r, g (Sum.inl r) * g (Sum.inr r) = ∑ r, f (Sum.inl r) * f (Sum.inr r) :=
      hg.sum_mul_eq.symm
    simp only [sub_mul, Finset.sum_sub_distrib, hgr] at hpot ⊢
    rw [hpot, sub_eq_zero]
    have e₁ := sum_telescopingQuotient_mul_eq P u 0
    have e₂ := sum_telescopingQuotient_mul_eq P 0 v
    have e₃ := sum_telescopingQuotient_mul_eq P u v
    simp only [Pi.zero_apply, sub_zero, zero_sub] at e₁ e₂
    simp only [Fintype.sum_sum_type, f, hc', Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, e₁, e₂, e₃]
    ring

omit [CharZero k] in
/-- The diagonal derivative of the power sum vanishes at the origin. -/
theorem telescopingQuotient_powerSum_zero {A : Type*} [CommRing A] [Algebra k A] (j : Fin n) :
    telescopingQuotient k (powerSumInElementary k n n) (0 : Fin n → A) 0 j = 0 := by
  rw [telescopingQuotient_self]
  have hj := j.isLt
  have h := pderiv_powerSumInElementary_sub_mem k (r := n) (N := n) ⟨n - 1 - j, by omega⟩ j
    (by simp only; omega)
  have h' := Ideal.mem_map_of_mem (aeval (0 : Fin n → A) : MvPolynomial (Fin n) k →ₐ[k] A) h
  rw [Ideal.map_span, Ideal.span_eq_bot.2 ?_, Ideal.mem_bot] at h'
  · simpa using h'
  · rintro _ ⟨_, ⟨l, -, rfl⟩, rfl⟩
    simp

omit [CharZero k] in
/-- The telescoping quotients of the power sum lie in every ideal that contains both points. -/
theorem telescopingQuotient_mem {A : Type*} [CommRing A] [Algebra k A] {I : Ideal A}
    {u v : Fin n → A} (hu : ∀ i, u i ∈ I) (hv : ∀ i, v i ∈ I) (j : Fin n) :
    telescopingQuotient k (powerSumInElementary k n n) u v j ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k, map_telescopingQuotient]
  have h₀ : ∀ w : Fin n → A, (∀ i, w i ∈ I) → Ideal.Quotient.mkₐ k I ∘ w = 0 := fun w hw =>
    funext fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hw i)
  rw [h₀ u hu, h₀ v hv, telescopingQuotient_powerSum_zero]

/-- The coefficients of the union of `X` and `B` lie in the ideal of those up to `c`, of the
differences of `X` and `X'` and of the left entries of the arc. -/
theorem outsPoly_coeff_mem (hn : a + c = n) (j : Fin n) :
    (outsPoly k a c).coeff ((j : ℕ) + 1) ∈
      Ideal.span ({x | ∃ i : Fin n, (i : ℕ) < c ∧ (outsPoly k a c).coeff ((i : ℕ) + 1) = x} ∪
        Set.range (fun i : Fin a => X ⟨0, i⟩ - X ⟨1, i⟩) ∪
        Set.range fun i : Fin a => telescopingQuotient k (powerSumInElementary k a n)
          (fun l => X ⟨0, l⟩) (fun l => X ⟨1, l⟩) i) := by
  classical
  set I : Ideal (MvPolynomial (Var a c) k) := Ideal.span _ with hI
  set P := powerSumInElementary k n n
  set E : Fin n → MvPolynomial (Var a c) k := fun i => (outsPoly k a c).coeff ((i : ℕ) + 1) with hE
  set segX := segmentPoly (colour a c) k 0
  set segB := segmentPoly (colour a c) k 2
  set xs : Fin a → MvPolynomial (Var a c) k := fun l => X ⟨0, l⟩
  -- the left entries of the arc are the derivatives by `X` modulo the differences
  have hder : ∀ i : Fin a, aeval xs (pderiv i (powerSumInElementary k a n)) ∈ I := fun i => by
    rw [← telescopingQuotient_self]
    have hv : telescopingQuotient k (powerSumInElementary k a n) xs (fun l => X ⟨1, l⟩) i ∈ I :=
      Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk k,
      map_telescopingQuotient] at hv ⊢
    convert hv using 2
    funext l
    simp only [Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk, xs]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span (Or.inl (Or.inr ⟨l, rfl⟩)))
  -- the derivative of the union by `X`
  have hB : ∀ v : Var a c, v.1 = 0 → ∀ m, pderiv v (segB.coeff m) = 0 := fun v hv m => by
    rcases m with _ | m
    · simp [segB, coeff_zero_segmentPoly]
    · simp only [segB, coeff_succ_segmentPoly]
      split_ifs with h
      · exact pderiv_X_of_ne fun e =>
          absurd ((congrArg Sigma.fst e).trans hv) (by simp)
      · exact map_zero _
  have hXB : ∀ v : Var a c, v.1 = 0 → ∀ l : Fin n, pderiv v (E l) =
      if (v.2 : ℕ) ≤ (l : ℕ) then segB.coeff ((l : ℕ) - v.2) else 0 := by
    rintro ⟨s₀, i⟩ hv l
    obtain rfl : s₀ = 0 := hv
    have hX : ∀ m, pderiv (⟨0, i⟩ : Var a c) (segX.coeff m) = if m = (i : ℕ) + 1 then 1 else 0 :=
      fun m => by
        rcases m with _ | m
        · simp [segX, coeff_zero_segmentPoly]
        · simp only [segX, coeff_succ_segmentPoly]
          by_cases h : m = i
          · subst h
            rw [if_pos rfl, dif_pos i.isLt]
            exact pderiv_X_self _
          · rw [if_neg (show ¬m + 1 = (i : ℕ) + 1 by omega)]
            split_ifs
            · exact pderiv_X_of_ne fun e => h (by
                have := congrArg (fun v : Var a c => (v.2 : ℕ)) e
                simpa using this)
            · exact map_zero _
    simp only [hE, outsPoly, Polynomial.coeff_mul, map_sum]
    rw [Finset.sum_congr rfl fun x _ => show pderiv (⟨0, i⟩ : Var a c)
        (segX.coeff x.1 * segB.coeff x.2) = if x.1 = (i : ℕ) + 1 then segB.coeff x.2 else 0 by
      rw [pderiv_mul, hB ⟨0, i⟩ rfl, hX, mul_zero, add_zero, ite_mul, one_mul, zero_mul],
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun p q => if p = (i : ℕ) + 1 then segB.coeff q else 0), Finset.sum_ite_eq']
    simp only [Finset.mem_range, Nat.succ_eq_add_one, Nat.lt_add_one_iff]
    split_ifs <;> first | rfl | (congr 1; omega)
  have hsum : ∀ i : Fin a, ∑ l : Fin n,
      aeval E (pderiv l P) * (if (i : ℕ) ≤ (l : ℕ) then segB.coeff ((l : ℕ) - i) else 0) ∈ I :=
    fun i => by
    have h := congrArg (pderiv (⟨0, i⟩ : Var a c)) (aeval_powerSum_mul (K := k) hn n
      (coeff_zero_segmentPoly (colour a c) k 0) (natDegree_segmentPoly_le _ k 0)
      (coeff_zero_segmentPoly (colour a c) k 2) (natDegree_segmentPoly_le _ k 2))
    change pderiv _ (aeval E P) = _ at h
    rw [pderiv_aeval, map_add, pderiv_aeval, pderiv_aeval] at h
    simp only [hXB ⟨0, i⟩ rfl] at h
    rw [h]
    refine add_mem (sum_mem fun l _ => Ideal.mul_mem_right _ _ ?_) (sum_mem fun l _ => ?_)
    · convert hder l using 3
      funext l'
      simp [xs, coeff_succ_segmentPoly, colour]
    · rw [hB ⟨0, i⟩ rfl ((l : ℕ) + 1), mul_zero]
      exact zero_mem _
  -- the derivative by `e_{n + 1 - m}` is a multiple of the `m`-th coefficient modulo those before
  have hlin : ∀ (i l : Fin n), (i : ℕ) + l + 1 = n → (∀ i' < i, E i' ∈ I) →
      aeval E (pderiv l P) - (-1) ^ (n + 1) * (n + 1 : ℕ) * E i ∈ I := fun i l h hlow => by
    have h' := Ideal.mem_map_of_mem (aeval E : MvPolynomial (Fin n) k →ₐ[k] _)
      (pderiv_powerSumInElementary_sub_mem k i l h)
    rw [Ideal.map_span] at h'
    refine Ideal.span_le.2 ?_ (by simpa using h')
    rintro _ ⟨_, ⟨i', hi', rfl⟩, rfl⟩
    simpa using hlow i' hi'
  obtain ⟨m, hm⟩ := j
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hmc : m < c
    · exact Ideal.subset_span (Or.inl (Or.inl ⟨⟨m, hm⟩, hmc, rfl⟩))
    have hlow : ∀ i' : Fin n, (i' : ℕ) < m → E i' ∈ I := fun i' h => ih i' h i'.isLt
    let l₀ : Fin n := ⟨n - 1 - m, by omega⟩
    have hl₀ : aeval E (pderiv l₀ P) ∈ I := by
      have h := hsum ⟨n - 1 - m, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)] at h
      simp only [l₀, le_refl, if_true, Nat.sub_self, segB, coeff_zero_segmentPoly, mul_one] at h
      refine (add_mem_cancel_right (sum_mem fun l hl => ?_)).1 h
      have hne : (l : ℕ) ≠ n - 1 - m := fun e => (Finset.mem_erase.1 hl).1 (Fin.ext e)
      split_ifs with hle
      · refine Ideal.mul_mem_right _ _ ?_
        have hlt : n - 1 - (l : ℕ) < m := by omega
        have hl' := hlin ⟨n - 1 - l, by omega⟩ l (by simp only; omega)
          fun i' hi' => hlow i' (by have := Fin.lt_def.1 hi'; simp only at this; omega)
        have hlow' := hlow ⟨n - 1 - l, by omega⟩ hlt
        have := add_mem hl' (Ideal.mul_mem_left I ((-1) ^ (n + 1) * (n + 1 : ℕ)) hlow')
        simpa using this
      · simp
    have hmem : (-1) ^ (n + 1) * (n + 1 : ℕ) * E ⟨m, hm⟩ ∈ I := by
      have h := hlin ⟨m, hm⟩ l₀ (by simp only [l₀]; omega) fun i' hi' => hlow i' hi'
      simpa using sub_mem hl₀ h
    have hu : IsUnit ((-1) ^ (n + 1) * ((n + 1 : ℕ) : MvPolynomial (Var a c) k)) := by
      refine ((isUnit_one.neg).pow _).mul ?_
      rw [← map_natCast (C : k →+* MvPolynomial (Var a c) k)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))).map _
    exact (Ideal.unit_mul_mem_iff_mem I hu).1 hmem

omit [CharZero k] in
/-- The coefficients of the generating polynomials of `X` and `X'`. -/
theorem coeff_succ_arc (m : ℕ) :
    (segmentPoly (colour a c) k 0).coeff (m + 1) =
      (if h : m < a then X (⟨0, ⟨m, h⟩⟩ : Var a c) else 0) ∧
    (segmentPoly (colour a c) k 1).coeff (m + 1) =
      (if h : m < a then X (⟨1, ⟨m, h⟩⟩ : Var a c) else 0) :=
  ⟨coeff_succ_segmentPoly _ _ _ _, coeff_succ_segmentPoly _ _ _ _⟩

omit [CharZero k] in
/-- The differences of `X` and `X'` are homogeneous. -/
theorem isWeightedHomogeneous_arcRight (j : Fin n) :
    IsWeightedHomogeneous MarkedWeb.varDegree (arcRight k a c n j)
      (2 * (((j : ℕ) : ℤ) + 1)) := by
  rw [arcRight]
  split_ifs
  · exact (isWeightedHomogeneous_X k _ _).sub (isWeightedHomogeneous_X k _ _)
  · exact isWeightedHomogeneous_zero k _ _

omit [CharZero k] in
/-- The coefficients of the differences of the generating polynomials are triangular in the
differences of the variables. -/
theorem coeff_sub_sub_mem (m : ℕ) (j : Fin n) (hm : m ≤ (j : ℕ) + 1) :
    (segmentPoly (colour a c) k 0 - segmentPoly (colour a c) k 1).coeff m -
        (if m = (j : ℕ) + 1 then arcRight k a c n j else 0) ∈
      Ideal.span (arcRight k a c n '' {l | l < j}) := by
  rw [Polynomial.coeff_sub]
  rcases m with _ | m
  · simp [coeff_zero_segmentPoly]
  · rw [(coeff_succ_arc m).1, (coeff_succ_arc m).2]
    by_cases hmj : m = j
    · subst hmj
      rw [if_pos rfl, arcRight]
      split_ifs <;> simp
    · rw [if_neg (by omega), sub_zero]
      by_cases hma : m < a
      · refine Ideal.subset_span ⟨⟨m, by omega⟩, Fin.lt_def.2 (by simp only; omega), ?_⟩
        simp [arcRight, hma]
      · simp [dif_neg hma]

omit [CharZero k] in
/-- The difference of the two unions is triangular in the differences of the variables. -/
theorem coeff_sub_mem (j : Fin n) :
    (outsPoly k a c).coeff ((j : ℕ) + 1) - (insPoly k a c).coeff ((j : ℕ) + 1) -
      arcRight k a c n j ∈ Ideal.span (arcRight k a c n '' {l | l < j}) := by
  simp only [outsPoly, insPoly]
  rw [← Polynomial.coeff_sub, ← sub_mul, Polynomial.coeff_mul,
    show arcRight k a c n j = ∑ x ∈ Finset.antidiagonal ((j : ℕ) + 1),
        (if x.1 = (j : ℕ) + 1 then arcRight k a c n j else 0) *
          (segmentPoly (colour a c) k 2).coeff x.2 by
      rw [Finset.sum_eq_single ((j : ℕ) + 1, 0)]
      · simp [coeff_zero_segmentPoly]
      · rintro ⟨p, q⟩ hpq hne
        rw [Finset.mem_antidiagonal] at hpq
        rw [if_neg fun e => hne (Prod.ext e (by simp only at hpq e ⊢; omega)), zero_mul]
      · simp, ← Finset.sum_sub_distrib]
  refine sum_mem fun x hx => ?_
  rw [Finset.mem_antidiagonal] at hx
  rw [← sub_mul]
  exact Ideal.mul_mem_right _ _ (coeff_sub_sub_mem x.1 j (by omega))

/-- The power sums of the two unions differ by those of `X` and `X'`. -/
theorem aeval_powerSum_sub (hn : a + c = n) :
    aeval (fun j : Fin n => (outsPoly k a c).coeff ((j : ℕ) + 1)) (powerSumInElementary k n n) -
      aeval (fun j : Fin n => (insPoly k a c).coeff ((j : ℕ) + 1)) (powerSumInElementary k n n) =
    aeval (fun i : Fin a => X (⟨0, i⟩ : Var a c)) (powerSumInElementary k a n) -
      aeval (fun i : Fin a => X (⟨1, i⟩ : Var a c)) (powerSumInElementary k a n) := by
  have key : ∀ P : Polynomial (MvPolynomial (Var a c) k), P.coeff 0 = 1 → P.natDegree ≤ a →
      aeval (fun j : Fin n => (P * segmentPoly (colour a c) k 2).coeff ((j : ℕ) + 1))
          (powerSumInElementary k n n) =
        aeval (fun i : Fin a => P.coeff ((i : ℕ) + 1)) (powerSumInElementary k a n) +
          aeval (fun i : Fin c => (segmentPoly (colour a c) k 2).coeff ((i : ℕ) + 1))
            (powerSumInElementary k c n) := fun P h0 h =>
    aeval_powerSum_mul hn n h0 h (coeff_zero_segmentPoly (colour a c) k 2)
      (natDegree_segmentPoly_le (colour a c) k 2)
  have hX : (fun i : Fin a => (segmentPoly (colour a c) k 0).coeff ((i : ℕ) + 1)) =
      fun i : Fin a => X (⟨0, i⟩ : Var a c) :=
    _root_.funext fun i => (coeff_succ_arc i.val).1.trans (dif_pos i.isLt)
  have hX' : (fun i : Fin a => (segmentPoly (colour a c) k 1).coeff ((i : ℕ) + 1)) =
      fun i : Fin a => X (⟨1, i⟩ : Var a c) :=
    _root_.funext fun i => (coeff_succ_arc i.val).2.trans (dif_pos i.isLt)
  rw [outsPoly, insPoly,
    key _ (coeff_zero_segmentPoly _ _ _) (natDegree_segmentPoly_le (colour a c) k 0),
    key _ (coeff_zero_segmentPoly _ _ _) (natDegree_segmentPoly_le (colour a c) k 1),
    add_sub_add_right_eq_sub, hX, hX']

omit [CharZero k] in
/-- The rows of the two turns are homogeneous. -/
theorem isWeightedHomogeneous_entries (z : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) :
    IsWeightedHomogeneous MarkedWeb.varDegree (entries k a c n z)
      (entryDegree (2 * ((n : ℤ) + 1)) (rowDeg n) z) := by
  have hP := isWeightedHomogeneous_powerSumInElementary k n n
  have h0 : ∀ j : Fin n, IsWeightedHomogeneous (MarkedWeb.varDegree (c := colour a c))
      (0 : MvPolynomial (Var a c) k) (2 * (((j : ℕ) : ℤ) + 1)) :=
    fun j => isWeightedHomogeneous_zero k _ _
  rcases z with (j | j) | (j | j)
  · exact isWeightedHomogeneous_telescopingQuotient hP
      (fun i => isWeightedHomogeneous_coeff_mul 0 2 i) h0 j
  · exact isWeightedHomogeneous_telescopingQuotient hP h0
      (fun i => isWeightedHomogeneous_coeff_mul 1 2 i) j
  · exact isWeightedHomogeneous_coeff_mul 0 2 j
  · exact (isWeightedHomogeneous_coeff_mul 1 2 j).neg

omit [CharZero k] in
/-- The first steps: the rows of the first turn keep `e_j(X ∪ B)` alone and those of the second
get the differences of `X` and `X'`, the left entries in the ideal of both. -/
theorem exists_twistsTo_turns :
    ∃ e : Fin n → MvPolynomial (Var a c) k,
      TwistsTo (MarkedWeb.varDegree (c := colour a c)) (2 * ((n : ℤ) + 1)) (rowDeg n)
        (entries k a c n)
        (Sum.elim (Sum.elim 0 e)
          (Sum.elim (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)) (arcRight k a c n))) ∧
      ∀ j, e j ∈ Ideal.span (Set.range (fun j : Fin n => (outsPoly k a c).coeff ((j : ℕ) + 1)) ∪
        Set.range (arcRight k a c n)) := by
  classical
  set w := MarkedWeb.varDegree (c := colour a c)
  set P := powerSumInElementary k n n
  have hP := isWeightedHomogeneous_powerSumInElementary k n n
  set U : Fin n → MvPolynomial (Var a c) k := fun j => (outsPoly k a c).coeff ((j : ℕ) + 1) with hU
  set V : Fin n → MvPolynomial (Var a c) k := fun j => (insPoly k a c).coeff ((j : ℕ) + 1) with hV
  have hUd : ∀ j : Fin n, IsWeightedHomogeneous w (U j) (2 * (((j : ℕ) : ℤ) + 1)) :=
    fun j => isWeightedHomogeneous_coeff_mul 0 2 j
  have hVd : ∀ j : Fin n, IsWeightedHomogeneous w (V j) (2 * (((j : ℕ) : ℤ) + 1)) :=
    fun j => isWeightedHomogeneous_coeff_mul 1 2 j
  -- two free `n`-edges
  let φ : MvPolynomial (Σ _ : Fin 2, Fin n) k →ₐ[k] MvPolynomial (Var a c) k :=
    aeval fun v => ![U, V] v.1 v.2
  have hφd : ∀ v : Σ _ : Fin 2, Fin n, IsWeightedHomogeneous w (![U, V] v.1 v.2)
      (MarkedWeb.varDegree v) := by
    rintro ⟨s, j⟩
    fin_cases s
    · exact hUd j
    · exact hVd j
  have hφ₀ : φ ∘ (fun j : Fin n => X ⟨0, j⟩) = U := funext fun j => by simp [φ]
  have hφ₁ : φ ∘ (fun j : Fin n => X ⟨1, j⟩) = V := funext fun j => by simp [φ]
  have hφz : φ ∘ (0 : Fin n → MvPolynomial (Σ _ : Fin 2, Fin n) k) = 0 :=
    funext fun _ => map_zero φ
  set f₁ : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → MvPolynomial (Var a c) k :=
    Sum.elim (Sum.elim 0 (telescopingQuotient k P U V)) (Sum.elim U fun j => U j - V j) with hf₁
  have h₁ : TwistsTo w (2 * ((n : ℤ) + 1)) (rowDeg n) (entries k a c n) f₁ := by
    have h := (twistsTo_free (k := k) (n := n)).map (w' := w) φ.toRingHom
      fun p j hp => isWeightedHomogeneous_aeval hφd hp
    convert h using 1
    · funext z
      rcases z with (j | j) | (j | j) <;>
        simp [entries, map_telescopingQuotient, hφ₀, hφ₁, hφz, hU, hV] <;> simp [φ, hU, hV]
    · funext z
      rcases z with (j | j) | (j | j) <;>
        simp [f₁, map_telescopingQuotient, hφ₀, hφ₁, P] <;> simp [φ]
  have hd₁ : ∀ z, IsWeightedHomogeneous w (f₁ z)
      (entryDegree (2 * ((n : ℤ) + 1)) (rowDeg n) z) := by
    rintro ((j | j) | (j | j))
    · exact isWeightedHomogeneous_zero k w _
    · exact isWeightedHomogeneous_telescopingQuotient hP hUd hVd j
    · exact hUd j
    · exact (hUd j).sub (hVd j)
  obtain ⟨e, he, her, hel⟩ := TwistsTo.exists_rows (w := w) (D := 2 * ((n : ℤ) + 1))
    (d := fun j : Fin n => 2 * (((j : ℕ) : ℤ) + 1))
    (f := Sum.elim (telescopingQuotient k P U V) fun j => U j - V j)
    (Sum.rec (fun j => isWeightedHomogeneous_telescopingQuotient hP hUd hVd j)
      fun j => (hUd j).sub (hVd j))
    (fun j => (j : ℕ)) (arcRight k a c n) isWeightedHomogeneous_arcRight Finset.univ
    (fun i hi => absurd (Finset.mem_univ i) hi) fun j _ => by
      refine Ideal.span_mono (Set.image_mono ?_) (coeff_sub_mem (k := k) j)
      exact fun r hr => ⟨Fin.ne_of_lt hr, .inr (Fin.lt_def.1 hr)⟩
  refine ⟨fun j => e (Sum.inl j), h₁.trans
    (TwistsTo.embed Function.Embedding.inr (fun i => rfl) ?_ ?_ (fun z hz => ?_) he), fun j => ?_⟩
  · funext z
    rcases z with j | j <;> rfl
  · funext z
    rcases z with j | j
    · rfl
    · exact (her j).symm
  · rcases z with (j | j) | (j | j)
    · rfl
    · exact absurd ⟨Sum.inl j, rfl⟩ hz
    · rfl
    · exact absurd ⟨Sum.inr j, rfl⟩ hz
  · refine Ideal.span_le.2 ?_ (hel j)
    rintro _ ⟨i, rfl⟩
    show telescopingQuotient k P U V i ∈ Ideal.span (Set.range U ∪ Set.range (arcRight k a c n))
    refine telescopingQuotient_mem
      (I := Ideal.span (Set.range U ∪ Set.range (arcRight k a c n)))
      (fun l => Ideal.subset_span (Or.inl ⟨l, rfl⟩)) (fun l => ?_) i
    have h : U l - V l - arcRight k a c n l ∈ Ideal.span (Set.range (arcRight k a c n)) :=
      Ideal.span_mono (Set.image_subset_range _ _) (coeff_sub_mem l)
    have h' := add_mem h (Ideal.subset_span (Set.mem_range_self l) :
      arcRight k a c n l ∈ Ideal.span (Set.range (arcRight k a c n)))
    rw [sub_add_cancel] at h'
    have hV' := sub_mem (Ideal.subset_span (Or.inl ⟨l, rfl⟩) :
      U l ∈ Ideal.span (Set.range U ∪ Set.range (arcRight k a c n)))
      (Ideal.span_mono Set.subset_union_right h')
    simpa [hU, hV] using hV'

/-- The middle steps: the left entries vanish at the zero rows and are those of the arc at the
differences. -/
theorem twistsTo_arc (hn : a + c = n) {e : Fin n → MvPolynomial (Var a c) k}
    (he : ∀ j, e j ∈ Ideal.span
      (Set.range (fun j : Fin n => (outsPoly k a c).coeff ((j : ℕ) + 1)) ∪
        Set.range (arcRight k a c n)))
    (hd : ∀ z, IsWeightedHomogeneous (MarkedWeb.varDegree (c := colour a c))
      ((Sum.elim (Sum.elim 0 e)
        (Sum.elim (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)) (arcRight k a c n)) :
          (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → _) z)
      (entryDegree (2 * ((n : ℤ) + 1)) (rowDeg n) z))
    (hsum : ∑ j, e j * arcRight k a c n j =
      aeval (fun j : Fin n => (outsPoly k a c).coeff ((j : ℕ) + 1)) (powerSumInElementary k n n) -
        aeval (fun j : Fin n => (insPoly k a c).coeff ((j : ℕ) + 1)) (powerSumInElementary k n n)) :
    TwistsTo (MarkedWeb.varDegree (c := colour a c)) (2 * ((n : ℤ) + 1)) (rowDeg n)
      (Sum.elim (Sum.elim 0 e)
        (Sum.elim (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)) (arcRight k a c n)))
      (Sum.elim (Sum.elim 0 (arcLeft k a c n))
        (Sum.elim (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)) (arcRight k a c n))) := by
  classical
  set U : Fin n → MvPolynomial (Var a c) k := fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)
  set t := arcRight k a c n with ht
  set f₂ : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → MvPolynomial (Var a c) k :=
    Sum.elim (Sum.elim 0 e) (Sum.elim U t) with hf₂
  have ht0 : ∀ j : Fin n, a ≤ (j : ℕ) → t j = 0 := fun j hj => dif_neg (Nat.not_lt.2 hj)
  set X₃ : Finset ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) :=
    (Finset.univ.filter fun j : Fin n => a ≤ (j : ℕ)).image fun j => Sum.inl (Sum.inr j) with hX₃
  have h₃ := TwistsTo.updates hd X₃ (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨ht0 j (Finset.mem_filter.1 hj).2, by simp [hX₃]⟩)
    (S := Set.range Sum.inr) (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      simp) 0 (fun x _ => isWeightedHomogeneous_zero k _ _) fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [← Set.range_comp, hf₂, Sum.elim_comp_inr, Set.Sum.elim_range, Pi.zero_apply, sub_zero]
      exact he j
  set f₃ := X₃.piecewise 0 f₂ with hf₃
  have hd₃ := h₃.isWeightedHomogeneous hd
  have hr₃ : ∀ r, f₃ (Sum.inr r) = Sum.elim U t r := fun r =>
    Finset.piecewise_eq_of_notMem _ _ _ (by simp [hX₃])
  set e₃ : Fin n → MvPolynomial (Var a c) k := fun j => if (j : ℕ) < a then e j else 0 with he₃
  have hl₃ : ∀ r, f₃ (Sum.inl r) =
      (Sum.elim 0 e₃ : Fin n ⊕ Fin n → MvPolynomial (Var a c) k) r := fun r => by
    rcases r with j | j
    · exact Finset.piecewise_eq_of_notMem _ _ _ (by simp [hX₃])
    · by_cases hj : (j : ℕ) < a
      · simp [hf₃, hX₃, hf₂, he₃, hj, Nat.not_le.2 hj]
      · simp [hf₃, hX₃, he₃, hj, Nat.not_lt.1 hj]
  set T : Finset (Fin n ⊕ Fin n) :=
    (Finset.univ.filter fun j : Fin n => (j : ℕ) < a).image Sum.inr with hT
  refine h₃.trans (Eq.subst (motive := TwistsTo _ _ _ f₃) ?_ (TwistsTo.exists_left hd₃
    (Sum.elim 0 (arcLeft k a c n)) ?_ T
    (Sum.elim (fun j : Fin n => (j : ℕ)) fun j : Fin n => (j : ℕ)) ?_ ?_ ?_ ?_))
  · funext z
    rcases z with r | r
    · rfl
    · exact hr₃ r
  · rintro (j | j)
    · exact isWeightedHomogeneous_zero k _ _
    · rw [Sum.elim_inr, arcLeft]
      split_ifs with h
      · exact isWeightedHomogeneous_telescopingQuotient
          (isWeightedHomogeneous_powerSumInElementary k a n)
          (fun i => isWeightedHomogeneous_X k MarkedWeb.varDegree _)
          (fun i => isWeightedHomogeneous_X k MarkedWeb.varDegree _) _
      · exact isWeightedHomogeneous_zero k _ _
  · intro x hx y hy h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hy
    exact congrArg Sum.inr (Fin.ext (by simpa using h))
  · intro r hr p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hr
    have hja : (j : ℕ) < a := (Finset.mem_filter.1 hj).2
    have e : (fun s => f₃ (Sum.inr s)) '' {s | s ∈ T ∧
        Sum.elim (fun j : Fin n => (j : ℕ)) (fun j : Fin n => (j : ℕ)) s < (j : ℕ)} =
        (fun i : Fin a => X (⟨0, i⟩ : Var a c) - X ⟨1, i⟩) '' {i | i < ⟨j, hja⟩} := by
      ext q
      constructor
      · rintro ⟨s, ⟨hs, hlt⟩, rfl⟩
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
        have hia : (i : ℕ) < a := (Finset.mem_filter.1 hi).2
        exact ⟨⟨i, hia⟩, by simpa using hlt, by simp [hr₃, ht, arcRight, hia]⟩
      · rintro ⟨i, hi, rfl⟩
        have hin : (i : ℕ) < n := by omega
        exact ⟨Sum.inr ⟨i, hin⟩, ⟨Finset.mem_image.2 ⟨⟨i, hin⟩, by simp, rfl⟩,
          by simpa using Fin.lt_def.1 hi⟩, by simp [hr₃, ht, arcRight]⟩
    simp only [Sum.elim_inr] at hp ⊢
    rw [e] at hp ⊢
    have hz : Function.Injective fun i : Fin a => (⟨0, i⟩ : Var a c) :=
      fun i l h => eq_of_heq (Sigma.mk.inj h).2
    have h := mem_span_of_linear hz (g := fun i => (X ⟨1, i⟩ : MvPolynomial (Var a c) k))
      (fun i => Algebra.subset_adjoin
        ⟨⟨1, i⟩, fun ⟨l, e⟩ => absurd (congrArg Sigma.fst e) (by simp), rfl⟩)
      (G := ∅) (Set.empty_subset _) ⟨j, hja⟩ p
    rw [Set.empty_union] at h
    exact h (by simpa [hr₃, ht, arcRight, hja] using hp)
  · rintro (j | j) hj
    · simp [hl₃]
    · have hja : ¬(j : ℕ) < a := fun h => hj (Finset.mem_image.2 ⟨j, by simp [h], rfl⟩)
      simp [hl₃, he₃, hja, arcLeft]
  · have harc : ∑ j, arcLeft k a c n j * t j = ∑ j, e j * t j := by
      rw [hsum, aeval_powerSum_sub hn, ← sum_telescopingQuotient_mul_eq]
      refine (Finset.sum_of_injOn (fun i : Fin a => (⟨i, by omega⟩ : Fin n))
        (fun x _ y _ h => by simpa [Fin.ext_iff] using h) (fun x _ => by simp)
        (fun j _ hj => ?_) (fun i _ => by simp [arcLeft, ht, arcRight])).symm
      have hja : ¬(j : ℕ) < a := fun h => hj ⟨⟨j, h⟩, by simp, rfl⟩
      simp [arcLeft, hja]
    refine Eq.trans ?_ (sub_eq_zero.2 harc.symm)
    rw [hT, Finset.sum_image (fun x _ y _ h => Sum.inr_injective h), Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr₃, hl₃, Sum.elim_inr, Sum.elim_inr, Sum.elim_inr]
    by_cases hj : (j : ℕ) < a
    · simp [he₃, hj, sub_mul]
    · simp [hj, ht0 j (Nat.not_lt.1 hj)]

/-- **Two turns that share their backward edge.**  The rows of the two turns, the `n`-edges set
to `0`, are twisted to those of the arc between the forward alphabets, rows that eliminate the
backward alphabet and zero rows. -/
theorem twistsTo_normal (hn : a + c = n) :
    TwistsTo (MarkedWeb.varDegree (c := colour a c)) (2 * ((n : ℤ) + 1)) (rowDeg n)
      (entries k a c n) (normal k a c n) := by
  classical
  obtain ⟨e, h₂, he⟩ := exists_twistsTo_turns (k := k) (a := a) (c := c) (n := n)
  have hd₂ := h₂.isWeightedHomogeneous (f := entries k a c n) isWeightedHomogeneous_entries
  have hsum := h₂.sum_mul_eq
  simp only [Fintype.sum_sum_type, entries, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, zero_add] at hsum
  have hsum' : ∑ j, e j * arcRight k a c n j =
      aeval (fun j : Fin n => (outsPoly k a c).coeff ((j : ℕ) + 1)) (powerSumInElementary k n n) -
        aeval (fun j : Fin n => (insPoly k a c).coeff ((j : ℕ) + 1))
          (powerSumInElementary k n n) := by
    have e₁ := sum_telescopingQuotient_mul_eq (powerSumInElementary k n n)
      (fun j : Fin n => (outsPoly k a c).coeff ((j : ℕ) + 1)) 0
    have e₂ := sum_telescopingQuotient_mul_eq (powerSumInElementary k n n) 0
      (fun j : Fin n => (insPoly k a c).coeff ((j : ℕ) + 1))
    simp only [Pi.zero_apply, sub_zero, zero_sub] at e₁ e₂
    rw [← hsum, e₁, e₂]
    ring
  have h₄ := twistsTo_arc hn he hd₂ hsum'
  set f₄ : (Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n) → MvPolynomial (Var a c) k :=
    Sum.elim (Sum.elim 0 (arcLeft k a c n))
      (Sum.elim (fun j => (outsPoly k a c).coeff ((j : ℕ) + 1)) (arcRight k a c n)) with hf₄
  -- the remaining coefficients of the union of `X` and `B`
  set X₅ : Finset ((Fin n ⊕ Fin n) ⊕ (Fin n ⊕ Fin n)) :=
    (Finset.univ.filter fun j : Fin n => c ≤ (j : ℕ)).image fun j => Sum.inr (Sum.inl j) with hX₅
  have h₅ := TwistsTo.updates (h₄.isWeightedHomogeneous hd₂) X₅ (fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨rfl, by simp [hX₅]⟩)
    (S := (↑X₅)ᶜ) (fun x hx h => h hx) 0 (fun x _ => isWeightedHomogeneous_zero k _ _)
    fun x hx => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Pi.zero_apply, sub_zero]
      refine Ideal.span_le.2 ?_ (outsPoly_coeff_mem (k := k) hn j)
      rintro q ((⟨i, hi, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · exact Ideal.subset_span ⟨Sum.inr (Sum.inl i), by simp [hX₅, hi], rfl⟩
      · exact Ideal.subset_span
          ⟨Sum.inr (Sum.inr ⟨i, by omega⟩), by simp [hX₅], by simp [f₄, arcRight]⟩
      · exact Ideal.subset_span
          ⟨Sum.inl (Sum.inr ⟨i, by omega⟩), by simp [hX₅], by simp [f₄, arcLeft]⟩
  refine h₂.trans (h₄.trans ?_)
  convert h₅ using 1
  funext z
  rcases z with (j | j) | (j | j)
  · simp [normal, hX₅, f₄]
  · simp [normal, hX₅, f₄]
  · by_cases hj : (j : ℕ) < c
    · simp [normal, hX₅, f₄, hj, Nat.not_le.2 hj]
    · simp [normal, hX₅, hj, Nat.not_lt.1 hj]
  · simp [normal, hX₅, f₄]

end TurnPair

end FoamCat
