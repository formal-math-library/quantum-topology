/-
The holonomy as a series of iterated integrals over the pairs of strands.
-/
import Canon.Lemmas.KZ.HolonomyFormula.Representative

/-!
# The formula of the holonomy

Regrouping the forms that carry one and the same coefficient does not change the series of the
iterated integrals. For a piecewise smooth path of configurations the holonomy is therefore the
series of the iterated integrals of `(2πi)⁻¹ ∑ d log (z i - z j) T i j`, the sum over `i < j`: its
term of degree `k` is the sum over the words of `k` such pairs of the iterated integral times the
product of the coefficients, in the order of the times.

## Main definitions

* `KZ.IncreasingPair n`, `KZ.increasingPairForm`: the pairs `i < j` and their forms.

## Main results

* `FlatTransport.algSeries_regroup`: regrouping.
* `KZ.pathTransport_eq_algSeries_increasing`, `KZ.coeff_pathTransport_eq_sum`: the formula.
-/

open Set MeasureTheory
open scoped unitInterval

noncomputable section

namespace FlatTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {P Q : Type*} [Fintype P]
  [Fintype Q] [DecidableEq Q] {η : P → E → E →L[ℂ] ℂ} {η' : Q → E → E →L[ℂ] ℂ} {X : Set E}
  {c : ℝ → E} {a b : ℝ}

omit [Fintype Q] in
/-- The iterated integrals of a regrouped word are the sums of those of the words above it. -/
theorem wordInt_regroup (hη : ∀ p, ContinuousOn (η p) X) (hc : IsCurve c a b)
    (hcX : MapsTo c (Icc a b) X) (π : P → Option Q)
    (hη' : ∀ q z, η' q z = ∑ p ∈ Finset.univ.filter (fun p => π p = some q), η p z) :
    ∀ (k : ℕ) (v : Fin k → Q), ∀ t ∈ Icc a b, wordInt η' c a k v t =
      ∑ w ∈ Fintype.piFinset fun i => Finset.univ.filter (fun p => π p = some (v i)),
        wordInt η c a k w t := by
  intro k
  induction k with
  | zero =>
    intro v t _
    simp
  | succ k ih =>
    intro v t ht
    set S : Fin (k + 1) → Finset P := fun i => Finset.univ.filter (fun p => π p = some (v i))
    set S₀ : Finset (Fin k → P) :=
      Fintype.piFinset fun i => Finset.univ.filter (fun p => π p = some (Fin.init v i))
    have ht' := hc.mono le_rfl ht.1 ht.2
    have hX := hcX.mono_left (Icc_subset_Icc le_rfl ht.2)
    have hint : ∀ (w : Fin k → P) (p : P), IntervalIntegrable
        (fun s => wordInt η c a k w s * η p (c s) (deriv c s)) volume a t := fun w p =>
      ht'.intervalIntegrable_mul (hη p) hX ((continuousOn_wordInt hη hc hcX k w).mono
        (Icc_subset_Icc le_rfl ht.2))
    have hcongr : ∀ s ∈ uIcc a t,
        wordInt η' c a k (Fin.init v) s * η' (v (Fin.last k)) (c s) (deriv c s) =
          ∑ x ∈ S₀ ×ˢ S (Fin.last k), wordInt η c a k x.1 s * η x.2 (c s) (deriv c s) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      rw [ih (Fin.init v) s ⟨hs.1, hs.2.trans ht.2⟩, hη', FunLike.coe_sum, Finset.sum_apply,
        Finset.sum_mul_sum, Finset.sum_product]
    rw [wordInt_succ, intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_finsetSum fun x _ => hint x.1 x.2]
    refine Finset.sum_bij' (fun x _ => Fin.snoc x.1 x.2) (fun w _ => (Fin.init w, w (Fin.last k)))
      (fun x hx => ?_) (fun w hw => ?_) (fun x _ => by simp) (fun w _ => Fin.snoc_init_self w)
      fun x _ => ?_
    · rw [Finset.mem_product] at hx
      rw [Fintype.mem_piFinset]
      refine Fin.lastCases ?_ (fun i => ?_)
      · rw [Fin.snoc_last]
        exact hx.2
      · rw [Fin.snoc_castSucc]
        exact Fintype.mem_piFinset.1 hx.1 i
    · rw [Fintype.mem_piFinset] at hw
      rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun i => hw i.castSucc, hw (Fin.last k)⟩
    · rw [wordInt_succ, Fin.init_snoc, Fin.snoc_last]

/-- **Regrouping.** If every coefficient `T p` is `T' (π p)`, or `0` where `π p` is missing, and
each form of the second family is the sum of the forms above it, then the series agree. -/
theorem algSeries_regroup {A : Type*} [Ring A] [Algebra ℂ A] {T : P → A} {T' : Q → A}
    (hη : ∀ p, ContinuousOn (η p) X) (hc : IsCurve c a b) (hcX : MapsTo c (Icc a b) X)
    (π : P → Option Q) (hT : ∀ p, T p = (π p).elim 0 T')
    (hη' : ∀ q z, η' q z = ∑ p ∈ Finset.univ.filter (fun p => π p = some q), η p z)
    {t : ℝ} (ht : t ∈ Icc a b) : algSeries η T c a t = algSeries η' T' c a t := by
  classical
  refine PowerSeries.ext fun k => ?_
  simp only [algSeries, PowerSeries.coeff_mk]
  have hzero : ∀ w : Fin k → P, (∃ i, π (w i) = none) → wordProd T w = 0 := by
    rintro w ⟨i, hi⟩
    refine List.prod_eq_zero (List.mem_ofFn.2 ⟨i, ?_⟩)
    rw [hT, hi]
    rfl
  rw [← Finset.sum_filter_of_ne (p := fun w : Fin k → P => ∀ i, (π (w i)).isSome) fun w _ hw i => by
    by_contra hi
    exact hw (by rw [hzero w ⟨i, by simpa using hi⟩, smul_zero])]
  have hfib : ∀ v : Fin k → Q,
      (Finset.univ.filter fun w : Fin k → P => ∀ i, π (w i) = some (v i)) =
        Fintype.piFinset fun i => Finset.univ.filter (fun p => π p = some (v i)) := fun v => by
    ext w
    simp [Fintype.mem_piFinset]
  calc ∑ w ∈ Finset.univ.filter (fun w : Fin k → P => ∀ i, (π (w i)).isSome),
        wordInt η c a k w t • wordProd T w
      = ∑ v : Fin k → Q, ∑ w ∈ Finset.univ.filter (fun w : Fin k → P => ∀ i, π (w i) = some (v i)),
          wordInt η c a k w t • wordProd T w := by
        rw [← Finset.sum_biUnion]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext w
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun h => ⟨fun i => (π (w i)).get (h i), fun i => (Option.some_get _).symm⟩, ?_⟩
          rintro ⟨v, hv⟩ i
          rw [hv i]
          rfl
        · intro v _ v' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro w hw hw'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
          exact hne (funext fun i => Option.some_injective _ ((hw i).symm.trans (hw' i)))
    _ = ∑ v : Fin k → Q, wordInt η' c a k v t • wordProd T' v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [wordInt_regroup hη hc hcX π hη' k v t ht, Finset.sum_smul, hfib]
        refine Finset.sum_congr rfl fun w hw => ?_
        congr 1
        simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [wordProd]
        congr 2
        funext i
        rw [hT, hw i]
        rfl

end FlatTransport

namespace KZ

variable {n : ℕ}

/-- The pairs of strands `i < j`. -/
abbrev IncreasingPair (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- The form `(2πi)⁻¹ d log (z i - z j)` of a pair `i < j`. -/
def increasingPairForm (q : IncreasingPair n) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℂ] ℂ :=
  ((2 * Real.pi * Complex.I)⁻¹ * (z q.1.1 - z q.1.2)⁻¹) • pointDiff q.1

/-- The value of the form on a velocity. -/
lemma increasingPairForm_apply (q : IncreasingPair n) (z u : Fin n → ℂ) :
    increasingPairForm q z u =
      (2 * Real.pi * Complex.I)⁻¹ * ((u q.1.1 - u q.1.2) / (z q.1.1 - z q.1.2)) := by
  simp [increasingPairForm]
  ring

/-- An ordered pair without its order, when its entries differ. -/
def toIncreasing (p : Fin n × Fin n) : Option (IncreasingPair n) :=
  if h : p.1 < p.2 then some ⟨p, h⟩
  else if h' : p.2 < p.1 then some ⟨(p.2, p.1), h'⟩ else none

/-- The two ordered pairs over a pair `i < j`. -/
theorem filter_toIncreasing (q : IncreasingPair n) :
    Finset.univ.filter (fun p : Fin n × Fin n => toIncreasing p = some q) =
      {q.1, (q.1.2, q.1.1)} := by
  obtain ⟨⟨i, j⟩, hij⟩ := q
  ext ⟨a, b⟩
  rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  simp only [Finset.mem_univ, true_and, Prod.mk.injEq, toIncreasing]
  split_ifs with h h'
  · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨Or.inl, fun h'' => h''.resolve_right (by rintro ⟨rfl, rfl⟩; exact lt_asymm h hij)⟩
  · simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    exact ⟨fun h'' => Or.inr ⟨h''.2, h''.1⟩,
      fun h'' => (h''.resolve_left (by rintro ⟨rfl, rfl⟩; exact h hij)).symm⟩
  · simp only [false_iff, not_or]
    exact ⟨fun e => h (e.1 ▸ e.2 ▸ hij), fun e => h' (e.1 ▸ e.2 ▸ hij)⟩

variable {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin n → Fin n → A}

/-- **The formula.** For a piecewise smooth path the holonomy is the series of the iterated
integrals of `(2πi)⁻¹ ∑ d log (z i - z j) T i j`, the sum over the pairs `i < j`. -/
theorem pathTransport_eq_algSeries_increasing
    (hflat : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2)
      (distinctTuples n))
    (hdiag : ∀ i, T i i = 0) (hsym : ∀ i j, T i j = T j i)
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : FlatTransport.IsCurve (pathPoints γ) 0 1) :
    pathTransport T γ = FlatTransport.algSeries increasingPairForm
      (fun q : IncreasingPair n => T q.1.1 q.1.2) (pathPoints γ) 0 1 := by
  rw [pathTransport, configTransport,
    hflat.algTransport_eq_algSeries (isOpen_distinctTuples n) hγ (mapsTo_pathPoints γ _)]
  refine FlatTransport.algSeries_regroup hflat.continuousOn hγ (mapsTo_pathPoints γ _) toIncreasing
    (fun p => ?_) (fun q z => ?_) (right_mem_Icc.2 zero_le_one)
  · obtain ⟨a, b⟩ := p
    rcases lt_trichotomy a b with h | rfl | h
    · simp [toIncreasing, h]
    · simp [toIncreasing, hdiag]
    · simp [toIncreasing, h, h.not_gt, hsym a b]
  · have hne : q.1 ≠ (q.1.2, q.1.1) := fun e => q.2.ne (Prod.ext_iff.1 e).1
    rw [filter_toIncreasing, Finset.sum_pair hne]
    refine ContinuousLinearMap.ext fun u => ?_
    rw [add_apply, increasingPairForm_apply, pairForm_apply, pairForm_apply,
      ← neg_sub (u q.1.1), ← neg_sub (z q.1.1), neg_div_neg_eq]
    ring

/-- The term of degree `k` of the holonomy of a piecewise smooth path: the sum over the words of
`k` pairs `i < j` of the iterated integral times the product of the coefficients. -/
theorem coeff_pathTransport_eq_sum
    (hflat : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2)
      (distinctTuples n))
    (hdiag : ∀ i, T i i = 0) (hsym : ∀ i j, T i j = T j i)
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (hγ : FlatTransport.IsCurve (pathPoints γ) 0 1) (k : ℕ) :
    PowerSeries.coeff k (pathTransport T γ) = ∑ w : Fin k → IncreasingPair n,
      FlatTransport.wordInt increasingPairForm (pathPoints γ) 0 k w 1 •
        (List.ofFn fun i => T (w i).1.1 (w i).1.2).prod := by
  rw [pathTransport_eq_algSeries_increasing hflat hdiag hsym γ hγ, FlatTransport.algSeries,
    PowerSeries.coeff_mk]
  rfl

end KZ

end
