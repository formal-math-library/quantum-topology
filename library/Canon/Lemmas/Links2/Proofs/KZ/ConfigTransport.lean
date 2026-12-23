import Canon.Lemmas.Links2.Proofs.KZ.PathTransport
import Canon.Published2.KZ.FormalTransport
import Canon.Topology.Knot.Kontsevich.KZOneForm

/-!
# The transport along a path of distinct points and the iterated integrals

`KZ.configTransport T f` multiplies series over the segments of a fine subdivision of the path `f`,
the earliest time on the left. The official `Published2.KZ.formalTransport` is the series of the
iterated integrals with later times on the left; so it is taken in the opposite algebra here.

## Main results

* `Published2.Links.KZ.pairForm_eq_smul_oneForm`: the scalar forms agree up to their norming.
* `Published2.Links.KZ.coeff_configTransport`: the transports agree.
-/

open Set Function

namespace Published2.Links.KZ

open _root_.KZ (pairForm configTransport distinctTuples IsPiecewiseSmooth)
open KnizhnikZamolodchikov (oneForm configurationSpace)

variable {n : ℕ}

/-- **The scalar forms agree up to their norming.** At every point of the configuration space the
form `KZ.pairForm` of two different indices is `(4πi)⁻¹` times `KnizhnikZamolodchikov.oneForm`. -/
theorem pairForm_eq_smul_oneForm {i j : Fin n} (h : i ≠ j) (z : configurationSpace n) :
    pairForm (i, j) z = (4 * Real.pi * Complex.I : ℂ)⁻¹ • oneForm i j h z := by
  rw [pairForm, oneForm, smul_smul]
  rfl

/-- A piecewise smooth path is a curve along which forms can be integrated. -/
private theorem isCurve_of_isPiecewiseSmooth {f : ℝ → Fin n → ℂ} (hf : IsPiecewiseSmooth f 0 1) :
    FlatTransport.IsCurve f 0 1 := by
  obtain ⟨N, τ, hτ, h0, h1, h⟩ := hf
  set τ' : ℕ → ℝ := fun i => τ ⟨min i N, by omega⟩ with hτ'
  have hm : Monotone τ' := fun i j hij => hτ (Fin.mk_le_mk.2 (min_le_min_right N hij))
  have hpiece : ∀ i < N, ContDiffOn ℝ 1 f (Icc (τ' i) (τ' (i + 1))) := fun i hi => by
    have h' := h ⟨i, hi⟩
    simp only [Fin.castSucc_mk, Fin.succ_mk] at h'
    simp only [hτ', Nat.min_eq_left hi.le, Nat.min_eq_left (Nat.succ_le_of_lt hi)]
    exact h'.of_le (WithTop.coe_le_coe.2 le_top)
  have hc : ∀ m ≤ N, ContinuousOn f (Icc (τ' 0) (τ' m)) := fun m => by
    induction m with
    | zero => exact fun _ => by simp
    | succ m ih =>
      intro hmN
      rw [← Icc_union_Icc_eq_Icc (hm (Nat.zero_le m)) (hm (Nat.le_succ m))]
      exact (ih (by omega)).union_of_isClosed (hpiece m (by omega)).continuousOn isClosed_Icc
        isClosed_Icc
  have h0' : τ' 0 = 0 := by simpa [hτ'] using h0
  have h1' : τ' N = 1 := by simpa [hτ', Fin.last] using h1
  rw [← h0', ← h1']
  exact FlatTransport.isCurve_of_contDiffOn_pieces hm (hc N le_rfl) hpiece

variable {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin n → Fin n → A}

/-- **The transports agree.** Let the elements `T i j` satisfy the infinitesimal braid relations.
Along a piecewise smooth path `f` of distinct points every coefficient of `KZ.configTransport` is
that of `Published2.KZ.formalTransport` for the opposite algebra, as the two multiply in opposite
orders. -/
theorem coeff_configTransport (hsym : ∀ i j, T i j = T j i)
    (hcomm : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      T i j * T k l = T k l * T i j)
    (h4T : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      T i j * (T i k + T j k) = (T i k + T j k) * T i j)
    {f : ℝ → Fin n → ℂ} (hf : IsPiecewiseSmooth f 0 1)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (f t)) (k : ℕ) :
    PowerSeries.coeff k (configTransport T f) = (PowerSeries.coeff k
      (Published2.KZ.formalTransport (fun p => MulOpposite.op (T p.1.1 p.1.2)) f 0 1)).unop := by
  classical
  have hc := isCurve_of_isPiecewiseSmooth hf
  have hflat := _root_.KZ.isAlgFlat_pairForm hsym hcomm h4T
  rw [configTransport, hflat.algTransport_eq_algSeries (_root_.KZ.isOpen_distinctTuples n) hc hinj]
  -- the elements `T i i` do not enter
  set T₀ : Fin n → Fin n → A := fun i j => if i = j then 0 else T i j with hT₀
  have h₀ : FlatTransport.algSeries pairForm (fun p : Fin n × Fin n => T p.1 p.2) f 0 1 =
      FlatTransport.algSeries pairForm (fun p : Fin n × Fin n => T₀ p.1 p.2) f 0 1 := by
    refine PowerSeries.ext fun k => ?_
    simp only [FlatTransport.algSeries, PowerSeries.coeff_mk]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : ∃ i, (w i).1 = (w i).2
    · obtain ⟨i, hi⟩ := hw
      have h0 : pairForm (w i) = 0 :=
        funext fun z => ContinuousLinearMap.ext fun u => by simp [pairForm, hi]
      rw [wordInt_eq_zero ⟨i, h0⟩, zero_smul, zero_smul]
    · push Not at hw
      simp only [FlatTransport.wordProd, hT₀, if_neg (hw _)]
  rw [h₀, FlatTransport.algSeries_regroup (η' := _root_.KZ.increasingPairForm)
    (T' := fun q : _root_.KZ.IncreasingPair n => T q.1.1 q.1.2) hflat.continuousOn hc hinj
    _root_.KZ.toIncreasing (fun p => ?_) (fun q z => ?_) (right_mem_Icc.2 zero_le_one)]
  · simp only [FlatTransport.algSeries, Published2.KZ.formalTransport, PowerSeries.coeff_mk,
      _root_.KZ.seriesTerm, _root_.KZ.iteratedIntegral_pullbackCoeff]
    refine Eq.trans ?_ (map_sum (AlgEquiv.opOp ℂ A).symm _ _).symm
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_smul, map_list_prod, List.map_ofFn]
    rfl
  · obtain ⟨a, b⟩ := p
    rcases lt_trichotomy a b with h | rfl | h
    · simp [_root_.KZ.toIncreasing, h, hT₀, h.ne]
    · simp [_root_.KZ.toIncreasing, hT₀]
    · simp [_root_.KZ.toIncreasing, h, h.not_gt, hsym a b, hT₀, h.ne']
  · have hne : q.1 ≠ (q.1.2, q.1.1) := fun e => q.2.ne (Prod.ext_iff.1 e).1
    rw [_root_.KZ.filter_toIncreasing, Finset.sum_pair hne]
    refine ContinuousLinearMap.ext fun u => ?_
    rw [add_apply, _root_.KZ.increasingPairForm_apply, _root_.KZ.pairForm_apply,
      _root_.KZ.pairForm_apply, ← neg_sub (u q.1.1), ← neg_sub (z q.1.1), neg_div_neg_eq]
    ring

end Published2.Links.KZ
