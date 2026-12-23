import Canon.Lemmas.FurtherTheorems.ExchangePatterns.PositiveClusters

/-!
# Exchange patterns: steps of the tree and clusters

Facts on the exchange patterns of Fomin and Zelevinsky with coefficients in any abelian group,
without a normalisation of the coefficients.

* `FurtherTheorems.ExchangePatterns.step_step`: a step of the regular tree is undone by the same step.
* `FurtherTheorems.ExchangePatterns.cluster_step`: the clusters at the two ends of an edge.
-/

open MvPolynomial ClusterAlgebra

namespace FurtherTheorems.ExchangePatterns

open ExchangePatternsModel

variable {P I : Type*}

section Tree

variable [DecidableEq I]

/-- Walking an edge of the regular tree twice leads back. -/
theorem step_step (t : RegularTree I) (k : I) : (t.step k).step k = t := by
  obtain ⟨_ | ⟨a, _ | ⟨b, w⟩⟩, h⟩ := t <;> apply Subtype.ext
  · simp only [RegularTree.step, ↓reduceDIte]
  · by_cases ha : a = k
    · subst ha
      simp only [RegularTree.step, ↓reduceDIte]
    · simp only [RegularTree.step, ha, ↓reduceDIte]
  · by_cases ha : a = k
    · subst ha
      simp only [RegularTree.step, ↓reduceDIte, (List.isChain_cons_cons.1 h).1.symm]
    · simp only [RegularTree.step, ha, ↓reduceDIte]

/-- A step of the regular tree leads away from the root or towards it. -/
theorem step_eq_or_eq_step (t : RegularTree I) (k : I) :
    (∃ h, t.step k = ⟨k :: t.1, h⟩) ∨ ∃ h, t = ⟨k :: (t.step k).1, h⟩ := by
  obtain ⟨_ | ⟨a, w⟩, h⟩ := t
  · exact Or.inl ⟨_, rfl⟩
  · by_cases ha : a = k
    · subst ha
      have hs : RegularTree.step a ⟨a :: w, h⟩ = ⟨w, h.tail⟩ := dif_pos rfl
      exact Or.inr ⟨hs ▸ h, Subtype.ext (congrArg (fun s : RegularTree I => a :: s.1) hs.symm)⟩
    · exact Or.inl ⟨_, dif_neg ha⟩

end Tree

variable [CommGroup P] [IsDomain (MonoidAlgebra ℤ P)] [DecidableEq I] (M : ExchangePattern P I)

/-- The values of the exchange polynomial are sums of values of monomials. -/
theorem aeval_exchangePolynomial (x : I → AmbientField P I) (t : RegularTree I) (k : I) :
    aeval x (M.exchangePolynomial t k) =
      aeval x (M.mono t k).toMvPolynomial + aeval x (M.mono (t.step k) k).toMvPolynomial := by
  rw [ExchangePattern.exchangePolynomial, map_add]

/-- The cluster at the far end of an edge that leads away from the root. -/
theorem cluster_cons (t : RegularTree I) (k : I) (h : (k :: t.1).IsChain (· ≠ ·)) :
    M.cluster ⟨k :: t.1, h⟩ = Function.update (M.cluster t) k
      (aeval (M.cluster t) (M.exchangePolynomial t k) / M.cluster t k) := rfl

/-- The exchange polynomials at the two ends of an edge have the same values at two points that
differ in the variable of the edge only. -/
theorem aeval_exchangePolynomial_step {x y : I → AmbientField P I} (t : RegularTree I) {k : I}
    (h : ∀ i, i ≠ k → x i = y i) :
    aeval x (M.exchangePolynomial (t.step k) k) = aeval y (M.exchangePolynomial t k) := by
  rw [Function.eq_update_iff.2 ⟨rfl, h⟩, aeval_exchangePolynomial, aeval_exchangePolynomial,
    step_step, add_comm, aeval_update _ _ _ (M.exp_self t k),
    aeval_update _ _ _ (M.exp_self (t.step k) k)]

/-- The clusters at the two ends of an edge agree away from the label of the edge, and the product
of their variables with that label is the value of the exchange polynomial. -/
theorem cluster_step (t : RegularTree I) (k : I) :
    (∀ i, i ≠ k → M.cluster (t.step k) i = M.cluster t i) ∧
      M.cluster t k * M.cluster (t.step k) k = aeval (M.cluster t) (M.exchangePolynomial t k) := by
  have out : ∀ (s : RegularTree I) (h : (k :: s.1).IsChain (· ≠ ·)),
      (∀ i, i ≠ k → M.cluster ⟨k :: s.1, h⟩ i = M.cluster s i) ∧
        M.cluster s k * M.cluster ⟨k :: s.1, h⟩ k =
          aeval (M.cluster s) (M.exchangePolynomial s k) := fun s h => by
    rw [cluster_cons]
    exact ⟨fun i hi => Function.update_of_ne hi _ _, by
      rw [Function.update_self, mul_div_cancel₀ _ (cluster_ne_zero M _ k)]⟩
  rcases step_eq_or_eq_step t k with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e]
    exact out t h
  · obtain ⟨h1, h2⟩ := out (t.step k) h
    rw [← e] at h1 h2
    refine ⟨fun i hi => (h1 i hi).symm, ?_⟩
    rw [mul_comm, h2]
    exact aeval_exchangePolynomial_step M t fun i hi => (h1 i hi).symm

end FurtherTheorems.ExchangePatterns
