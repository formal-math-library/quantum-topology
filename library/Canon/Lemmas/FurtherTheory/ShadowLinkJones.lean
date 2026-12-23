/-
The coloured Jones invariant of a fundamental shadow link as a function, and its evaluations.
-/
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient
import Canon.Lemmas.Topology.FundamentalShadowLink.StateSum

/-!
# Values of the coloured Jones invariant

The state sum computed weight by weight has default values where a denominator vanishes.  Elsewhere
its values are those of the invariant, and near each point the two functions agree.

## Main results

* `FurtherTheory.exists_coloredJonesInvariant_eq_eval`: the invariant is an element of `ℚ(t)`.
* `FurtherTheory.coloredJonesInvariant_eventuallyEq`: near each point it is the state sum.
* `FurtherTheory.coloredJonesInvariant_eq_of_tendsto`: its values are limits of the state sum.
* `FurtherTheory.coloredJonesInvariant_eq_coloredJones`: its values at most points.
* `FurtherTheory.coloredJonesEval_eq`, `FurtherTheory.norm_coloredJonesEval`: its evaluation.
-/

noncomputable section

open Filter QuantumGroup Topology

namespace FurtherTheory

variable {g : ℕ} (D : FundamentalShadowLink g) (c : ConnectedComponents D.link → ℕ)

open FundamentalShadowLink

/-- **The coloured Jones invariant is an element of `ℚ(t)`**, `t = q^{1/2}`. -/
theorem exists_coloredJonesInvariant_eq_eval : ∃ J : RatFunc ℚ,
    coloredJonesInvariant D c = fun t => J.eval (algebraMap ℚ ℂ) t := by
  obtain ⟨J, hJ⟩ := isRationalExpr_coloredJones D c
  exact ⟨J, toMeromorphicNFOn_eq_eval hJ⟩

/-- Near each point, but for the point itself, the invariant is the state sum. -/
theorem coloredJonesInvariant_eventuallyEq (z : ℂ) :
    coloredJonesInvariant D c =ᶠ[𝓝[≠] z] D.coloredJones c :=
  (isRationalExpr_coloredJones D c).toMeromorphicNFOn_eventuallyEq z

/-- The value of the invariant at a point is the limit of the state sum, if there is one. -/
theorem coloredJonesInvariant_eq_of_tendsto {z w : ℂ}
    (h : Tendsto (D.coloredJones c) (𝓝[≠] z) (𝓝 w)) : coloredJonesInvariant D c z = w :=
  (isRationalExpr_coloredJones D c).toMeromorphicNFOn_eq_of_tendsto h

/-- The quantum factorial is continuous in the parameter. -/
theorem continuousAt_balancedFactorial {t : ℂ} (ht : t ≠ 0) (k : ℕ) : ∃ B : ℂ → ℂ,
    ContinuousAt B t ∧ ∀ s (hs : s ≠ 0), balancedFactorial (Units.mk0 s hs) k = B s := by
  refine ⟨fun s => ∏ i ∈ Finset.range k, ((((i : ℤ) + 1).sign : ℤ) : ℂ) *
    ∑ j ∈ Finset.range ((i : ℤ) + 1).natAbs, s ^ ((((i : ℤ) + 1).natAbs : ℤ) - 1 - 2 * j), ?_,
    fun s hs => ?_⟩
  · exact tendsto_finsetProd _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => continuousAt_zpow₀ t _ (.inl ht))
  · simp [balancedFactorial, balancedInt, Units.val_zpow_eq_zpow_val]

/-- Where no quantum integer in a denominator vanishes, the invariant is the state sum computed
weight by weight. -/
theorem coloredJonesInvariant_eq_coloredJones {M : ℕ} (hM : ∀ l, c l ≤ M) {t : ℂ} (ht : t ≠ 0)
    (h : balancedFactorial (Units.mk0 t ht) (2 * M + 1) ≠ 0) :
    coloredJonesInvariant D c t = D.coloredJones c t := by
  by_cases hc : ∀ v, IsAdmissibleSpinTuple fun j => (c (D.strand v j) : ℚ) / 2
  swap
  · refine coloredJonesInvariant_eq_of_tendsto D c ?_
    simp only [show D.coloredJones c = fun _ => 0 from funext fun t => D.coloredJones_eq_zero t hc]
    exact tendsto_const_nhds
  choose B hB hBs using fun k => continuousAt_balancedFactorial ht k
  have h0 : ∀ k ≤ 2 * M + 1, B k t ≠ 0 := fun k hk => by
    rw [← hBs k t ht]
    refine Finset.prod_ne_zero_iff.2 fun i hi => Finset.prod_ne_zero_iff.1 h i ?_
    rw [Finset.mem_range] at hi ⊢
    omega
  refine coloredJonesInvariant_eq_of_tendsto D c (ContinuousAt.tendsto ?_ |>.mono_left
    nhdsWithin_le_nhds)
  refine ContinuousAt.congr (f := fun s =>
    (∏ v, (∏ a, ∏ b, B (racahQuadSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
        (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5)) b -
        racahFaceSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
        (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5)) a) s) /
      (B (c (D.strand v 0)) s * B (c (D.strand v 1)) s * B (c (D.strand v 2)) s *
        B (c (D.strand v 3)) s * B (c (D.strand v 4)) s * B (c (D.strand v 5)) s) *
      racahSum (fun k => B k s) (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
        (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5))) *
    ∏ e ∈ Finset.univ.filter fun e => toLex e < toLex (D.partner e),
      (let i := c (D.strand e.1 (cornerStrands e.2).1)
       let j := c (D.strand e.1 (cornerStrands e.2).2.1)
       let k := c (D.strand e.1 (cornerStrands e.2).2.2)
       (-1) ^ ((i + j + k) / 2) * (B ((i + j + k) / 2 + 1) s * B ((i + j - k) / 2) s *
        B ((j + k - i) / 2) s * B ((k + i - j) / 2) s) / (B i s * B j s * B k s))⁻¹) ?_ ?_
  · refine ContinuousAt.mul (tendsto_finsetProd _ fun v _ => ContinuousAt.mul (ContinuousAt.div
      (tendsto_finsetProd _ fun a _ => tendsto_finsetProd _ fun b _ => hB _) ?_ ?_) ?_)
      (tendsto_finsetProd _ fun e _ => ContinuousAt.inv₀ (ContinuousAt.div ?_ ?_ ?_) ?_)
    · exact ((((((hB _).mul (hB _)).mul (hB _)).mul (hB _)).mul (hB _)).mul (hB _))
    · simp only [ne_eq, mul_eq_zero, not_or]
      refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;> exact h0 _ ((hM _).trans (by omega))
    · have hQ : ∀ b, racahQuadSum (c (D.strand v 0)) (c (D.strand v 1)) (c (D.strand v 2))
          (c (D.strand v 3)) (c (D.strand v 4)) (c (D.strand v 5)) b ≤ 2 * M := fun b => by
        have := hM (D.strand v 0); have := hM (D.strand v 1); have := hM (D.strand v 2)
        have := hM (D.strand v 3); have := hM (D.strand v 4); have := hM (D.strand v 5)
        fin_cases b <;> simp [racahQuadSum] <;> omega
      refine tendsto_finsetSum _ fun z hz => ContinuousAt.div (continuousAt_const.mul (hB _))
        ((tendsto_finsetProd _ fun a _ => hB _).mul (tendsto_finsetProd _ fun b _ => hB _))
        (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => h0 _ ?_)
          (Finset.prod_ne_zero_iff.2 fun b _ => h0 _ ((Nat.sub_le _ _).trans ?_)))
      · have := (Finset.mem_Icc.1 hz).2.trans (min_le_left _ _)
        have := hQ 0
        omega
      · have := hQ b
        omega
    · exact continuousAt_const.mul ((((hB _).mul (hB _)).mul (hB _)).mul (hB _))
    · exact ((hB _).mul (hB _)).mul (hB _)
    · exact mul_ne_zero (mul_ne_zero (h0 _ ((hM _).trans (by omega)))
        (h0 _ ((hM _).trans (by omega)))) (h0 _ ((hM _).trans (by omega)))
    · have := hM (D.strand e.1 (cornerStrands e.2).1)
      have := hM (D.strand e.1 (cornerStrands e.2).2.1)
      have := hM (D.strand e.1 (cornerStrands e.2).2.2)
      refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) (mul_ne_zero (mul_ne_zero
        (h0 _ (by omega)) (h0 _ (by omega))) (h0 _ (by omega)))
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (h0 _ (by omega)) (h0 _ (by omega)))
        (h0 _ (by omega))) (h0 _ (by omega))
  · filter_upwards [eventually_ne_nhds ht] with s hs
    rw [D.coloredJones_eq hs hc]
    simp only [tetrahedralCoefficient, trihedralCoefficient, sixJSymbol,
      show balancedFactorial (Units.mk0 s hs) = fun k => B k s from funext fun k => hBs k s hs]

/-- The evaluation of the invariant is the lowest coefficient of its values. -/
theorem coloredJonesEval_eq_invariant (n : ℕ) : D.coloredJonesEval n c =
    meromorphicTrailingCoeffAt (fun q => coloredJonesInvariant D c (sqrtNearRoot n q))
      (Complex.exp (2 * Real.pi * Complex.I / n)) :=
  congrArg (meromorphicTrailingCoeffAt · _) <| funext fun _ =>
    ((existsUnique_ratFunc_coloredJonesInvariant D c).choose_spec.1.1 _).symm

/-- The evaluation of the invariant is the lowest coefficient of the state sum. -/
theorem coloredJonesEval_eq (n : ℕ) : D.coloredJonesEval n c =
    meromorphicTrailingCoeffAt (fun q => D.coloredJones c (sqrtNearRoot n q))
      (Complex.exp (2 * Real.pi * Complex.I / n)) :=
  (coloredJonesEval_eq_invariant D c n).trans <| meromorphicTrailingCoeffAt_congr_nhdsNE
    ((tendsto_sqrtNearRoot n).eventually (coloredJonesInvariant_eventuallyEq D c _))

/-- The modulus of the evaluation of the invariant is that of the state sum. -/
theorem norm_coloredJonesEval (n : ℕ) :
    ‖D.coloredJonesEval n c‖ = D.coloredJonesLeadingAbs n c := by
  rw [coloredJonesEval_eq, coloredJonesLeadingAbs]

end FurtherTheory
