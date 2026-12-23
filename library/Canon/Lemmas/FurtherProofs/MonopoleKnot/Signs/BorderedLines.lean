/-
Linearised monopole equations with further unknowns and equations which can be solved.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineCompact
import Canon.Lemmas.SeibergWitten.ApproximatedMap
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Operators which can be solved up to small errors

If the linearised monopole equations over a cylinder, with further unknowns and equations, can be
solved up to small errors, they are invertible, and the inverse is bounded in terms of the
approximate solutions. The numbers of unknowns and equations have to fit to the index.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isInvertible_borderedLine`
-/

open Filter MeasureTheory Topology
open scoped BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Equations which can be solved up to small errors can be solved. -/
theorem exists_apply_eq_of_forall {T : E →L[ℝ] F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖T x - y‖ ≤ 3 / 4 * ‖y‖) (y : F) :
    ∃ x, T x = y ∧ ‖x‖ ≤ C * (4 * ‖y‖) := by
  choose g hg hg' using h
  let r (n : ℕ) : F := (fun z => z - T (g z))^[n] y
  have hr1 (n : ℕ) : r (n + 1) = r n - T (g (r n)) := Function.iterate_succ_apply' _ _ _
  have hr (n : ℕ) : ‖r n‖ ≤ (3 / 4) ^ n * ‖y‖ := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      rw [hr1, norm_sub_rev, pow_succ', mul_assoc]
      exact (hg' _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))
  have h1 : HasSum (fun n : ℕ => C * ((3 / 4) ^ n * ‖y‖)) (C * (4 * ‖y‖)) := by
    have h2 := ((hasSum_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).mul_right ‖y‖).mul_left C
    norm_num at h2 ⊢
    exact h2
  have h2 (n : ℕ) : ‖g (r n)‖ ≤ C * ((3 / 4) ^ n * ‖y‖) :=
    (hg _).trans (mul_le_mul_of_nonneg_left (hr n) hC)
  refine ⟨∑' n, g (r n), ?_, tsum_of_norm_bounded h1 h2⟩
  have h3 := ((Summable.of_norm_bounded h1.summable h2).hasSum.mapL T).tendsto_sum_nat
  have h4 (n : ℕ) : ∑ i ∈ Finset.range n, T (g (r i)) = y - r n := by
    induction n with
    | zero => simp [r]
    | succ n ih => rw [Finset.sum_range_succ, ih, hr1]; abel
  simp only [h4] at h3
  have h5 : Tendsto r atTop (𝓝 0) := squeeze_zero_norm hr (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num)
      (by norm_num)).mul_const ‖y‖)
  exact tendsto_nhds_unique h3 (by simpa using tendsto_const_nhds.sub h5)

variable [CompleteSpace F] {p q p₀ q₀ : ℕ} {S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)}
  {S₀ : E × (Fin p₀ → ℝ) →L[ℝ] F × (Fin q₀ → ℝ)}

/-- An operator which is onto and has the right numbers of unknowns and equations is invertible. -/
theorem isInvertible_of_surjective_of_add_eq (h₀ : S₀.IsInvertible)
    (h : corner S - corner S₀ ∈ approximable E F) (hpq : p + q₀ = p₀ + q)
    (hS : Function.Surjective S) : S.IsInvertible := by
  obtain ⟨h1, h2⟩ : (corner S₀).IsFredholm ∧ (corner S₀).toLinearMap.index =
      (Module.finrank ℝ (Fin q₀ → ℝ) : ℤ) - Module.finrank ℝ (Fin p₀ → ℝ) := isFredholm_of_prod h₀
  obtain ⟨h3, h4⟩ := FloerAnalysis.isFredholm_prodMap h1
    (SeibergWitten.isFredholm_of_finiteDimensional (0 : (Fin p → ℝ) →L[ℝ] (Fin q → ℝ)))
  have h5 : S - (corner S₀).prodMap 0 ∈ approximable (E × (Fin p → ℝ)) (F × (Fin q → ℝ)) := by
    refine mem_approximable_coprod (mem_approximable_prod ?_
      (mem_approximable_of_finiteDimensional _ (.inr inferInstance)))
        (mem_approximable_of_finiteDimensional _ (.inl inferInstance))
    convert h using 1
    ext x
    simp
  obtain ⟨h6, h7⟩ := FloerAnalysis.isFredholm_add_compact h3
    (isCompactOperator_of_mem_approximable h5)
  rw [add_sub_cancel] at h6 h7
  have h8 : S.toLinearMap.index = 0 := by
    refine (h7.trans (h4.trans (congrArg₂ (· + ·) h2 LinearMap.index_zero))).trans ?_
    simp only [Module.finrank_fin_fun]
    omega
  rw [LinearMap.index_of_surjective hS] at h8
  have := h6.finite_ker
  exact ⟨.ofBijective S (Submodule.finrank_eq_zero.1 (by exact_mod_cast h8))
    (LinearMap.range_eq_top.2 hS), ContinuousLinearMap.ext fun _ => rfl⟩

/-- Operators with unknowns and equations which can be solved up to small errors. -/
theorem isInvertible_borderedBy_of_forall {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {π : E →L[ℝ] G} {T : E →L[ℝ] F} {u : Fin p → F} {w : Fin q → E →L[ℝ] ℝ}
    {X : Matrix (Fin q) (Fin p) ℝ} {C K : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hT : ∀ x, ‖x‖ ≤ ‖T x‖ + C * ‖π x‖) (h₀ : S₀.IsInvertible)
    (hTS : T - corner S₀ ∈ approximable E F) (hp : p ≤ K) (hu : ∀ i, ‖u i‖ ≤ K)
    (hpq : p + q₀ = p₀ + q) {𝒯 : Set F} (h𝒯 : Dense 𝒯)
    (h : ∀ f ∈ 𝒯, ∀ y : Fin q → ℝ, ∃ (x : E) (s : Fin p → ℝ), ‖π x‖ + ‖s‖ ≤ K * ‖(f, y)‖ ∧
      ‖borderedBy T u w X (x, s) - (f, y)‖ ≤ 1 / 2 * ‖(f, y)‖) :
    (borderedBy T u w X).IsInvertible ∧
      ∀ x, ‖x‖ ≤ 2 * (2 + K + K ^ 3 + C * K) * (4 * ‖borderedBy T u w X x‖) := by
  set S := borderedBy T u w X
  have h1 (f : F) (hf : f ∈ 𝒯) (y : Fin q → ℝ) : ∃ x, ‖x‖ ≤ (2 + K + K ^ 3 + C * K) * ‖(f, y)‖ ∧
      ‖S x - (f, y)‖ ≤ 1 / 2 * ‖(f, y)‖ := by
    obtain ⟨x, s, h1, h2⟩ := h f hf y
    refine ⟨(x, s), ?_, h2⟩
    set N := ‖(f, y)‖
    have hN : 0 ≤ N := norm_nonneg _
    have h3 : ‖s‖ ≤ K * N := (le_add_of_nonneg_left (norm_nonneg _)).trans h1
    have h4 : ‖π x‖ ≤ K * N := (le_add_of_nonneg_right (norm_nonneg _)).trans h1
    have h5 : ‖∑ i, s i • u i‖ ≤ K ^ 3 * N := by
      refine (norm_sum_le_of_le _ fun i _ => (norm_smul_le _ _).trans (mul_le_mul
        ((norm_le_pi_norm s i).trans h3) (hu i) (norm_nonneg _) (by positivity))).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
      ring
    have h6 : ‖T x‖ ≤ 3 / 2 * N + K ^ 3 * N := by
      have h7 : T x = (S (x, s) - (f, y)).1 + f - ∑ i, s i • u i := by
        simp [S, borderedBy_apply]
      rw [h7]
      have h8 := (norm_fst_le (S (x, s) - (f, y))).trans h2
      have h9 : ‖f‖ ≤ N := norm_fst_le (f, y)
      linarith [norm_sub_le ((S (x, s) - (f, y)).1 + f) (∑ i, s i • u i),
        norm_add_le (S (x, s) - (f, y)).1 f]
    have h7 := (hT x).trans (add_le_add h6 (mul_le_mul_of_nonneg_left h4 hC))
    refine max_le (h7.trans ?_) (h3.trans ?_)
    · nlinarith [mul_nonneg hK hN]
    · have := mul_nonneg (mul_nonneg hC hK) hN
      have := mul_nonneg (pow_nonneg hK 3) hN
      nlinarith
  set C' := 2 + K + K ^ 3 + C * K
  have hC' : 0 ≤ C' := by positivity
  have h2 (y) : ∃ x, ‖x‖ ≤ 2 * C' * ‖y‖ ∧ ‖S x - y‖ ≤ 3 / 4 * ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have hy0 := norm_pos_iff.2 hy
    obtain ⟨f, hf, hfy⟩ := h𝒯.exists_dist_lt y.1 (by positivity : 0 < ‖y‖ / 6)
    obtain ⟨x, h2, h3⟩ := h1 f hf y.2
    have h4 : ‖(f, y.2) - y‖ ≤ ‖y‖ / 6 := by
      have h5 : (f, y.2) - y = (f - y.1, 0) := Prod.ext rfl (sub_self _)
      rw [h5, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _), ← dist_eq_norm, dist_comm]
      exact hfy.le
    have h5 : ‖(f, y.2)‖ ≤ 7 / 6 * ‖y‖ := by
      linarith [norm_sub_norm_le (f, y.2) y]
    refine ⟨x, h2.trans ?_, ?_⟩
    · refine (mul_le_mul_of_nonneg_left h5 hC').trans ?_
      nlinarith [mul_nonneg hC' hy0.le]
    · linarith [norm_sub_le_norm_sub_add_norm_sub (S x) (f, y.2) y]
  have h3 := exists_apply_eq_of_forall (T := S) (by positivity) h2
  have hS := isInvertible_of_surjective_of_add_eq (S := S) h₀ (by simpa [S] using hTS) hpq
    fun y => (h3 y).imp fun _ => And.left
  refine ⟨hS, fun x => ?_⟩
  obtain ⟨x', hx, hx'⟩ := h3 (S x)
  rwa [hS.injective hx] at hx'

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

variable (D : SliceDatum)

/-- The elliptic estimate of the operators over the cylinder is uniform. -/
theorem exists_norm_le_line (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ b : ℝ →ᵇ D.ZeroTerm, ‖b‖ ≤ K →
    ∀ J : D.spinc.pairs.jets, ‖J‖ ≤ ‖D.line b J‖ + C * ‖D.spinc.pairs.jetValue J‖ := by
  obtain ⟨R, hR⟩ := MetricBundle.exists_isCurvatureBound_of_translate D.isIdentification_pairs
  set L : Lp PairSpace 2 D.metric.cylinder.volume →L[ℝ] Lp SlicePair 2 D.metric.cylinder.volume :=
    slicePair.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 _
  set L' : Lp SlicePair 2 D.metric.cylinder.volume →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume :=
    slicePair.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 _
  refine ⟨|1 + (3 + 1 : ℕ) ^ 2 * R + ‖L'‖ * (‖D.pairs.sliceTerm‖ * K * ‖L‖)|, abs_nonneg _,
    fun b hb J => ?_⟩
  refine (D.spinc.isParallelSymbol_pairSymbol.norm_le_diracOperator isDiracSymbol_pairSymbol hR
    (L' ∘L D.pairs.sliceTerm b ∘L L) J).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_trans (add_le_add le_rfl ?_) (le_abs_self _))
        (norm_nonneg _)))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ?_
      (norm_nonneg _))) (norm_nonneg _))
  exact (D.pairs.sliceTerm.le_opNorm b).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

variable {D}

private theorem sub_mem_approximable {β₀ β₁ : D.ZeroTerm}
    {K K' : D.spinc.pairs.jets →L[ℝ] Lp PairSpace 2 D.metric.cylinder.volume}
    (hK : K ∈ D.lines (-1) (by norm_num) β₀ β₁) (hK' : K' ∈ D.lines (-1) (by norm_num) β₀ β₁) :
    K' - K ∈ PropertyP.approximable D.spinc.pairs.jets
      (Lp PairSpace 2 D.metric.cylinder.volume) := by
  have h := MetricBundle.sub_mem_approximable_of_mem_lineOperators
    (Ψ := D.metric.cylinderEnd (-1) (by norm_num)) (F := D.pairs) (F' := D.spinc.pairs)
    (γ := pairSymbol)
    (L := slicePair.toContinuousLinearEquiv) (L' := slicePair.symm.toContinuousLinearEquiv)
    (β₀ := β₀) (β₁ := β₁) (K := K) (K' := K')
  exact h hK hK'

/-- **Operators which can be solved up to small errors** are invertible, with bounds. -/
theorem exists_isInvertible_borderedLine {β₀ β₁ : D.ZeroTerm} {p₀ q₀ : ℕ}
    {S₀ : D.spinc.pairs.jets × (Fin p₀ → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q₀ → ℝ)}
    (hS₀ : corner S₀ ∈ D.lines (-1) (by norm_num) β₀ β₁) (hi : S₀.IsInvertible) (K : ℝ) :
    ∃ C, ∀ {b : ℝ →ᵇ D.ZeroTerm} {p q : ℕ}
      {u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume}
      {w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume} {X : Matrix (Fin q) (Fin p) ℝ}
      {𝒯 : Set (Lp PairSpace 2 D.metric.cylinder.volume)}, Tendsto b atTop (𝓝 β₀) →
      Tendsto b atBot (𝓝 β₁) → ‖b‖ ≤ K → p ≤ K → (∀ i, ‖u i‖ ≤ K) → p + q₀ = p₀ + q → Dense 𝒯 →
      (∀ f ∈ 𝒯, ∀ y : Fin q → ℝ, ∃ (J : D.spinc.pairs.jets) (s : Fin p → ℝ),
        ‖D.spinc.pairs.jetValue J‖ + ‖s‖ ≤ K * ‖(f, y)‖ ∧
          ‖D.borderedLine b u w X (J, s) - (f, y)‖ ≤ 1 / 2 * ‖(f, y)‖) →
      (D.borderedLine b u w X).IsInvertible ∧ ∀ x, ‖x‖ ≤ C * ‖D.borderedLine b u w X x‖ := by
  obtain ⟨C, hC, h1⟩ := D.exists_norm_le_line K
  refine ⟨2 * (2 + K + K ^ 3 + C * K) * 4, fun {b p q u w X 𝒯} hb₀ hb₁ hb hp hu hpq h𝒯 h => ?_⟩
  have h2 : D.line b ∈ D.lines (-1) (by norm_num) β₀ β₁ :=
    ⟨b, (hb₀.comp tendsto_neg_atBot_atTop).congr fun t => congrArg b (neg_one_mul t).symm,
      (hb₁.comp tendsto_neg_atTop_atBot).congr fun t => congrArg b (neg_one_mul t).symm, rfl⟩
  have h3 := isInvertible_borderedBy_of_forall hC ((norm_nonneg _).trans hb) (h1 b hb) hi
    (sub_mem_approximable hS₀ h2) hp hu hpq h𝒯 h
  exact h3.imp_right fun h x => (h x).trans_eq (mul_assoc _ _ _).symm

end FurtherProofs.MonopoleKnot.SliceDatum
