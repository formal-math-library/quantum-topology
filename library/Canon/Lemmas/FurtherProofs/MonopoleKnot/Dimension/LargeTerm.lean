/-
Operators of Dirac type with large terms of order zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.BoundedBelow
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.PairingTerm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Classes.Products
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedField.Core

/-!
# Large terms of order zero

Let `D` be an operator of Dirac type and `A` a term of order zero which preserves the norm.  If the
products of `A` with the symbol of `D` are symmetric, `D* A + A* D` is of order zero, too, so
`D + tA` is an isomorphism for large `t`.

## Main result

* `FurtherProofs.InstantonKnot.IsParallelSymbol.exists_forall_isInvertible`: these operators.
-/

open scoped Manifold ContDiff ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FurtherProofs.PropertyP (IsDiracSymbol IsExhaustion)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {n : ℕ}
  {T : MetricFrame I M n}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {γ : Fin n → V →L[ℝ] V} {F₀ : MetricBundle T U} {F F' : MetricBundle T V}
  {B : U →ₗ[ℝ] V →ₗ[ℝ] V} {a : M → U}

/-- The operator is bounded below, if the term of order zero is large. -/
private theorem exists_forall_norm_jetValue_le (h : IsParallelSymbol F F' γ)
    (hB : IsParallelPairing F₀ F F' B) (hγ : ∀ i p v w, ⟪γ i v, B p w⟫ = ⟪γ i w, B p v⟫)
    (hn : ∀ p v, ‖B p v‖ = ‖p‖ * ‖v‖) (ha : F₀.IsBounded a) (ha1 : ∀ x, ‖a x‖ = 1) :
    ∃ t₀ : ℝ, ∀ t ≥ t₀, ∀ J : F.jets, ‖F.jetValue J‖ ≤
      ‖F.diracOperator γ (t • fieldMulL T.volume _ (ha.memLp B)) J‖ := by
  set A := fieldMulL T.volume _ (ha.memLp B)
  set R := fieldMulL T.volume _ (ha.memLp_gradient
    (symbolPairing (fun i => -ContinuousLinearMap.adjoint (γ i)) B))
  have hA (f : Lp V 2 T.volume) : ‖A f‖ = ‖f‖ := by
    have h1 : ∀ᵐ x ∂T.volume, ‖A f x‖ = ‖f x‖ := by
      filter_upwards [coeFn_fieldMulL (ha.memLp B) f] with x hx
      rw [hx]
      exact (hn _ _).trans (by rw [ha1, one_mul])
    exact le_antisymm (Lp.norm_le_norm_of_ae_le (h1.mono fun _ => le_of_eq))
      (Lp.norm_le_norm_of_ae_le (h1.mono fun _ => ge_of_eq))
  have h1 (J : F.jets) : 2 * ⟪F.diracOperator γ 0 J, A (F.jetValue J)⟫ =
      ⟪F.jetValue J, R (F.jetValue J)⟫ := by
    have h2 : F'.formalAdjoint γ 0 (MetricBundle.pairJets hB ha J) =
        R (F.jetValue J) - ContinuousLinearMap.adjoint A (F.diracOperator γ 0 J) := by
      have h3 : F'.formalAdjoint γ 0 (MetricBundle.pairJets hB ha J) =
          F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i)) 0
            (MetricBundle.pairJets hB ha J) := by
        rw [MetricBundle.formalAdjoint, map_zero]
      rw [h3, PropertyP.adjoint_fieldMulL]
      refine Lp.ext ?_
      filter_upwards [MetricBundle.coeFn_diracOperator_zero
          (γ := fun i => -ContinuousLinearMap.adjoint (γ i)) (MetricBundle.pairJets hB ha J),
        MetricBundle.coeFn_pairJet_snd B ha J.1, MetricBundle.coeFn_diracOperator_zero (γ := γ) J,
        coeFn_fieldMulL (ha.memLp_gradient (symbolPairing
          (fun i => -ContinuousLinearMap.adjoint (γ i)) B)) (F.jetValue J),
        coeFn_fieldMulL (PropertyP.memLp_top_adjoint (ha.memLp B)) (F.diracOperator γ 0 J),
        Lp.coeFn_sub (R (F.jetValue J)) (fieldMulL T.volume _
          (PropertyP.memLp_top_adjoint (ha.memLp B)) (F.diracOperator γ 0 J))]
        with x h4 h5 h6 h7 h8 h9
      have h10 (i : Fin n) : F'.jetGradient (MetricBundle.pairJets hB ha J) x i =
          B (a x) (F.jetGradient J x i) + B (F₀.gradient a x i) (F.jetValue J x) :=
        congrArg (fun b : PiLp 2 fun _ : Fin n => V => b i) h5
      have h11 : (symbolPairing (fun i => -ContinuousLinearMap.adjoint (γ i))
          B).toContinuousBilinearMap (F₀.gradient a x) (F.jetValue J x) =
            ∑ i, -ContinuousLinearMap.adjoint (γ i) (B (F₀.gradient a x i) (F.jetValue J x)) :=
        symbolPairing_apply _ _ _ _
      rw [h4, h9, Pi.sub_apply, h7, h8, h6, h11, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ext_inner_right ℝ fun w => ?_
      rw [h10, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, _root_.neg_apply, map_add,
        neg_add, inner_add_left, inner_neg_left, ContinuousLinearMap.adjoint_inner_left]
      have h12 : ⟪B (a x) (F.jetGradient J x i), γ i w⟫ =
          ⟪γ i (F.jetGradient J x i), B (a x) w⟫ := by
        rw [real_inner_comm, hγ]
      rw [h12, neg_add_eq_sub]
      rfl
    have h3 := h.inner_diracOperator (B := 0) J (MetricBundle.pairJets hB ha J)
    have h4 : F'.jetValue (MetricBundle.pairJets hB ha J) = A (F.jetValue J) := rfl
    rw [h2, h4, inner_sub_right, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm (F.diracOperator γ 0 J)] at h3
    linarith
  refine ⟨‖R‖ + 1, fun t ht J => ?_⟩
  have h2 : ‖F.diracOperator γ (t • A) J‖ ^ 2 = ‖F.diracOperator γ 0 J‖ ^ 2 +
      t * ⟪F.jetValue J, R (F.jetValue J)⟫ + t ^ 2 * ‖F.jetValue J‖ ^ 2 := by
    rw [MetricBundle.diracOperator_eq_add, norm_add_sq_real, _root_.smul_apply,
      real_inner_smul_right, norm_smul, hA, ← h1, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h3 : |⟪F.jetValue J, R (F.jetValue J)⟫| ≤ ‖R‖ * ‖F.jetValue J‖ ^ 2 := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [R.le_opNorm (F.jetValue J), norm_nonneg (F.jetValue J)]
  have hR := norm_nonneg R
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h2]
  have h4 := neg_le_of_abs_le h3
  have h5 : ‖F.jetValue J‖ ^ 2 ≤ t * (t - ‖R‖) * ‖F.jetValue J‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  nlinarith [sq_nonneg ‖F.diracOperator γ 0 J‖]

/-- **Operators of Dirac type with a large term of order zero** are isomorphisms, if the term
preserves the norm up to a factor and its products with the symbol are symmetric. -/
theorem IsParallelSymbol.exists_forall_isInvertible (h : IsParallelSymbol F F' γ)
    (hγ : IsDiracSymbol γ) {N N' : ℝ} (hN : F.IsCurvatureBound N) (hN' : F'.IsCurvatureBound N')
    {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (hB : IsParallelPairing F₀ F F' B)
    (hγB : ∀ i p v w, ⟪γ i v, B p w⟫ = ⟪γ i w, B p v⟫) (hn : ∀ p v, ‖B p v‖ = ‖p‖ * ‖v‖)
    (ha : F₀.IsBounded a) (ha1 : ∀ x, ‖a x‖ = 1) : ∃ t₀ : ℝ, ∀ t ≥ t₀,
      ∀ hm : MemLp (fun x => (B (t • a x)).toContinuousLinearMap) ∞ T.volume,
        (F.diracOperator γ (fieldMulL T.volume _ hm)).IsInvertible := by
  let B' : U →ₗ[ℝ] V →ₗ[ℝ] V := {
    toFun p := (ContinuousLinearMap.adjoint (B p).toContinuousLinearMap).toLinearMap
    map_add' p q := by
      rw [map_add, map_add, map_add]
      rfl
    map_smul' c p := by
      rw [map_smul, map_smul, map_smulₛₗ]
      rfl }
  have hB' (p : U) (v w : V) : ⟪v, B' p w⟫ = ⟪B p v, w⟫ :=
    ContinuousLinearMap.adjoint_inner_right (B p).toContinuousLinearMap v w
  have h2 (p : U) (v : V) : B' p (B p v) = ‖p‖ ^ 2 • v := by
    refine ext_inner_left ℝ fun w => ?_
    rw [hB', real_inner_smul_right,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add, hn,
      hn, hn]
    ring
  have h3 {p : U} (hp : p ≠ 0) : Function.Surjective (B p) := by
    refine LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun v hv => ?_)
    have h4 := hn p v
    rw [hv, norm_zero] at h4
    exact norm_eq_zero.1 ((mul_eq_zero.1 h4.symm).resolve_left (norm_ne_zero_iff.2 hp))
  obtain ⟨t₀, h4⟩ := exists_forall_norm_jetValue_le h hB hγB hn ha ha1
  obtain ⟨t₁, h5⟩ := exists_forall_norm_jetValue_le h.adjoint
    (hB.flip.transpose fun v p w => hB' p v w) (fun i p v w => by
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      obtain ⟨v, rfl⟩ := h3 hp v
      obtain ⟨w, rfl⟩ := h3 hp w
      rw [h2, h2, _root_.neg_apply, _root_.neg_apply, inner_neg_left, inner_neg_left,
        ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, map_smul,
        map_smul, real_inner_smul_right, real_inner_smul_right, real_inner_comm, hγB,
        real_inner_comm]) (fun p v => by
      rcases eq_or_ne p 0 with rfl | hp
      · simp
      obtain ⟨v, rfl⟩ := h3 hp v
      rw [h2, hn, norm_smul, Real.norm_of_nonneg (sq_nonneg _), sq, mul_assoc]) ha ha1
  refine ⟨max t₀ t₁, fun t ht hm => ?_⟩
  have h6 : fieldMulL T.volume _ hm = t • fieldMulL T.volume _ (ha.memLp B) := by
    refine ContinuousLinearMap.ext fun f => Lp.ext ?_
    filter_upwards [coeFn_fieldMulL hm f, coeFn_fieldMulL (ha.memLp B) f,
      Lp.coeFn_smul t (fieldMulL T.volume _ (ha.memLp B) f)] with x h6 h7 h8
    rw [h6, _root_.smul_apply, h8, Pi.smul_apply, h7, map_smul]
    rfl
  have h7 : F'.formalAdjoint γ (fieldMulL T.volume _ hm) =
      F'.diracOperator (fun i => -ContinuousLinearMap.adjoint (γ i))
        (t • fieldMulL T.volume _ (ha.memLp B')) := by
    rw [h6, MetricBundle.formalAdjoint, map_smulₛₗ, PropertyP.adjoint_fieldMulL]
    rfl
  have h8 (J : F.jets) : ‖F.jetValue J‖ ≤ ‖F.diracOperator γ (fieldMulL T.volume _ hm) J‖ :=
    h6 ▸ h4 t (le_trans (le_max_left _ _) ht) J
  have h9 (K : F'.jets) : ‖F'.jetValue K‖ ≤ ‖F'.formalAdjoint γ (fieldMulL T.volume _ hm) K‖ :=
    h7 ▸ h5 t (le_trans (le_max_right _ _) ht) K
  exact MetricBundle.isInvertible_diracOperator (h.isFredholm hγ hN hτ hN'
    (PropertyP.isLayered_fieldMulL hm τ) (R := 0) (C := 1)
      (fun J _ _ _ _ => (h8 J).trans_eq (one_mul _).symm)
        fun K _ _ _ _ => (h9 K).trans_eq (one_mul _).symm) one_pos
          (fun J _ _ _ => (one_mul _).trans_le (h8 J)) fun K _ _ _ => (one_mul _).trans_le (h9 K)

end FurtherProofs.InstantonKnot
