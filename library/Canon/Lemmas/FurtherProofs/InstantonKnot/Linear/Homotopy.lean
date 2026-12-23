/-
The index of operators of Dirac type does not depend on the metric.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Change

/-!
# Homotopies of operators of Dirac type

Let the Riemannian metric of a manifold and the metric bundles over it change continuously on a
compact set.  Then an operator of Dirac type stays a Fredholm operator, and its index does not
change.  On the complement of the compact set the operator is arbitrary, so the manifold may have
ends.

## Main definition

* `FurtherProofs.InstantonKnot.MetricBundle.IsLowerTerm`: terms of lower order.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.isFredholm_index_eq_of_isChange`: the index is the
  same for all metrics of the family.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.PropertyP (IsDiracSymbol isCompactOperator_of_norm_le lpSmul coeFn_lpSmul)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- An operator which is a given Fredholm operator on one part, and bounded below on another one up
to compact operators, has a finite dimensional kernel and a closed range. -/
private theorem semiFredholm_of_patch {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u u₀ : X →L[ℝ] Y} (hu₀ : IsFredholm u₀)
    {m : X →L[ℝ] X} {m' : Y →L[ℝ] Y} (hm : IsCompactOperator (u ∘L m - m' ∘L u))
    (h0 : ∀ x, u (x - m x) = u₀ (x - m x)) {κ : X →L[ℝ] Z} (hκ : IsCompactOperator κ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ x, ‖m x‖ ≤ C * (‖u (m x)‖ + ‖κ x‖)) :
    FiniteDimensional ℝ u.ker ∧ IsClosed (u.range : Set Y) := by
  obtain ⟨q, hq⟩ := hu₀.exists_isQuasiInverse
  have hq' : IsCompactOperator (q ∘L u₀ - ContinuousLinearMap.id ℝ X) :=
    FloerAnalysis.isCompactOperator_sub_of_equiv
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hq.1)
  set κ₀ := (q ∘L u₀ - ContinuousLinearMap.id ℝ X) ∘L (ContinuousLinearMap.id ℝ X - m)
  set c := u ∘L m - m' ∘L u
  have hK : IsCompactOperator (κ₀.prod (c.prod κ)) :=
    ((hq'.comp_clm (ContinuousLinearMap.id ℝ X - m)).clm_comp (.inl ℝ X (Y × Z))).add
      (((hm.clm_comp (.inl ℝ Y Z)).add (hκ.clm_comp (.inr ℝ Y Z))).clm_comp (.inr ℝ X (Y × Z)))
      |> (congrArg IsCompactOperator (funext fun x => by simp [κ₀, c]; abel)).mp
  refine FloerAnalysis.semiFredholm_of_norm_le u (κ₀.prod (c.prod κ)) hK
    (C := (‖q‖ + C) * (1 + ‖m'‖) + (‖q‖ + 1 + 2 * C)) fun x => ?_
  have e1 : ‖u (m x)‖ ≤ ‖m'‖ * ‖u x‖ + ‖c x‖ := by
    have h1 : u (m x) = m' (u x) + c x := by simp [c]
    rw [h1]
    exact (norm_add_le _ _).trans (add_le_add (m'.le_opNorm _) le_rfl)
  have e2 : ‖u₀ (x - m x)‖ ≤ ‖u x‖ + (‖m'‖ * ‖u x‖ + ‖c x‖) := by
    rw [← h0, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl e1)
  have e3 : ‖x - m x‖ ≤ ‖q‖ * ‖u₀ (x - m x)‖ + ‖κ₀ x‖ := by
    have h1 : x - m x = q (u₀ (x - m x)) - κ₀ x := by
      simp [κ₀]
      abel
    exact (congrArg norm h1).trans_le ((norm_sub_le _ _).trans (add_le_add (q.le_opNorm _) le_rfl))
  have e4 : ‖κ₀ x‖ ≤ ‖(κ₀.prod (c.prod κ)) x‖ := le_max_left _ _
  have e5 : ‖c x‖ ≤ ‖(κ₀.prod (c.prod κ)) x‖ := (le_max_left _ _).trans (le_max_right _ _)
  have e6 : ‖κ x‖ ≤ ‖(κ₀.prod (c.prod κ)) x‖ := (le_max_right _ _).trans (le_max_right _ _)
  have e7 : ‖x‖ ≤ ‖m x‖ + ‖x - m x‖ := norm_le_norm_add_norm_sub' x (m x)
  generalize ‖(κ₀.prod (c.prod κ)) x‖ = k at *
  have hq0 := norm_nonneg q
  have hm0 := norm_nonneg m'
  have hux := norm_nonneg (u x)
  have hk : 0 ≤ k := (norm_nonneg _).trans e4
  have e8 := h x
  have e9 : ‖m x‖ ≤ C * (‖m'‖ * ‖u x‖ + k + k) :=
    e8.trans (mul_le_mul_of_nonneg_left (add_le_add (e1.trans (add_le_add le_rfl e5)) e6) hC)
  have e10 : ‖x - m x‖ ≤ ‖q‖ * (‖u x‖ + (‖m'‖ * ‖u x‖ + k)) + k :=
    e3.trans (add_le_add (mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hq0) e4)
  have e11 : ‖x‖ ≤ C * (‖m'‖ * ‖u x‖ + k + k) + (‖q‖ * (‖u x‖ + (‖m'‖ * ‖u x‖ + k)) + k) :=
    e7.trans (add_le_add e9 e10)
  refine e11.trans ?_
  nlinarith [mul_nonneg hC hux, mul_nonneg hq0 hux, mul_nonneg hC hk, mul_nonneg hq0 hk,
    mul_nonneg (mul_nonneg hC hm0) hk, mul_nonneg (mul_nonneg hq0 hm0) hk,
    mul_nonneg (mul_nonneg hC hm0) hux, mul_nonneg (mul_nonneg hq0 hm0) hux]

/-- A lower bound of an operator between isomorphic spaces. -/
private theorem norm_le_of_equiv {X X' Y Y' Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] [NormedAddCommGroup Z] (Φ : X ≃L[ℝ] X')
    (ι : Y ≃L[ℝ] Y') {D : X' →L[ℝ] Y'} {x : X} {u r : Y} {z : Z} {C : ℝ}
    (h : D (Φ x) = ι (u + r)) (hC : ‖Φ x‖ ≤ C * (‖D (Φ x)‖ + ‖z‖)) :
    ‖x‖ ≤ ‖(Φ.symm : X' →L[ℝ] X)‖ * |C| * (‖(ι : Y →L[ℝ] Y')‖ * 2 + 1) * (‖u‖ + ‖(r, z)‖) := by
  have e1 : ‖r‖ ≤ ‖(r, z)‖ := le_max_left _ _
  have e2 : ‖z‖ ≤ ‖(r, z)‖ := le_max_right _ _
  have e4 : ‖D (Φ x)‖ ≤ ‖(ι : Y →L[ℝ] Y')‖ * (‖u‖ + ‖(r, z)‖) := by
    rw [h]
    exact ((ι : Y →L[ℝ] Y').le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add le_rfl e1)) (norm_nonneg _))
  have e6 : ‖x‖ ≤ ‖(Φ.symm : X' →L[ℝ] X)‖ * ‖Φ x‖ := by
    have := (Φ.symm : X' →L[ℝ] X).le_opNorm (Φ x)
    rwa [ContinuousLinearEquiv.coe_coe, Φ.symm_apply_apply] at this
  have e5 := hC.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (mul_le_mul_of_nonneg_left (add_le_add e4 e2) (abs_nonneg C)))
  refine e6.trans ((mul_le_mul_of_nonneg_left e5 (norm_nonneg _)).trans ?_)
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C)) (norm_nonneg _)
  have hι := norm_nonneg (ι : Y →L[ℝ] Y')
  nlinarith [norm_nonneg u, norm_nonneg (r, z), mul_nonneg hι (norm_nonneg u),
    mul_nonneg hι (norm_nonneg (r, z))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n} {K : Set M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {θ : M → ℝ}

namespace MetricBundle

/-- A term of lower order on the sections of class `L²_1`: over compact sets it is compact. -/
structure IsLowerTerm (F : MetricBundle T V) (b : F.jets →L[ℝ] Lp W 2 T.volume) : Prop where
  isCompactOperator_comp_jetSmul {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ) :
    HasCompactSupport θ → IsCompactOperator (b ∘L F.jetSmul hθ)
  isCompactOperator_lpSmul_comp {θ : M → ℝ} (hθ : IsBoundedCutoff T.frame θ) :
    HasCompactSupport θ → IsCompactOperator (lpSmul W hθ ∘L b)

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- The covariant derivative commutes with cutting off up to a compact operator. -/
private theorem isCompactOperator_jetGradient_jetSmul_sub (hθ : IsBoundedCutoff T.frame θ)
    (hc : HasCompactSupport θ) : IsCompactOperator (F.jetGradient ∘L F.jetSmul hθ -
      lpSmul (PiLp 2 fun _ : Fin n => V) hθ ∘L F.jetGradient) := by
  obtain ⟨χ, hχ, hχc, hχ1⟩ := T.exists_isBoundedCutoff (K := tsupport θ) hc
  obtain ⟨C, hC⟩ := hθ.exists_bound
  refine isCompactOperator_of_norm_le (F.isCompactOperator_jetValue_jetSmul hχ hχc)
    (C := √n * |C|) fun J => Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (F.jetGradient (F.jetSmul hθ J)) (lpSmul _ hθ (F.jetGradient J)),
    coeFn_jetGradient_jetSmul hθ J, coeFn_lpSmul hθ (F.jetGradient J),
    coeFn_jetValue_jetSmul hχ J] with x h1 h2 h3 h4
  refine (congrArg norm
    (h1.trans ((congrArg₂ _ h2 h3).trans (add_sub_cancel_left _ _)))).trans_le ?_
  rw [ContinuousLinearMap.comp_apply, h4]
  by_cases hx : x ∈ tsupport θ
  · rw [(hχ1 x hx).self_of_nhds, one_smul]
    exact (T.tensorDeriv V θ x).le_of_opNorm_le (T.norm_tensorDeriv_le (abs_nonneg C)
      fun i => ((hC x).2 i).trans (le_abs_self C)) _
  · have h5 : T.tensorDeriv V θ x = 0 :=
      T.tensorDeriv_eq_zero (notMem_tsupport_iff_eventuallyEq.1 hx)
    rw [h5, zero_apply, norm_zero]
    positivity

/-- An operator of first order commutes with cutting off up to a compact operator. -/
private theorem isCompactOperator_comp_jetSmul_sub
    {A : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W} (hA : MemLp A ∞ T.volume)
    {b : F.jets →L[ℝ] Lp W 2 T.volume} (hb : F.IsLowerTerm b) (hθ : IsBoundedCutoff T.frame θ)
    (hc : HasCompactSupport θ) :
    IsCompactOperator ((fieldMulL T.volume A hA ∘L F.jetGradient + b) ∘L F.jetSmul hθ -
      lpSmul W hθ ∘L (fieldMulL T.volume A hA ∘L F.jetGradient + b)) := by
  have h1 (f : Lp (PiLp 2 fun _ : Fin n => V) 2 T.volume) :
      fieldMulL T.volume A hA (lpSmul _ hθ f) = lpSmul W hθ (fieldMulL T.volume A hA f) := by
    refine Lp.ext ?_
    filter_upwards [coeFn_fieldMulL hA (lpSmul _ hθ f), coeFn_lpSmul hθ f,
      coeFn_lpSmul hθ (fieldMulL T.volume A hA f), coeFn_fieldMulL hA f] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, map_smul]
  refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
    (((isCompactOperator_jetGradient_jetSmul_sub hθ hc).clm_comp (fieldMulL T.volume A hA)).add
      ((hb.isCompactOperator_comp_jetSmul hθ hc).sub (hb.isCompactOperator_lpSmul_comp hθ hc)))
  show fieldMulL T.volume A hA (F.jetGradient (F.jetSmul hθ J) - lpSmul _ hθ (F.jetGradient J)) +
    (b (F.jetSmul hθ J) - lpSmul W hθ (b J)) =
      fieldMulL T.volume A hA (F.jetGradient (F.jetSmul hθ J)) + b (F.jetSmul hθ J) -
        lpSmul W hθ (fieldMulL T.volume A hA (F.jetGradient J) + b J)
  rw [map_sub, map_add, h1]
  abel

variable {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {γ : Fin n → V' →L[ℝ] W}

/-- An operator of Dirac type for another metric is bounded below on the sections with support in a
compact set, up to a compact operator. -/
private theorem exists_norm_jetSmul_le {T' : MetricFrame I M n} {F' : MetricBundle T' V'}
    {F'' : MetricBundle T' W} {Y : M → V →L[ℝ] V'} {Z : M → V' →L[ℝ] V}
    {P : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V'}
    (h : IsChange F F' Y Z P K) (hK : IsCompact K) (hF : IsParallelSymbol F' F'' γ)
    (hγ : IsDiracSymbol γ) {A : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    (hA : MemLp A ∞ T.volume) (hA' : ∀ x a, A x a = symbolMap γ (P x a))
    {b : F.jets →L[ℝ] Lp W 2 T.volume} (hb : F.IsLowerTerm b) (hθ : IsBoundedCutoff T.frame θ)
    (hc : HasCompactSupport θ) :
    ∃ (κ : F.jets →L[ℝ] Lp W 2 T.volume × Lp V' 2 T'.volume) (C : ℝ), IsCompactOperator κ ∧
      0 ≤ C ∧ ∀ J, ‖F.jetSmul hθ J‖ ≤
        C * (‖(fieldMulL T.volume A hA ∘L F.jetGradient + b) (F.jetSmul hθ J)‖ + ‖κ J‖) := by
  obtain ⟨Φ, ι, R, hR, h1, -, -, h2⟩ := h.exists_diracOperator_eq hK γ hA hA'
  have hθ' := isBoundedCutoff_of_hasCompactSupport T' hθ.contMDiff hc
  obtain ⟨C, hC⟩ := hF.exists_norm_jetSmul_le hγ hθ' hc
  have h3 (J : F.jets) : Φ (F.jetSmul hθ J) = F'.jetSmul hθ' (Φ J) := by
    refine jets_induction (P := fun J => Φ (F.jetSmul hθ J) = F'.jetSmul hθ' (Φ J))
      (isClosed_eq (Φ.continuous.comp (F.jetSmul hθ).continuous)
        ((F'.jetSmul hθ').continuous.comp Φ.continuous)) (fun J w _ hJ => Subtype.ext ?_) J
    have h4 := h1 (F.jetSmul hθ J) (fun x => θ x • w x) (hJ.smulJet hθ)
    have h5 : F'.IsJet (F'.jetSmul hθ' (Φ J)).1 fun x => θ x • Y x (w x) :=
      (h1 J w hJ).smulJet hθ'
    simp only [map_smul] at h4
    exact h4.eq h5
  refine ⟨((R - b) ∘L F.jetSmul hθ).prod (F'.jetValue ∘L Φ ∘L F.jetSmul hθ),
    ‖(Φ.symm : F'.jets →L[ℝ] F.jets)‖ * |C| * (‖(ι : Lp W 2 T.volume →L[ℝ] Lp W 2 T'.volume)‖ * 2 +
      1), ?_, by positivity, fun J => ?_⟩
  · refine (congrArg IsCompactOperator (funext fun J => ?_)).mp
      ((((hR.comp_clm (F.jetSmul hθ)).sub (hb.isCompactOperator_comp_jetSmul hθ hc)).clm_comp
        (.inl ℝ (Lp W 2 T.volume) (Lp V' 2 T'.volume))).add
          (((F'.isCompactOperator_jetValue_jetSmul hθ' hc).comp_clm (Φ : F.jets →L[ℝ] F'.jets)
            ).clm_comp (.inr ℝ (Lp W 2 T.volume) (Lp V' 2 T'.volume))))
    exact Prod.ext (add_zero _) ((zero_add _).trans (congrArg F'.jetValue (h3 J).symm))
  · have h4 := hC (Φ J)
    rw [← h3] at h4
    refine norm_le_of_equiv Φ ι (D := F'.diracOperator γ 0) ?_ h4
    refine (h2 _).trans (congrArg ι ?_)
    show _ = fieldMulL T.volume A hA (F.jetGradient (F.jetSmul hθ J)) + b (F.jetSmul hθ J) +
      (R (F.jetSmul hθ J) - b (F.jetSmul hθ J))
    abel

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ W] in
/-- Fields which agree off a set act in the same way on the sections which vanish near this set. -/
private theorem fieldMulL_jetGradient_sub {A A₀ : M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}
    (hA : MemLp A ∞ T.volume) (hA₀ : MemLp A₀ ∞ T.volume) (h : ∀ x ∉ K, A x = A₀ x)
    (hθ : IsBoundedCutoff T.frame θ) (h1 : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, θ y = 1) (J : F.jets) :
    fieldMulL T.volume A hA (F.jetGradient (J - F.jetSmul hθ J)) =
      fieldMulL T.volume A₀ hA₀ (F.jetGradient (J - F.jetSmul hθ J)) := by
  refine Lp.ext ((coeFn_fieldMulL hA _).trans (EventuallyEq.trans ?_ (coeFn_fieldMulL hA₀ _).symm))
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (F.jetGradient J) (F.jetGradient (F.jetSmul hθ J)),
    coeFn_jetGradient_jetSmul hθ J] with x h2 h3
  by_cases hx : x ∈ K
  · rw [h2, Pi.sub_apply, h3, (h1 x hx).self_of_nhds, one_smul,
      T.tensorDeriv_eq_zero (h1 x hx), zero_apply, add_zero, sub_self, map_zero, map_zero]
  · rw [h x hx]

variable {S : Type*} [TopologicalSpace S] [PreconnectedSpace S] {T' : S → MetricFrame I M n}
  {F' : (s : S) → MetricBundle (T' s) V'} {F'' : (s : S) → MetricBundle (T' s) W}
  {Y : S → M → V →L[ℝ] V'} {Z : S → M → V' →L[ℝ] V}
  {P : S → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] PiLp 2 fun _ : Fin n => V'}
  {A : S → M → (PiLp 2 fun _ : Fin n => V) →L[ℝ] W}

/-- **The index is the same for all metrics of a family** which changes on a compact set. -/
theorem isFredholm_index_eq_of_isChange (h : ∀ s, IsChange F (F' s) (Y s) (Z s) (P s) K)
    (hK : IsCompact K) (hF : ∀ s, IsParallelSymbol (F' s) (F'' s) γ) (hγ : IsDiracSymbol γ)
    (hA : ∀ s, MemLp (A s) ∞ T.volume) (hA' : ∀ s x a, A s x a = symbolMap γ (P s x a))
    (hc : Continuous fun s => fieldMulL T.volume (A s) (hA s)) {s₀ : S}
    (h0 : ∀ s, ∀ x ∉ K, A s x = A s₀ x) {b : F.jets →L[ℝ] Lp W 2 T.volume} (hb : F.IsLowerTerm b)
    (hf : IsFredholm (fieldMulL T.volume (A s₀) (hA s₀) ∘L F.jetGradient + b)) (s : S) :
    IsFredholm (fieldMulL T.volume (A s) (hA s) ∘L F.jetGradient + b) ∧
      (fieldMulL T.volume (A s) (hA s) ∘L F.jetGradient + b).toLinearMap.index =
        (fieldMulL T.volume (A s₀) (hA s₀) ∘L F.jetGradient + b).toLinearMap.index := by
  obtain ⟨θ, hθ, hθc, hθ1⟩ := T.exists_isBoundedCutoff hK
  refine FloerAnalysis.isFredholm_index_eq_of_preconnected
    (u := fun s => fieldMulL T.volume (A s) (hA s) ∘L F.jetGradient + b)
    ((hc.clm_comp continuous_const).add continuous_const) (fun t => ?_) hf s
  obtain ⟨κ, C, hκ, hC, h1⟩ := exists_norm_jetSmul_le (h t) hK (hF t) hγ (hA t) (hA' t) hb hθ hθc
  exact semiFredholm_of_patch hf (isCompactOperator_comp_jetSmul_sub (hA t) hb hθ hθc)
    (fun J => congrArg (· + b (J - F.jetSmul hθ J))
      (fieldMulL_jetGradient_sub (hA t) (hA s₀) (h0 t) hθ hθ1 J)) hκ hC h1

end MetricBundle

end FurtherProofs.InstantonKnot
