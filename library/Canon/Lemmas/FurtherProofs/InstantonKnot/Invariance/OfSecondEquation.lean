/-
Slices of an equation which is differentiable on variations of class `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.SecondSlice
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Injective

/-!
# Slices on variations of class `L²_2`

Let an equation of gauge theory with gauge fixing be a smooth map on the variations of class `L²_2`
near a field.  The derivatives in the directions of the parameters and those of the conditions are
continuous along these variations.  So the linearised problems are continuous if they are so in the
directions of the fields, and then the equation and the conditions form a slice.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsSecondEquation.eventually_norm_sub_le`: the linearised
  problems are continuous.
* `FurtherProofs.InstantonKnot.Problem.IsSecondEquation.exists_isSecondSlice`: the slice.
-/

open MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.InstantonKnot.Problem

section Parts

variable {X Y F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

private theorem fst_apply (L : X × Y →L[ℝ] F × G) (x : X) (y : Y) :
    (L (x, y)).1 = (L (x, 0)).1 + (L (0, y)).1 := by
  rw [← Prod.fst_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- The norm of the difference of two operators on a product. -/
private theorem norm_sub_le_of_parts {L L' : X × Y →L[ℝ] F × G} {ε : ℝ} (hε : 0 < ε)
    (h1 : ∀ x, ‖(L' (x, 0)).1 - (L (x, 0)).1‖ ≤ ε / 2 * ‖x‖)
    (h2 : ∀ y, ‖(L' (0, y)).1 - (L (0, y)).1‖ ≤ ε / 2 * ‖y‖)
    (h3 : ∀ v, ‖(L' v).2 - (L v).2‖ ≤ ε * ‖v‖) : ‖L' - L‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun ⟨x, y⟩ => norm_prod_le_iff.2 ⟨?_, h3 _⟩
  show ‖(L' (x, y)).1 - (L (x, y)).1‖ ≤ _
  rw [fst_apply, fst_apply L, add_sub_add_comm]
  refine (norm_add_le_of_le (h1 x) (h2 y)).trans ?_
  have h4 := mul_le_mul_of_nonneg_left (norm_fst_le (x, y)) (half_pos hε).le
  have h5 := mul_le_mul_of_nonneg_left (norm_snd_le (x, y)) (half_pos hε).le
  linarith

/-- An operator on a product and its part on smoother vectors of one factor. -/
theorem isPart_prodMap {Y₁ F₁ : Type*} [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {i : Y₁ →L[ℝ] Y} {q : F₁ →L[ℝ] F}
    {L : X × Y →L[ℝ] F × G} {L₁ : X × Y₁ →L[ℝ] F₁ × G} (hi : Function.Injective i)
    (hq : Function.Injective q) (h : ∀ x y, (q (L₁ (x, y)).1, (L₁ (x, y)).2) = L (x, i y))
    (hreg : ∀ y z, (L (0, y)).1 = q z → ∃ y₁, i y₁ = y) :
    IsPart ((ContinuousLinearMap.id ℝ X).prodMap i) (q.prodMap (.id ℝ G)) L₁ L where
  injective := Function.injective_id.prodMap hi
  injective_value := hq.prodMap Function.injective_id
  apply_eq v := h v.1 v.2
  exists_eq := by
    rintro ⟨x, y⟩ z hz
    obtain ⟨y₁, rfl⟩ := hreg y (z.1 - (L₁ (x, 0)).1) (by
      have h1 : (L (x, 0)).1 = q (L₁ (x, 0)).1 := by rw [← map_zero i, ← h]
      rw [map_sub, eq_sub_iff_add_eq', ← h1, ← fst_apply, hz]
      rfl)
    exact ⟨(x, y₁), rfl⟩

end Parts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D]
  [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {F' : MetricBundle T D}
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {P : Problem 𝒯 Λ Φ} {z : Λ × (M → V)} {Ψ : Λ × 𝒯.bundle.secondJets → F'.jets}
  {K : Set (Λ × (M → V))}

/-- The derivatives of the conditions. -/
private theorem snd_apply {B : M → V} {c : Λ × 𝒯.bundle.jets → Φ} (hc : Differentiable ℝ c)
    (hcP : ∀ (l : Λ) (J : 𝒯.bundle.jets) (w : M → D), 𝒯.bundle.IsJet J.1 w →
      P.condition l (B + fun x => 𝒯.inclusion (w x)) = c (l, J)) {l : Λ} {J : 𝒯.bundle.jets}
    {w : M → D} (hJ : 𝒯.bundle.IsJet J.1 w) {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization (l, B + fun x => 𝒯.inclusion (w x)) L) (v : Λ × 𝒯.bundle.jets) :
    (L v).2 = fderiv ℝ c (l, J) v := by
  obtain ⟨k, K⟩ := v
  refine MetricBundle.jets_induction (P := fun K => (L (k, K)).2 = fderiv ℝ c (l, J) (k, K))
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun K v _ hK => ?_) K
  refine ((hL k K v hK).2.congr_of_eventuallyEq (.of_forall fun s => ?_)).unique
    ((hc (l, J)).hasFDerivAt.hasLineDerivAt (k, K))
  refine (hcP _ (J + s • K) _ (hJ.add (hK.smul s))).symm.trans (congrArg (P.condition _) ?_)
  funext x
  show B x + 𝒯.inclusion (w x + s • v x) = B x + 𝒯.inclusion (w x) + s • 𝒯.inclusion (v x)
  rw [map_add, map_smul, add_assoc]

omit [NormedSpace ℝ Φ] in
/-- The slice map consists of the equation and of the conditions. -/
theorem IsSecondEquation.fst_eq [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
    (h : P.IsSecondEquation F' z Ψ) {S : Λ × 𝒯.bundle.secondJets → F'.jets × Φ}
    (hS : P.IsSecondSliceMap F' z S) (y : Λ × 𝒯.bundle.secondJets) : (S y).1 = Ψ y := by
  obtain ⟨l, J⟩ := y
  refine MetricBundle.secondJets_induction (P := fun J => (S (l, J)).1 = Ψ (l, J))
    (isClosed_eq (hS.continuous.fst.comp (by fun_prop)) (h.contDiff.continuous.comp (by fun_prop)))
    (fun J w _ hJ => F'.injective_jetValue (Lp.ext ?_)) J
  filter_upwards [(hS.apply_eq l hJ).1, h.coeFn_apply l hJ] with x h1 h2
  exact 𝒯.inclusion.injective (h1.trans h2.symm)

/-- The linearised problems at the solutions of the slice are near that at its centre. -/
private theorem eventually_linearization_mem [BoundarylessManifold I M]
    (hL : ∀ z ∈ P.solutions K, ∃ L, P.IsLinearization z L)
    {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ} (hd : ∀ ε > 0,
      ∀ᶠ y in 𝓝 (0 : Λ × 𝒯.bundle.secondJets), ∀ w L', 𝒯.bundle.IsSecondJet y.2.1 w →
        P.IsLinearization (z + (y.1, fun x => 𝒯.inclusion (w x))) L' → ‖L' - L‖ ≤ ε)
    {Z : Set (Λ × 𝒯.bundle.secondJets)} (hZ : ∀ᶠ y in 𝓝 0, y ∈ Z → ∃ w,
      𝒯.bundle.IsSecondJet y.2.1 w ∧ 𝒯.bundle.IsBounded w ∧
        z + (y.1, fun x => 𝒯.inclusion (w x)) ∈ P.solutions K)
    {N : Set (Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ)} (hN : N ∈ 𝓝 L) :
    ∀ᶠ y in 𝓝 0, y ∈ Z → ∀ w, 𝒯.bundle.IsSecondJet y.2.1 w →
      P.linearization (z + (y.1, fun x => 𝒯.inclusion (w x))) ∈ N := by
  obtain ⟨ε, hε, hN⟩ := (NormedAddCommGroup.nhds_basis_norm_lt L).mem_iff.1 hN
  filter_upwards [hZ, hd (ε / 2) (half_pos hε)] with y hy hy' hy0 w hw
  obtain ⟨w', hw', -, hK⟩ := hy hy0
  obtain rfl := hw.fst.section_eq hw'.fst
  obtain ⟨L', hL'⟩ := hL _ hK
  rw [hL'.linearization_eq]
  exact hN ((hy' w L' hw hL').trans_lt (half_lt_self hε))

variable {A : V →L[ℝ] V}

omit [FiniteDimensional ℝ E] [TopologicalSpace M] [BorelSpace M] [FiniteDimensional ℝ D] in
/-- Square-integrable functions which are images of others at almost every point. -/
private theorem norm_sub_le_of_ae {μ : Measure M} {a a' b b' : Lp D 2 μ} (ι : D →ₗᵢ[ℝ] V)
    (h : ∀ᵐ x ∂μ, A (ι (b x)) = ι (a x)) (h' : ∀ᵐ x ∂μ, A (ι (b' x)) = ι (a' x)) :
    ‖a - a'‖ ≤ ‖A‖ * ‖b - b'‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [h, h', Lp.coeFn_sub a a', Lp.coeFn_sub b b'] with x h1 h2 h3 h4
  rw [h3, h4, Pi.sub_apply, Pi.sub_apply, ← ι.norm_map, map_sub, ← h1, ← h2, ← map_sub, ← map_sub]
  exact (A.le_opNorm _).trans_eq (by rw [ι.norm_map])

variable (h : P.IsSecondEquation F' z Ψ) (hA : ∀ y x, A (P.equation y x) = P.equation y x)
  (hA0 : ∀ G u w x, A (𝒯.fixing G u w x) = 0) (h0 : ∀ G u x, 𝒯.fixing G u 0 x = 0)
include h hA hA0 h0

/-- The derivatives in the directions of the parameters. -/
private theorem ae_parameter {y : Λ × 𝒯.bundle.secondJets} {w : M → D}
    (hw : 𝒯.bundle.IsSecondJet y.2.1 w) {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization (z + (y.1, fun x => 𝒯.inclusion (w x))) L) (k : Λ) :
    ∀ᵐ x ∂T.volume, A (𝒯.inclusion (F'.jetValue (fderiv ℝ Ψ y (k, 0)) x)) =
      𝒯.inclusion ((L (k, 0)).1 x) := by
  refine ae_eq_of_hasDerivAt (F'.jetValue.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((h.contDiff.differentiable (by simp) y).hasFDerivAt.hasLineDerivAt (k, 0)))
    (A ∘L 𝒯.inclusion.toContinuousLinearMap)
    (f := fun s x => P.equation (z + (y.1 + s • k, fun x => 𝒯.inclusion (w x))) x) (fun s => ?_) ?_
  · have h1 : y + s • (k, (0 : 𝒯.bundle.secondJets)) = (y.1 + s • k, y.2) :=
      Prod.ext rfl ((congrArg (y.2 + ·) (smul_zero s)).trans (add_zero _))
    filter_upwards [h.coeFn_apply (y.1 + s • k) hw] with x hx
    show A (𝒯.inclusion (F'.jetValue (Ψ (y + s • (k, (0 : 𝒯.bundle.secondJets)))) x)) = _
    rw [h1, hx, P.sliceEquation_add, map_add, hA, hA0, add_zero]
  · filter_upwards [(hL k 0 0 .zero).1] with x hx
    refine hx.congr_of_eventuallyEq (.of_forall fun s => ?_)
    have h1 : s • ((k, fun x => 𝒯.inclusion ((0 : M → D) x)) : Λ × (M → V)) = (s • k, 0) :=
      Prod.ext rfl (funext fun x => (congrArg (s • ·) (map_zero _)).trans (smul_zero s))
    show P.equation _ x = P.sliceEquation _ (s • _) x
    rw [h1, sliceEquation, h0, add_zero]
    exact congrArg (fun y => P.equation y x) (Prod.ext (add_assoc _ _ _).symm (add_zero _).symm)

/-- **The linearised problems are continuous** along the slice if they are so in the directions of
the fields.  The map `A` forgets the gauge fixing and keeps the equation. -/
theorem IsSecondEquation.eventually_norm_sub_le (hc : 𝒯.IsCondition P.condition)
    (hz : 𝒯.IsField z.2) {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ}
    (hL : P.IsLinearization z L) (hd : ∀ ε > 0, ∀ᶠ y in 𝓝 (0 : Λ × 𝒯.bundle.secondJets), ∀ w L',
      𝒯.bundle.IsSecondJet y.2.1 w → P.IsLinearization (z + (y.1, fun x => 𝒯.inclusion (w x))) L' →
        ∀ J, ‖(L' (0, J)).1 - (L (0, J)).1‖ ≤ ε * ‖J‖) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 (0 : Λ × 𝒯.bundle.secondJets), ∀ w L', 𝒯.bundle.IsSecondJet y.2.1 w →
      P.IsLinearization (z + (y.1, fun x => 𝒯.inclusion (w x))) L' → ‖L' - L‖ ≤ ε := by
  obtain ⟨c, hc, hcP⟩ := hc.exists_contDiff hz
  have hL0 : P.IsLinearization
      (z + ((0 : Λ × 𝒯.bundle.secondJets).1, fun x => 𝒯.inclusion ((0 : M → D) x))) L := by
    convert hL
    exact Prod.ext (add_zero _)
      (funext fun x => (congrArg (z.2 x + ·) (map_zero _)).trans (add_zero _))
  have h1 : Continuous fun y => F'.jetValue ∘L fderiv ℝ Ψ y ∘L .inl ℝ Λ 𝒯.bundle.secondJets := by
    have := h.contDiff.continuous_fderiv (by simp)
    fun_prop
  have h2 : Continuous fun y : Λ × 𝒯.bundle.secondJets =>
      fderiv ℝ c (z.1 + y.1, 𝒯.bundle.toJet y.2) :=
    (hc.continuous_fderiv (by simp)).comp (by fun_prop)
  have h3 : 0 < ε / 2 / (‖A‖ + 1) := by positivity
  filter_upwards [hd (ε / 2) (half_pos hε), (h1.tendsto 0).eventually
      (eventually_norm_sub_lt (E := Λ →L[ℝ] Lp D 2 T.volume) _ h3),
    (h2.tendsto 0).eventually (eventually_norm_sub_lt (E := Λ × 𝒯.bundle.jets →L[ℝ] Φ) _ hε)]
    with y h4 h5 h6 w L' hw hL'
  refine norm_sub_le_of_parts hε (fun k => ?_) (h4 w L' hw hL') fun v => ?_
  · refine (norm_sub_le_of_ae 𝒯.inclusion (ae_parameter h hA hA0 h0 hw hL' k)
      (ae_parameter h hA hA0 h0 (y := 0) .zero hL0 k)).trans ((mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.le_of_opNorm_le _ h5.le k) (norm_nonneg A)).trans ?_)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg k)
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg A]
  · rw [snd_apply (hc.differentiable (by simp)) hcP (J := 𝒯.bundle.toJet y.2) hw.fst hL',
      snd_apply (hc.differentiable (by simp)) hcP
        (J := 𝒯.bundle.toJet (0 : 𝒯.bundle.secondJets)) .zero hL0]
    exact ContinuousLinearMap.le_of_opNorm_le _ h6.le _

/-- **Slices on variations of class `L²_2`.**  The linearised problem at the centre is regular, the
linearised problems are continuous in the directions of the fields, and small zeros which satisfy
the conditions are solutions in `K`. -/
theorem IsSecondEquation.exists_isSecondSlice [T2Space M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] (hc : 𝒯.IsCondition P.condition) (hz : z ∈ P.solutions K)
    (hzf : P.HasContinuousFixing z) (hL : ∀ z ∈ P.solutions K, ∃ L, P.IsLinearization z L)
    (hd : ∀ L, P.IsLinearization z L → ∀ ε > 0, ∀ᶠ y in 𝓝 (0 : Λ × 𝒯.bundle.secondJets), ∀ w L',
      𝒯.bundle.IsSecondJet y.2.1 w → P.IsLinearization (z + (y.1, fun x => 𝒯.inclusion (w x))) L' →
        ∀ J, ‖(L' (0, J)).1 - (L (0, J)).1‖ ≤ ε * ‖J‖)
    (hreg : ∀ L, P.IsLinearization z L → ∀ (J : 𝒯.bundle.jets) (J' : F'.jets),
      (L (0, J)).1 = F'.jetValue J' → ∃ J'', 𝒯.bundle.toJet J'' = J)
    (hzero : ∀ᶠ y in 𝓝 (0 : Λ × 𝒯.bundle.secondJets), Ψ y = 0 → ∃ w,
      𝒯.bundle.IsSecondJet y.2.1 w ∧ 𝒯.bundle.IsBounded w ∧
        (P.condition (z.1 + y.1) (z.2 + fun x => 𝒯.inclusion (w x)) = 0 →
          z + (y.1, fun x => 𝒯.inclusion (w x)) ∈ P.solutions K)) :
    ∃ S, P.IsSecondSlice F' K z S := by
  obtain ⟨S, hS, hS2⟩ := h.exists_isSecondSliceMap hc hz.1.isField
  obtain ⟨L, hL0⟩ := hL _ hz
  have h1 : ∀ᶠ y in 𝓝 0, S y = 0 → ∃ w, 𝒯.bundle.IsSecondJet y.2.1 w ∧ 𝒯.bundle.IsBounded w ∧
      z + (y.1, fun x => 𝒯.inclusion (w x)) ∈ P.solutions K := by
    filter_upwards [hzero] with y hy hy0
    obtain ⟨w, hw, hw', hK⟩ := hy ((h.fst_eq hS y).symm.trans (congrArg Prod.fst hy0))
    exact ⟨w, hw, hw', hK ((hS.apply_eq y.1 hw).2.symm.trans (congrArg Prod.snd hy0))⟩
  have h2 := hL0.linearization_eq
  refine ⟨S, hS, hS2.of_le (by norm_num), h2.symm ▸ hL0, h2.symm ▸ isPart_prodMap
    𝒯.bundle.injective_toJet F'.injective_jetValue
      (hS.apply_fderiv hzf (hS2.differentiable (by simp) 0).hasFDerivAt hL0) (hreg L hL0), ?_,
    fun N hN => eventually_linearization_mem hL (fun ε hε => h.eventually_norm_sub_le hA hA0 h0 hc
      hz.1.isField hL0 (hd L hL0) hε) (Z := {y | S y = 0}) h1 (h2 ▸ hN)⟩
  filter_upwards [h1] with y hy hy0
  obtain ⟨w, hw, hw', hK⟩ := hy hy0
  exact ⟨w, hw, hw', hK.2⟩

end FurtherProofs.InstantonKnot.Problem
