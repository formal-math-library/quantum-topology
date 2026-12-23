/-
The cokernel of the connection zero obstructs solutions near connections with a parallel unit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Bracket
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelJets
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndDeformation

/-!
# Obstructions along a parallel unit

Let a connection have a parallel unit which is its holonomy along circles.  The part of a twisted
form orthogonal to the unit is bounded by the deformation operator.  So small solutions of an
equation with a small term `t F` nearly lie along the unit, and the quadratic part of the equation
is of second order in `t`.  Therefore the component of `F` along the unit is orthogonal to the
cokernel of the deformation operator of the connection zero.

## Main results

* `FurtherProofs.PropertyP.IsParallelUnit.exists_norm_offLine_le`: the bound.
* `FurtherProofs.PropertyP.IsParallelUnit.inner_eq_zero_of_tendsto`: the obstruction.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ENNReal NNReal Topology
open Set Manifold MeasureTheory Filter
open SeibergWitten (jetValue coeFn_jetValue)

noncomputable section

namespace FurtherProofs.PropertyP

/-- The projection onto the quaternions orthogonal to `1` and to a unit. -/
theorem offLine_offLine {n : ℍ[ℝ]} (hn : n * n = -1) (v : ℍ[ℝ]) :
    offLine n (offLine n v) = offLine n v := by
  have h1 : n * (n * v * n) * n = v := by
    calc _ = (n * n) * v * (n * n) := by noncomm_ring
      _ = _ := by simp [hn]
  simp only [offLine_apply, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h1]
  module

/-- The bracket with a form along `n` is orthogonal to `n`. -/
theorem mapForm_lineMap_formBracket {n : ℍ[ℝ]} (u : ℍ[ℝ]) {a : FormSpace}
    (ha : ∀ i, ∃ c : ℝ, a i = c • n) (b : FormSpace) :
    mapForm (lineMap n u) (formBracket a b) = 0 ∧ mapForm (lineMap n u) (formBracket b a) = 0 := by
  have h1 : ∀ (c : ℝ) (v : ℍ[ℝ]), ⟪n, (c • n) * v - v * (c • n)⟫ = 0 := fun c v => by
    simp [Quaternion.inner_def]
    ring
  have h2 : ∀ k, mapForm (lineMap n u) (mapForm (bracketWith (a k)) b) = 0 := fun k => by
    obtain ⟨c, hc⟩ := ha k
    ext i : 1
    rw [mapForm_apply, mapForm_apply, bracketWith_apply, hc, lineMap_apply, h1, zero_smul]
    rfl
  have h3 : ∀ k, mapForm (lineMap n u) (mapForm (bracketWith (b k)) a) = 0 := fun k => by
    ext i : 1
    obtain ⟨c, hc⟩ := ha i
    have h3 := h1 c (b k)
    rw [← neg_sub, inner_neg_right, neg_eq_zero] at h3
    rw [mapForm_apply, mapForm_apply, bracketWith_apply, hc, lineMap_apply, h3, zero_smul]
    rfl
  simp only [formBracket_eq_sum, map_sum, ← deformationSymbol_mapForm, h2, h3, map_zero,
    Finset.sum_const_zero, and_self]

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V} {s : G → W →L[ℝ] W} {W₀ : Submodule ℝ W}

/-- Fields of linear maps act on the jets of smooth functions. -/
theorem IsSmoothJet.twistedJetMul {J : TwistedJets r V₀ he} {w : M → V} (hJ : IsSmoothJet J w)
    (ht : IsTwist e q) {S : M → V →L[ℝ] W} (hS : IsBoundedField e S)
    (h : IsTwistedField S r V₀ s W₀) :
    IsSmoothJet (twistedJetMul he ht hS h J) fun x => S x (w x) where
  contMDiff := hS.contMDiff.clm_apply hJ.contMDiff
  isCarried := ⟨fun x => h.mem x _ (hJ.isCarried.mem x), fun g x => by
    rw [hJ.isCarried.smul, h.smul]⟩
  ae_eq := by
    filter_upwards [coeFn_twistedJetMul he ht hS h J, hJ.ae_eq] with x h1 h2
    rw [h1, h2]
    refine Prod.ext rfl (funext fun i => ?_)
    have h3 := frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
      (hS.contMDiff.mdifferentiableAt (x := x) (by simp))
      (hJ.contMDiff.mdifferentiableAt (x := x) (by simp))
    exact (h3.trans (add_comm _ _)).symm

end Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {B : Fin 4 → M → ℍ[ℝ]} {n : M → ℍ[ℝ]} {g : G} {p : Fin 4} {ℓ : ℝ} {Θ : ℝ → M → M}

namespace IsParallelUnit

variable (hn : IsParallelUnit e q B univ g n) (ht : IsTwist e q) {hB : IsConnection I q B}
  {hm : MemLp (deformationPotential he B) ∞ (frameVolume e)}
  (hS : IsParallelMap e q B B fun x => offLine (n x))
  (hb : IsBoundedField e fun x => mapForm (offLine (n x)))

include hn

/-- **The part orthogonal to a parallel unit** which is the holonomy along circles is bounded by the
deformation operator. -/
theorem exists_norm_offLine_le (hp : IsParallelField he p) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N)
    (hF : ∀ i x, curvature he B p i x = 0) (hΘ : Continuous fun z : ℝ × M => Θ z.1 z.2)
    (hΘμ : ∀ s, MeasurePreserving (Θ s) (frameVolume e) (frameVolume e))
    (hd : ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ x, f (g • x) = q g * f x * (q g)⁻¹) →
      ∀ x, ‖f x - n x * f x * (n x)⁻¹‖ ≤ |ℓ| * ∫ s in (0 : ℝ)..1, ‖covDeriv e B f p (Θ s x)‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ J, ‖twistedJetMul he ht hb hS.isTwistedField J‖ ≤
      K * ‖deformationOperator ht hB hm (twistedJetMul he ht hb hS.isTwistedField J)‖ := by
  set S := twistedJetMul he ht hb hS.isTwistedField
  set D := deformationOperator ht hB hm
  set V := twistedValue (twistForm q) imaginaryForms he
  have key : ∀ J, ‖V (S J)‖ ^ 2 ≤ ℓ ^ 2 * ‖D (S J)‖ ^ 2 := fun J => by
    refine induction_on_twisted ht ht.isIsometricAction_twistForm.isTwistedProjection hτ
      (Q := fun J => ‖V (S J)‖ ^ 2 ≤ ℓ ^ 2 * ‖D (S J)‖ ^ 2)
      (isClosed_le (by fun_prop) (by fun_prop)) (fun J w hw hwc hwG hJ => ?_) J
    have hK : IsSmoothJet (S J) fun x => mapForm (offLine (n x)) (w x) :=
      IsSmoothJet.twistedJetMul ⟨hw, hwG, hJ⟩ ht hb hS.isTwistedField
    have hc : HasCompactSupport fun x => mapForm (offLine (n x)) (w x) :=
      hwc.mono fun x hx h0 => hx (by simp [h0])
    have h1 : ‖V (S J)‖ ^ 2 = ∫ x, ‖mapForm (offLine (n x)) (w x)‖ ^ 2 ∂frameVolume e :=
      norm_sq_eq_integral hK.coeFn_twistedValue
    have h2 : ‖D (S J)‖ ^ 2 =
        ∫ x, ‖deformationAt he B (fun x => mapForm (offLine (n x)) (w x)) x‖ ^ 2
          ∂frameVolume e := norm_sq_eq_integral (by
      filter_upwards [coeFn_deformationOperator ht hB hm (S J), hK.ae_eq] with x h1 h2
      refine h1.trans ?_
      rw [h2]
      rfl)
    rw [h1, h2]
    have h3 := hn.integral_norm_sq_offLine_le (W := fun _ => 0) (δ := 0) (ℓ := ℓ) hp isOpen_univ hB
      (fun x _ i => hF i x) (Θ := Θ) hΘ.continuousOn (by simpa using hΘμ)
      (fun f hf hfg x _ => hd f hf hfg x) continuous_const le_rfl
      (fun x _ => (norm_zero (E := FormSpace →L[ℝ] FormSpace)).le) (by simp) hK.contMDiff hc
      (subset_univ _) (hK.isCarried.smul g) fun x => by
        ext i : 1
        exact offLine_offLine (hn.mul_self x (mem_univ x)) (w x i)
    simpa only [_root_.zero_apply, add_zero] using h3
  have h1 : ∀ J, ‖V (S J)‖ ≤ |ℓ| * ‖D (S J)‖ := fun J => by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ((key J).trans_eq ?_)
    rw [mul_pow, sq_abs]
  set C := diracConstant deformationSymbol N * (1 + ‖fieldMulL (frameVolume e) _ hm‖)
  have hC : 0 ≤ C := mul_nonneg (diracConstant_pos _ _).le (by positivity)
  refine ⟨C * (1 + |ℓ|), by positivity, fun J => ?_⟩
  have h2 := norm_le_diracOperator hτ isDiracSymbol_deformationSymbol hN
    (fieldMulL (frameVolume e) _ hm) (S J).1
  have h3 : (D (S J)).1 = diracOperator he deformationSymbol
      (fieldMulL (frameVolume e) _ hm) (S J).1 := by
    rw [diracOperator_eq_add]
    exact coe_twistedOperator ht ht.isTwistedSymbol_deformationSymbol (S J)
  rw [← h3] at h2
  refine h2.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (h1 J)) hC).trans_eq ?_)
  rw [show ‖(D (S J)).1‖ = ‖D (S J)‖ from rfl]
  ring

end IsParallelUnit

section Obstruction

variable {C : ℝ≥0} (hC : IsEmbedded he q C) (ht : IsTwist e q)

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- The bracket with a form along `n`, for the component along `n`. -/
theorem twistedField_lineMap_bracketMap {u : ℍ[ℝ]}
    {hL : IsTwistedField (fun x => mapForm (lineMap (n x) u)) (twistForm q) imaginaryForms
      (twistForm q) imaginaryForms}
    (hLm : MemLp (fun x => mapForm (lineMap (n x) u)) ∞ (frameVolume e))
    {J : TwistedJets (twistForm q) imaginaryForms he}
    (hJ : ∀ᵐ x ∂frameVolume e, ∀ i, ∃ c : ℝ, (J.1.1 x).1 i = c • n x)
    (K : TwistedJets (twistForm q) imaginaryForms he) :
    twistedField (frameVolume e) _ hLm hL (bracketMap hC ht J K) = 0 ∧
      twistedField (frameVolume e) _ hLm hL (bracketMap hC ht K J) = 0 := by
  constructor <;> refine Subtype.ext (Lp.ext ?_)
  · filter_upwards [coeFn_twistedField hLm hL (bracketMap hC ht J K), coeFn_bracketMap hC ht J K,
      hJ, Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2 h3 h4
    rw [h1, h2, (mapForm_lineMap_formBracket u h3 _).1]
    exact h4.symm
  · filter_upwards [coeFn_twistedField hLm hL (bracketMap hC ht K J), coeFn_bracketMap hC ht K J,
      hJ, Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h1 h2 h3 h4
    rw [h1, h2, (mapForm_lineMap_formBracket u h3 _).2]
    exact h4.symm

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] in
/-- Forms along `n` have bracket zero. -/
theorem bracketMap_eq_zero {J K : TwistedJets (twistForm q) imaginaryForms he}
    (hJ : ∀ᵐ x ∂frameVolume e, ∀ i, ∃ c : ℝ, (J.1.1 x).1 i = c • n x)
    (hK : ∀ᵐ x ∂frameVolume e, ∀ i, ∃ c : ℝ, (K.1.1 x).1 i = c • n x) :
    bracketMap hC ht J K = 0 := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_bracketMap hC ht J K, hJ, hK, Lp.coeFn_zero FormSpace 2 (frameVolume e)]
    with x h1 h2 h3 h4
  refine h1.trans (Eq.trans ?_ h4.symm)
  rw [formBracket_eq_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have h5 : mapForm (bracketWith ((J.1.1 x).1 k)) (K.1.1 x).1 = 0 := by
    ext i : 1
    obtain ⟨c, hc⟩ := h2 k
    obtain ⟨d, hd⟩ := h3 i
    rw [mapForm_apply, bracketWith_apply, hc, hd, smul_mul_smul_comm, smul_mul_smul_comm,
      mul_comm d c, sub_self]
    rfl
  rw [h5, map_zero]

namespace IsParallelUnit

variable (hn : IsParallelUnit e q B univ g n) {hB : IsConnection I q B}
  {hm : MemLp (deformationPotential he B) ∞ (frameVolume e)}
  (hS : IsParallelMap e q B B fun x => offLine (n x))
  (hb : IsBoundedField e fun x => mapForm (offLine (n x)))

omit [SigmaCompactSpace M] [Fintype G] in
include hn in
/-- The difference of a form and its part orthogonal to `n`. -/
theorem ae_exists_eq_smul (J : TwistedJets (twistForm q) imaginaryForms he) :
    ∀ᵐ x ∂frameVolume e, ∀ i, ∃ c : ℝ,
      ((J - twistedJetMul he ht hb hS.isTwistedField J).1.1 x).1 i = c • n x := by
  obtain ⟨a, ha, ha'⟩ := exists_isCarried_value J
  filter_upwards [coeFn_twistedJetMul he ht hb hS.isTwistedField J, ha, Lp.coeFn_sub J.1.1
    (twistedJetMul he ht hb hS.isTwistedField J).1.1] with x h1 h2 h3 i
  refine ⟨⟪n x, a x i⟫, ?_⟩
  have h4 := offLine_eq (hn.mul_self x (mem_univ x)) (mem_imaginaryForms.1 (ha'.mem x) i)
  have h5 : ((J - twistedJetMul he ht hb hS.isTwistedField J).1.1 x).1 =
      (J.1.1 x).1 - ((twistedJetMul he ht hb hS.isTwistedField J).1.1 x).1 := congrArg Prod.fst h3
  rw [h5, h1, h2]
  show a x i - offLine (n x) (a x i) = _
  rw [h4, sub_sub_cancel]

include hn in
/-- **The obstruction.**  Let small forms solve equations with a small term `t F`.  The component of
the limit of `F` along a parallel unit is orthogonal to the cokernel of the deformation operator of
the connection zero. -/
theorem inner_eq_zero_of_tendsto {h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ])}
    {hm0 : MemLp (deformationPotential he 0) ∞ (frameVolume e)}
    (hL : IsParallelMap e q B 0 fun x => lineMap (n x) (q g))
    (hLb : IsBoundedField e fun x => mapForm (lineMap (n x) (q g)))
    (hLm : MemLp (fun x => mapForm (lineMap (n x) (q g))) ∞ (frameVolume e))
    (hSm : MemLp (fun x => mapForm (offLine (n x))) ∞ (frameVolume e)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ J, ‖twistedJetMul he ht hb hS.isTwistedField J‖ ≤
      K * ‖deformationOperator ht hB hm (twistedJetMul he ht hb hS.isTwistedField J)‖)
    {κ : Type*} {l : Filter κ} [l.NeBot] {J : κ → TwistedJets (twistForm q) imaginaryForms he}
    {t : κ → ℝ} {F : κ → TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    {F₀ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} (hJ : Tendsto J l (𝓝 0))
    (ht0 : ∀ k, t k ≠ 0) (htl : Tendsto t l (𝓝 0)) (hF : Tendsto F l (𝓝 F₀))
    (heq : ∀ k, deformationOperator ht hB hm (J k) + (1 / 2 : ℝ) • bracketMap hC ht (J k) (J k) +
      t k • F k = 0)
    {ψ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hψ : ∀ J, ⟪ψ, deformationOperator ht h0 hm0 J⟫ = 0) :
    ⟪ψ, twistedField (frameVolume e) _ hLm hL.isTwistedField F₀⟫ = 0 := by
  set S := twistedJetMul he ht hb hS.isTwistedField
  set S' := twistedField (frameVolume e) _ hSm hS.isTwistedField
  set L := twistedField (frameVolume e) _ hLm hL.isTwistedField
  set D := deformationOperator ht hB hm
  set b := bracketMap hC ht
  have hDS : ∀ J, D (S J) = S' (D J) := fun J => hS.deformationOperator_twistedJetMul ht hb hSm J
  -- the part of the solution orthogonal to the unit
  have h1 : ∀ J, b J J = b (S J) J + b (J - S J) (S J) := fun J => by
    have h1 := bracketMap_eq_zero hC ht (hn.ae_exists_eq_smul ht hS hb J)
      (hn.ae_exists_eq_smul ht hS hb J)
    have h2 : b J J = b (S J) J + b (J - S J) (S J) + b (J - S J) (J - S J) := by
      simp only [map_sub, _root_.sub_apply]
      abel
    rw [h2]
    exact (congrArg _ h1).trans (add_zero _)
  have h2 : ∀ J, L (b J J) = L (b (S J) (S J)) := fun J => by
    obtain ⟨h3, -⟩ := twistedField_lineMap_bracketMap hC ht (hL := hL.isTwistedField) hLm
      (hn.ae_exists_eq_smul ht hS hb J) J
    obtain ⟨-, h4⟩ := twistedField_lineMap_bracketMap hC ht (hL := hL.isTwistedField) hLm
      (hn.ae_exists_eq_smul ht hS hb J) (S J)
    have h5 : b J J = b (S J) (S J) + b (S J) (J - S J) + b (J - S J) J := by
      simp only [map_sub, _root_.sub_apply]
      abel
    rw [h5, map_add, map_add]
    exact (congrArg₂ (fun u v => L (b (S J) (S J)) + u + v) h4 h3).trans (by simp)
  have hDJ : ∀ k, D (J k) = -((1 / 2 : ℝ) • b (J k) (J k) + t k • F k) := fun k =>
    eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans (heq k))
  have h3 : ∀ k, ‖S (J k)‖ ≤ K * ‖S'‖ * (‖b‖ * (2 + ‖S‖)) * ‖J k‖ * ‖S (J k)‖ +
      K * ‖S'‖ * (|t k| * ‖F k‖) := fun k => by
    have a1 : ‖b (J k) (J k)‖ ≤ ‖b‖ * (2 + ‖S‖) * ‖J k‖ * ‖S (J k)‖ := by
      rw [h1]
      have a2 := b.le_opNorm₂ (S (J k)) (J k)
      have a3 := b.le_opNorm₂ (J k - S (J k)) (S (J k))
      have a4 : ‖J k - S (J k)‖ ≤ (1 + ‖S‖) * ‖J k‖ :=
        (norm_sub_le _ _).trans (by linarith [S.le_opNorm (J k)])
      have a5 := mul_le_mul_of_nonneg_left a4 (norm_nonneg b)
      have a6 := mul_le_mul_of_nonneg_right a5 (norm_nonneg (S (J k)))
      refine (norm_add_le _ _).trans ?_
      linarith
    have a2 : ‖S' (D (J k))‖ ≤ ‖S'‖ * ((1 / 2) * ‖b (J k) (J k)‖ + |t k| * ‖F k‖) := by
      refine (S'.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [hDJ, norm_neg]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos one_half_pos]
    have a3 : (1 / 2) * ‖b (J k) (J k)‖ ≤ ‖b‖ * (2 + ‖S‖) * ‖J k‖ * ‖S (J k)‖ := by
      linarith [norm_nonneg (b (J k) (J k))]
    have a4 := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left a3 _) (norm_nonneg _))) hK0
    have a5 := hK (J k)
    rw [hDS] at a5
    refine a5.trans (a4.trans_eq ?_)
    ring
  -- it is small of first order in `t`, so the quadratic term is of second order
  have h4 : ∀ k, |t k| * |⟪ψ, L (F k)⟫| ≤ 1 / 2 * (‖ψ‖ * (‖L‖ * (‖b‖ * ‖S (J k)‖ * ‖S (J k)‖))) :=
    fun k => by
      have a1 := hψ (twistedJetMul he ht hLb hL.isTwistedField (J k))
      rw [hL.deformationOperator_twistedJetMul ht hLb (hA := hB) (hm := hm) hLm, hDJ k, map_neg,
        map_add, map_smul, map_smul, inner_neg_right, neg_eq_zero, inner_add_right,
        real_inner_smul_right, real_inner_smul_right] at a1
      have a2 : t k * ⟪ψ, L (F k)⟫ = -(1 / 2 * ⟪ψ, L (b (S (J k)) (S (J k)))⟫) := by
        rw [← h2]
        exact eq_neg_of_add_eq_zero_right a1
      rw [← abs_mul, a2, abs_neg, abs_mul, abs_of_pos one_half_pos]
      refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
          (b.le_opNorm₂ _ _) (norm_nonneg L))) (norm_nonneg ψ))) one_half_pos.le
  have h5 : ∀ᶠ k in l, |⟪ψ, L (F k)⟫| ≤
      2 * (‖ψ‖ * (‖L‖ * ‖b‖)) * (K * ‖S'‖ * ‖F k‖) ^ 2 * |t k| := by
    have a1 : Tendsto (fun k => K * ‖S'‖ * (‖b‖ * (2 + ‖S‖)) * ‖J k‖) l (𝓝 0) := by
      simpa using hJ.norm.const_mul (K * ‖S'‖ * (‖b‖ * (2 + ‖S‖)))
    filter_upwards [a1.eventually (gt_mem_nhds one_half_pos)] with k hk
    have a2 : ‖S (J k)‖ ≤ 2 * (K * ‖S'‖ * ‖F k‖) * |t k| := by
      have a3 := h3 k
      have a4 := mul_le_mul_of_nonneg_right hk.le (norm_nonneg (S (J k)))
      linarith
    have a3 : 0 < |t k| := abs_pos.2 (ht0 k)
    refine le_of_mul_le_mul_left ((h4 k).trans ?_) a3
    have a4 := mul_self_le_mul_self (norm_nonneg _) a2
    have a5 : 0 ≤ ‖ψ‖ * (‖L‖ * ‖b‖) := by positivity
    have a6 := mul_le_mul_of_nonneg_left a4 a5
    linarith
  have h6 : Tendsto (fun k => ⟪ψ, L (F k)⟫) l (𝓝 0) := by
    refine squeeze_zero_norm' h5 ?_
    have a1 := ((((hF.norm.const_mul (K * ‖S'‖)).pow 2).const_mul
      (2 * (‖ψ‖ * (‖L‖ * ‖b‖)))).mul htl.abs)
    simpa using a1
  exact tendsto_nhds_unique ((tendsto_const_nhds (x := ψ)).inner
    ((L.continuous.tendsto F₀).comp hF)) h6

end IsParallelUnit

end Obstruction

end FurtherProofs.PropertyP
