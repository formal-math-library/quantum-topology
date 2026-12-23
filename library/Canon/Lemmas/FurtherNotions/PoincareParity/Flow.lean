/-
The spectral flow of Hessians that a constant term makes linear over the quaternions.
-/
import Canon.Lemmas.Gauge.TwistedSignature.MetricChange.Flow
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexEnd
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.PathFlow
import Canon.Lemmas.SpectralFlow.Quaternionic

/-!
# Hessians with a quaternionic structure

A constant term may be added to the extended Hessians along a path of connections without a change
of the spectral flow, as long as the operators at the two ends stay injective.  If the sums commute
with two anticommuting complex structures on pairs, then four divides the flow.

## Main definitions

* `FurtherNotions.PoincareParity.constEnd e L`: a constant matrix as an operator on the fields.
* `FurtherNotions.PoincareParity.pairJ`: the second complex structure on pairs.

## Main results

* `FurtherNotions.PoincareParity.solvableOperator_hessianEnd_add`: the sums are solvable operators.
* `FurtherNotions.PoincareParity.four_dvd_of_isSpectralFlow`: four divides the flow.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed FarTopology.InstantonClosed
open FarTopology.InstantonClosed.Cylinder (coe_valueI pairIEnd pairIEnd_pairIEnd toPair_pairIEnd
  valueI)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherNotions.PoincareParity

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {L : imaginaryValues →L[ℝ] imaginaryValues}

variable (e) in
/-- A constant matrix as an operator on the fields. -/
def constEnd (L : imaginaryValues →L[ℝ] imaginaryValues) : End ℝ (PairFields e) where
  toFun u := FrameFields.mk e.isFrame (fun x => L (u x)) (L.contMDiff.comp u.contMDiff)
  map_add' u v := FrameFields.ext' (funext fun x => by simp)
  map_smul' c u := FrameFields.ext' (funext fun x => by simp)

omit [MeasurableSpace M] [BorelSpace M] in
/-- The value of a constant matrix. -/
@[simp]
theorem constEnd_apply (u : PairFields e) (x : M) : constEnd e L u x = L (u x) := rfl

variable [CompactSpace M]

/-- A symmetric matrix gives a symmetric operator. -/
theorem isSymmetric_constEnd (hL : ∀ p q, ⟪L p, q⟫ = ⟪p, L q⟫) : (constEnd e L).IsSymmetric :=
  fun u v => by
    rw [FrameFields.inner_def, FrameFields.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => hL _ _)

/-- A constant matrix is bounded in square mean. -/
theorem norm_constEnd_le (u : PairFields e) : ‖constEnd e L u‖ ≤ ‖L‖ * ‖u‖ := by
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  exact meanNorm_le_mul e.isFrame u.contMDiff.continuous (norm_nonneg L) fun x => L.le_opNorm _

variable [T2Space M] (P : PerturbationFamily e) (π : P.Element) {A : Form M}

/-- **The Hessian plus a symmetric constant matrix is solvable.** -/
theorem solvableOperator_hessianEnd_add (hA : IsConnection A) (hL : ∀ p q, ⟪L p, q⟫ = ⟪p, L q⟫) :
    SpectralFlow.SolvableOperator (hessianEnd P π hA + constEnd e L) := by
  obtain ⟨Y, hY, hD⟩ := exists_extendedHessianEnd_eq_systemApply (e := e) hA
  obtain ⟨C, -, hC⟩ := exists_norm_gradientDerivEnd_le P π
  rw [hessianEnd, add_assoc]
  refine solvableOperator_add_of_jetBounded inner_imaginarySymbol imaginarySymbol_clifford hY hD
    (isSymmetric_extendedHessianEnd hA)
    ((isSymmetric_gradientDerivEnd P π hA).add (isSymmetric_constEnd hL))
    ⟨C + ‖L‖, fun u => ?_⟩ (k := 2) fun n hn => ?_
  · rw [LinearMap.add_apply, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC hA u) (norm_constEnd_le u))
  · obtain ⟨D, hD'⟩ := exists_jetNorm_gradientDerivEnd_le P π hA hn
    refine ⟨D + ‖L‖, fun u => ?_⟩
    rw [LinearMap.add_apply, FrameFields.coe_add, add_mul]
    exact (jetNorm_add_le e.isFrame n (FrameFields.contMDiff _) (FrameFields.contMDiff _)).trans
      (add_le_add (hD' u) (jetNorm_clm_le e.isFrame L n u.contMDiff))

/-- A continuous family of connections and matrices gives operators continuous for relative
bounds. -/
theorem eventually_norm_hessianEnd_add_sub_le {X : Type*} [TopologicalSpace X] {B : X → Form M}
    (hB : ∀ t, IsConnection (B t)) (hc : ∀ a, Continuous fun p : X × M => B p.1 a p.2)
    {K : X → imaginaryValues →L[ℝ] imaginaryValues} (hK : Continuous K) (t : X)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝 t, ∀ v,
      ‖(hessianEnd P π (hB s) + constEnd e (K s)) v -
          (hessianEnd P π (hB t) + constEnd e (K t)) v‖ ≤
        ε * (‖v‖ + ‖(hessianEnd P π (hB t) + constEnd e (K t)) v‖) := by
  obtain ⟨C, hC0, hC⟩ := FarTopology.InstantonClosed.exists_norm_hessianEnd_sub_le P π
  have hρ : 0 < ε / 2 / (C + 1) := by positivity
  filter_upwards [eventually_forall_norm_sub_le hc t hρ,
    (hK.tendsto t).eventually (Metric.closedBall_mem_nhds (K t) (half_pos hε))] with s hs hs' v
  have h1 : C * (ε / 2 / (C + 1)) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    nlinarith
  have h2 : constEnd e (K s) v - constEnd e (K t) v = constEnd e (K s - K t) v :=
    FrameFields.ext' (funext fun x => by simp)
  rw [LinearMap.add_apply, LinearMap.add_apply, add_sub_add_comm, h2]
  refine (norm_add_le _ _).trans ((add_le_add (hC (hB t) (hB s) _ hρ hs v)
    (norm_constEnd_le v)).trans ?_)
  have h3 : ‖K s - K t‖ ≤ ε / 2 := (dist_eq_norm (K s) (K t)).symm.trans_le hs'
  nlinarith [norm_nonneg v, norm_nonneg ((hessianEnd P π (hB t) v + constEnd e (K t) v)),
    mul_le_mul_of_nonneg_right h1 (norm_nonneg v), mul_le_mul_of_nonneg_right h3 (norm_nonneg v)]

variable {A' : Form M} {B : ℝ → Form M} {n : ℤ}

/-- **A constant term that keeps the operators at the ends injective keeps the flow.** -/
theorem isSpectralFlow_hessianEnd_add (hB : IsPath A A' B)
    {K : ℝ → imaginaryValues →L[ℝ] imaginaryValues} (hK : Continuous K)
    (hKs : ∀ u p q, ⟪K u p, q⟫ = ⟪p, K u q⟫)
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, t = 0 ∨ t = 1 → ∀ v : PairFields e,
      (hessianEnd P π (hB.2.2.1 t) + constEnd e (K u)) v = 0 → v = 0)
    (h : SpectralFlow.IsSpectralFlow
      (fun t => (hessianEnd P π (hB.2.2.1 t) + constEnd e (K 0)).toPMap ⊤) 0 1 n) :
    SpectralFlow.IsSpectralFlow
      (fun t => (hessianEnd P π (hB.2.2.1 t) + constEnd e (K 1)).toPMap ⊤) 0 1 n := by
  have hc : ∀ a, Continuous fun p : (ℝ × ℝ) × M => B p.1.2 a p.2 := fun a =>
    (continuous_of_isPath hB a).comp (continuous_fst.snd.prodMk continuous_snd)
  have h0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, t = 0 ∨ t = 1 → SpectralFlow.eigenCount
      ((hessianEnd P π (hB.2.2.1 t) + constEnd e (K u)).toPMap ⊤) {0} = 0 := fun u hu t ht => by
    have hbot : SpectralFlow.eigenspace
        ((hessianEnd P π (hB.2.2.1 t) + constEnd e (K u)).toPMap ⊤) 0 = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun v hv => hends u hu t ht v <| by
        rw [SpectralFlow.mem_eigenspace_toPMap_iff.1 hv, zero_smul]
    rw [SpectralFlow.eigenCount, SpectralFlow.spectralSubspace, iSup_singleton, hbot, finrank_bot]
  exact SpectralFlow.isSpectralFlow_of_homotopy (γ := 0) (ν := 1) zero_le_one LinearMap.id
    Function.injective_id
    (D := fun u t => (hessianEnd P π (hB.2.2.1 t) + constEnd e (K u)).toPMap ⊤)
    (T := fun u t => hessianEnd P π (hB.2.2.1 t) + constEnd e (K u))
    (fun u _ t _ μ => (Submodule.map_id _).symm)
    (fun u _ t _ => (solvableOperator_hessianEnd_add P π (hB.2.2.1 t) (hKs u)).toRegularOperator)
    (fun u _ t _ ε hε => (eventually_norm_hessianEnd_add_sub_le P π
      (B := fun q : ℝ × ℝ => B q.2) (fun q => hB.2.2.1 q.2) hc (hK.comp continuous_fst)
        (u, t) hε).filter_mono nhdsWithin_le_nhds)
    (fun u hu => have h := h0 0 (left_mem_Icc.2 zero_le_one)
      ⟨(h0 u hu 0 (.inl rfl)).trans (h 0 (.inl rfl)).symm,
        (h0 u hu 1 (.inr rfl)).trans (h 1 (.inr rfl)).symm⟩)
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h

/-- The reflection `(γ, b) ↦ (-γ, b)` of pairs. -/
def reflect (v : Pair M) : Pair M := (-v.1, v.2)

/-- The complex structure `(γ, b) ↦ (-b 1, (-b 2, γ, b 0))` on pairs, right multiplication by the
second field of the frame. -/
def pairJ (v : Pair M) : Pair M := (-v.2 1, ![-v.2 2, v.1, v.2 0])

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- It keeps smooth pairs smooth. -/
theorem isSmoothPair_pairJ {v : Pair M} (hv : IsSmoothPair v) : IsSmoothPair (pairJ v) := by
  refine ⟨(hv.2.2 1).1.neg, fun x => by simp [pairJ, (hv.2.2 1).2 x], fun a => ?_⟩
  fin_cases a
  · exact ⟨(hv.2.2 2).1.neg, fun x => by simp [pairJ, (hv.2.2 2).2 x]⟩
  · exact ⟨hv.1, hv.2.1⟩
  · exact hv.2.2 0

/-- Four imaginary quaternions in another order and with signs. -/
def signedValue (s : Fin 4 → ℝ) (σ : Fin 4 → Fin 4) : imaginaryValues →L[ℝ] imaginaryValues :=
  ((LinearMap.toContinuousLinearMap
    { toFun := fun p : PairValue => WithLp.toLp 2 (fun k => s k • p (σ k) : Fin 4 → ℍ[ℝ])
      map_add' := fun p q => by
        ext k : 1
        simp
      map_smul' := fun c p => by
        ext k : 1
        simp [smul_comm c] }).comp imaginaryValues.subtypeL).codRestrict imaginaryValues
    fun p k => by simp [p.2 (σ k)]

/-- Their values. -/
theorem signedValue_apply (s : Fin 4 → ℝ) (σ : Fin 4 → Fin 4) (p : imaginaryValues) (k : Fin 4) :
    (signedValue s σ p : PairValue) k = s k • p.1 (σ k) := rfl

/-- The reflection of four imaginary quaternions. -/
def valueSign : imaginaryValues →L[ℝ] imaginaryValues := signedValue ![-1, 1, 1, 1] id

/-- The reflection is symmetric. -/
theorem inner_valueSign (p q : imaginaryValues) : ⟪valueSign p, q⟫ = ⟪p, valueSign q⟫ := by
  simp only [Submodule.coe_inner, PiLp.inner_apply, valueSign, signedValue_apply, id,
    real_inner_smul_left, real_inner_smul_right]

/-- The second complex structure on four imaginary quaternions. -/
def valueJ : imaginaryValues →L[ℝ] imaginaryValues := signedValue ![-1, -1, 1, 1] ![2, 3, 0, 1]

/-- Its square is minus one. -/
theorem valueJ_valueJ (p : imaginaryValues) : valueJ (valueJ p) = -p :=
  Subtype.ext (by ext k : 1; fin_cases k <;> simp [valueJ, signedValue_apply])

/-- It anticommutes with the first one. -/
theorem valueJ_valueI (p : imaginaryValues) : valueJ (valueI p) = -valueI (valueJ p) :=
  Subtype.ext (by ext k : 1; fin_cases k <;> simp [valueJ, signedValue_apply, coe_valueI])

/-- A line in a normed space is continuous. -/
theorem continuous_smul_sub {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : V) :
    Continuous fun u : ℝ => u • a - b := by
  fun_prop

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The reflection on the fields is that of pairs. -/
theorem toPair_constEnd_valueSign (u : PairFields e) :
    toPair (constEnd e valueSign u) = reflect (toPair u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact neg_one_smul ℝ _
  · fin_cases a <;> exact one_smul ℝ _

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The second complex structure on the fields is that of pairs. -/
theorem toPair_constEnd_valueJ (u : PairFields e) :
    toPair (constEnd e valueJ u) = pairJ (toPair u) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · exact neg_one_smul ℝ _
  · fin_cases a
    · exact neg_one_smul ℝ _
    all_goals exact one_smul ℝ _

/-- **The flow is divisible by four.**  Along a path of connections let the Hessians plus the
reflection of pairs commute with the two complex structures.  If at both ends `δ` is no eigenvalue
of the Hessian plus `u` times the reflection for `u` from `0` to `1`, then four divides the spectral
flow of the Hessians shifted by `δ`. -/
theorem four_dvd_of_isSpectralFlow (hB : IsPath A A' B) {δ : ℝ}
    (hI : ∀ t v, IsSmoothPair v → hessian P π (B t) (pairI v) + reflect (pairI v) =
      pairI (hessian P π (B t) v + reflect v))
    (hJ : ∀ t v, IsSmoothPair v → hessian P π (B t) (pairJ v) + reflect (pairJ v) =
      pairJ (hessian P π (B t) v + reflect v))
    (hends : ∀ u ∈ Icc (0 : ℝ) 1, ∀ C, C = A ∨ C = A' → ∀ v, IsSmoothPair v →
      hessian P π C v + u • reflect v = δ • v → v = 0)
    (h : SpectralFlow.IsSpectralFlow (fun t => shiftedHessian P π δ (B t)) 0 1 n) : 4 ∣ n := by
  set K : ℝ → imaginaryValues →L[ℝ] imaginaryValues := fun u =>
    u • valueSign - δ • ContinuousLinearMap.id ℝ imaginaryValues
  have hK : Continuous K :=
    continuous_smul_sub valueSign (δ • ContinuousLinearMap.id ℝ imaginaryValues)
  have hKs : ∀ u p q, ⟪K u p, q⟫ = ⟪p, K u q⟫ := fun u p q => by
    have h1 : ⟪(valueSign p : PairValue), q⟫ = ⟪(p : PairValue), valueSign q⟫ := inner_valueSign p q
    simp [K, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h1]
  have hT : ∀ u {C : Form M} (hC : IsConnection C) (v : PairFields e),
      toPair ((hessianEnd P π hC + constEnd e (K u)) v) =
        hessian P π C (toPair v) + u • reflect (toPair v) - δ • toPair v := fun u C hC v => by
    have h1 : constEnd e (K u) v = u • constEnd e valueSign v - δ • v :=
      FrameFields.ext' (funext fun x => by simp [K])
    rw [LinearMap.add_apply, h1, map_add, map_sub, map_smul, map_smul, toPair_hessianEnd,
      toPair_constEnd_valueSign, add_sub_assoc]
  have h0 : ∀ t, hessianEnd P π (hB.2.2.1 t) + constEnd e (K 0) = shiftedEnd P π δ (hB.2.2.1 t) :=
    fun t => LinearMap.ext fun v => toPair_injective <| by
      rw [hT, toPair_shiftedEnd, zero_smul, add_zero]
  obtain ⟨m, hm⟩ := SpectralFlow.exists_isSpectralFlow_of_regularOperator zero_le_one LinearMap.id
    Function.injective_id (D := fun t => (hessianEnd P π (hB.2.2.1 t) + constEnd e (K 0)).toPMap ⊤)
    (T := fun t => hessianEnd P π (hB.2.2.1 t) + constEnd e (K 0))
    (fun t _ μ => (Submodule.map_id _).symm)
    (fun t _ => (solvableOperator_hessianEnd_add P π (hB.2.2.1 t) (hKs 0)).toRegularOperator)
    fun t _ ε hε => (eventually_norm_hessianEnd_add_sub_le P π hB.2.2.1 (continuous_of_isPath hB)
      (K := fun _ => K 0) continuous_const t hε).filter_mono nhdsWithin_le_nhds
  obtain rfl := h.unique (hm.of_eigenspace_eq_map_injective toPair toPair_injective
    fun t μ => by rw [h0]; exact eigenspace_shiftedHessian P π δ (hB.2.2.1 t) μ)
  have h1 := isSpectralFlow_hessianEnd_add P π hB (K := K) hK hKs
    (fun u hu t ht v hv => toPair_injective <| by
      rw [map_zero]
      refine hends u hu (B t) (ht.imp (fun h => by rw [h, hB.1]) fun h => by rw [h, hB.2.1]) _
        (isSmoothPair_toPair v) (sub_eq_zero.1 ?_)
      rw [← hT u (hB.2.2.1 t), hv, map_zero]) hm
  have key : ∀ (L : End ℝ (PairFields e)) (l : Pair M → Pair M),
      (∀ v, toPair (L v) = l (toPair v)) →
      (∀ t v, IsSmoothPair v → hessian P π (B t) (l v) + reflect (l v) =
        l (hessian P π (B t) v + reflect v)) → ∀ t μ, (SpectralFlow.eigenspace
          ((hessianEnd P π (hB.2.2.1 t) + constEnd e (K 1)).toPMap ⊤) μ).map L ≤
            SpectralFlow.eigenspace ((hessianEnd P π (hB.2.2.1 t) + constEnd e (K 1)).toPMap ⊤) μ :=
    fun L l hL hl t μ => by
      rintro _ ⟨v, hv, rfl⟩
      refine SpectralFlow.mem_eigenspace_toPMap_iff.2 (toPair_injective ?_)
      have hv' := congrArg toPair (SpectralFlow.mem_eigenspace_toPMap_iff.1 hv)
      rw [hT, one_smul, map_smul, sub_eq_iff_eq_add, ← add_smul] at hv'
      have h2 : l ((μ + δ) • toPair v) = (μ + δ) • toPair (L v) := by
        rw [← map_smul, ← hL, map_smul, map_smul]
      rw [hT, one_smul, map_smul, hL, hl t _ (isSmoothPair_toPair v), hv', h2, hL, add_smul,
        add_sub_cancel_right]
  exact h1.four_dvd_of_map_le (pairIEnd e) (constEnd e valueJ) (LinearMap.ext pairIEnd_pairIEnd)
    (LinearMap.ext fun v => FrameFields.ext' (funext fun x => valueJ_valueJ (v x)))
    (LinearMap.ext fun v => FrameFields.ext' (funext fun x => valueJ_valueI (v x)))
    (key _ _ toPair_pairIEnd hI) (key _ _ toPair_constEnd_valueJ hJ)

end FurtherNotions.PoincareParity
