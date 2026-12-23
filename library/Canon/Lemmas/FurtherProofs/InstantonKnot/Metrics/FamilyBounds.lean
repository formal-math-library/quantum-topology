/-
Common bounds for the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilyBundle
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FieldGradient

/-!
# Common bounds for the metrics of a family

Let fields of linear maps between one bundle and the bundles for the metrics of a smooth family
depend smoothly on the parameter and the point together.  On a compact set they bound the covariant
derivatives of sections with one constant for all parameters near a given one.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.exists_norm_gradient_le`: fields of linear
  maps to the bundles of the family.
* `FurtherProofs.InstantonKnot.MetricBundle.IsFamily.exists_norm_gradient_le'`: fields of linear
  maps from these bundles.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {B : ∀ s, MetricBundle (T.stretch (G s)) W} {K : Set M} {s₀ : P}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- A common bound for the data of a field of linear maps in a gauge. -/
private theorem exists_bound {X : Type*} [TopologicalSpace X] {x₀ : X}
    {S : X → Matrix (Fin n) (Fin n) ℝ} {Z : X → V →L[ℝ] W} {D : Fin n → X → V →L[ℝ] W}
    {φ : Fin n → X → V →L[ℝ] V} {ψ : Fin n → X → W →L[ℝ] W}
    (hS : ∀ i l, ContinuousAt (fun x => S x i l) x₀) (hZ : ContinuousAt Z x₀)
    (hD : ∀ i, ContinuousAt (D i) x₀) (hφ : ∀ i, ContinuousAt (φ i) x₀)
    (hψ : ∀ i, ContinuousAt (ψ i) x₀) : ∃ C : ℝ≥0, ∀ᶠ x in 𝓝 x₀, (∀ i l, |S x i l| ≤ C) ∧
      ‖Z x‖ ≤ C ∧ (∀ i, ‖D i x‖ ≤ C) ∧ (∀ i, ‖φ i x‖ ≤ C) ∧ ∀ i, ‖ψ i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_eventually_norm_le
    ((continuousAt_pi.2 fun i => continuousAt_pi.2 (hS i)).prodMk (hZ.prodMk
      ((continuousAt_pi.2 hD).prodMk ((continuousAt_pi.2 hφ).prodMk (continuousAt_pi.2 hψ)))))
  refine ⟨C, hC.mono fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := by simpa only [norm_prod_le_iff] using hx
  exact ⟨fun i l => (norm_le_pi_norm (fun l => S x i l) l).trans
      ((norm_le_pi_norm (fun i l => S x i l) i).trans h1), h2,
    fun i => (norm_le_pi_norm _ i).trans h3, fun i => (norm_le_pi_norm _ i).trans h4,
    fun i => (norm_le_pi_norm _ i).trans h5⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
/-- Isometries do not change the norm of a linear map. -/
private theorem norm_le_of_comp {L : V →L[ℝ] W} {a : V ≃ₗᵢ[ℝ] V} {b : W ≃ₗᵢ[ℝ] W} {C : ℝ≥0}
    (h : ‖b.toContinuousLinearEquiv.toContinuousLinearMap ∘L L ∘L
      a.symm.toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ C) : ‖L‖ ≤ C :=
  L.opNorm_le_bound C.coe_nonneg fun p => by
    simpa using ContinuousLinearMap.le_of_opNorm_le _ h (a p)

variable [FiniteDimensional ℝ E]

/-- **Fields of linear maps to the bundles of a smooth family** bound the covariant derivatives with
one constant. -/
theorem IsFamily.exists_norm_gradient_le (hB : IsFamily B) (hG : MetricFrame.IsSmoothFamily G)
    (F : MetricBundle T V) {Y : P → M → V →L[ℝ] W}
    (hY : ∀ (k : T.Index) (p : V), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞ (fun z : P × M =>
      (B z.1).turn k z.2 (Y z.1 z.2 ((F.turn k z.2).symm p))) (univ ×ˢ T.source k))
    (hK : IsCompact K) (s₀ : P) : ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ‖Y s x‖ ≤ C ∧
      ∀ u, F.IsDiffAt u x →
        ‖(B s).gradient (fun y => Y s y (u y)) x‖ ≤ C * (‖F.gradient u x‖ + ‖u x‖) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine hK.exists_eventually_forall (p := fun C s x => ‖Y s x‖ ≤ C ∧ ∀ u, F.IsDiffAt u x →
    ‖(B s).gradient (fun y => Y s y (u y)) x‖ ≤ C * (‖F.gradient u x‖ + ‖u x‖))
      (fun h _ _ h' => ⟨h'.1.trans h, fun u hu => (h'.2 u hu).trans (by gcongr)⟩) fun x₀ _ => ?_
  set k : T.Index := T.index x₀
  have hO := (isOpen_univ (X := P)).prod (T.isOpen_source k)
  have hk : (univ ×ˢ T.source k : Set (P × M)) ∈ 𝓝 (s₀, x₀) :=
    hO.mem_nhds ⟨mem_univ _, T.mem_source_index x₀⟩
  let Z (s : P) (y : M) : V →L[ℝ] W :=
    ((B s).turn k y).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y s y ∘L
      (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hZ {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) :
      ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞ (fun z : P × M => Z z.1 z.2) z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => (hY k p).contMDiffAt (hO.mem_nhds hz)
  have hZ' {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) :
      MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] W) (Z z.1) z.2 :=
    ((hZ hz).comp z.2 (f := fun y => (z.1, y)) (contMDiffAt_const.prodMk
      contMDiffAt_id)).mdifferentiableAt (by simp)
  have hD (i : Fin n) : ContinuousAt (fun z : P × M =>
      (frameDeriv ((T.stretch (G z.1)).gauge k) i (Z z.1) z.2 : V →L[ℝ] W)) (s₀, x₀) :=
    continuousAt_clm_apply.2 fun p => by
      refine ((hG.contMDiffOn_frameDeriv (hY k p) i).contMDiffAt hk).continuousAt.congr ?_
      filter_upwards [hk] with z hz
      exact frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ W p) (hZ' hz)
  obtain ⟨C, hC⟩ := exists_bound (S := fun z : P × M => (G z.1).turned k z.2)
    (fun i l => ((hG k i l).contMDiffAt hk).continuousAt)
    (hZ (mem_of_mem_nhds hk)).continuousAt hD
    (fun i => ((F.continuousOn_gaugeForm k i).continuousAt
      ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀))).comp (f := Prod.snd) continuousAt_snd)
    (fun i => (hB.contMDiffAt_gaugeForm (z := (s₀, x₀)) (T.mem_source_index x₀) i).continuousAt)
  refine ⟨C + ⟨√n * (n * C ^ 2 + C + C ^ 2 + n * C ^ 3), by positivity⟩, ?_⟩
  filter_upwards [hC, hk] with z ⟨h1, h2, h3, h4, h5⟩ hz
  refine ⟨(norm_le_of_comp h2).trans (NNReal.coe_le_coe.2 le_self_add), fun u hu => le_trans ?_
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 le_add_self) (by positivity))⟩
  refine norm_gradient_field_le (T' := T.stretch (G z.1)) (F := F) (F' := B z.1) (k := k) (k' := k)
    (Z := Z z.1) (S := (G z.1).turned k z.2) hz.2 hz.2 (fun i => (G z.1).gauge_stretch k i z.2)
      (hZ' hz) (.of_forall fun y p => ?_) h1 h2 h3 h4 h5 hu
  simp [Z]

/-- **Fields of linear maps from the bundles of a smooth family** bound the covariant derivatives
with one constant. -/
theorem IsFamily.exists_norm_gradient_le' (hB : IsFamily B) (hG : MetricFrame.IsSmoothFamily G)
    (F : MetricBundle T V) {Y : P → M → W →L[ℝ] V}
    (hY : ∀ (k : T.Index) (p : W), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M =>
      F.turn k z.2 (Y z.1 z.2 (((B z.1).turn k z.2).symm p))) (univ ×ˢ T.source k))
    (hK : IsCompact K) (s₀ : P) : ∃ C : ℝ≥0, ∀ᶠ s in 𝓝 s₀, ∀ x ∈ K, ‖Y s x‖ ≤ C ∧
      ∀ u, (B s).IsDiffAt u x →
        ‖F.gradient (fun y => Y s y (u y)) x‖ ≤ C * (‖(B s).gradient u x‖ + ‖u x‖) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine hK.exists_eventually_forall (p := fun C s x => ‖Y s x‖ ≤ C ∧ ∀ u, (B s).IsDiffAt u x →
    ‖F.gradient (fun y => Y s y (u y)) x‖ ≤ C * (‖(B s).gradient u x‖ + ‖u x‖))
      (fun h _ _ h' => ⟨h'.1.trans h, fun u hu => (h'.2 u hu).trans (by gcongr)⟩) fun x₀ _ => ?_
  set k : T.Index := T.index x₀
  have hO := (isOpen_univ (X := P)).prod (T.isOpen_source k)
  have hk : (univ ×ˢ T.source k : Set (P × M)) ∈ 𝓝 (s₀, x₀) :=
    hO.mem_nhds ⟨mem_univ _, T.mem_source_index x₀⟩
  let Z (s : P) (y : M) : W →L[ℝ] V :=
    (F.turn k y).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y s y ∘L
      ((B s).turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hZ {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) :
      ContMDiffAt (𝓘(ℝ, P).prod I) 𝓘(ℝ, W →L[ℝ] V) ∞ (fun z : P × M => Z z.1 z.2) z :=
    contMDiffAt_clm_of_apply (I := 𝓘(ℝ, P).prod I) fun p => (hY k p).contMDiffAt (hO.mem_nhds hz)
  have hZ' {z : P × M} (hz : z ∈ (univ ×ˢ T.source k : Set (P × M))) :
      MDifferentiableAt I 𝓘(ℝ, W →L[ℝ] V) (Z z.1) z.2 :=
    ((hZ hz).comp z.2 (f := fun y => (z.1, y)) (contMDiffAt_const.prodMk
      contMDiffAt_id)).mdifferentiableAt (by simp)
  have hD (i : Fin n) : ContinuousAt (fun z : P × M =>
      (frameDeriv (T.gauge k) i (Z z.1) z.2 : W →L[ℝ] V)) (s₀, x₀) :=
    continuousAt_clm_apply.2 fun p => by
      refine ((contMDiffOn_mvfderiv_snd hO (hY k p) (T.isOpen_source k)
        ((T.isLocalFrameOn_gauge k).contMDiffOn i) fun z hz => hz.2).contMDiffAt
          hk).continuousAt.congr ?_
      filter_upwards [hk] with z hz
      exact frameDeriv_clm_apply _ _ (ContinuousLinearMap.apply ℝ V p) (hZ' hz)
  obtain ⟨C, hC⟩ := exists_bound (S := fun z : P × M => ((G z.1).turned k z.2)⁻¹)
    (fun i l => ((hG.contMDiffOn_inv_turned k i l).contMDiffAt hk).continuousAt)
    (hZ (mem_of_mem_nhds hk)).continuousAt hD
    (fun i => (hB.contMDiffAt_gaugeForm (z := (s₀, x₀)) (T.mem_source_index x₀) i).continuousAt)
    (fun i => ((F.continuousOn_gaugeForm k i).continuousAt
      ((T.isOpen_source k).mem_nhds (T.mem_source_index x₀))).comp (f := Prod.snd) continuousAt_snd)
  refine ⟨C + ⟨√n * (n * C ^ 2 + C + C ^ 2 + n * C ^ 3), by positivity⟩, ?_⟩
  filter_upwards [hC, hk] with z ⟨h1, h2, h3, h4, h5⟩ hz
  refine ⟨(norm_le_of_comp h2).trans (NNReal.coe_le_coe.2 le_self_add), fun u hu => le_trans ?_
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 le_add_self) (by positivity))⟩
  refine norm_gradient_field_le (T := T.stretch (G z.1)) (F := B z.1) (F' := F) (k := k) (k' := k)
    (Z := Z z.1) (S := ((G z.1).turned k z.2)⁻¹) hz.2 hz.2
      (fun i => (G z.1).gauge_eq_sum_inv k i z.2) (hZ' hz) (.of_forall fun y p => ?_) h1 h2 h3 h4 h5
        hu
  simp [Z]

end FurtherProofs.InstantonKnot.MetricBundle
