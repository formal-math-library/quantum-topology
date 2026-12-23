/-
Components of sections over orbifolds in charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.FormOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DecayingOrders
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Components of sections in charts

A section over an orbifold may be given by its components in a chart which covers an open part of
the orbifold, also near singular points.  If the components and the section in a gauge are smooth
linear images of each other, then the derivatives of the components and the covariant derivatives of
the section bound each other near each point.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsReadAt`: components of sections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isReadAt_of_injective`: sections given by components which
  satisfy linear equations.
* `FurtherProofs.Orbifold.MetricBundle.IsReadAt.comp`,
  `FurtherProofs.Orbifold.MetricBundle.IsReadAt.map`: other charts and other bundles.
* `FurtherProofs.Orbifold.MetricBundle.IsReadAt.exists_enorm_iteratedFDeriv_le`,
  `FurtherProofs.Orbifold.MetricBundle.IsReadAt.exists_orderSize_le`: the two bounds.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

section Composite

open scoped Nat

variable {Z Z' W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z']
  [NormedSpace ℝ Z'] [NormedAddCommGroup W] [NormedSpace ℝ W] {U K : Set Z} {O : Set Z'}
  {ψ : Z → Z'} {m : ℕ}

/-- Derivatives of composites with a smooth map, on compact sets. -/
private theorem exists_enorm_iteratedFDeriv_comp_le (hU : IsOpen U) (hO : IsOpen O)
    (hψ : ContDiffOn ℝ m ψ U) (hm : MapsTo ψ U O) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ C : ℝ≥0, ∀ g : Z' → W, ContDiffOn ℝ m g O → ∀ z ∈ K, ∀ B : ℝ≥0∞,
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i g (ψ z)‖ₑ ≤ B) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (g ∘ ψ) z‖ₑ ≤ C * B := by
  have key (i : ℕ) : ∃ b, i ≤ m → ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i ψ U z‖ ≤ b := by
    by_cases hi : i ≤ m
    · exact (hK.exists_bound_of_continuousOn ((hψ.continuousOn_iteratedFDerivWithin
        (mod_cast hi) hU.uniqueDiffOn).mono hKU)).imp fun b hb _ => hb
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using key
  set D : ℝ := 1 + ∑ i ∈ Finset.range (m + 1), |b i|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hbD (i : ℕ) (hi : 1 ≤ i) (him : i ≤ m) : b i ≤ D ^ i := by
    refine le_trans ?_ (le_self_pow₀ hD (Nat.one_le_iff_ne_zero.1 hi))
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |b i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le him))).trans
        (le_add_of_nonneg_left zero_le_one))
  refine ⟨(m ! * D ^ m).toNNReal, fun g hg z hz B hB i hi => ?_⟩
  have hC : 1 ≤ (m ! : ℝ) * D ^ m :=
    one_le_mul_of_one_le_of_one_le (mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero m))
      (one_le_pow₀ hD)
  obtain rfl | hB' := eq_or_ne B ⊤
  · rw [ENNReal.mul_top (by simpa using one_pos.trans_le hC)]
    exact le_top
  have h1 := norm_iteratedFDerivWithin_comp_le (n := i) hg hψ (mod_cast hi)
    hO.uniqueDiffOn hU.uniqueDiffOn hm (hKU hz) (C := B.toReal) (D := D) (fun j hj => ?_)
      fun j hj hji => (hb j (hji.trans hi) z hz).trans (hbD j hj (hji.trans hi))
  · rw [iteratedFDerivWithin_of_isOpen _ hU (hKU hz)] at h1
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hB', ← ENNReal.ofReal, ← ENNReal.ofReal_mul
      (zero_le_one.trans hC)]
    refine ENNReal.ofReal_le_ofReal (h1.trans ?_)
    rw [mul_right_comm]
    gcongr
  · rw [iteratedFDerivWithin_of_isOpen _ hO (hm (hKU hz))]
    simpa using ENNReal.toReal_mono hB' (hB j (hj.trans hi))

/-- Derivatives of images under a field of linear maps, on compact sets. -/
private theorem exists_enorm_iteratedFDeriv_apply_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {L : Z → V →L[ℝ] W} (hU : IsOpen U) (hL : ContDiffOn ℝ m L U)
    (hK : IsCompact K) (hKU : K ⊆ U) : ∃ C : ℝ≥0, ∀ u : Z → V, ContDiffOn ℝ m u U → ∀ z ∈ K,
      ∀ B : ℝ≥0∞, (∀ i ≤ m, ‖iteratedFDeriv ℝ i u z‖ₑ ≤ B) →
        ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun y => L y (u y)) z‖ₑ ≤ C * B := by
  have key (i : ℕ) : ∃ b, i ≤ m → ∀ z ∈ K, ‖iteratedFDerivWithin ℝ i L U z‖ ≤ b := by
    by_cases hi : i ≤ m
    · exact (hK.exists_bound_of_continuousOn ((hL.continuousOn_iteratedFDerivWithin
        (mod_cast hi) hU.uniqueDiffOn).mono hKU)).imp fun b hb _ => hb
    · exact ⟨0, fun h => (hi h).elim⟩
  choose b hb using key
  refine ⟨∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (i + 1),
    ((i.choose j : ℝ) * b j).toNNReal, fun u hu z hz B hB i hi => ?_⟩
  have h1 := norm_iteratedFDerivWithin_clm_apply (n := i) hL hu hU.uniqueDiffOn (hKU hz)
    (mod_cast hi)
  simp only [iteratedFDerivWithin_of_isOpen _ hU (hKU hz)] at h1
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine (Finset.sum_le_sum (g := fun j => (((i.choose j : ℝ) * b j).toNNReal : ℝ≥0∞) * B)
    fun j hj => ?_).trans ?_
  · have hj' : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have h2 := hb j (hj'.trans hi) z hz
    rw [iteratedFDerivWithin_of_isOpen _ hU (hKU hz)] at h2
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h2 (by positivity)))
      (hB _ ((Nat.sub_le i j).trans hi))
  · rw [← Finset.sum_mul, ← ENNReal.ofNNReal_finsetSum]
    refine mul_le_mul' (ENNReal.coe_le_coe.2 ?_) le_rfl
    exact Finset.single_le_sum (f := fun i => ∑ j ∈ Finset.range (i + 1),
      ((i.choose j : ℝ) * b j).toNNReal) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

end Composite

namespace MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type*}

/-- Near the point `z` of the chart `c` the functions `a u` are the components of the sections
`s u`: along a local diffeomorphism to the manifold over the orbifold, the components and the
section in a gauge are smooth linear images of each other. -/
def IsReadAt (F : MetricBundle T V) (s : ι → X → V) (c : E → X) (a : ι → E → G) (z : E) : Prop :=
  ∃ (φ : E → Cover I X) (L : E → V →L[ℝ] G) (L' : E → G →L[ℝ] V),
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ φ z ∧ φ z = lift (c z) ∧ ContDiffAt ℝ ∞ L z ∧
      ContDiffAt ℝ ∞ L' z ∧ ∀ᶠ y in 𝓝 z, proj (φ y) = c y ∧ ∀ u,
        a u y = L y (F.cover.read (T.cover.index (lift (c z))) (s u ∘ proj) (φ y)) ∧
          F.cover.read (T.cover.index (lift (c z))) (s u ∘ proj) (φ y) = L' y (a u y)

variable {F : MetricBundle T V} {s : ι → X → V} {c : E → X} {a : ι → E → G} {z : E}
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']

/-- Invertible maps are open. -/
private theorem eventually_isInvertible {Z : Type*} [TopologicalSpace Z] {z : Z} [CompleteSpace G]
    {M : Z → G →L[ℝ] G'} (hM : ContinuousAt M z) (h : (M z).IsInvertible) :
    ∀ᶠ y in 𝓝 z, (M y).IsInvertible := by
  obtain ⟨e, he⟩ := h
  exact hM.eventually (he ▸ e.nhds)

/-- Components of sections on an open set. -/
theorem IsReadAt.exists_isOpen (h : F.IsReadAt s c a z) (m : ℕ) :
    ∃ (Φ : PartialDiffeomorph 𝓘(ℝ, E) I E (Cover I X) ∞) (k : T.cover.Index) (U : Set E)
      (L : E → V →L[ℝ] G) (L' : E → G →L[ℝ] V), IsOpen U ∧ z ∈ U ∧ U ⊆ Φ.source ∧
        MapsTo Φ U ((T.cover.source k) ∩ (extChartAt I (Φ z)).source) ∧ ContDiffOn ℝ m L U ∧
          ContDiffOn ℝ m L' U ∧ ∀ y ∈ U, proj (Φ y) = c y ∧ ∀ u,
            a u y = L y (F.cover.read k (s u ∘ proj) (Φ y)) ∧
              F.cover.read k (s u ∘ proj) (Φ y) = L' y (a u y) := by
  obtain ⟨φ, L, L', ⟨Φ, hz, hΦ⟩, hφz, hL, hL', h⟩ := h
  set k := T.cover.index (lift (c z) : Cover I X)
  have hm : (m : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := mod_cast le_top
  have hm' : (m : WithTop ℕ∞) ≠ (⊤ : ℕ∞) := mod_cast ENat.natCast_ne_top m
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.1 (((hL.of_le hm).eventually hm').and
    (((hL'.of_le hm).eventually hm').and h))
  have hO : IsOpen ((T.cover.source k) ∩ (extChartAt I (Φ z)).source) :=
    (T.cover.isOpen_source k).inter (isOpen_extChartAt_source _)
  have hzO : Φ z ∈ (T.cover.source k) ∩ (extChartAt I (Φ z)).source := by
    refine ⟨?_, mem_extChartAt_source _⟩
    rw [← hΦ hz, hφz]
    exact T.cover.mem_source_index _
  have hV := Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source hO
  refine ⟨Φ, k, Φ.source ∩ Φ ⁻¹' _ ∩ U, L, L', hV.inter hUo, ⟨⟨hz, hzO⟩, hzU⟩, fun y hy => hy.1.1,
    fun y hy => hy.1.2, fun y hy => (hU y hy.2).1.contDiffWithinAt,
    fun y hy => (hU y hy.2).2.1.contDiffWithinAt, fun y hy => ?_⟩
  rw [← hΦ hy.1.1]
  exact (hU y hy.2).2.2

/-- **Components in other charts.** -/
theorem IsReadAt.comp [FiniteDimensional ℝ G] {ψ : E → E} {c' : E → X} {a' : ι → E → G'}
    {M : E → G →L[ℝ] G'} (h : F.IsReadAt s c a (ψ z))
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ z) (hM : ContDiffAt ℝ ∞ M z)
    (hM' : (M z).IsInvertible)
    (hc : ∀ᶠ y in 𝓝 z, c (ψ y) = c' y ∧ ∀ u, a' u y = M y (a u (ψ y))) : F.IsReadAt s c' a' z := by
  have := FiniteDimensional.complete ℝ G
  obtain ⟨φ, L, L', hφ, hφz, hL, hL', h⟩ := h
  have hψ' : ContDiffAt ℝ ∞ ψ z := hψ.contMDiffAt.contDiffAt
  have hz := hc.self_of_nhds.1
  refine ⟨φ ∘ ψ, fun y => M y ∘L L (ψ y), fun y => L' (ψ y) ∘L (M y).inverse, hψ.comp I _ hφ,
    hz ▸ hφz, hM.clm_comp (hL.comp z hψ'), (hL'.comp z hψ').clm_comp
      (hM'.contDiffAt_map_inverse.comp z hM), ?_⟩
  filter_upwards [hc, hψ'.continuousAt.eventually h, eventually_isInvertible hM.continuousAt hM']
    with y hy h hMy
  refine ⟨h.1.trans hy.1, fun u => ?_⟩
  rw [← hz, hy.2 u]
  exact ⟨congrArg (M y) (h.2 u).1, (h.2 u).2.trans (congrArg (L' (ψ y))
    (hMy.inverse_apply_self _).symm)⟩

/-- **Sections given by their components.**  It is enough that the section in a gauge is a smooth
linear image of the components, if the components satisfy linear equations which make that map
injective. -/
theorem isReadAt_of_injective [FiniteDimensional ℝ G] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ G'] {φ : E → Cover I X} {L : E → G →L[ℝ] V} {N : E → G →L[ℝ] G'}
    (hφ : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ φ z) (hφz : φ z = lift (c z)) (hL : ContDiffAt ℝ ∞ L z)
    (hN : ContDiffAt ℝ ∞ N z) (hi : ∀ v, L z v = 0 → N z v = 0 → v = 0)
    (h : ∀ᶠ y in 𝓝 z, proj (φ y) = c y ∧ ∀ u, N y (a u y) = 0 ∧
      F.cover.read (T.cover.index (lift (c z))) (s u ∘ proj) (φ y) = L y (a u y)) :
    F.IsReadAt s c a z := by
  have := FiniteDimensional.complete ℝ G
  obtain ⟨B, hB⟩ := ((L z).prod (N z)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v hv => hi v (congrArg Prod.fst hv) (congrArg Prod.snd hv))
  let B₁ := B.toContinuousLinearMap ∘L .inl ℝ V G'
  let C (y : E) : G →L[ℝ] G := B₁ ∘L L y + (B.toContinuousLinearMap ∘L .inr ℝ V G') ∘L N y
  have hC : ContDiffAt ℝ ∞ C z :=
    (contDiffAt_const.clm_comp hL).add (contDiffAt_const.clm_comp hN)
  have hC' (y : E) (v : G) : C y v = B (L y v, N y v) := by
    simp [C, B₁, ← map_add]
  have hCz : C z = .id ℝ G := ContinuousLinearMap.ext fun v =>
    (hC' z v).trans (LinearMap.congr_fun hB v)
  have hCi : (C z).IsInvertible := ⟨.refl ℝ G, hCz.symm⟩
  refine ⟨φ, fun y => (C y).inverse ∘L B₁, L, hφ, hφz,
    (hCi.contDiffAt_map_inverse.comp z hC).clm_comp contDiffAt_const, hL, ?_⟩
  filter_upwards [h, eventually_isInvertible hC.continuousAt hCi] with y hy hCy
  refine ⟨hy.1, fun u => ⟨(hCy.inverse_apply_self (a u y)).symm.trans
    (congrArg (C y).inverse ?_), (hy.2 u).2⟩⟩
  rw [hC', (hy.2 u).1, ← (hy.2 u).2]
  rfl

variable [I.Boundaryless] [FiniteDimensional ℝ V]

/-- **The derivatives of the components** are bounded by the covariant derivatives. -/
theorem IsReadAt.exists_enorm_iteratedFDeriv_le (h : F.IsReadAt s c a z)
    (hs : ∀ u, F.IsSmooth (s u)) (m : ℕ) : ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 z, ∀ u, ∀ l ≤ m,
      ‖iteratedFDeriv ℝ l (a u) y‖ₑ ≤ C * F.orderSize m (s u) (c y) := by
  obtain ⟨Φ, k, U, L, L', hU, hz, hUΦ, hk, hL, -, h⟩ := h.exists_isOpen m
  set e := extChartAt I (Φ z)
  have hψ : ContDiffOn ℝ ∞ (e ∘ Φ) U := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (n := ∞)).comp (Φ.contMDiffOn_toFun.mono hUΦ) fun y hy => by
      simpa [e] using (hk hy).2)
  have hm : MapsTo (e ∘ Φ) U (T.cover.chartDomain k (Φ z)) := fun y hy =>
    ⟨e.map_source (hk hy).2, by
      rw [mem_preimage, Function.comp_apply, e.left_inv (hk hy).2]
      exact (hk hy).1⟩
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset hU hz
  obtain ⟨C₁, h1⟩ := F.cover.exists_enorm_iteratedFDeriv_read_le
    (image_subset_iff.2 fun y hy => hm (hKU hy)) (hK.image_of_continuousOn
      (hψ.continuousOn.mono hKU)) m
  obtain ⟨C₂, h2⟩ := exists_enorm_iteratedFDeriv_comp_le (W := V) (m := m) hU
    (T.cover.isOpen_chartDomain k (Φ z)) (hψ.of_le (mod_cast le_top)) hm hK hKU
  obtain ⟨C₃, h3⟩ := exists_enorm_iteratedFDeriv_apply_le hU hL hK hKU
  refine ⟨C₃ * (C₂ * C₁), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hzK] with y hy u l hl
  set R := F.cover.read k (s u ∘ proj) ∘ e.symm
  have hR : ContDiffOn ℝ ∞ R (T.cover.chartDomain k (Φ z)) := fun x hx =>
    (InstantonKnot.contDiffAt_comp_chart hx.1
      (InstantonKnot.MetricBundle.IsSmooth.contMDiffAt (hs u) hx.2)).contDiffWithinAt
  have hyU := hKU hy
  have h4 : a u =ᶠ[𝓝 y] fun x => L x (R (e (Φ x))) := by
    filter_upwards [hU.mem_nhds hyU] with x hx
    rw [((h x hx).2 u).1]
    simp only [R, Function.comp_apply, e.left_inv (hk hx).2]
  rw [(h4.iteratedFDeriv ℝ l).eq_of_nhds, ← (h y hyU).1, (hs u).orderSize_proj, ENNReal.coe_mul,
    mul_assoc]
  refine h3 _ ((hR.comp hψ hm).of_le (mod_cast le_top)) y hy _ (fun i hi => ?_) l hl
  rw [ENNReal.coe_mul, mul_assoc]
  refine h2 R (hR.of_le (mod_cast le_top)) y hy _ (fun j hj => ?_) i hi
  refine (h1 _ (hs u) _ (mem_image_of_mem _ hy) j hj).trans_eq ?_
  rw [Function.comp_apply, e.left_inv (hk hyU).2]

/-- **The covariant derivatives** are bounded by the derivatives of the components. -/
theorem IsReadAt.exists_orderSize_le (h : F.IsReadAt s c a z)
    (hs : ∀ u, F.IsSmooth (s u)) (m : ℕ) : ∃ C : ℝ≥0, ∀ᶠ y in 𝓝 z, ∀ u,
      F.orderSize m (s u) (c y) ≤
        C * ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l (a u) y‖ₑ := by
  obtain ⟨Φ, k, U, L, L', hU, hz, hUΦ, hk, hL, hL', h⟩ := h.exists_isOpen m
  set e := extChartAt I (Φ z)
  have hΦ := Φ.contMDiffOn_toFun
  have he : ContinuousOn e.symm e.target := continuousOn_extChartAt_symm _
  set O := (e.target ∩ e.symm ⁻¹' Φ.target) ∩ (Φ.symm ∘ e.symm) ⁻¹' U
  have hO' : IsOpen (e.target ∩ e.symm ⁻¹' Φ.target) :=
    he.isOpen_inter_preimage (isOpen_extChartAt_target _) Φ.open_target
  have hψ' : ContDiffOn ℝ ∞ (Φ.symm ∘ e.symm) (e.target ∩ e.symm ⁻¹' Φ.target) :=
    contMDiffOn_iff_contDiffOn.1 (Φ.contMDiffOn_invFun.comp
      ((contMDiffOn_extChartAt_symm _).mono inter_subset_left) fun y hy => hy.2)
  have hO : IsOpen O := hψ'.continuousOn.isOpen_inter_preimage hO' hU
  have hψ : ContDiffOn ℝ ∞ (Φ.symm ∘ e.symm) O := hψ'.mono inter_subset_left
  have hm : MapsTo (Φ.symm ∘ e.symm) O U := fun y hy => hy.2
  obtain ⟨K, hK, hzK, hKU⟩ := exists_compact_subset hU hz
  have hinv {y : E} (hy : y ∈ U) : Φ.symm (e.symm (e (Φ y))) = y :=
    (congrArg Φ.symm (e.left_inv (hk hy).2)).trans (Φ.left_inv (hUΦ hy))
  have hKO : (e ∘ Φ) '' K ⊆ O := image_subset_iff.2 fun y hy => ⟨⟨e.map_source (hk (hKU hy)).2,
    (congrArg (· ∈ Φ.target) (e.left_inv (hk (hKU hy)).2)).mpr (Φ.map_source (hUΦ (hKU hy)))⟩,
      (congrArg (· ∈ U) (hinv (hKU hy))).mpr (hKU hy)⟩
  have hK' : IsCompact ((e ∘ Φ) '' K) := hK.image_of_continuousOn
    ((continuousOn_extChartAt _).comp (hΦ.continuousOn.mono (hKU.trans hUΦ))
      fun y hy => (hk (hKU hy)).2)
  obtain ⟨C₁, h1⟩ := F.cover.exists_orderSize_le_of_iteratedFDeriv (k := k) (c := Φ z)
    (image_subset_iff.2 fun y hy => ⟨e.map_source (hk (hKU hy)).2,
      (congrArg (· ∈ T.cover.source k) (e.left_inv (hk (hKU hy)).2)).mpr (hk (hKU hy)).1⟩) hK' m
  obtain ⟨C₂, h2⟩ := exists_enorm_iteratedFDeriv_comp_le (W := V) (m := m) hO hU
    (hψ.of_le (mod_cast le_top)) hm hK' hKO
  obtain ⟨C₃, h3⟩ := exists_enorm_iteratedFDeriv_apply_le hU hL' hK hKU
  refine ⟨C₁ * (C₂ * C₃), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 hzK] with y hy u
  have hyU := hKU hy
  have ha : ContDiffOn ℝ m (a u) U := (hL.clm_apply ((contMDiffOn_iff_contDiffOn.1
    ((hs u k).comp (hΦ.mono hUΦ) fun x hx => (hk hx).1)).of_le (mod_cast le_top))).congr
      fun x hx => ((h x hx).2 u).1
  set B := ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l (a u) y‖ₑ
  have h4 : F.cover.read k (s u ∘ proj) ∘ e.symm =ᶠ[𝓝 (e (Φ y))]
      (fun x => L' x (a u x)) ∘ Φ.symm ∘ e.symm := by
    filter_upwards [hO.mem_nhds (hKO (mem_image_of_mem _ hy))] with x hx
    have h5 : Φ (Φ.symm (e.symm x)) = e.symm x := Φ.right_inv hx.1.2
    have h6 := ((h _ (hm hx)).2 u).2
    rw [Function.comp_apply, h5] at h6
    exact h6
  have h5 := h1 (s u ∘ proj) (hs u) _ (mem_image_of_mem _ hy) (C₂ * (C₃ * B)) fun i hi => by
    refine (congrArg _ (h4.iteratedFDeriv ℝ i).eq_of_nhds).trans_le ?_
    refine h2 _ (hL'.clm_apply ha) _ (mem_image_of_mem _ hy) _ (fun j hj => ?_) i hi
    have h7 : (Φ.symm ∘ e.symm) ((e ∘ Φ) y) = y := hinv hyU
    rw [h7]
    exact h3 _ ha y hy B (fun l hl => Finset.single_le_sum
      (f := fun l => ‖iteratedFDeriv ℝ l (a u) y‖ₑ) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))) j hj
  have h6 : (extChartAt I (Φ z)).symm (e (Φ y)) = Φ y := e.left_inv (hk hyU).2
  rw [h6] at h5
  rw [← (h y hyU).1, (hs u).orderSize_proj, ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc,
    mul_assoc]
  exact h5

/-- **Components in other bundles.** -/
theorem IsReadAt.map {T' : MetricFrame I X n} {V' : Type*} [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {F' : MetricBundle T' V'}
    {P : X → V →L[ℝ] V'} (h : F.IsReadAt s c a z) (hs : ∀ u, F.IsSmooth (s u))
    (hP : F'.IsFibreMap F (.refl X) P) (hP' : (P (c z)).IsInvertible) :
    F'.IsReadAt (fun u x => P x (s u x)) c a z := by
  have := FiniteDimensional.complete ℝ V
  obtain ⟨φ, L, L', hφ, hφz, hL, hL', h⟩ := h
  obtain ⟨e, Q, he⟩ := hP (c z) (mem_univ _)
  obtain ⟨K, hK, hQ⟩ := he.exists_read
  have hx : e (lift (c z)) = lift (c z) := he.apply_lift
  set x : Cover I X := lift (c z)
  have hx' : e.symm x = x := by
    conv_lhs => rw [← hx]
    exact e.left_inv he.lift_mem_source
  set k := T.cover.index x
  set k' := T'.cover.index x
  have h1 : ∀ᶠ y in 𝓝 x, ∀ u, F'.cover.read k' ((fun x => P x (s u x)) ∘ proj) y =
      K y (F.cover.read k (s u ∘ proj) (e y)) := by
    have hU := (e.continuousAt he.lift_mem_source).preimage_mem_nhds
      ((T.cover.isOpen_source k).mem_nhds (hx ▸ T.cover.mem_source_index x))
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (((hQ.and
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1 (hK.of_le zero_le))).and
        (e.open_source.mem_nhds he.lift_mem_source)).and (Filter.inter_mem hU
          ((T'.cover.isOpen_source k').mem_nhds (T'.cover.mem_source_index x))))
    filter_upwards [hUo.mem_nhds hxU] with y hy u
    have h2 : EqOn (F'.cover.read k' ((fun x => P x (s u x)) ∘ proj))
        (fun y => K y (F.cover.read k (s u ∘ proj) (e y))) U := by
      refine EqOn.of_subset_closure (fun w hw => ?_) (fun w hw => ?_) (fun w hw => ?_)
        inter_subset_left (dense_regular.open_subset_closure_inter hUo)
      · refine (congrArg (F'.cover.turn k' w) ?_).trans ((hU w hw.1).1.1.1 (s u (proj (e w))))
        rw [he.apply_eq (hU w hw.1).1.2 (.inr hw.2), he.proj_apply (hU w hw.1).1.2]
        rfl
      · exact (InstantonKnot.MetricBundle.IsSmooth.contMDiffAt
          (isSmooth_iff.2 fun x => hP.isSmoothAt (mem_univ x) ((hs u).isSmoothAt x))
            (hU w hw).2.2).continuousAt.continuousWithinAt
      · exact ((hU w hw).1.1.2.continuousAt.clm_apply
          ((InstantonKnot.MetricBundle.IsSmooth.contMDiffAt (hs u) (hU w hw).2.1).continuousAt.comp
            (e.continuousAt (hU w hw).1.2))).continuousWithinAt
    exact h2 hy
  have hKx : (K x).IsInvertible := by
    obtain ⟨B, hB⟩ := hP'
    refine ⟨(F.cover.turn k x).symm.toContinuousLinearEquiv.trans
      (B.trans (F'.cover.turn k' x).toContinuousLinearEquiv), ContinuousLinearMap.ext fun v => ?_⟩
    have h2 := hQ.self_of_nhds ((F.cover.turn k x).symm v)
    rw [he.apply_eq he.lift_mem_source (mem_insert _ _), proj_lift, ← hB] at h2
    refine h2.trans (congrArg (K x) ?_)
    exact (congrArg (fun y => F.cover.turn k y ((F.cover.turn k x).symm v)) hx).trans
      ((F.cover.turn k x).apply_symm_apply v)
  have hz : φ z ∈ e.target := by
    rw [hφz, ← hx]
    exact e.map_source he.lift_mem_source
  have hφ' : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ (e.symm ∘ φ) z := hφ.comp I _
    ⟨⟨e.symm.toPartialEquiv, e.open_target, e.open_source, he.contMDiffOn_symm, he.contMDiffOn⟩,
      hz, fun _ _ => rfl⟩
  have hφz' : (e.symm ∘ φ) z = x := (congrArg e.symm hφz).trans hx'
  let M (y : E) : V →L[ℝ] V' := K (e.symm (φ y))
  have hM : ContDiffAt ℝ ∞ M z := (hK.comp_of_eq hφ'.contMDiffAt hφz').contDiffAt
  have hMz : (M z).IsInvertible := (congrArg (fun y => (K y).IsInvertible) hφz').mpr hKx
  refine ⟨e.symm ∘ φ, fun y => L y ∘L (M y).inverse, fun y => M y ∘L L' y, hφ', hφz',
    hL.clm_comp (hMz.contDiffAt_map_inverse.comp z hM), hM.clm_comp hL', ?_⟩
  filter_upwards [h, hφ.contMDiffAt.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hz),
    (hφ'.contMDiffAt.continuousAt.tendsto.mono_right (congrArg 𝓝 hφz').le).eventually h1,
    eventually_isInvertible hM.continuousAt hMz] with y hy hye hy1 hyM
  have h2 (u : ι) : F'.cover.read k' ((fun x => P x (s u x)) ∘ proj) (e.symm (φ y)) =
      M y (F.cover.read k (s u ∘ proj) (φ y)) :=
    (hy1 u).trans (congrArg (fun w => M y (F.cover.read k (s u ∘ proj) w)) (e.right_inv hye))
  refine ⟨(he.proj_apply (e.map_target hye)).symm.trans
    ((congrArg proj (e.right_inv hye)).trans hy.1), fun u => ⟨(hy.2 u).1.trans
      (congrArg (L y) ?_), (h2 u).trans (congrArg (M y) (hy.2 u).2)⟩⟩
  exact (hyM.inverse_apply_self _).symm.trans (congrArg (M y).inverse (h2 u).symm)

end MetricBundle

end FurtherProofs.Orbifold
