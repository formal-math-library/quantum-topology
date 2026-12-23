/-
The classes of connections with given limits on an orbifold of dimension four with ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.EndClass
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.LocalDegree
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The classes of connections with given limits over orbifolds

On an orbifold of dimension four with ends, the connections which converge to given critical classes
lie in countably many classes: far out, such a connection is a transform of one representative of
the limits by gauge transformations of the slices.  These form a space with a countable basis, and
two of them which are close to each other differ by one that extends to the orbifold.

## Main results

* `FurtherProofs.Orbifold.exists_mem_gaugeGroup_map_eq`: gauge transformations of the slices
  which are close to one extend to the orbifold.
* `FurtherProofs.Orbifold.exists_countable_inClass`: the connections with given limits lie in
  countably many classes.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

section Separable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N]
  [OrbifoldSpace I N] [CompactSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The smooth sections over a closed orbifold** have a countable basis in the supremum norm. -/
theorem MetricBundle.exists_dist_le_iff (F : MetricBundle T V) :
    ∃ (Y : Type) (_ : PseudoMetricSpace Y) (_ : SecondCountableTopology Y)
      (Φ : {f : N → V // F.IsSmooth f} → Y), ∀ f g (r : ℝ), 0 ≤ r →
        (dist (Φ f) (Φ g) ≤ r ↔ ∀ x, ‖f.1 x - g.1 x‖ ≤ r) := by
  have : LocallyCompactSpace (Cover I N) := Manifold.locallyCompact_of_finiteDimensional I
  choose K hK hyK hKs using fun y : Cover I N =>
    exists_compact_subset (T.cover.isOpen_source (T.cover.index y)) (T.cover.mem_source_index y)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => proj '' interior (K y))
    (fun y => isOpenMap_proj _ isOpen_interior)
    fun x _ => mem_iUnion.2 ⟨lift x, lift x, hyK _, proj_lift x⟩
  have (y : Cover I N) : CompactSpace (K y) := isCompact_iff_compactSpace.1 (hK y)
  have : ProperSpace V := FiniteDimensional.proper_real V
  refine ⟨(y : t) → C(K y, V), inferInstance, inferInstance, fun f y =>
    ⟨fun z => F.cover.read (T.cover.index y) (f.1 ∘ proj) z,
      ((f.2 (T.cover.index y)).continuousOn.mono (hKs y)).domRestrict⟩, fun f g r hr => ?_⟩
  have h (y : Cover I N) (z : K y) : dist (F.cover.read (T.cover.index y) (f.1 ∘ proj) z)
      (F.cover.read (T.cover.index y) (g.1 ∘ proj) z) = ‖f.1 (proj z.1) - g.1 (proj z.1)‖ :=
    (dist_eq_norm _ _).trans ((congrArg norm (map_sub (F.cover.turn (T.cover.index y) z) _
      _)).symm.trans ((F.cover.turn (T.cover.index y) z).norm_map _))
  refine ((dist_pi_le_iff hr).trans (forall_congr' fun y => ContinuousMap.dist_le hr)).trans
    ⟨fun h1 x => ?_, fun h1 y z => (h y z).trans_le (h1 _)⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact (h y ⟨z, interior_subset hz⟩).symm.trans_le (h1 ⟨y, hy⟩ _)

end Separable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*}
  {τ : M → ℝ} {Φ : κ → F.End J} (h : IsEndSystem τ fun k => (Φ k).toEnd)
include h

/-- Gauge transformations of the slices which are close to one extend to the orbifold. -/
theorem exists_mem_gaugeGroup_map_eq {w : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ]}
    (hw : ∀ k, w k ∈ (Φ k).bundle.gaugeGroup) (h1 : ∀ k y, ‖w k y - 1‖ < 1) :
    ∃ g ∈ F.gaugeGroup, ∀ k, ∀ p ∈ (Φ k).toEnd.map.source, 2 ≤ (Φ k).toEnd.sign * p.1 →
      g ((Φ k).toEnd.map p) = w k p.2 := by
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k p => w k p.2 - 1
  set φ : M → ℝ := fun x => Real.smoothTransition (τ x - 1)
  have hφ : IsSmoothFunction I φ :=
    Real.smoothTransition.contDiff.contMDiff.comp (h.contMDiff.sub contMDiff_const)
  set u : M → ℍ[ℝ] := fun x => 1 + φ x • v x
  have hφ0 {x : M} (hx : τ x ≤ 1) : u x = 1 := by
    show 1 + Real.smoothTransition (τ x - 1) • v x = 1
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]
  have hu0 (x : M) : u x ≠ 0 := fun h0 => by
    rcases le_or_gt (τ x) 1 with hx | hx
    · exact one_ne_zero ((hφ0 hx).symm.trans h0)
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans hx)
      have h2 := congrArg norm (eq_neg_of_add_eq_zero_right h0)
      rw [norm_neg, norm_one, norm_smul, hv k p hp, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg _)] at h2
      exact h2.not_lt ((mul_le_of_le_one_left (norm_nonneg _)
        (Real.smoothTransition.le_one _)).trans_lt (h1 k p.2))
  have hu (x : M) : F.IsSmoothAt u x := by
    rcases lt_or_ge (τ x) 1 with hx | hx
    · refine (QuaternionBundle.isSmooth_one.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
        using hφ0 hy.le
    · obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (one_pos.trans_le hx)
      refine (QuaternionBundle.isSmooth_one.isSmoothAt _).add (.smul (hφ _)
        ((Φ k).isSmoothAt_of_eventuallyEq hp (g := fun y => w k y - 1)
          ((hw k).1.sub QuaternionBundle.isSmooth_one) ?_))
      filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hv k q hq
  refine ⟨fun x => ‖u x‖⁻¹ • u x, ⟨MetricBundle.isSmooth_iff.2 fun x =>
    QuaternionBundle.isSmoothAt_normalize (hu x) (hu0 x), fun x => ?_⟩, fun k p hp hp2 => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hu0 x))]
  · have h2 : u ((Φ k).toEnd.map p) = w k p.2 := by
      have h3 : φ ((Φ k).toEnd.map p) = 1 := Real.smoothTransition.one_of_one_le (by
        rw [h.apply_map k p hp]
        linarith)
      show 1 + φ _ • v _ = _
      rw [h3, one_smul, hv k p hp, add_sub_cancel]
    show ‖u _‖⁻¹ • u _ = _
    rw [h2, (hw k).2, inv_one, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]

omit h in
/-- Connections which agree outside a compact set are near each other. -/
theorem isNear_of_eqOn_compl {A B : M → FormSpace} {K : Set M} (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hK : IsCompact K) (h0 : EqOn A B Kᶜ) : T.IsNear A B := by
  have hs := hA.1.sub hB.1
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hs.continuous_norm.continuousOn
  refine ⟨((memLp_indicator_iff_restrict hK.measurableSet).2 (hs.memLp_restrict 2 hK)).ae_eq
    (ae_of_all _ fun y => ?_), max C 0, fun y => ?_⟩
  · by_cases hy : y ∈ K
    · exact indicator_of_mem hy _
    · exact (indicator_of_notMem hy _).trans (sub_eq_zero.2 (h0 hy)).symm
  · by_cases hy : y ∈ K
    · exact ((le_abs_self _).trans (hC y hy)).trans (le_max_left _ _)
    · rw [h0 hy, sub_self, norm_zero]
      exact le_max_right _ _

/-- **The connections with given limits lie in countably many classes.** -/
theorem exists_countable_inClass [Finite κ] (x : ∀ k, (Φ k).term.CriticalClass) :
    ∃ 𝒜 : Set (M → FormSpace), 𝒜.Countable ∧ (∀ A₀ ∈ 𝒜, F.IsConnection A₀ ∧
      ∃ R, ∀ k, (Φ k).IsConstantAfter A₀ (x k) R) ∧
        ∀ A ∈ withLimits Φ x, ∃ A₀ ∈ 𝒜, F.InClass A₀ A := by
  have := Fintype.ofFinite κ
  choose Y hY hY' ψ hψ using fun k => (Φ k).bundle.toMetricBundle.exists_dist_le_iff
  -- gauge transformations of the slices, which a connection of the bundle takes as limits
  let S : Set (∀ k, {f // (Φ k).bundle.IsSmooth f}) := {u | (∀ k, (u k).1 ∈ (Φ k).bundle.gaugeGroup)
    ∧ ∃ A₀ R, F.IsConnection A₀ ∧ (∀ k, (Φ k).IsConstantAfter A₀ (x k) R) ∧ ∀ k t y,
      R < (Φ k).toEnd.sign * t → A₀ ((Φ k).toEnd.map (t, y)) =
        liftForm ((Φ k).bundle.gaugeTransform (u k).1 (x k).out.1 y)}
  obtain ⟨c, hcS, hc, hcd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    ((fun u k => ψ k (u k)) '' S : Set (∀ k, Y k))).exists_countable_dense_subset
  choose! v hvS hv using hcS
  choose! A₀ R hA₀ hR hA₀v using fun d (hd : d ∈ c) => (hvS hd).2
  refine ⟨A₀ '' c, hc.image _, ?_, fun A ⟨B₀, R', hB₀, hAB, hB⟩ => ?_⟩
  · rintro _ ⟨d, hd, rfl⟩
    exact ⟨hA₀ d hd, R d, hR d hd⟩
  choose b hb hB₀b using hB
  choose u hu hub using fun k => (Quotient.exact ((x k).out_eq.trans (hb k).symm) :
    (Φ k).bundle.IsGaugeEquivalent (x k).out.1 (b k).1)
  have huS : (fun k => ⟨u k, (hu k).1⟩ : ∀ k, {f // (Φ k).bundle.IsSmooth f}) ∈ S :=
    ⟨hu, B₀, R', hB₀, fun k => ⟨b k, hb k, hB₀b k⟩, fun k t y ht => by
      rw [hub]
      exact hB₀b k t y ht⟩
  obtain ⟨d, hd, hud⟩ := Metric.mem_closure_iff.1 (hcd (mem_image_of_mem _ huS)) 1 one_pos
  rw [← hv hd] at hud
  set w : ∀ k, (Φ k).toEnd.Slice → ℍ[ℝ] := fun k => (fun y => (u k y)⁻¹) * (v hd k).1
  have hw (k : κ) : w k ∈ (Φ k).bundle.gaugeGroup :=
    mul_mem (QuaternionBundle.inv_mem_gaugeGroup (hu k)) ((hvS hd).1 k)
  have hu0 (k : κ) := QuaternionBundle.ne_zero_of_mem_gaugeGroup (hu k)
  have huw (k : κ) : u k * w k = (v hd k).1 := funext fun y => mul_inv_cancel_left₀ (hu0 k y) _
  obtain ⟨g, hg, hgw⟩ := exists_mem_gaugeGroup_map_eq h hw fun k y => by
    have h1 : w k y - 1 = (u k y)⁻¹ * ((v hd k).1 y - u k y) := by
      rw [mul_sub, inv_mul_cancel₀ (hu0 k y)]
      rfl
    rw [h1, norm_mul, norm_inv, (hu k).2, inv_one, one_mul, norm_sub_rev]
    exact ((hψ k ⟨u k, (hu k).1⟩ (v hd k) _ dist_nonneg).1 le_rfl y).trans_lt
      ((dist_le_pi_dist _ _ k).trans_lt hud)
  refine ⟨A₀ d, mem_image_of_mem _ hd, .trans hAB ⟨g, hg, isNear_of_eqOn_compl
    (hB₀.gaugeTransform hg) (hA₀ d hd) (h.isCompact_le (max 2 (max R' (R d)))) fun y hy => ?_⟩⟩
  have hy' : max 2 (max R' (R d)) < τ y := not_le.1 hy
  obtain ⟨hy2, hy1, hyR⟩ := (max_lt_iff.1 hy').imp_right max_lt_iff.1
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq (two_pos.trans hy2)
  rw [h.apply_map k p hp] at hy1 hy2 hyR
  rw [(Φ k).gaugeTransform_map_eq hp (hw k).1 ?_ (hB₀b k p.1 p.2 hy1), ← hub,
    ← QuaternionBundle.gaugeTransform_mul (hu k) (hw k), huw, hA₀v d hd k p.1 p.2 hyR]
  filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp, (isOpen_lt continuous_const
    (continuous_const.mul continuous_fst)).mem_nhds hy2] with q hq hq2 using hgw k q hq hq2.le

end FurtherProofs.Orbifold
