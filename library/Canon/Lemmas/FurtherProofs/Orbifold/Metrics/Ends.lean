/-
The ends of a four-orbifold with singular points for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Perturbation

/-!
# Ends for another metric over orbifolds

Let a Riemannian metric on an orbifold with cylindrical ends be changed on a compact set.  The ends
begin later for the new metric, and the connections with given limits are the same.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.stretch`: the ends for the new metric.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_withLimits_stretch`: the connections with
  given limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isSliceTermAfter_stretch`: the perturbations
  of the slices.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (translate)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- One-forms have comparable differences for two metrics. -/
private theorem exists_norm_sub_components_le {G : T.Stretch} {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (A B : M → FormSpace) (x : M),
      ‖G.components A x - G.components B x‖ ≤ C * ‖A x - B x‖ := by
  obtain ⟨C, hC⟩ := G.exists_enorm_components_le ℍ[ℝ] hK h
  refine ⟨C, C.coe_nonneg, fun A B x => ?_⟩
  have h3 : G.components (A - B) = G.components A - G.components B := by
    rw [sub_eq_add_neg A, ← neg_one_smul ℝ B, G.components_add, G.components_smul, neg_one_smul,
      sub_eq_add_neg]
  have h4 := hC (A - B) x
  rw [h3, enorm_eq_nnnorm, enorm_eq_nnnorm] at h4
  exact_mod_cast h4

/-- Sections which are near each other for one metric are so for another one. -/
private theorem isNear_of_le [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    {T₁ T₂ : MetricFrame I M 4} {A B A' B' : M → FormSpace} {C : ℝ} {v : ℝ≥0} (hC : 0 ≤ C)
    (h : ∀ x, ‖A' x - B' x‖ ≤ C * ‖A x - B x‖)
    (hv : T₂.volume ≤ (v : ℝ≥0∞) • T₁.volume)
    (hm : AEStronglyMeasurable (fun x => A' x - B' x) T₂.volume) (hAB : T₁.IsNear A B) :
    T₂.IsNear A' B' := by
  obtain ⟨D, hD⟩ := hAB.exists_norm_le
  exact ⟨(hAB.memLp_two.of_measure_le_smul (by simp) hv).of_le_mul hm (ae_of_all _ h), C * D,
    fun x => (h x).trans (mul_le_mul_of_nonneg_left (hD x) hC)⟩

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) {G : T.Stretch} {R : ℝ} (hR : 0 ≤ R)
  (h : ∀ x, R < W.time x → G.toFun x = 1)

/-- The time on the ends is that of the cylinder. -/
theorem time_map (k : κ) {p : ℝ × (N k).Slice} (hp : 0 < ε k * p.1) :
    W.time ((W.endAt k).map p) = ε k * p.1 :=
  W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp)

private theorem isOpen_later : IsOpen {x | R < W.time x} :=
  isOpen_lt continuous_const W.isEndSystem.contMDiff.continuous

/-- The end after the time `R`. -/
private def later (k : κ) : OpenPartialHomeomorph (ℝ × (N k).Slice) M :=
  ((translate (N k).Slice (ε k * R)).trans (W.endAt k).map).trans
    (OpenPartialHomeomorph.ofSet {x | R < W.time x} W.isOpen_later)

private theorem later_apply (k : κ) (p : ℝ × (N k).Slice) :
    W.later (R := R) k p = (W.endAt k).map (p.1 + ε k * R, p.2) := rfl

include W in
private theorem mul_add_mul (k : κ) (t : ℝ) : ε k * (t + ε k * R) = ε k * t + R := by
  rw [mul_add, ← mul_assoc, W.sign_mul_self, one_mul]

include hR in
private theorem mem_source_later (k : κ) (p : ℝ × (N k).Slice) :
    p ∈ (W.later (R := R) k).source ↔ 0 < ε k * p.1 := by
  have h1 : p ∈ (W.later (R := R) k).source ↔ 0 < ε k * (p.1 + ε k * R) ∧
      R < W.time ((W.endAt k).map (p.1 + ε k * R, p.2)) := by
    simp only [later, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      (W.endAt k).mem_source_map]
    simp only [translate, Homeomorph.toOpenPartialHomeomorph_source, mem_univ, true_and]
    exact Iff.rfl
  rw [h1, W.mul_add_mul]
  refine ⟨fun ⟨h, h'⟩ => ?_, fun h => ⟨by linarith, ?_⟩⟩
  · rw [W.time_map k (by rwa [W.mul_add_mul]), W.mul_add_mul] at h'
    linarith
  · rw [W.time_map k (by rw [W.mul_add_mul]; linarith), W.mul_add_mul]
    linarith

private theorem target_later (k : κ) :
    (W.later (R := R) k).target = {x | R < W.time x} ∩ (W.endAt k).map.target := by
  simp only [later, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.ofSet_target]
  congr 1
  exact inter_eq_left.2 fun _ _ => mem_univ _

/-- **The ends for another metric** which is the same outside a compact set.  They begin at the time
`R`. -/
@[simps endAt time]
def stretch [I.Boundaryless] : (F.stretch G).Ends N ε where
  endAt k :=
    { map := W.later (R := R) k
      mem_source_map := W.mem_source_later hR k
      isIdentification := (((N k).bundle.toMetricBundle.isIdentification_translate _).trans
        (W.endAt k).isIdentification).trans (F.isIdentification_stretch W.isOpen_later h) }
  sign_mul_self := W.sign_mul_self
  time x := W.time x - R
  isEndSystem := by
    have h1 (k : κ) (p : ℝ × (N k).Slice) (hp : 0 < ε k * p.1) :
        W.time (W.later (R := R) k p) = ε k * p.1 + R := by
      rw [later_apply, W.time_map k (by rw [W.mul_add_mul]; linarith), W.mul_add_mul]
    refine ⟨W.isEndSystem.contMDiff.sub contMDiff_const, fun r => ?_, fun k p hp => ?_, ?_, ?_⟩
    · simpa only [sub_le_iff_le_add] using W.isEndSystem.isCompact_le (r + R)
    · exact eq_sub_of_add_eq (h1 k p ((W.mem_source_later hR k p).1 hp)).symm |>.symm
    · have h2 : ⋃ k, (W.endAt k).map.target = {x | 0 < W.time x} := W.isEndSystem.iUnion_target
      refine (iUnion_congr fun k => W.target_later k).trans ?_
      rw [← inter_iUnion, h2]
      ext x
      show R < W.time x ∧ 0 < W.time x ↔ 0 < W.time x - R
      rw [sub_pos]
      exact ⟨fun hx => hx.1, fun hx => ⟨hx, hR.trans_lt hx⟩⟩
    · exact fun j k hjk => (W.isEndSystem.disjoint hjk).mono
        ((W.target_later j).trans_subset inter_subset_right)
        ((W.target_later k).trans_subset inter_subset_right)

/-- The identifications of the ends. -/
theorem stretch_map [I.Boundaryless] (k : κ) (p : ℝ × (N k).Slice) :
    ((W.stretch hR h).endAt k).map p = (W.endAt k).map (p.1 + ε k * R, p.2) := rfl

/-- The slices of a connection. -/
theorem slice_stretch [I.Boundaryless] (A : M → FormSpace) {k : κ} {t : ℝ} (ht : 0 < ε k * t) :
    ((W.stretch hR h).toEnd k).slice (G.components A) t =
      (W.toEnd k).slice A (t + ε k * R) := by
  refine funext fun y => PiLp.ext fun i => congrArg (fun a : FormSpace => a i.succ)
    (G.components_of_eq_one A (h _ ?_))
  show R < W.time ((W.endAt k).map (t + ε k * R, y))
  rw [W.time_map k (by rw [W.mul_add_mul]; linarith), W.mul_add_mul]
  linarith

end QuaternionBundle.Ends

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {A B : M → FormSpace}

/-- **The classes of connections** do not depend on the metric. -/
theorem QuaternionBundle.inClass_components [I.Boundaryless] {G : T.Stretch} {K : Set M}
    (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) [T2Space M] (hA : F.IsConnection A)
    (hB : F.IsConnection B) :
    (F.stretch G).InClass (G.components A) (G.components B) ↔ F.InClass A B := by
  refine exists_congr fun u => and_congr_right fun hu => ?_
  have hB' := hB.gaugeTransform hu
  have h0 {T : MetricFrame I M 4} {F : QuaternionBundle T} {A B : M → FormSpace}
      (hA : F.IsConnection A) (hB : F.IsConnection B) :
      AEStronglyMeasurable (fun x => A x - B x) T.volume :=
    (hA.1.stronglyMeasurable.sub hB.1.stronglyMeasurable).aestronglyMeasurable
  obtain ⟨C, hC, h1⟩ := exists_norm_sub_components_le hK h
  obtain ⟨C', hC', h2⟩ := exists_norm_sub_components_le (G := G.inv) hK fun x hx => by
    show (G.toFun x)⁻¹ = 1
    rw [h x hx, inv_one]
  obtain ⟨v, -, h3, h4⟩ := G.exists_volume_le hK h
  rw [F.gaugeTransform_components G]
  refine ⟨isNear_of_le hC' (fun x => ?_) h4 (h0 hB' hA), isNear_of_le hC (fun x => h1 _ _ x) h3
    (h0 ((F.isConnection_components G).2 hB') ((F.isConnection_components G).2 hA))⟩
  have h5 := h2 (G.components (F.gaugeTransform u B)) (G.components A) x
  rwa [G.components_inv, G.components_inv] at h5

namespace QuaternionBundle.Ends

variable (W : F.Ends N ε) {G : T.Stretch} {R : ℝ} (hR : 0 ≤ R)
  (h : ∀ x, R < W.time x → G.toFun x = 1)

/-- **The connections with given limits** do not depend on the metric. -/
theorem mem_withLimits_stretch [I.Boundaryless] [J.Boundaryless] [T2Space M] (hA : F.IsConnection A)
    (x : ∀ k, (N k).CriticalClass) :
    G.components A ∈ (W.stretch hR h).withLimits x ↔ A ∈ W.withLimits x := by
  have hK := W.isEndSystem.isCompact_le R
  have h1 : ∀ x ∉ {x | W.time x ≤ R}, G.toFun x = 1 := fun x hx => h x (not_le.1 hx)
  constructor
  · rintro ⟨A₀, r, hA₀, hA', hx⟩
    rw [← G.components_components_inv A₀] at hA₀ hA'
    rw [F.isConnection_components] at hA₀
    rw [QuaternionBundle.inClass_components hK h1 hA₀ hA] at hA'
    refine ⟨_, max R (r + R), hA₀, hA', fun k => ?_⟩
    obtain ⟨B, hB, h2⟩ := hx k
    refine ⟨B, hB, fun t y ht => ?_⟩
    have ht' : max R (r + R) < ε k * t := ht
    obtain ⟨ht1, ht2⟩ := max_lt_iff.1 ht'
    have h3 := h2 (t - ε k * R) y (show r < ε k * (t - ε k * R) by
      rw [mul_sub, ← mul_assoc, W.sign_mul_self, one_mul]
      linarith)
    have h4 : ((W.stretch hR h).endAt k).map (t - ε k * R, y) = (W.endAt k).map (t, y) := by
      rw [stretch_map, sub_add_cancel]
    refine Eq.trans ?_ ((congrArg A₀ h4).symm.trans h3)
    refine MetricFrame.Stretch.components_of_eq_one _ _ ?_
    show (G.toFun ((W.endAt k).map (t, y)))⁻¹ = 1
    rw [h _ (by rwa [W.time_map k (hR.trans_lt ht1)]), inv_one]
  · rintro ⟨A₀, r, hA₀, hA', hx⟩
    refine ⟨_, max r 0, (F.isConnection_components G).2 hA₀,
      (QuaternionBundle.inClass_components hK h1 hA₀ hA).2 hA', fun k => ?_⟩
    obtain ⟨B, hB, h2⟩ := hx k
    refine ⟨B, hB, fun t y ht => ?_⟩
    have ht' : max r 0 < ε k * t := ht
    obtain ⟨ht1, ht2⟩ := max_lt_iff.1 ht'
    refine Eq.trans (G.components_of_eq_one _ (h _ ?_)) (h2 (t + ε k * R) y ?_)
    · show R < W.time ((W.endAt k).map (t + ε k * R, y))
      rw [W.time_map k (by rw [W.mul_add_mul]; linarith), W.mul_add_mul]
      linarith
    · show r < ε k * (t + ε k * R)
      rw [W.mul_add_mul]
      linarith

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The terms of the slices.** -/
theorem isSliceTermAfter_stretch [I.Boundaryless] {Q : (M → FormSpace) → M → FormSpace} {k : κ}
    {r : ℝ} (hQ : (W.toEnd k).IsSliceTermAfter Q r) :
    ((W.stretch hR h).toEnd k).IsSliceTermAfter (fun A => Q (G.inv.components A))
      (max (r - R) 0) := by
  intro A hA t y ht
  have ht' : max (r - R) 0 < ε k * t := ht
  obtain ⟨ht1, ht2⟩ := max_lt_iff.1 ht'
  rw [← G.components_components_inv A, F.isConnection_components] at hA
  have h1 := hQ _ hA (t + ε k * R) y (show r < ε k * (t + ε k * R) by
    rw [W.mul_add_mul]
    linarith)
  rw [← W.slice_stretch hR h _ ht2, G.components_components_inv] at h1
  exact h1

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
