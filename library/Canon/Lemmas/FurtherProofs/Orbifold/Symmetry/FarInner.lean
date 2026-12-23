/-
Automorphisms which are gauge transformations far out on the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SliceEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Breaks
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.LateStabilizers
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Automorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Conjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.InnerMap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Static
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Limits

/-!
# Automorphisms which are gauge transformations far out

Let an automorphism of a bundle over an orbifold with ends be a gauge transformation far out on an
end of each component.  If it carries a connection with irreducible limits to an equivalent one,
then it is a gauge transformation of the whole bundle.  For with this gauge transformation it is a
parallel automorphism, which is nearly the identity far out, so it is the identity.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasInnerEnds W Z`: such ends of all components.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.isInner_of_mem_staticSymmetries`: gauge
  transformations of the whole bundle.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.clock_carry`: the clocks of the ends.
-/

open scoped Manifold ContDiff Quaternion NNReal ENNReal
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (formMap formMap_one_apply)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open Ends

/-- The norm of functions which are small in the mean and have a constant norm on an open set. -/
private theorem eq_zero_of_forall_eLpNorm_lt {X V : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [NormedAddCommGroup V] {μ : Measure X} [μ.IsOpenPosMeasure] {O : Set X}
    (hO : IsOpen O) (hne : O.Nonempty) {r : ℝ}
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ f : X → V, eLpNorm f 2 μ < δ ∧ ∀ y ∈ O, ‖f y‖ ^ 2 = r) : r = 0 := by
  have ⟨f₀, _, h0⟩ := h 1 one_ne_zero
  have ⟨y₀, hy₀⟩ := hne
  by_contra hr
  have hr' : ‖f₀ y₀‖ ≠ 0 := fun h1 => hr (by rw [← h0 y₀ hy₀, h1, zero_pow two_ne_zero])
  obtain ⟨f, hf, hfr⟩ := h (eLpNorm (fun _ : X => ‖f₀ y₀‖) 2 (μ.restrict O)) (by
    rw [eLpNorm_const' _ two_ne_zero ENNReal.ofNat_ne_top, Measure.restrict_apply_univ]
    simp [norm_ne_zero_iff.1 hr', (hO.measure_pos μ hne).ne'])
  refine ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hf).ne
    (eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem hO.measurableSet fun y hy => ?_))
  rw [norm_norm, ← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, hfr y hy, h0 y₀ hy₀]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b A : M → FormSpace} {v : M → ℍ[ℝ]}

/-- **The automorphisms keep the clocks** with windows far out if their slices keep the function of
the slice term. -/
theorem IsTurn.clock_carry (h : F.IsTurn F U b) {k : κ} {u : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {c : (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hu : (N k).bundle.IsTurn (N k).bundle u c)
    {R : ℝ} (hR : 0 ≤ R)
    (hU : ∀ p : ℝ × (N k).Slice, R < ε k * p.1 → U ((W.endAt k).map p) = u p.2)
    (hA : F.IsConnection A) {S : SliceTerm (N k).bundle}
    (hS : ∀ B, (N k).bundle.IsConnection B → S.function (hu.carry B) = S.function B) {ρ R' : ℝ}
    (hR' : R + ρ ≤ R') : W.clock S ρ R' (h.carry A) = W.clock S ρ R' A := by
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  beta_reduce
  by_cases ht : ρ ≤ |t - R'|
  · rw [InstantonKnot.window_eq_zero ht, zero_mul, zero_mul]
  · have h1 : R < ε k * (ε k * t) := by
      rw [← mul_assoc, W.sign_mul_self, one_mul]
      linarith [(abs_lt.1 (not_le.1 ht)).1]
    rw [h.slice_carry hu hR hU h1, hS _ ((W.toEnd k).isConnection_slice hA (hR.trans_lt h1))]

variable (W) in
/-- Each component of the orbifold has an end `k` for which the automorphisms in `Z k` are gauge
transformations. -/
def Ends.HasInnerEnds (Z : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Prop :=
  ∀ V : Set M, IsClopen V → V.Nonempty → ∃ k, Z k ≤ (N k).bundle.innerAutomorphisms ∧
    ∃ p, 0 < ε k * p.1 ∧ (W.endAt k).map p ∈ V

variable {Z : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

omit [I.Boundaryless] in
/-- Then all components have ends. -/
theorem Ends.HasInnerEnds.exists_time_pos (hW : W.HasInnerEnds Z) {V : Set M} (hV : IsClopen V)
    (hV' : V.Nonempty) : ∃ y ∈ V, 0 < W.time y := by
  obtain ⟨k, -, p, hp, hpV⟩ := hW V hV hV'
  exact ⟨_, hpV, hp.trans_eq
    (W.isEndSystem.apply_map k p (((W.endAt k).mem_source_map p).2 hp)).symm⟩

omit [I.Boundaryless] in
/-- All ends will do for gauge transformations. -/
theorem Ends.hasInnerEnds (hW : ∀ V : Set M, IsClopen V → V.Nonempty → ∃ y ∈ V, 0 < W.time y) :
    W.HasInnerEnds fun k => (N k).bundle.innerAutomorphisms := fun V hV hV' => by
  obtain ⟨y, hy, hy0⟩ := hW V hV hV'
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq hy0
  exact ⟨k, le_rfl, p, ((W.endAt k).mem_source_map p).1 hp, hy⟩

omit [J.Boundaryless] [I.Boundaryless] in
/-- Components with a point on an end contain half a cylinder. -/
private theorem exists_map_mem {Q : Set M} (hQ : IsClopen Q) {k : κ} {p : ℝ × (N k).Slice}
    (hp : 0 < ε k * p.1) (hpQ : (W.endAt k).map p ∈ Q) : ∃ O : Set (N k).Slice, IsOpen O ∧
      O.Nonempty ∧ ∀ s, 0 < ε k * s → ∀ y ∈ O, (W.endAt k).map (s, y) ∈ Q := by
  have hL : IsPreconnected {s | 0 < ε k * s} :=
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mul ℝ ℝ (ε k))).isPreconnected
  have hc (s : ℝ) (hs : 0 < ε k * s) : Continuous fun y => (W.endAt k).map (s, y) :=
    (W.endAt k).map.continuousOn.comp_continuous (by fun_prop) fun y =>
      ((W.endAt k).mem_source_map _).2 hs
  refine ⟨{y | (W.endAt k).map (p.1, y) ∈ Q}, hQ.isOpen.preimage (hc _ hp), ⟨p.2, hpQ⟩,
    fun s hs y hy => ?_⟩
  exact (hL.image (fun s => (W.endAt k).map (s, y)) ((W.endAt k).map.continuousOn.comp
    (by fun_prop) fun s hs => ((W.endAt k).mem_source_map _).2 hs)).subset_isClopen hQ
      ⟨_, ⟨p.1, hp, rfl⟩, hy⟩ ⟨s, hs, rfl⟩

/-- Gauge transformations which keep late slices. -/
private theorem gaugeTransform_slice (h : F.IsTurn F U b) {k : κ} {u : (N k).Slice → ℍ[ℝ]}
    (hu : u ∈ (N k).bundle.gaugeGroup)
    (hU : ∀ p : ℝ × (N k).Slice, 1 < ε k * p.1 → ∀ q,
      U ((W.endAt k).map p) q = u p.2 * q * (u p.2)⁻¹)
    (hA : F.IsConnection A) (hv : v ∈ F.gaugeGroup) (hvA : F.gaugeTransform v (h.carry A) = A)
    {s : ℝ} (hs : 1 < ε k * s) :
    (u * fun y => v ((W.endAt k).map (s, y))) ∈ (N k).bundle.gaugeGroup ∧
      (N k).bundle.gaugeTransform (u * fun y => v ((W.endAt k).map (s, y)))
        ((W.toEnd k).slice A s) = (W.toEnd k).slice A s := by
  have hs' : 0 < ε k * s := one_pos.trans hs
  have h1 : (fun y => v ((W.endAt k).map (s, y))) ∈ (N k).bundle.gaugeGroup :=
    (W.toEnd k).slice_mem_gaugeGroup hv hs'
  have h2 : (W.toEnd k).slice (h.carry A) s =
      (N k).bundle.gaugeTransform u ((W.toEnd k).slice A s) := by
    obtain ⟨K, hK, hKu⟩ := (N k).bundle.exists_mem_innerAutomorphisms hu
    obtain ⟨c, hc⟩ := (N k).bundle.exists_isTurn ((N k).bundle.innerAutomorphisms_le hK)
    rw [h.slice_carry hc zero_le_one (fun p hp => LinearIsometryEquiv.ext fun q =>
      (hU p hp q).trans (hKu p.2 q).symm) hs]
    refine (hc.gaugeTransform_eq_carry hu (fun x q => ?_) ((W.toEnd k).isConnection_slice hA
      hs')).symm
    rw [LinearIsometryEquiv.symm_apply_eq, hKu]
    simp [mul_assoc, ne_zero_of_mem_gaugeGroup hu x]
  refine ⟨mul_mem hu h1, ?_⟩
  refine (gaugeTransform_mul hu h1 _).trans ((congrArg _ h2.symm).trans
    (((W.toEnd k).slice_gaugeTransform hv.1 (h.carry A) hs').symm.trans ?_))
  rw [hvA]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Automorphisms which are gauge transformations far out** on an end of each component and carry
a connection with irreducible limits to an equivalent one are gauge transformations. -/
theorem IsTurn.isInner_of_mem_staticSymmetries {h : F.IsTurn F U b} (hU : U ∈ W.staticSymmetries Z)
    (hW : W.HasInnerEnds Z) {x : ∀ k, (N k).CriticalClass}
    (hx : ∀ k (B : {B // (N k).term.IsCritical B}), (⟦B⟧ : (N k).CriticalClass) = x k →
      (N k).bundle.IsIrreducible B.1)
    (hA : F.IsConnection A) (hAx : A ∈ W.withLimits x) (he : F.IsGaugeEquivalent (h.carry A) A) :
    h.IsInner := by
  obtain ⟨v, hv, hvA⟩ := he
  have h0 := ne_zero_of_mem_gaugeGroup hv
  obtain ⟨A₀, R₁, -, hA₀, hc⟩ := hAx
  choose V hV using fun y => exists_forall_eq_mul_mul_inv (hv.2 y)
  have hV' (y : M) (q : ℍ[ℝ]) : (V y).symm q = (v y)⁻¹ * q * v y :=
    (V y).symm_apply_eq.2 (by simp [hV, mul_assoc, h0])
  -- the automorphism with the gauge transformation keeps the connection
  set D : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := fun y => (V y).trans (U y)
  have h1 := (isBundleMap_of_mem_gaugeGroup hv hV').trans h.isBundleMap
  simp only [OpenPartialHomeomorph.refl_trans, mul_one] at h1
  have h2 (y : M) : formMap 1 ((D y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A y) +
      (F.gaugeTransform v 0 y + formMap 1 (V y).symm (b y)) = A y := by
    refine Eq.trans (PiLp.ext fun i => ?_) (congrFun hvA y)
    have h4 : (D y).symm (A y i) = (v y)⁻¹ * (U y).symm (A y i) * v y := hV' y _
    rw [PiLp.add_apply, PiLp.add_apply, formMap_one_apply, formMap_one_apply, h4, hV',
      gaugeTransform_apply, gaugeTransform_apply, h.carry_apply, PiLp.add_apply, formMap_one_apply]
    simp only [Pi.zero_apply, PiLp.zero_apply, mul_zero, zero_mul, zero_add, mul_add, add_mul]
    abel
  have h3 := h1.isLocallyConstant_trace hA h2
  suffices hD : ∀ y, D y = .refl ℝ ℍ[ℝ] by
    refine ⟨_, inv_mem_gaugeGroup hv, fun y q => ?_⟩
    have h4 : U y (V y q) = q := congrArg (fun L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => L q) (hD y)
    rw [(U y).symm_apply_eq, inv_inv, ← hV, h4]
  intro x₀
  rw [← InstantonKnot.trace_eq_four_iff]
  -- the points with the same trace contain a part of the end
  set c := LinearMap.trace ℝ ℍ[ℝ] (D x₀).toLinearEquiv
  have hQ := h3.isClopen_fiber c
  obtain ⟨k, hk, p, hp, hpQ⟩ := hW _ hQ ⟨x₀, rfl⟩
  obtain ⟨O, hO, hO0, hOQ⟩ := exists_map_mem hQ hp hpQ
  obtain ⟨u, hu, huU⟩ := hk (sliceHom_mem hU k)
  have hu' (p : ℝ × (N k).Slice) (hp : 1 < ε k * p.1) (q : ℍ[ℝ]) :
      U ((W.endAt k).map p) q = u p.2 * q * (u p.2)⁻¹ :=
    (congrArg (· q) (apply_eq_sliceHom hU hp)).trans (huU p.2 q)
  refine (sub_eq_zero.1 (eq_zero_of_forall_eLpNorm_lt (μ := (N k).frame.volume) (V := ℍ[ℝ])
    (r := 4 - c) hO hO0 fun δ hδ => ?_)).symm
  obtain ⟨s, hs, hsw⟩ := (hc k).exists_eLpNorm_sub_star_lt hA₀ hA (hx k) zero_le_one hδ
  obtain ⟨h5, h6⟩ := gaugeTransform_slice h hu hu' hA hv hvA hs
  refine ⟨_, hsw _ h5 h6, fun y hy => ?_⟩
  rw [← show _ = c from hOQ s (one_pos.trans hs) y hy]
  refine InstantonKnot.norm_sub_star_sq (h5.2 y) fun q => ?_
  have h7 := ne_zero_of_mem_gaugeGroup hu y
  have h8 : v ((W.endAt k).map (s, y)) * q * (v ((W.endAt k).map (s, y)))⁻¹ =
      (u y)⁻¹ * D ((W.endAt k).map (s, y)) q * u y := by
    have h9 : D ((W.endAt k).map (s, y)) q = _ := hu' (s, y) hs _
    rw [← hV, h9]
    simp [mul_assoc, h7]
  rw [Pi.mul_apply, mul_inv_rev, mul_assoc (u y), mul_assoc (u y), ← mul_assoc _ _ (u y)⁻¹, h8]
  simp [mul_assoc, h7, D]

end FurtherProofs.Orbifold.QuaternionBundle
