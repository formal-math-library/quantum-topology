/-
The linearised equation with weights over a four-orbifold with ends between Sobolev completions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SobolevEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.WeightedEquation
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.ClosedOrders
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TameDeformation
import Canon.Lemmas.FurtherProofs.SingularSigns.LimitOperators

/-!
# The linearised equation between Sobolev completions of all orders

Over a four-orbifold with cylindrical ends let a connection tend exponentially to non-degenerate
connections of the slices.  The linearised equation of anti-self-duality extends to a Fredholm
operator from the forms of class `L²_(k + 1)` to the right sides of class `L²_k`, for each `k` and
with each small weight.  Its index does not depend on `k` or the weight.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isFredholm_completion`
-/

open scoped ContDiff ENNReal NNReal Quaternion Topology
open Filter MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm imaginarySymbol toForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

universe u

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type u}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The derivatives of an exponent are bounded. -/
private theorem IsExponent.exists_orderSize_gradient_le {r : ℝ} {φ : M → ℝ} (h : W.IsExponent r φ)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ x, (MetricBundle.trivial T ℝ).forms.orderSize m
      ((MetricBundle.trivial T ℝ).gradient φ) x ≤ C := by
  have := Fintype.ofFinite κ
  choose s hs _ hs' h1 using h.exists_eq
  obtain ⟨η, hη, h0⟩ := h.exists_eq_zero
  have h2 (k : κ) : ∃ C : ℝ≥0, ∀ x, (MetricBundle.trivial T ℝ).forms.orderSize m
      ((MetricBundle.trivial T ℝ).gradient fun x => s k (ε k * W.time x)) x ≤ C := by
    have h3 : ContDiff ℝ ∞ fun t => s k (ε k * t) := (hs k).comp (contDiff_const.mul contDiff_id)
    refine W.exists_orderSize_gradient_time_le h3 (fun m => (hs' k m).imp fun C hC t => ?_) m
    have h4 : |ε k| = 1 := (W.toEnd k).toEnd.abs_sign
    rw [iteratedDeriv_comp_const_mul ((hs k).of_le (by exact_mod_cast le_top)), abs_mul, abs_pow,
      h4, one_pow, one_mul]
    exact hC _
  choose C hC using h2
  have h3 {ψ : M → ℝ} {x : M} (h : φ =ᶠ[𝓝 x] ψ) :
      (MetricBundle.trivial T ℝ).forms.orderSize m ((MetricBundle.trivial T ℝ).gradient φ) x =
        (MetricBundle.trivial T ℝ).forms.orderSize m ((MetricBundle.trivial T ℝ).gradient ψ) x :=
    MetricBundle.orderSize_congr_of_eventuallyEq m
      (h.eventuallyEq_nhds.mono fun _ h => MetricBundle.gradient_congr h)
  refine ⟨∑ k, C k, fun x => ?_⟩
  rcases lt_or_ge (W.time x) η with hx | hx
  · have h4 : x ∉ tsupport φ := notMem_tsupport_iff_eventuallyEq.2
      (((W.isEndSystem.contMDiff.continuous.tendsto x).eventually_lt_const hx).mono h0)
    exact ((le_add_self.trans_eq (MetricBundle.orderSize_succ _ m _ x).symm).trans_eq
      ((MetricBundle.trivial T ℝ).orderSize_eq_zero_of_notMem_tsupport (m + 1) h4)).trans zero_le
  · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hη.trans_le hx)
    refine (h3 ?_).trans_le ((hC k _).trans (ENNReal.coe_le_coe.2 (Finset.single_le_sum (f := C)
      (fun _ _ => zero_le) (Finset.mem_univ k))))
    filter_upwards [(W.endAt k).map.open_target.mem_nhds ((W.endAt k).map.map_source hp)] with x hx
    obtain ⟨q, hq, rfl⟩ := (W.endAt k).map.surjOn hx
    refine (h1 k q.1 q.2 (((W.endAt k).mem_source_map q).1 hq)).trans (congrArg (s k) ?_)
    have h4 : W.time ((W.endAt k).map q) = ε k * q.1 := W.isEndSystem.apply_map k q hq
    rw [h4, ← mul_assoc, W.sign_mul_self, one_mul]

/-- The norms of forms of all orders are closable. -/
private theorem isClosable_formSize (m : ℕ) : IsClosable W.formJet (W.formSize m) := by
  intro u hu
  have h0 : Tendsto (fun n => eLpNorm (u n).1 2 T.volume) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_zero_iff_enorm_tendsto_zero.1 hu.tendsto) (fun _ => zero_le) fun n => ?_
    exact (eLpNorm_enorm _).symm.trans_le (eLpNorm_orderSize_zero_le (u n))
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (MetricBundle.tendsto_eLpNorm_orderSize m (fun n => (u n).2.1.1)
      (fun n => eLpNorm_orderSize_ne_top W m (u n).2.2) h0 ?_)
  exact (ENNReal.tendsto_toReal_iff (fun n : ℕ × ℕ =>
    eLpNorm_orderSize_ne_top W m (u n.1 - u n.2).2.2) ENNReal.zero_ne_top).1 hu.tendsto_sub

/-- The norms of right sides of all orders are closable. -/
private theorem isClosable_valueSize (m : ℕ) : IsClosable W.valueClass (W.valueSize m) := by
  intro v hv
  have h0 : Tendsto (fun n => eLpNorm (v n).1 2 T.volume) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_enorm_tendsto_zero.1 hv.tendsto).congr fun n => ?_
    rw [Lp.enorm_def]
    refine eLpNorm_congr_enorm_ae ?_
    filter_upwards [toForm_valueClass (v n)] with x hx
    rw [← hx, toForm.enorm_map]
  refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (MetricBundle.tendsto_eLpNorm_orderSize m (fun n => (v n).2.1)
      (fun n => eLpNorm_orderSize_ne_top W m (v n).2.2.2) h0 ?_)
  exact (ENNReal.tendsto_toReal_iff (fun n : ℕ × ℕ =>
    eLpNorm_orderSize_ne_top W m (v n.1 - v n.2).2.2.2) ENNReal.zero_ne_top).1 hv.tendsto_sub

variable {P : Perturbation F} {A A₁ : M → FormSpace} {R : ℝ}
  {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hN : ∀ k, (N k).term.IsRegular) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (hB : ∀ k, (N k).term.IsCritical (B k)) (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hA : F.IsConnection A) (hd : A - A₁ ∈ W.decayingForms) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
include hN hP hB hA₁ hA₁B hd

/-- **The linearised equation between Sobolev completions** of the orders `k + 1` and `k`, with each
small weight. -/
theorem exists_isFredholm_completion : ∃ r > 0, ∀ φ (hφ : W.IsExponent r φ),
    (∀ w, F.IsConnection w → P.deriv A (fun x => Real.exp (φ x) • w x) =
      fun x => Real.exp (φ x) • P.deriv A w x) → ∀ k,
    ∃ (X Y : Type u) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (_ : NormedAddCommGroup Y) (_ : NormedSpace ℝ Y) (_ : CompleteSpace Y)
      (J : W.decayingForms →ₗ[ℝ] X) (J' : W.decayingValues →ₗ[ℝ] Y) (D : X →L[ℝ] Y),
        (DenseRange J ∧ ∀ w, ‖J w‖ = W.formSize (k + 1) w) ∧
        (DenseRange J' ∧ ∀ v, ‖J' v‖ = W.valueSize k v) ∧
        (∀ w v, weightedDeriv P hA hb hC hφ.toIsExponent (W.formJet w) = W.valueClass v →
          D (J w) = J' v) ∧ D.IsFredholm ∧
        D.toLinearMap.index = (P.sliceDeriv hA hb hC 0).toLinearMap.index ∧
        (Function.Surjective D ↔ Function.Surjective (P.sliceDeriv hA hb hC 0)) := by
  obtain ⟨r, hr, h⟩ := exists_isFredholm_weightedDeriv hA hb hC hN hP hB hA₁ hA₁B hd
  refine ⟨r, hr, fun φ hφ hPφ k => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h φ hφ hPφ
  have hL := isGaining hN hP hB hA₁ hA₁B hA hd hb hC
  obtain ⟨K, hK⟩ := exists_isTame_weightTerm (W := W) hφ.toIsExponent
    hφ.exists_orderSize_gradient_le k
  have h4 : weightedDeriv P hA hb hC hφ.toIsExponent = P.sliceDeriv hA hb hC 0 +
      -(T.weightTerm imaginarySymbol hφ.toIsExponent ∘L F.imaginaryForms.jetValue) :=
    sub_eq_add_neg _ _
  obtain ⟨K₁, hK₁⟩ := exists_valueSize_le hP hA₁ hA₁B hA hd hb hC k
  rw [← h2, ← h3]
  simp only [h4] at h1 ⊢
  exact hL.exists_isFredholm (K := K) (fun u => (hK u).elim fun v hv => ⟨-v, by
    rw [neg_apply, hv.1, map_neg], fun m hm => by rw [map_neg_eq_map]; exact hv.2 m hm⟩) h1
      (isClosable_formSize _) (isClosable_valueSize _)
      ⟨2, fun u => (norm_formJet_le u).trans (mul_le_mul_of_nonneg_left
        (hL.monotone_left (Nat.le_add_left 1 k) u) zero_le_two)⟩
      ⟨1, fun v => by
        rw [one_mul]
        exact (norm_valueClass_le v).trans (hL.monotone_right k.zero_le v)⟩ ⟨K₁, hK₁⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
