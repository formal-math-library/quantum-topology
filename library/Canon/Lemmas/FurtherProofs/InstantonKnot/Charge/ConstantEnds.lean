/-
Connections which are constant on cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.EndClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Cobordism
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FiniteEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Flux

/-!
# Connections which are constant far out

On a four-manifold with cylindrical ends there are connections which do not depend on the time far
out and have given slices there.  The difference of the charges of two of them is the sum of the
differences of the values of the Chern-Simons function at the slices.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.chernSimonsDifference`: the difference of the
  values of the Chern-Simons function.

## Main results

* `FurtherProofs.InstantonKnot.IsEndSystem.exists_isConnection_map_eq`: connections with given
  slices far out.
* `FurtherProofs.InstantonKnot.IsEndSystem.charge_sub_charge_eq_sum`: the charges.
* `FurtherProofs.InstantonKnot.SliceDatum.exists_isConnection_cylinder`,
  `FurtherProofs.InstantonKnot.SliceDatum.charge_eq`: the same on a cylinder.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {T : MetricFrame I N 3} {F : QuaternionBundle T}
  {a b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

variable (F a b) in
/-- The difference of the values of the Chern-Simons function at the connections `b` and `a`. -/
def QuaternionBundle.chernSimonsDifference [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
    [BorelSpace N] : ℝ :=
  (2 * Real.pi ^ 2)⁻¹ * ∫ y, F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => b)
    (0, y) 0 ∂T.volume

/-- The transgression form of connections which do not depend on the time does not depend on it
either. -/
private theorem transgression_pathForm_zero [I.Boundaryless] (ha : F.IsConnection a)
    (hb : F.IsConnection b) (t : ℝ) (y : N) :
    F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => b) (t, y) 0 =
      F.cylinder.transgression (pathForm fun _ => a) (pathForm fun _ => b) (0, y) 0 := by
  have h {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnection a) (s : ℝ) (i j : Fin 3) :
      F.cylinder.curvature (pathForm fun _ => a) i.succ j.succ (s, y) = F.curvature a i j y :=
    F.curvature_cylinder_succ (ha.path.isConnection_pathForm.1.isDiffAt _) i j
  simp only [QuaternionBundle.transgression, PropertyP.wedgeField, Fin.cons_zero, h ha, h hb]
  rfl

end Slice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {τ : M → ℝ} {Φ : κ → F.End J} {A B : M → FormSpace}
  {a b : ∀ k, (Φ k).toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {R : ℝ}

namespace QuaternionBundle.End

variable (e : F.End J) {b : e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hb : ∀ t y, R < e.toEnd.sign * t → A (e.toEnd.map (t, y)) = liftForm (b y))
  {p : ℝ × e.toEnd.Slice}
include hb

/-- A connection on an end where it does not depend on the time. -/
theorem comp_map_eventuallyEq (hp : R < e.toEnd.sign * p.1) :
    A ∘ e.toEnd.map =ᶠ[𝓝 p] pathForm fun _ => b := by
  filter_upwards [(isOpen_lt (continuous_const (y := R))
    (continuous_const.mul continuous_fst)).mem_nhds hp] with q hq using hb q.1 q.2 hq

/-- Its curvature. -/
private theorem curvature_map_eq [FiniteDimensional ℝ E] [BoundarylessManifold I M] [J.Boundaryless]
    (hA : F.IsConnection A) (hp : p ∈ e.toEnd.map.source) (hR : R < e.toEnd.sign * p.1)
    (i j : Fin 4) : F.curvature A i j (e.toEnd.map p) =
      e.bundle.cylinder.curvature (pathForm fun _ => b) i j p :=
  (QuaternionBundle.curvature_comp (F' := e.bundle.cylinder) e.isIdentification hp
    (hA.1.isDiffAt _) i j).symm.trans (curvature_congr (e.comp_map_eventuallyEq hb hR) i j)

end QuaternionBundle.End

namespace IsEndSystem

variable (h : IsEndSystem τ fun k => (Φ k).toEnd)
include h

/-- **Connections with given slices far out.** -/
theorem exists_isConnection_map_eq [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    [J.Boundaryless] (ha : ∀ k, (Φ k).bundle.IsConnection (a k)) :
    ∃ A, F.IsConnection A ∧ ∀ k t y, 1 < (Φ k).toEnd.sign * t →
      A ((Φ k).toEnd.map (t, y)) = liftForm (a k y) := by
  obtain ⟨v, hv⟩ := h.exists_map_eq_apply fun k p => liftForm (a k p.2)
  have hs : ∀ x, 0 < τ x → F.forms.IsSmoothAt v x ∧ ∀ i, (v x i).re = 0 := fun x hx => by
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hx
    refine ⟨((Φ k).isIdentification.forms.isSmoothAt_comp_iff hp).1
      (((ha k).path.isConnection_pathForm.1.isSmoothAt p).congr_of_eventuallyEq ?_), ?_⟩
    · filter_upwards [(Φ k).toEnd.map.open_source.mem_nhds hp] with q hq using hv k q hq
    · rw [hv k p hp]
      exact (ha k).path.isConnection_pathForm.2 p
  refine ⟨fun x => Real.smoothTransition (2 * τ x - 1) • v x, ⟨MetricBundle.isSmooth_iff.2
    fun x => ?_, fun x i => ?_⟩, fun k t y ht => ?_⟩
  · rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt h.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [show τ y < 1 / 2 from hy]), zero_smul,
        Pi.zero_apply]
    · refine (hs x (by linarith)).1.smul (Real.smoothTransition.contDiff.contMDiff.comp
        ((contMDiff_const.mul h.contMDiff).sub contMDiff_const)).contMDiffAt
  · rcases lt_or_ge (τ x) (1 / 2) with hx | hx
    · simp [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * τ x - 1 ≤ 0)]
    · simp [(hs x (by linarith)).2 i]
  · have hp : (t, y) ∈ (Φ k).toEnd.map.source := ((Φ k).toEnd.mem_source_map _).2
      (zero_lt_one.trans ht)
    have h1 := h.apply_map k (t, y) hp
    beta_reduce
    rw [h1, hv k _ hp, Real.smoothTransition.one_of_one_le (by linarith), one_smul]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]

omit [SigmaCompactSpace M] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- The density of the charge vanishes where the connection does not depend on the time. -/
theorem chargeDensity_eq_zero (hA : F.IsConnection A)
    (ha : ∀ k, (Φ k).bundle.IsConnection (a k)) (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t →
      A ((Φ k).toEnd.map (t, y)) = liftForm (a k y)) {x : M} (hx : max 0 R < τ x) :
    F.chargeDensity A x = 0 := by
  obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq ((le_max_left _ _).trans_lt hx)
  rw [h.apply_map k p hp] at hx
  rw [← QuaternionBundle.chargeDensity_comp (F' := (Φ k).bundle.cylinder) (Φ k).isIdentification hp
    (hA.1.isDiffAt _), QuaternionBundle.chargeDensity_congr
      ((Φ k).comp_map_eventuallyEq (hAa k) ((le_max_right _ _).trans_lt hx))]
  obtain ⟨K, -, hK⟩ := (ha k).exists_energyDensity_pathForm_le
  exact (hK p).1

omit [SigmaCompactSpace M] in
/-- So it is integrable. -/
theorem integrable_chargeDensity (hA : F.IsConnection A) (ha : ∀ k, (Φ k).bundle.IsConnection (a k))
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t → A ((Φ k).toEnd.map (t, y)) = liftForm (a k y)) :
    Integrable (F.chargeDensity A) T.volume :=
  (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (h.isCompact_le (max 0 R)) fun _ hx =>
      h.chargeDensity_eq_zero hA ha hAa (not_le.1 hx))

/-- **The charges of connections which are constant far out.** -/
theorem charge_sub_charge_eq_sum [Fintype κ] (hA : F.IsConnection A) (hB : F.IsConnection B)
    (ha : ∀ k, (Φ k).bundle.IsConnection (a k)) (hb : ∀ k, (Φ k).bundle.IsConnection (b k))
    (hAa : ∀ k t y, R < (Φ k).toEnd.sign * t →
      A ((Φ k).toEnd.map (t, y)) = liftForm (a k y))
    (hBb : ∀ k t y, R < (Φ k).toEnd.sign * t →
      B ((Φ k).toEnd.map (t, y)) = liftForm (b k y)) :
    F.charge B - F.charge A =
      ∑ k, (Φ k).toEnd.sign * (Φ k).bundle.chernSimonsDifference (a k) (b k) := by
  have h1 := h.sum_flux_eq_integral_divergence (R := max 0 R)
    (QuaternionBundle.isSmooth_transgression hA hB) (fun x hx => by
      rw [QuaternionBundle.divergence_transgression hA hB, h.chargeDensity_eq_zero hA ha hAa hx,
        h.chargeDensity_eq_zero hB hb hBb hx, sub_zero])
    (c := fun k => ∫ y, (Φ k).bundle.cylinder.transgression (pathForm fun _ => a k)
      (pathForm fun _ => b k) (0, y) 0 ∂(Φ k).toEnd.frame.volume) fun k t ht => by
    have ht' := max_lt_iff.1 (max_lt_iff.1 ht).2
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hp : (t, y) ∈ (Φ k).toEnd.map.source := ((Φ k).toEnd.mem_source_map _).2 ht'.1
    have h2 (i j : Fin 4) := (Φ k).curvature_map_eq (hAa k) hA hp ht'.2 i j
    have h3 (i j : Fin 4) := (Φ k).curvature_map_eq (hBb k) hB hp ht'.2 i j
    beta_reduce
    rw [← transgression_pathForm_zero (ha k) (hb k) t y, QuaternionBundle.transgression,
      QuaternionBundle.transgression, hAa k t y ht'.2, hBb k t y ht'.2]
    simp only [h2, h3]
    rfl
  rw [funext (QuaternionBundle.divergence_transgression hA hB), integral_sub
    (h.integrable_chargeDensity hB hb hBb) (h.integrable_chargeDensity hA ha hAa)] at h1
  rw [QuaternionBundle.charge, QuaternionBundle.charge, ← mul_sub, ← h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [QuaternionBundle.chernSimonsDifference, mul_left_comm]

end IsEndSystem

namespace SliceDatum

variable [J.Boundaryless] (N : SliceDatum J) {b b' : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hb : N.bundle.IsConnection b) (hb' : N.bundle.IsConnection b')
include hb hb'

/-- Connections on a cylinder with given limits. -/
theorem exists_isConnection_cylinder : ∃ A, N.bundle.cylinder.IsConnection A ∧
    (∀ t y, t < -2 → A (t, y) = liftForm (b y)) ∧ ∀ t y, 2 < t → A (t, y) = liftForm (b' y) := by
  obtain ⟨A, hA, h⟩ := N.cylinder.isEndSystem.exists_isConnection_map_eq (Φ := N.cylinder.toEnd)
    (a := Sum.rec (fun _ => b) fun _ => b') (Sum.rec (fun _ => hb) fun _ => hb')
  refine ⟨A, hA, fun t y ht => ?_, fun t y ht => ?_⟩
  · have h1 : A (t + 1 + -1, y) = liftForm (b y) :=
      h (.inl 0) (t + 1) y (show 1 < -1 * (t + 1) by linarith)
    rwa [add_neg_cancel_right] at h1
  · have h1 : A (t - 1 + 1, y) = liftForm (b' y) :=
      h (.inr 0) (t - 1) y (show 1 < 1 * (t - 1) by linarith)
    rwa [sub_add_cancel] at h1

/-- **The charge of a connection on a cylinder** which is constant far out is the difference of the
values of the Chern-Simons function at its limits. -/
theorem charge_eq {A : ℝ × N.Slice → FormSpace} (hA : N.bundle.cylinder.IsConnection A)
    (hAb : ∀ t y, t < -R → A (t, y) = liftForm (b y))
    (hAb' : ∀ t y, R < t → A (t, y) = liftForm (b' y)) :
    N.bundle.cylinder.charge A =
      N.bundle.chernSimonsDifference 0 b' - N.bundle.chernSimonsDifference 0 b := by
  have h0 : N.bundle.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩
  have hR := le_abs_self R
  have h1 := N.cylinder.isEndSystem.charge_sub_charge_eq_sum (Φ := N.cylinder.toEnd) (R := |R|)
    (a := Sum.rec (fun _ => 0) fun _ => 0) (b := Sum.rec (fun _ => b) fun _ => b')
    h0.path.isConnection_pathForm hA (Sum.rec (fun _ => h0) fun _ => h0)
    (Sum.rec (fun _ => hb) fun _ => hb') (Sum.rec (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)
    (Sum.rec (fun _ t y ht => hAb (t + -1) y (by linarith [show |R| < -1 * t from ht]))
      fun _ t y ht => hAb' (t + 1) y (by linarith [show |R| < 1 * t from ht]))
  obtain ⟨K, -, hK⟩ := h0.exists_energyDensity_pathForm_le
  have h2 : N.bundle.cylinder.charge (pathForm fun _ => 0) = 0 := by
    rw [QuaternionBundle.charge, funext fun p => (hK p).1, integral_zero, mul_zero]
  rw [h2, sub_zero, Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at h1
  refine h1.trans ?_
  show -1 * N.bundle.chernSimonsDifference 0 b + 1 * N.bundle.chernSimonsDifference 0 b' = _
  ring

end SliceDatum

end FurtherProofs.InstantonKnot
