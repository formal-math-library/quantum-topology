/-
Flat connections on a line over a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.FlatEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.StaticGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.UniqueLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExistsBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms

/-!
# Flat connections on a line

A line over a three-orbifold is the cylinder with another metric, and its bundle is that of the
cylinder with the fibres identified anew.  Its flat connections are those of the slice.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_flat_of_slice`: they extend from the left
  end.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isGaugeEquivalent_of_flat`: they are given by
  their limits there.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_mem_automorphisms`: automorphisms extend
  from there.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap pathForm timeSlice)
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {K : SliceDatum J}
  {T : MetricFrame (𝓘(ℝ, ℝ).prod J) (ℝ × K.Slice) 4} {F : QuaternionBundle T}
  (W : F.Ends (Sum.elim (fun _ : Fin 1 => K) fun _ : Fin 1 => K)
    (Sum.elim (fun _ => -1) fun _ => 1))
  {U : ℝ × K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {r : ℝ} (hT : K.frame.cylinder.IsPositive T (.refl _))
  (hU : K.bundle.cylinder.toMetricBundle.IsCovered F.toMetricBundle (.refl _) U)
  (hUm : ∀ x p q, U x (p * q) = U x p * U x q)
  (hr : ∀ t y, t < -r → (W.endAt (.inl 0)).map (t, y) = (t, y) ∧ U (t, y) = .refl ℝ ℍ[ℝ])
include hr

/-- On the cylinder a flat connection is equivalent to its limit at the left end, which does not
depend on the time. -/
private theorem exists_static {B : ℝ × K.Slice → Matrix (Fin 4) (Fin 4) ℝ}
    {c : ℝ × K.Slice → FormSpace} (h : K.bundle.cylinder.IsBundleMap F (.refl _) U B c)
    (h1 : ∀ t < -max r 0, ∀ y, B (t, y) = 1 ∧ c (t, y) = 0) {A : ℝ × K.Slice → FormSpace}
    (hA : F.IsConnection A) (hA0 : ∀ i m p, F.curvature A i m p = 0)
    {x : ∀ k, (Sum.elim (fun _ : Fin 1 => K) (fun _ : Fin 1 => K) k).CriticalClass}
    (hx : A ∈ W.withLimits x) :
    ∃ X : {X // K.term.IsCritical X}, (⟦X⟧ : K.CriticalClass) = x (.inl 0) ∧
      K.bundle.cylinder.IsGaugeEquivalent (fun y => formMap (B y) (U y).symm (A y) + c y)
        (pathForm fun _ => X.1) := by
  set C := fun y => formMap (B y) (U y).symm (A y) + c y with hCdef
  have hC : K.bundle.cylinder.IsConnection C := h.isConnection rfl hA
  have hC0 (i m p) : K.bundle.cylinder.curvature C i m p = 0 :=
    h.curvature_eq_zero (mem_univ p) hA hA0 i m
  obtain ⟨w, hw, -, hw0⟩ := K.bundle.exists_temporalGauge hC
  have hD := hC.gaugeTransform hw
  set D := K.bundle.cylinder.gaugeTransform w C with hDdef
  have hDp := hD.isConnectionPath_timeSlice
  have hD1 : pathForm (timeSlice D) = D :=
    funext fun p => PiLp.ext (Fin.cases (hw0 p).symm fun _ => rfl)
  have hD0 (y : K.Slice) (t : ℝ) : HasDerivAt (fun s => timeSlice D s y) 0 t := by
    have h3 := MetricBundle.hasDerivAt_cylinder (p := (t, y)) (hDp.isSmooth.isDiffAt (t, y))
    refine h3.congr_deriv (h3.deriv.symm.trans (PiLp.ext fun i => ?_))
    refine (hDp.curvature_pathForm_zero (t, y) i).symm.trans ?_
    rw [hD1, hDdef, curvature_gaugeTransform (hC.1.isDiffAt _) (hw.1.isSmoothAt _)
      (ne_zero_of_mem_gaugeGroup hw _), hC0, mul_zero, zero_mul]
    rfl
  have hDt (t : ℝ) : timeSlice D t = timeSlice D 0 := funext fun y =>
    is_const_of_deriv_eq_zero (fun t => (hD0 y t).differentiableAt) (fun t => (hD0 y t).deriv) t 0
  obtain ⟨A₀, R, -, hn, hxR⟩ := hx
  obtain ⟨X, hX, hDX⟩ := (hxR (.inl 0)).exists_isGaugeEquivalent hn (hDp.isConnection 0).1
    (R' := max r 0) fun s hs => by
      have hs' : s < -max r 0 := by
        have h3 : max r 0 < -1 * s := hs
        linarith
      have h3 : (W.toEnd (.inl 0)).slice A s = timeSlice C s := funext fun y => by
        obtain ⟨h5, h6⟩ := hr s y (hs'.trans_le (neg_le_neg (le_max_left _ _)))
        have h7 : C (s, y) = A ((W.endAt (.inl 0)).map (s, y)) := by
          rw [h5]
          simp [hCdef, h1 s hs' y, h6]
        exact PiLp.ext fun i => (congrArg (fun v : FormSpace => v i.succ) h7).symm
      rw [h3, ← hDt s, hDdef, timeSlice_gaugeTransform hw.1]
      exact IsGaugeEquivalent.symm ⟨_, slice_mem_gaugeGroup hw s, rfl⟩
  obtain ⟨v, hv, hvX⟩ : K.bundle.IsGaugeEquivalent (timeSlice D 0) X.1 := hDX
  refine ⟨X, hX, w * fun p => v p.2, mul_mem hw (static_mem_gaugeGroup hv), ?_⟩
  rw [gaugeTransform_mul hw (static_mem_gaugeGroup hv)]
  funext p
  refine (gaugeTransform_static hv hw0 p.1 p.2).trans ?_
  rw [hDt, hvX]
  rfl

include hU hUm

/-- **Automorphisms extend** from the left end of a line. -/
theorem exists_mem_automorphisms {u : K.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hu : u ∈ K.bundle.automorphisms) :
    ∃ V ∈ F.automorphisms, ∀ t y, t < -r → V ((W.endAt (.inl 0)).map (t, y)) = u y := by
  obtain ⟨b, hb⟩ := hu
  refine ⟨_, conj_mem_automorphisms hU.symm rfl (fun x p q => (U x).injective (by simp [hUm]))
    ⟨_, hb.isTurn.cylinder.isBundleMap⟩, fun t y ht => ?_⟩
  refine LinearIsometryEquiv.ext fun q => ?_
  rw [(hr t y ht).1]
  show (U (t, y)).symm.symm (u y ((U (t, y)).symm q)) = u y q
  rw [(hr t y ht).2]
  rfl

include hT

/-- The map from the bundle of the cylinder is the identity at the left end. -/
private theorem exists_isBundleMap_eq : ∃ B b, K.bundle.cylinder.IsBundleMap F (.refl _) U B b ∧
    ∀ t < -max r 0, ∀ y, B (t, y) = 1 ∧ b (t, y) = 0 := by
  obtain ⟨B, b, h, h1⟩ := exists_isBundleMap hT hUm hU
  have hs : IsOpen {p : ℝ × K.Slice | p.1 < -max r 0} := isOpen_lt continuous_fst continuous_const
  have h2 {p : ℝ × K.Slice} (hp : p.1 < -max r 0) := hr p.1 p.2
    (hp.trans_le (neg_le_neg (le_max_left _ _)))
  refine ⟨B, b, h, fun t ht y => h1 _ hs (.of_forall_exists fun x hx => ⟨_,
    (W.endAt (.inl 0)).isIdentification, ((W.endAt (.inl 0)).mem_source_map x).2 ?_, ?_⟩)
      (fun x hx => (h2 hx).2) (t, y) ⟨mem_univ _, ht⟩⟩
  · have h3 : x.1 < -max r 0 := hx.2
    have h4 : (0 : ℝ) < -1 * x.1 := by linarith [le_max_right r 0]
    exact h4
  · filter_upwards [hs.mem_nhds hx.2] with z hz using (h2 hz).1.symm

/-- **Flat connections extend** from the left end of a line. -/
theorem exists_flat_of_slice {b : K.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : K.bundle.IsConnection b) (hb0 : ∀ i m y, K.bundle.curvature b i m y = 0) :
    ∃ A, F.IsConnection A ∧ (∀ i m p, F.curvature A i m p = 0) ∧
      ∃ b', K.bundle.IsConnection b' ∧ (∀ i m y, K.bundle.curvature b' i m y = 0) ∧
        ∃ R, ∀ t y, (t < -R → A ((W.endAt (.inl 0)).map (t, y)) = liftForm (b y)) ∧
          (R < t → A ((W.endAt (.inr 0)).map (t, y)) = liftForm (b' y)) := by
  obtain ⟨B, c, h, h1⟩ := exists_isBundleMap_eq W hT hU hUm hr
  have h2 := h.symm hT
  have h3 := hb.path.isConnection_pathForm
  have hA := h2.isConnection rfl h3
  have hA0 := fun i m p => h2.curvature_eq_zero (mem_univ p) h3
    (fun i m p => hb.curvature_pathForm_eq_zero hb0 i m p) i m
  obtain ⟨g, hg, hg1, hg2⟩ := W.exists_gaugeTransform_eq_liftForm hA (s := {.inr 0}) (R := 0)
    fun k _ p _ i m => hA0 i m _
  obtain ⟨b', hb', hb0', h4⟩ := hg2 (.inr 0) rfl
  refine ⟨_, hA.gaugeTransform hg, fun i m p => ?_, b', hb', hb0', max (max r 0) (1 / 4),
    fun t y => ⟨fun ht => ?_, fun ht => ?_⟩⟩
  · rw [curvature_gaugeTransform (hA.1.isDiffAt _) (hg.1.isSmoothAt _)
      (ne_zero_of_mem_gaugeGroup hg _), hA0, mul_zero, zero_mul]
  · have ht' : t < -max r 0 := ht.trans_le (neg_le_neg (le_max_left _ _))
    obtain ⟨h5, h6⟩ := hr t y (ht'.trans_le (neg_le_neg (le_max_left _ _)))
    have h7 : (W.endAt (.inl 0)).map (t, y) ∈ (W.endAt (.inl 0)).map.target :=
      (W.endAt (.inl 0)).map.map_source (((W.endAt (.inl 0)).mem_source_map (t, y)).2 (by
        have h8 : (0 : ℝ) < -1 * t := by linarith [le_max_right r 0]
        exact h8))
    refine (gaugeTransform_congr (w := 1) ?_).trans ?_
    · filter_upwards [(W.endAt (.inl 0)).map.open_target.mem_nhds h7] with z hz
      exact hg1 z fun k hk hz' => (W.isEndSystem.disjoint
        (show (.inl 0 : Fin 1 ⊕ Fin 1) ≠ k by rintro rfl; simp at hk)).le_bot ⟨hz, hz'⟩
    · rw [gaugeTransform_one, h5]
      simp [h1 t ht' y, h6, show pathForm (fun _ => b) (t, y) = liftForm (b y) from rfl]
  · exact h4 t y (by
      have h8 : max 0 (1 / 4) < 1 * t := by
        rw [one_mul]
        exact (max_le_max (le_max_right _ _) le_rfl).trans_lt ht
      exact h8)

/-- **Flat connections on a line** are given by their limits at the left end. -/
theorem isGaugeEquivalent_of_flat {A A' : ℝ × K.Slice → FormSpace}
    (hA : F.IsConnection A) (hA0 : ∀ i m p, F.curvature A i m p = 0) (hA' : F.IsConnection A')
    (hA0' : ∀ i m p, F.curvature A' i m p = 0)
    {x x' : ∀ k, (Sum.elim (fun _ : Fin 1 => K) (fun _ : Fin 1 => K) k).CriticalClass}
    (hx : A ∈ W.withLimits x) (hx' : A' ∈ W.withLimits x') (h : x (.inl 0) = x' (.inl 0)) :
    F.IsGaugeEquivalent A A' := by
  obtain ⟨B, c, hB, hB1⟩ := exists_isBundleMap_eq W hT hU hUm hr
  obtain ⟨X, hX, hAX⟩ := exists_static W hr hB hB1 hA hA0 hx
  obtain ⟨X', hX', hAX'⟩ := exists_static W hr hB hB1 hA' hA0' hx'
  obtain ⟨v, hv, hvX⟩ := Quotient.exact (hX.trans (h.trans hX'.symm))
  refine (hB.isGaugeEquivalent_iff hT rfl rfl).1 (hAX.trans (.trans ⟨_, static_mem_gaugeGroup hv,
    funext fun p => ?_⟩ hAX'.symm))
  exact (gaugeTransform_static hv (fun _ => rfl) p.1 p.2).trans
    (congrArg (fun b => liftForm (b p.2)) hvX)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
