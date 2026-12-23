/-
Surfaces which separate a three-orbifold, and the automorphisms which are dual to surfaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.CarriedGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.Orbifold.Join.DualTurn
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Composites
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.RotationLift

/-!
# Surfaces which separate

A surface with a collar in a three-orbifold has a dual automorphism of the bundle: across the collar
the rotations about an axis make a full turn.  If the surface separates, then this is a gauge
transformation, as the unit quaternions of the rotations extend by `1` to one side and by `-1` to
the other side.  If it does not separate, then it is not.

## Main results

* `FurtherProofs.Orbifold.Join.not_isInner_dual`: **surfaces which do not separate**.
* `FurtherProofs.Orbifold.Join.exists_symmetries_dual`: **surfaces which separate**.
-/

open scoped Manifold Quaternion Topology
open Set Function
open FurtherProofs.InstantonKnot (formMap_one_apply map_inv_of_map_mul)

noncomputable section

namespace FurtherProofs.Orbifold.Join

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] [OrbifoldSpace (𝓡 2) S]
  [OrbifoldSpace (𝓡 3) Y] {T : MetricFrame (𝓡 3) Y 3} {TS : MetricFrame (𝓡 2) S 2}
  {G : QuaternionBundle TS} {F : QuaternionBundle T} {w : OpenPartialHomeomorph (ℝ × S) Y}
  {ξ : S → ℍ[ℝ]} {N : SliceDatum (𝓡 3)} {y : N.Slice → Y} {m : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

variable (hs : w.source = univ) (hw : G.cylinder.AgreesAlong F.toMetricBundle w)
  (hξ : G.IsSmooth ξ) (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0)
  (hy : ∀ x, N.bundle.IsCoveredAt F.toMetricBundle y m x)
  (hm : ∀ x p q, m x (p * q) = m x p * m x q)
include hs hw hξ h1 hy hm

/-- **A surface which does not separate** the slice gives an automorphism which is no gauge
transformation. -/
theorem not_isInner_dual [ConnectedSpace S] (hyi : Injective y) (hwy : ∀ p, w p ∈ range y)
    (hc : IsPreconnected {x | ∀ p, w p = y x → 1 < |p.1|}) {U : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : N.bundle.IsTurn N.bundle U b)
    (hU : ∀ x q, m x (U x q) = collarRotor w ξ (y x) * m x q * (collarRotor w ξ (y x))⁻¹) :
    ¬h.IsInner := by
  rintro ⟨v, hv, hvU⟩
  obtain ⟨s⟩ : Nonempty S := inferInstance
  have h0 := QuaternionBundle.ne_zero_of_mem_gaugeGroup hv
  -- the gauge transformation is the rotation, up to signs
  let r (x : N.Slice) : ℍ[ℝ] := (m x).symm (collarRotor w ξ (y x))
  have hr1 (x : N.Slice) : ‖r x‖ = 1 := by simp [r, norm_collarRotor h1]
  have hr (x : N.Slice) : v x = r x ∨ v x = -r x := by
    refine PropertyP.eq_or_eq_neg_of_forall_conj (hv.2 x) (hr1 x) fun q => (m x).injective ?_
    have h2 : U x q = v x * q * (v x)⁻¹ := by
      refine (U x).symm.injective ?_
      rw [LinearIsometryEquiv.symm_apply_apply, hvU]
      simp [mul_assoc, h0 x]
    rw [← h2, hU, hm, hm, map_inv_of_map_mul (hm x)]
    simp [r]
  have hm1 (x : N.Slice) : (m x).symm 1 = 1 := by
    have h2 := hm x ((m x).symm 1) ((m x).symm 1)
    simp only [LinearIsometryEquiv.apply_symm_apply, mul_one] at h2
    exact (mul_eq_left₀ (show (m x).symm 1 ≠ 0 by simp)).1 ((m x).injective (by simp [h2]))
  have hD : IsDiscrete ({0, 2} : Set ℝ) := (toFinite _).isDiscrete
  have h2 {a : ℍ[ℝ]} (ha : ‖a‖ = 1) : ‖a + a‖ = 2 := by
    rw [← two_smul ℝ, norm_smul, ha, Real.norm_two, mul_one]
  have h3 {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (h : b = a ∨ b = -a) : ‖b + a‖ ∈ ({0, 2} : Set ℝ) := by
    rcases h with rfl | rfl
    exacts [.inr (h2 ha), .inl (by simp)]
  -- off the collar it is constant
  have hc1 {x : N.Slice} (hx : ∀ p, w p = y x → 1 < |p.1|) : v x = 1 ∨ v x = -1 := by
    have h4 : collarRotor w ξ (y x) = 1 ∨ collarRotor w ξ (y x) = -1 := by
      by_cases h5 : y x ∈ w.target
      · obtain ⟨p, hp, hpx⟩ := w.image_source_eq_target ▸ h5
        rw [← hpx]
        rcases lt_abs.1 (hx p hpx) with h6 | h6
        exacts [.inr (collarRotor_eq_neg_one hp h6.le), .inl (collarRotor_eq_one hp (by linarith))]
      · exact .inl (if_neg h5)
    rcases h4 with h4 | h4 <;> simpa [r, h4, hm1, or_comm] using hr x
  have hg := (MetricBundle.IsSmooth.add hv.1 QuaternionBundle.isSmooth_one).continuous_norm
  -- along a line across the collar the sign is constant
  have : Nonempty N.Slice := ⟨(hwy (0, s)).choose⟩
  obtain ⟨j, hj, hjy, -⟩ :=
    MetricBundle.exists_isCovered_of_isCoveredAt isOpen_univ hyi.injOn fun x _ => hy x
  have hγ (t : ℝ) : w (t, s) ∈ j.target := by
    obtain ⟨x, hx⟩ := hwy (t, s)
    rw [← hx, ← hjy]
    exact j.map_source (hj ▸ mem_univ x)
  let γ (t : ℝ) : N.Slice := j.symm (w (t, s))
  have hγy (t : ℝ) : y (γ t) = w (t, s) := (hjy _).symm.trans (j.right_inv (hγ t))
  have hγc : Continuous γ := j.continuousOn_symm.comp_continuous
    (w.continuousOn.comp_continuous (by fun_prop) fun t => hs ▸ mem_univ _) hγ
  have hf : Continuous fun t => ‖v (γ t) + r (γ t)‖ := continuous_iff_continuousAt.2 fun t =>
    ((hv.1.isSmoothAt _).add ((hy _).isSmoothAt (isSmoothAt_collarRotor hw hξ (by
      rw [hγy]
      exact w.map_source (hs ▸ mem_univ _))))).continuousAt_norm.comp hγc.continuousAt
  have h4 := isPreconnected_univ.constant_of_mapsTo hD hf.continuousOn
    (fun t _ => h3 (hr1 _) (hr _)) (mem_univ (-2)) (mem_univ 2)
  have h5 {t : ℝ} (ht : 1 < |t|) : γ t ∈ {x | ∀ p, w p = y x → 1 < |p.1|} := fun p hp => by
    rwa [w.injOn (hs ▸ mem_univ p) (hs ▸ mem_univ _) (hp.trans (hγy t))]
  have h6 := hc.constant_of_mapsTo hD hg.continuousOn (fun x hx => h3 norm_one (hc1 hx))
    (h5 (t := -2) (by norm_num)) (h5 (t := 2) (by norm_num))
  have h7 : r (γ (-2)) = 1 := by
    simp only [r, hγy]
    rw [collarRotor_eq_one (hs ▸ mem_univ _) (by norm_num), hm1]
  have h8 : r (γ 2) = -1 := by
    simp only [r, hγy]
    rw [collarRotor_eq_neg_one (hs ▸ mem_univ _) (by norm_num), map_neg, hm1]
  beta_reduce at h4 h6
  rw [h7, h8, h6] at h4
  rcases hc1 (h5 (t := 2) (by norm_num)) with h9 | h9 <;> rw [h9, h2 (by simp)] at h4 <;> simp at h4

/-- **A surface which separates** the slice, and is the boundary of `D`, gives a gauge
transformation. -/
theorem exists_symmetries_dual [CompactSpace S] [T2Space Y] {D : Set Y} (hD : IsOpen D)
    (hD' : IsOpen {x | x ∉ D ∧ ∀ s, w (0, s) ≠ x}) (hwD : ∀ t s, w (t, s) ∈ D ↔ 0 < t) :
    ∃ u : N.Symmetries Unit, ∀ x q,
      m x (u.turn () x q) = collarRotor w ξ (y x) * m x q * (collarRotor w ξ (y x))⁻¹ := by
  classical
  -- the unit quaternions of the rotations
  let V (z : Y) : ℍ[ℝ] := if z ∈ w.target then collarRotor w ξ z else if z ∈ D then -1 else 1
  have hV (z : Y) : ‖V z‖ = 1 ∧
      ∀ q, V z * q * (V z)⁻¹ = collarRotor w ξ z * q * (collarRotor w ξ z)⁻¹ := by
    by_cases hz : z ∈ w.target
    · rw [show V z = collarRotor w ξ z from if_pos hz]
      exact ⟨norm_collarRotor h1 z, fun _ => rfl⟩
    · rw [show V z = if z ∈ D then -1 else 1 from if_neg hz,
        show collarRotor w ξ z = 1 from if_neg hz]
      split_ifs <;> simp
  have hK : IsClosed (w '' Icc (-1) 1 ×ˢ univ) :=
    ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (w.continuousOn.mono (hs ▸ subset_univ _))).isClosed
  have hVK {z : Y} (hz : z ∉ w '' Icc (-1) 1 ×ˢ univ) : V z = if z ∈ D then -1 else 1 := by
    by_cases hz' : z ∈ w.target
    · obtain ⟨p, hp, rfl⟩ := w.image_source_eq_target ▸ hz'
      have h2 : 1 < |p.1| := lt_of_not_ge fun h2 => hz ⟨p, ⟨abs_le.1 h2, mem_univ _⟩, rfl⟩
      refine (if_pos hz').trans ?_
      rcases lt_abs.1 h2 with h3 | h3
      · rw [collarRotor_eq_neg_one hp h3.le, if_pos ((hwD p.1 p.2).2 (by linarith))]
      · rw [collarRotor_eq_one hp (by linarith), if_neg fun h4 => by linarith [(hwD p.1 p.2).1 h4]]
    · exact if_neg hz'
  have h1s := QuaternionBundle.isSmooth_one (Q := F)
  have hVs : F.IsSmooth V := MetricBundle.isSmooth_iff.2 fun z => by
    by_cases hz : z ∈ w.target
    · refine (isSmoothAt_collarRotor hw hξ hz).congr_of_eventuallyEq ?_
      filter_upwards [w.open_target.mem_nhds hz] with z hz using if_pos hz
    have h2 : ∀ᶠ z in 𝓝 z, V z = if z ∈ D then -1 else 1 := by
      have h3 : z ∉ w '' Icc (-1) 1 ×ˢ univ := by
        rintro ⟨p, -, rfl⟩
        exact hz (w.map_source (hs ▸ mem_univ p))
      filter_upwards [hK.isOpen_compl.mem_nhds h3] with z hz using hVK hz
    by_cases hzD : z ∈ D
    · refine ((h1s.const_smul (-1)).isSmoothAt z).congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds hzD, h2] with z h3 h4
      simp [h4, h3]
    · refine (h1s.isSmoothAt z).congr_of_eventuallyEq ?_
      filter_upwards [hD'.mem_nhds ⟨hzD, fun s h3 => hz (h3 ▸ w.map_source (hs ▸ mem_univ _))⟩, h2]
        with z h3 h4
      simp [h4, h3.1]
  let v (x : N.Slice) : ℍ[ℝ] := (m x).symm (V (y x))
  have hv : v ∈ N.bundle.gaugeGroup := ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (hy x).isSmoothAt (hVs.isSmoothAt _), fun x => by simp [v, (hV _).1]⟩
  obtain ⟨U, b, h, hU⟩ := exists_isTurn_dual hs hw hξ h1 hy hm
  have hvU (x : N.Slice) (q : ℍ[ℝ]) : (U x).symm q = (v x)⁻¹ * q * v x := by
    refine (U x).injective ((m x).injective ?_)
    rw [LinearIsometryEquiv.apply_symm_apply, hU, ← (hV _).2, hm, hm, map_inv_of_map_mul (hm x)]
    have h2 : V (y x) ≠ 0 := norm_ne_zero_iff.1 (by simp [(hV _).1])
    simp [v, mul_assoc, h2]
  refine ⟨⟨fun _ => U, fun _ => b, fun _ => h, fun _ => ⟨fun A hA x => PiLp.ext fun i => ?_,
    fun _ _ => ⟨v, hv, hvU⟩⟩⟩, hU⟩
  rw [← h.gaugeTransform_eq_carry hv hvU hA, N.term.toFun_gaugeTransform hA hv, formMap_one_apply,
    hvU]

end FurtherProofs.Orbifold.Join
