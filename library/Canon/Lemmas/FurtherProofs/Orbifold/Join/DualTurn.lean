/-
The automorphism of a bundle over an orbifold which is dual to a surface.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.MarkAt
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SignedConjugation
import Canon.Lemmas.FurtherProofs.Orbifold.Join.CollarSection

/-!
# The automorphism dual to a surface

Let a surface with a collar lie in an orbifold, and let `ξ` be a section of imaginary units over the
surface.  The rotations about the axis `ξ`, which make a full turn across the collar, are an
automorphism of the bundle over the orbifold.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsCoveredAt.isSmoothAt`: sections which correspond.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isBundleMap_conj_of_sign`: conjugations by
  sections up to a sign.
* `FurtherProofs.Orbifold.Join.exists_isTurn_dual`: **the automorphism**.
* `FurtherProofs.Orbifold.Join.exists_mem_gaugeGroup_dual`: its square.
-/

open scoped Quaternion Topology
open Set

namespace FurtherProofs.Orbifold

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}

/-- Smooth sections are carried to smooth ones. -/
theorem MetricBundle.IsCoveredAt.isSmoothAt {f : X' → X} {U : X' → V ≃ₗᵢ[ℝ] V} {x : X'}
    (h : F'.IsCoveredAt F f U x) {s : X → V} (hs : F.IsSmoothAt s (f x)) :
    F'.IsSmoothAt (fun y => (U y).symm (s (f y))) x := by
  obtain ⟨j, hx, hj, -, h1⟩ := h
  rw [← hj.self_of_nhds] at hs
  refine (h1.isFibreMap.isSmoothAt hx hs).congr_of_eventuallyEq ?_
  filter_upwards [hj] with y hy
  rw [hy]
  rfl

/-- Isomorphisms carry conjugations to conjugations. -/
private theorem apply_eq_conj_iff {m : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ p q, m (p * q) = m p * m q)
    {r p q : ℍ[ℝ]} (hr : ‖r‖ = 1) :
    m p = r * m q * r⁻¹ ↔ p = m.symm r * q * (m.symm r)⁻¹ := by
  have h0 : r ≠ 0 := norm_ne_zero_iff.1 (by simp [hr])
  rw [eq_mul_inv_iff_mul_eq₀ h0, eq_mul_inv_iff_mul_eq₀ (by simpa),
    ← m.injective.eq_iff (a := p * m.symm r), hm, hm, m.apply_symm_apply]

private theorem symm_eq_one {m : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hm : ∀ p q, m (p * q) = m p * m q) :
    m.symm 1 = 1 := by
  have h1 := hm 1 (m.symm 1)
  rw [one_mul, m.apply_symm_apply, mul_one] at h1
  exact m.injective ((m.apply_symm_apply 1).trans h1)

variable {Q : QuaternionBundle T} {Q' : QuaternionBundle T'} {f : X' → X}
  {m : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hf : ∀ x, Q'.IsCoveredAt Q.toMetricBundle f m x)
  (hm : ∀ x p q, m x (p * q) = m x p * m x q) {r : X → ℍ[ℝ]}
  (h : ∀ x, (∀ᶠ z in 𝓝 (f x), Q.IsSmoothAt r z) ∨ ∀ᶠ z in 𝓝 (f x), r z = 1 ∨ r z = -1)
include hf hm h

/-- Unit quaternions which near each point are smooth, or real, are carried to such ones. -/
private theorem eventually_symm (x : X') :
    (∀ᶠ z in 𝓝 x, Q'.IsSmoothAt (fun z => (m z).symm (r (f z))) z) ∨
      ∀ᶠ z in 𝓝 x, (m z).symm (r (f z)) = 1 ∨ (m z).symm (r (f z)) = -1 := by
  refine (h x).imp (fun h => ?_) fun h => ?_
  · filter_upwards [(hf x).continuousAt.eventually h] with z hz using (hf z).isSmoothAt hz
  · filter_upwards [(hf x).continuousAt.eventually h] with z hz
    obtain hz | hz := hz <;> simp [hz, symm_eq_one (hm z)]

/-- **Conjugations by unit quaternions** on `X`, which near each point are smooth or real, over an
orbifold `X'` which lies in `X`. -/
theorem QuaternionBundle.exists_isBundleMap_conj_of_sign (h1 : ∀ x, ‖r x‖ = 1) :
    ∃ U b, Q'.IsBundleMap Q' (.refl X') U 1 b ∧
      ∀ x q, m x (U x q) = r (f x) * m x q * (r (f x))⁻¹ := by
  obtain ⟨U, b, hU, h2⟩ := exists_isBundleMap_of_sign (F := Q')
    (fun x => ((m x).symm.norm_map _).trans (h1 _)) (eventually_symm hf hm h)
  exact ⟨U, b, hU, fun x q => (apply_eq_conj_iff (hm x) (h1 _)).2 (h2 x q)⟩

end

namespace Join

variable {S Y : Type*} [TopologicalSpace S] [TopologicalSpace Y] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [OrbifoldSpace I Y] {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [OrbifoldSpace I' S]
  {n : ℕ} {T : MetricFrame I Y (n + 1)} {TS : MetricFrame I' S n} {G : QuaternionBundle TS}
  {F : QuaternionBundle T} {ξ : S → ℍ[ℝ]}

/-- Off the middle of the collar the unit quaternions are real. -/
private theorem collarRotor_eq_or {w : OpenPartialHomeomorph (ℝ × S) Y} {y : Y}
    (hy : y ∉ w '' (Icc (-1) 1 ×ˢ univ)) : collarRotor w ξ y = 1 ∨ collarRotor w ξ y = -1 := by
  by_cases hyw : y ∈ w.target
  · obtain ⟨p, hp, rfl⟩ := w.image_source_eq_target ▸ hyw
    rcases le_or_gt p.1 (-1) with h1 | h1
    · exact .inl (collarRotor_eq_one hp h1)
    · exact .inr (collarRotor_eq_neg_one hp (le_of_not_gt fun h2 =>
        hy ⟨p, ⟨⟨h1.le, h2.le⟩, mem_univ _⟩, rfl⟩))
  · exact .inl (if_neg hyw)

variable [T2Space Y] [CompactSpace S] {w : OpenPartialHomeomorph (ℝ × S) Y} (hs : w.source = univ)
  (hw : G.cylinder.AgreesAlong F.toMetricBundle w) (hξ : G.IsSmooth ξ)
include hs hw hξ

/-- Near each point the unit quaternions are smooth, or they are real. -/
private theorem eventually_collarRotor (y : Y) :
    (∀ᶠ z in 𝓝 y, F.IsSmoothAt (collarRotor w ξ) z) ∨
      ∀ᶠ z in 𝓝 y, collarRotor w ξ z = 1 ∨ collarRotor w ξ z = -1 := by
  by_cases hy : y ∈ w.target
  · refine .inl ?_
    filter_upwards [w.open_target.mem_nhds hy] with z hz using isSmoothAt_collarRotor hw hξ hz
  · have hK : IsClosed (w '' (Icc (-1) 1 ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (w.continuousOn.mono (hs ▸ subset_univ _))).isClosed
    refine .inr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds (x := y) (by
      rintro ⟨p, -, h2⟩
      exact hy (h2 ▸ w.map_source (hs ▸ mem_univ p)))] with z hz using collarRotor_eq_or hz

variable (h1 : ∀ s, ‖ξ s‖ = 1 ∧ (ξ s).re = 0) {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  {T' : MetricFrame I X (n + 1)} {F' : QuaternionBundle T'} {y : X → Y}
  {m : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hy : ∀ x, F'.IsCoveredAt F.toMetricBundle y m x)
  (hm : ∀ x p q, m x (p * q) = m x p * m x q)
include h1 hy hm

/-- **The automorphism dual to a surface**, over an orbifold `X` which lies in `Y`. -/
theorem exists_isTurn_dual [CompactSpace X] :
    ∃ U b, F'.IsTurn F' U b ∧
      ∀ x q, m x (U x q) = collarRotor w ξ (y x) * m x q * (collarRotor w ξ (y x))⁻¹ := by
  obtain ⟨U, b, hU, h⟩ := QuaternionBundle.exists_isBundleMap_conj_of_sign hy hm
    (fun x => eventually_collarRotor hs hw hξ (y x)) (norm_collarRotor h1)
  exact ⟨U, b, hU.isTurn, h⟩

/-- **The square of this automorphism** makes two full turns, so it is a gauge transformation. -/
theorem exists_mem_gaugeGroup_dual {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x q, m x (U x q) = collarRotor w ξ (y x) * m x q * (collarRotor w ξ (y x))⁻¹) :
    ∃ v ∈ F'.gaugeGroup, ∀ x q, U x (U x q) = v x * q * (v x)⁻¹ := by
  refine ⟨_, QuaternionBundle.mul_self_mem_gaugeGroup (F := F')
    (fun x => ((m x).symm.norm_map _).trans (norm_collarRotor h1 _))
    (eventually_symm hy hm fun x => eventually_collarRotor hs hw hξ (y x)), fun x q => ?_⟩
  have h2 (q : ℍ[ℝ]) := (apply_eq_conj_iff (hm x) (norm_collarRotor h1 _)).1 (hU x q)
  rw [h2, h2, mul_inv_rev]
  simp only [mul_assoc]

end Join

end FurtherProofs.Orbifold
