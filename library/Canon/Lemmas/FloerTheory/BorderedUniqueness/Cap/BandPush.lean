/-
Continuous pushes along the fibres of band coordinates.
-/
import Canon.Lemmas.FloerAnalysis.ISO.BandJump

/-!
# Pushes along fibres

A periodic continuous change of the height that fixes heights of modulus at least a half moves the
points of a band system along their fibres and fixes all other points, continuously.

## Main definitions

* `FloerAnalysis.bandPush`: the push.

## Main results

* `FloerAnalysis.IsBandSystem.continuous_bandPush`: it is continuous.
-/

open scoped Topology Real
open Set Filter Function

noncomputable section

namespace FloerAnalysis

variable {S ι : Type*} [TopologicalSpace S]

open Classical in
/-- The push by `φ`: on the band `i` the map `G i (s, t) ↦ G i (s, φ i (s, t))`, the identity off
the bands. -/
def bandPush (G : ι → ℝ × ℝ → S) (φ : ι → ℝ × ℝ → ℝ) (x : S) : S :=
  if h : ∃ q : ι × ℝ × ℝ, q.2 ∈ bandStrip ∧ G q.1 q.2 = x then
    G h.choose.1 (h.choose.2.1, φ h.choose.1 h.choose.2)
  else x

omit [TopologicalSpace S] in
/-- The push fixes the points off the bands. -/
theorem bandPush_of_notMem {G : ι → ℝ × ℝ → S} (φ : ι → ℝ × ℝ → ℝ) {x : S}
    (hx : ∀ i, ∀ p ∈ bandStrip, G i p ≠ x) : bandPush G φ x = x :=
  dif_neg fun ⟨q, hq, hqx⟩ => hx q.1 q.2 hq hqx

namespace IsBandSystem

variable {G : ι → ℝ × ℝ → S} (hG : IsBandSystem G) {φ : ι → ℝ × ℝ → ℝ}
  (hper : ∀ i t, Periodic (fun s => φ i (s, t)) (2 * π))

include hG hper

/-- The push in band coordinates. -/
theorem bandPush_apply {i : ι} {p : ℝ × ℝ} (hp : p ∈ bandStrip) :
    bandPush G φ (G i p) = G i (p.1, φ i p) := by
  have h : ∃ q : ι × ℝ × ℝ, q.2 ∈ bandStrip ∧ G q.1 q.2 = G i p := ⟨(i, p), hp, rfl⟩
  obtain ⟨hi, h2, k, hk⟩ := hG.eq_of_apply_eq _ _ _ _ h.choose_spec.1 hp h.choose_spec.2
  rw [bandPush, dif_pos h]
  generalize h.choose = q at hi h2 hk ⊢
  obtain ⟨j, s, t⟩ := q
  obtain rfl : j = i := hi
  obtain ⟨s', t'⟩ := p
  obtain rfl : t = t' := h2
  simp only at hk ⊢
  obtain rfl : s = s' + k * (2 * π) := by linarith
  have h1 : φ j (s' + k * (2 * π), t) = φ j (s', t) := (hper j t).int_mul k s'
  rw [h1]
  exact (hG.periodic j _).int_mul k s'

/-- The push is continuous. -/
theorem continuous_bandPush [T2Space S] [Finite ι] (hφ : ∀ i, Continuous (φ i))
    (hfix : ∀ i p, 1 / 2 ≤ |p.2| → φ i p = p.2) : Continuous (bandPush G φ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : ∃ i, ∃ p ∈ bandStrip, G i p = x
  · obtain ⟨i, p, hp, rfl⟩ := hx
    intro N hN
    rw [hG.bandPush_apply hper hp] at hN
    have hc : Continuous fun q : ℝ × ℝ => G i (q.1, φ i q) :=
      (hG.continuous i).comp (continuous_fst.prodMk (hφ i))
    obtain ⟨O, hO, hOo, hpO⟩ :=
      _root_.mem_nhds_iff.1 (inter_mem (hc.continuousAt.preimage_mem_nhds hN)
        ((isOpen_univ.prod isOpen_Ioo).mem_nhds hp))
    rw [Filter.mem_map]
    refine mem_of_superset ((hG.isOpen_image i O hOo fun q hq => (hO hq).2).mem_nhds
      ⟨p, hpO, rfl⟩) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_preimage, hG.bandPush_apply hper (hO hq).2]
    exact (hO hq).1
  · push Not at hx
    set Z : Set S := ⋃ i, G i '' (Icc 0 (2 * π) ×ˢ Icc (-(1 / 2)) (1 / 2))
    have hZ : IsClosed Z := isClosed_iUnion_of_finite fun i =>
      ((isCompact_Icc.prod isCompact_Icc).image (hG.continuous i)).isClosed
    have hxZ : x ∉ Z := by
      intro h
      obtain ⟨i, q, ⟨-, hq⟩, he⟩ := mem_iUnion.1 h
      exact hx i q ⟨mem_univ _, by linarith [hq.1], by linarith [hq.2]⟩ he
    refine continuousAt_id.congr (eventually_of_mem (hZ.isOpen_compl.mem_nhds hxZ) fun y hy => ?_)
    by_cases hy' : ∃ i, ∃ q ∈ bandStrip, G i q = y
    · obtain ⟨i, q, hq, rfl⟩ := hy'
      rw [hG.bandPush_apply hper hq, hfix i q (le_of_not_gt fun h => hy ?_)]
      · rfl
      · obtain ⟨θ, hθ, he⟩ := (hG.periodic i q.2).exists_mem_Ico₀ Real.two_pi_pos q.1
        exact mem_iUnion.2 ⟨i, (θ, q.2), ⟨Ico_subset_Icc_self hθ, abs_le.1 h.le⟩, he.symm⟩
    · push Not at hy'
      exact (bandPush_of_notMem φ hy').symm

end IsBandSystem

end FloerAnalysis

end
