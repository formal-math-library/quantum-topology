/-
A map to the circle that makes one turn across an annulus.
-/
import Canon.Lemmas.Topology.CircleDegree
import Mathlib.Tactic.FunProp

/-!
# One turn across an annulus

A map from a surface to the circle that is constant off an annulus and makes one turn across it has
non-zero degree on every circle that crosses the annulus once.

## Main results

* `FurtherNotions.KnotFloer.exists_turn`: the map.
* `FurtherNotions.KnotFloer.degree_ne_zero_of_turn`: its degree.
-/

open Set Function Filter
open scoped Topology Real

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **One turn across a band.**  A map to the circle which is constant off an annulus of a surface
and makes one turn across it. -/
theorem exists_turn {Y : Type*} [TopologicalSpace Y] [T2Space Y] {H : ℝ × ℝ → Y} {a b : ℝ}
    (hab : a < b) (hH : ContinuousOn H (univ ×ˢ Ioo a b))
    (hHo : ∀ O ⊆ univ ×ˢ Ioo a b, IsOpen O → IsOpen (H '' O))
    (hHp : ∀ t ∈ Ioo a b, Periodic (fun s => H (s, t)) (2 * π))
    (hHi : ∀ p ∈ univ ×ˢ Ioo a b, ∀ q ∈ univ ×ˢ Ioo a b, H p = H q → p.2 = q.2) :
    ∃ (u : C(Y, Circle)) (T : ℝ → ℝ), Continuous T ∧ (∀ t ≤ a, T t = 0) ∧
      (∀ t, b ≤ t → T t = 2 * π) ∧ (∀ p ∈ univ ×ˢ Ioo a b, u (H p) = Circle.exp (T p.2)) ∧
      ∀ y ∉ H '' (univ ×ˢ Ioo a b), u y = 1 := by
  classical
  set Q : Set (ℝ × ℝ) := univ ×ˢ Ioo a b
  have hQo : IsOpen Q := isOpen_univ.prod isOpen_Ioo
  set δ := (b - a) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ' : b - a = 3 * δ := by rw [hδ]; ring
  set T : ℝ → ℝ := fun t => 2 * π * max 0 (min 1 ((t - (a + δ)) / δ)) with hT
  have hTc : Continuous T := by fun_prop
  have hT0 : ∀ t ≤ a + δ, T t = 0 := fun t ht => by
    have : (t - (a + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
    simp only [hT]
    rw [max_eq_left ((min_le_right _ _).trans this), mul_zero]
  have hT1 : ∀ t, b - δ ≤ t → T t = 2 * π := fun t ht => by
    have : 1 ≤ (t - (a + δ)) / δ := (one_le_div hδ0).2 (by linarith)
    simp only [hT]
    rw [min_eq_left this, max_eq_right zero_le_one, mul_one]
  set u : Y → Circle := fun y => if h : ∃ p ∈ Q, H p = y then Circle.exp (T h.choose.2) else 1
  have huQ : ∀ p ∈ Q, u (H p) = Circle.exp (T p.2) := fun p hp => by
    have h : ∃ q ∈ Q, H q = H p := ⟨p, hp, rfl⟩
    refine (dif_pos h).trans ?_
    rw [hHi _ h.choose_spec.1 _ hp h.choose_spec.2]
  have hu1 : ∀ y ∉ H '' Q, u y = 1 := fun y hy => dif_neg fun ⟨p, hp, h⟩ => hy ⟨p, hp, h⟩
  set K := H '' (Icc 0 (2 * π) ×ˢ Icc (a + δ) (b - δ))
  have hsub : Icc 0 (2 * π) ×ˢ Icc (a + δ) (b - δ) ⊆ Q := fun p hp =>
    ⟨trivial, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hK : IsClosed K :=
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hH.mono hsub)).isClosed
  have huK : ∀ y ∉ K, u y = 1 := fun y hy => by
    by_cases hyQ : y ∈ H '' Q
    · obtain ⟨p, hp, rfl⟩ := hyQ
      rw [huQ p hp]
      rcases le_or_gt p.2 (a + δ) with h | h
      · rw [hT0 _ h, Circle.exp_zero]
      rcases le_or_gt (b - δ) p.2 with h' | h'
      · rw [hT1 _ h', Circle.exp_two_pi]
      refine absurd ?_ hy
      obtain ⟨s, hs, e⟩ := (hHp p.2 hp.2).exists_mem_Ico₀ Real.two_pi_pos p.1
      exact ⟨(s, p.2), ⟨⟨hs.1, hs.2.le⟩, h.le, h'.le⟩, e.symm⟩
    · exact hu1 y hyQ
  refine ⟨⟨u, continuous_iff_continuousAt.2 fun y => ?_⟩, T, hTc, fun t ht => hT0 t (by linarith),
    fun t ht => hT1 t (by linarith), huQ, hu1⟩
  by_cases hy : y ∈ K
  · obtain ⟨p, hp, rfl⟩ := hy
    have hpQ := hsub hp
    refine fun V hV => ?_
    have hc : ContinuousAt (fun q : ℝ × ℝ => Circle.exp (T q.2)) p := by fun_prop
    rw [huQ p hpQ] at hV
    obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem (hc hV) (hQo.mem_nhds hpQ))
    refine mem_map.2 (mem_of_superset
      ((hHo O (fun q hq => (hO hq).2) hOo).mem_nhds ⟨p, hpO, rfl⟩) ?_)
    rintro _ ⟨q, hq, rfl⟩
    rw [mem_preimage, huQ q (hO hq).2]
    exact (hO hq).1
  · exact continuousAt_const.congr (eventually_of_mem (hK.isOpen_compl.mem_nhds hy) fun y' hy' =>
      (huK y' hy').symm)

/-- A circle that crosses the band once has non-zero degree. -/
theorem degree_ne_zero_of_turn {Y : Type*} [TopologicalSpace Y] {u : C(Y, Circle)}
    {c m : Circle → Y} (hc : Topology.IsEmbedding c) (hm : Continuous m)
    (hr : range m ⊆ range c) {T : ℝ → ℝ} (hT : Continuous T) (hT' : T π = T (-π) + 2 * π)
    (hu : ∀ t ∈ Icc (-π) π, u (m (Circle.exp t)) = Circle.exp (T t)) :
    Circle.degree (u.comp ⟨c, hc.continuous⟩) ≠ 0 := by
  intro h0
  choose g hg using fun z => hr (mem_range_self z)
  have hgc : Continuous g := hc.isInducing.continuous_iff.2 (hm.congr fun z => (hg z).symm)
  have e : u.comp ⟨m, hm⟩ = (u.comp ⟨c, hc.continuous⟩).comp ⟨g, hgc⟩ :=
    ContinuousMap.ext fun z => congrArg u (hg z).symm
  obtain ⟨F, hF⟩ := Circle.exists_lift (u.comp ⟨m, hm⟩)
  have hper := Circle.lift_add_two_pi F.continuous hF (-π)
  rw [e, Circle.degree_comp, h0, zero_mul, Int.cast_zero, zero_mul, add_zero] at hper
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have : Nonempty (Icc (-π) π) := ⟨⟨π, hπ, le_rfl⟩⟩
  have : PreconnectedSpace (Icc (-π) π) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨k, hk⟩ := Circle.exists_int_of_exp_eq (A := Icc (-π) π) (F := fun t => F t)
    (G := fun t => T t) (by fun_prop) (by fun_prop) fun t => (hF t).trans (hu t t.2)
  have h1 := hk ⟨π, hπ, le_rfl⟩
  have h2 := hk ⟨-π, le_rfl, hπ⟩
  simp only at h1 h2
  rw [show -π + 2 * π = π by ring, h1, h2, hT'] at hper
  linarith [Real.pi_pos]

end FurtherNotions.KnotFloer
