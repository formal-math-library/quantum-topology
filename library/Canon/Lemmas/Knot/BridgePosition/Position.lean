/-
A normalised Morse knot is isotopic to one that is round outside a window with few maxima there.
-/
import Canon.Lemmas.Knot.BridgePosition.Angle
import Canon.Lemmas.Knot.BridgePosition.Finger
import Canon.Lemmas.Knot.BridgePosition.Round
import Canon.Lemmas.Knot.Reparam
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.LocalExtr

/-!
# From bridge position to top-standard position

Let the first coordinate of a knot be Morse with values in `[-3/5, -3/10]`, with a largest value
at `tP` and a local minimum at `tq` followed by no critical point up to `tP`, the ray below the
minimum being free.  Two fingers, the angle parameter and the rounding make the knot the unit
circle outside a window.  The maximum at `tP` becomes the maximum of the circle, so the window
keeps one local maximum less than the knot has.

## Main results

* `Knot.BridgePosition.exists_topStandard_of_normal`: the statement above.
-/

open Set Filter
open scoped ContDiff Manifold Topology

namespace Knot

namespace BridgePosition

/-- An angle outside the interval of radius `δ` around the multiples of a turn has a smaller
cosine than `δ`. -/
theorem cos_lt_cos_of_mem_Ioo {δ u : ℝ} (hδ : 0 ≤ δ)
    (hu : u ∈ Ioo δ (2 * Real.pi - δ)) : Real.cos u < Real.cos δ := by
  rcases le_or_gt u Real.pi with h | h
  · exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ h hu.1
  · rw [← Real.cos_two_pi_sub u]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hδ (by linarith) (by linarith [hu.2])

/-- An angle of the window as the angle in the upper half turn of its cosine. -/
theorem exists_arccos_cos_sub {s : ℝ} (hs : 0 ≤ Real.sin s) :
    ∃ m : ℤ, s - m * (2 * Real.pi) = Real.arccos (Real.cos s) := by
  obtain ⟨m, hm⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq
    (Real.cos_arccos (Real.neg_one_le_cos s) (Real.cos_le_one s)).symm
    (show Real.sin s = Real.sin (Real.arccos (Real.cos s)) by
      rw [Real.sin_arccos, ← Real.sin_sq, Real.sqrt_sq hs])
  exact ⟨m, by linarith⟩

/-- Outside the open window the parameter may be taken in the range of the angle parameter. -/
theorem exists_sub_mem_of_not_window {s c₁ c₂ : ℝ}
    (hs : ¬(0 < Real.sin s ∧ c₁ < Real.cos s ∧ Real.cos s < c₂)) :
    ∃ m : ℤ, s - m * (2 * Real.pi) ∈ Icc (Real.arccos c₁) (2 * Real.pi + Real.arccos c₂) := by
  have hπ := Real.pi_pos
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s - m * (2 * Real.pi) ∈
      Ico (Real.arccos c₁) (Real.arccos c₁ + 2 * Real.pi) := by
    refine ⟨toIcoDiv (show 0 < 2 * Real.pi by positivity) (Real.arccos c₁) s, ?_⟩
    have h := toIcoMod_mem_Ico (show 0 < 2 * Real.pi by positivity) (Real.arccos c₁) s
    rw [toIcoMod] at h
    simpa using h
  refine ⟨m, hm.1, le_of_not_gt fun hlt => hs ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = s - m * (2 * Real.pi) - 2 * Real.pi := ⟨_, rfl⟩
  have hu1 : Real.arccos c₂ < u := by linarith
  have hu2 : u < Real.arccos c₁ := by linarith [hm.2]
  have hu0 : 0 < u := (Real.arccos_nonneg c₂).trans_lt hu1
  have huπ : u < Real.pi := hu2.trans_le (Real.arccos_le_pi c₁)
  have hs' : s = u + ((m + 1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; linarith
  rw [hs', Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
  refine ⟨Real.sin_pos_of_pos_of_lt_pi hu0 huπ, ?_, ?_⟩
  · by_contra hcon
    have := Real.arccos_le_arccos (not_lt.1 hcon)
    rw [Real.arccos_cos hu0.le huπ.le] at this
    linarith
  · by_contra hcon
    have := Real.arccos_le_arccos (not_lt.1 hcon)
    rw [Real.arccos_cos hu0.le huπ.le] at this
    linarith

/-- The parameters of a set of local maxima are one fewer than all when they miss one of them:
a set mapping injectively modulo the period into the local maxima of a periodic function and
missing `tP`. -/
theorem encard_le_sub_one_of_maxima {x φ : ℝ → ℝ} {n : ℕ} {tP : ℝ} {S : Set ℝ}
    (hx : Function.Periodic x (2 * Real.pi)) (hφ : StrictMono φ)
    (hφper : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi)
    (hn : {t | t ∈ Ico 0 (2 * Real.pi) ∧ IsLocalMax x t}.encard = n) (hP : IsLocalMax x tP)
    (hS : ∀ s ∈ S, s ∈ Ico 0 (2 * Real.pi) ∧ IsLocalMax x (φ s) ∧
      Real.cos (φ s - tP) ≠ 1) :
    S.encard ≤ (n - 1 : ℕ) := by
  have h2π : 0 < 2 * Real.pi := by positivity
  have hloc : ∀ t, IsLocalMax x t → IsLocalMax x (toIcoMod h2π 0 t) := by
    intro t ht
    obtain ⟨k, hk⟩ : ∃ k : ℤ, toIcoMod h2π 0 t = t - k * (2 * Real.pi) :=
      ⟨toIcoDiv h2π 0 t, by rw [toIcoMod]; simp⟩
    have hfun : (fun u : ℝ => x (u + k * (2 * Real.pi))) = x := funext fun u => hx.int_mul k u
    rw [← hfun, hk]
    exact IsLocalMax.comp_continuous
      (g := fun u : ℝ => u + k * (2 * Real.pi)) (by simpa using ht) (by fun_prop)
  obtain ⟨T, hT⟩ : ∃ T, T = {t | t ∈ Ico 0 (2 * Real.pi) ∧ IsLocalMax x t} := ⟨_, rfl⟩
  have hTmem : ∀ t, IsLocalMax x t → toIcoMod h2π 0 t ∈ T := fun t ht => by
    rw [hT]
    exact ⟨by simpa using toIcoMod_mem_Ico h2π 0 t, hloc t ht⟩
  have hinj : InjOn (fun s => toIcoMod h2π 0 (φ s)) S := by
    intro s hs s' hs' he
    obtain ⟨k, hk⟩ : ∃ k : ℤ, φ s' - φ s = k * (2 * Real.pi) := by
      refine ⟨toIcoDiv h2π 0 (φ s') - toIcoDiv h2π 0 (φ s), ?_⟩
      simp only [toIcoMod, zsmul_eq_mul] at he
      push_cast
      linarith
    have he' : s' = s + k * (2 * Real.pi) := hφ.injective (by
      rw [Link.add_int_mul_two_pi_of_add_two_pi hφper s k]
      linarith)
    have hs0 := (hS s hs).1
    have hs0' := (hS s' hs').1
    have hk0 : k = 0 := by
      have h5 : |(k : ℝ)| < 1 := by
        refine abs_lt.2 ⟨?_, ?_⟩
        · nlinarith [hs0.2, hs0'.1]
        · nlinarith [hs0.1, hs0'.2]
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    subst hk0
    simpa using he'.symm
  rw [← hinj.encard_image]
  refine (encard_le_encard (t := T \ {toIcoMod h2π 0 tP}) ?_).trans ?_
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨hTmem _ (hS s hs).2.1, fun he => (hS s hs).2.2 ?_⟩
    simp only [mem_singleton_iff, toIcoMod, zsmul_eq_mul] at he
    refine (Real.cos_eq_one_iff _).2 ⟨toIcoDiv h2π 0 (φ s) - toIcoDiv h2π 0 tP, ?_⟩
    push_cast
    linarith
  · rw [← hT] at hn
    rw [encard_sdiff_singleton_of_mem (hTmem _ hP), hn]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
      simp

/-- **The fingers.**  The two fingers at the largest value and at the minimum below it. -/
theorem exists_two_fingers
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {tq tP : ℝ}
    (hrange : ∀ t, -(3 / 5) ≤ (L 0 t) 0 ∧ (L 0 t) 0 ≤ -(3 / 10))
    (hqP : tq < tP) (hPq : tP < tq + 2 * Real.pi) (hmax : ∀ t, (L 0 t) 0 ≤ (L 0 tP) 0)
    (hdP : deriv (fun t => (L 0 t) 0) tP = 0)
    (hd2P : deriv (deriv fun t => (L 0 t) 0) tP < 0)
    (hdq : deriv (fun t => (L 0 t) 0) tq = 0)
    (hd2q : 0 < deriv (deriv fun t => (L 0 t) 0) tq)
    (hM : ∀ t ∈ Ioo tq tP, 0 < deriv (fun t => (L 0 t) 0) t)
    (hfree : ∀ t, (L 0 t) 1 = (L 0 tq) 1 → (L 0 t) 2 = (L 0 tq) 2 → (L 0 t) 0 ≤ (L 0 tq) 0 →
      ∃ k : ℤ, t - tq = k * (2 * Real.pi)) :
    ∃ (L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (δP δq P Q : ℝ),
      L.IsotopicB L' ∧ 0 < δP ∧ 0 < δq ∧ δP ≤ Real.pi ∧ δq ≤ Real.pi ∧ tq + δq < tP - δP ∧
      tP + δP < tq - δq + 2 * Real.pi ∧
      (∀ t, Real.cos (t - tP) ≤ Real.cos δP → Real.cos (t - tq) ≤ Real.cos δq →
        (L' 0 t) 0 = (L 0 t) 0) ∧
      (∀ᶠ t in 𝓝 tP, (L' 0 t) 0 = Real.cos (t - tP)) ∧
      (∀ᶠ t in 𝓝 tq, (L' 0 t) 0 = -Real.cos (t - tq)) ∧
      (∀ t ∈ Ico (tq - δq) tq, deriv (fun t => (L' 0 t) 0) t < 0) ∧
      (∀ t ∈ Ioo tq tP, 0 < deriv (fun t => (L' 0 t) 0) t) ∧
      (∀ t ∈ Ioc tP (tP + δP), deriv (fun t => (L' 0 t) 0) t < 0) ∧
      StrictMonoOn (fun t => tilt P (L' 0 t)) (Icc (tP - δP) (tP + δP)) ∧
      0 < deriv (fun t => tilt P (L' 0 t)) tP ∧
      StrictAntiOn (fun t => tilt Q (L' 0 t)) (Icc (tq - δq) (tq + δq)) ∧
      deriv (fun t => tilt Q (L' 0 t)) tq < 0 := by
  have hπ := Real.pi_pos
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε, 0 < ε ∧ ε ≤ (tP - tq) / 3 ∧
      ε ≤ (tq + 2 * Real.pi - tP) / 3 :=
    ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨L₁, δP, P, hiso₁, hδP, hδPε, hyz₁, hout₁, hev₁, hup₁, hdown₁, hmono₁, hder₁⟩ :=
    exists_finger L (t₀ := tP) (σ := 1) (Or.inl rfl) hε hdP (by linarith)
      (hrange tP).1 (hrange tP).2 fun t h1 h2 h3 => by
        refine (L.injective (i := 0) (j := 0) ?_).2
        ext i
        fin_cases i
        · show (L 0 t) 0 = (L 0 tP) 0
          linarith [hmax t]
        · exact h1
        · exact h2
  have hδPπ : δP ≤ Real.pi := by linarith
  have hfar₁ : ∀ t, Real.cos (t - tP) < Real.cos δP →
      (fun t => (L₁ 0 t) 0) =ᶠ[𝓝 t] fun t => (L 0 t) 0 := by
    intro t ht
    filter_upwards [(Real.continuous_cos.comp
      (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds ht)] with s hs
      using hout₁ s (le_of_lt hs)
  have hnot : ∀ t, t ∈ Ioo (tP - 2 * Real.pi + δP) (tP - δP) →
      Real.cos (t - tP) < Real.cos δP := fun t ht => by
    rw [← Real.cos_neg]
    exact cos_lt_cos_of_mem_Ioo hδP.le ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hq₁ : (fun t => (L₁ 0 t) 0) =ᶠ[𝓝 tq] fun t => (L 0 t) 0 :=
    hfar₁ tq (hnot tq ⟨by linarith, by linarith⟩)
  obtain ⟨L₂, δq, Q, hiso₂, hδq, hδqε, hyz₂, hout₂, hev₂, hup₂, hdown₂, hmono₂, hder₂⟩ :=
    exists_finger L₁ (t₀ := tq) (σ := -1) (Or.inr rfl) hε (hq₁.deriv_eq.trans hdq)
      (by rw [hq₁.deriv.deriv_eq]; linarith) ((hrange tq).1.trans hq₁.self_of_nhds.ge)
      (hq₁.self_of_nhds.le.trans (hrange tq).2) fun t h1 h2 h3 => by
        rw [(hyz₁ t).1, (hyz₁ tq).1] at h1
        rw [(hyz₁ t).2.1, (hyz₁ tq).2.1] at h2
        refine hfree t h1 h2 ?_
        have h4 := hq₁.self_of_nhds
        have h5 := (hyz₁ t).2.2
        simp only at h4
        linarith
  have hδqπ : δq ≤ Real.pi := by linarith
  have hfar₂ : ∀ t, Real.cos (t - tq) < Real.cos δq →
      (fun t => (L₂ 0 t) 0) =ᶠ[𝓝 t] fun t => (L₁ 0 t) 0 := by
    intro t ht
    filter_upwards [(Real.continuous_cos.comp
      (continuous_id.sub continuous_const)).continuousAt.eventually (gt_mem_nhds ht)] with s hs
      using hout₂ s (le_of_lt hs)
  have hnotq : ∀ t, t ∈ Ioo (tq + δq) (tq + 2 * Real.pi - δq) →
      Real.cos (t - tq) < Real.cos δq := fun t ht =>
    cos_lt_cos_of_mem_Ioo hδq.le ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hnearP : ∀ t ∈ Icc (tP - δP) (tP + δP),
      (fun t => (L₂ 0 t) 0) =ᶠ[𝓝 t] fun t => (L₁ 0 t) 0 := fun t ht =>
    hfar₂ t (hnotq t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have htiltP : (fun t => tilt P (L₂ 0 t)) = fun t => tilt P (L₁ 0 t) :=
    funext fun t => by simp only [tilt, (hyz₂ t).1, (hyz₂ t).2.1]
  refine ⟨L₂, δP, δq, P, Q, hiso₁.trans hiso₂, hδP, hδq, hδPπ, hδqπ, by linarith, by linarith,
    fun t h1 h2 => (hout₂ t h2).trans (hout₁ t h1), ?_, ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hev₁, hnearP tP ⟨by linarith, by linarith⟩] with t h1 h2
    rw [h2, h1, one_mul]
  · filter_upwards [hev₂] with t h1
    rw [h1, neg_one_mul]
  · have := hup₂ t ⟨ht.1, by linarith [ht.2]⟩ ht.2
    linarith
  · rcases le_or_gt t (tq + δq) with h | h
    · have := hdown₂ t ⟨by linarith [ht.1], h⟩ ht.1
      linarith
    rcases le_or_gt (tP - δP) t with h' | h'
    · rw [(hnearP t ⟨h', by linarith [ht.2]⟩).deriv_eq]
      simpa using hup₁ t ⟨h', by linarith [ht.2]⟩ ht.2
    · rw [((hfar₂ t (hnotq t ⟨h, by linarith [ht.2]⟩)).trans
        (hfar₁ t (hnot t ⟨by linarith [ht.1], h'⟩))).deriv_eq]
      exact hM t ht
  · rw [(hnearP t ⟨by linarith [ht.1], ht.2⟩).deriv_eq]
    simpa using hdown₁ t ⟨by linarith [ht.1], ht.2⟩ ht.1
  · simp only [funext_iff] at htiltP
    intro u hu v hv huv
    simp only [htiltP]
    simpa using hmono₁ hu hv huv
  · rw [htiltP]
    simpa using hder₁
  · intro u hu v hv huv
    have := hmono₂ hu hv huv
    simp only at this ⊢
    linarith
  · linarith [hder₂]

/-- Off the two fingers and between their ends the first coordinate is not changed, so a
parameter there has the two cosines at most those of the radii. -/
theorem cos_sub_le_of_mem {tq tP δq δP t : ℝ} (hδq : 0 ≤ δq) (hδP : 0 ≤ δP)
    (hδqπ : δq ≤ Real.pi) (hδPπ : δP ≤ Real.pi) (hqP : tq + δq ≤ tP - δP)
    (hPq : tP + δP ≤ tq - δq + 2 * Real.pi)
    (ht : t ∈ Icc (tP + δP) (tq - δq + 2 * Real.pi) ∪ Icc (tq + δq) (tP - δP)) :
    Real.cos (t - tP) ≤ Real.cos δP ∧ Real.cos (t - tq) ≤ Real.cos δq := by
  have key : ∀ c δ : ℝ, 0 ≤ δ → δ ≤ Real.pi → t ∈ Icc (c + δ) (c + 2 * Real.pi - δ) →
      Real.cos (t - c) ≤ Real.cos δ := fun c δ h0 h1 h => by
    rcases le_or_gt (t - c) Real.pi with h' | h'
    · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h' (by linarith [h.1])
    · rw [← Real.cos_two_pi_sub (t - c)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith [h.2])
  rcases ht with h | h
  · exact ⟨key tP δP hδP hδPπ ⟨h.1, by linarith [h.2]⟩,
      key tq δq hδq hδqπ ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · have h' := key (tP - 2 * Real.pi) δP hδP hδPπ ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [show t - (tP - 2 * Real.pi) = t - tP + 2 * Real.pi by ring, Real.cos_add_two_pi] at h'
    exact ⟨h', key tq δq hδq hδqπ ⟨h.1, by linarith [h.2]⟩⟩

/-- The values of the first coordinate in the window after the change of parameter. -/
theorem mem_window_range {x φ : ℝ → ℝ} {tq tP δq δP a' b' u : ℝ}
    (hxper : Function.Periodic x (2 * Real.pi)) (hφ : StrictMono φ)
    (hφper : ∀ s, φ (s + 2 * Real.pi) = φ s + 2 * Real.pi)
    (hφA : φ (Real.arccos (-(13 / 20))) = a')
    (hφB : φ (2 * Real.pi + Real.arccos (-(7 / 25))) = b')
    (ha' : a' ∈ Ioo (tq - δq) tq) (hb' : b' ∈ Ioo tP (tP + δP))
    (hxa' : x a' = -(13 / 20)) (hxb' : x b' = -(7 / 25))
    (hm₁ : StrictAntiOn x (Icc (tq - δq) tq)) (hm₃ : StrictAntiOn x (Icc tP (tP + δP)))
    (hkq : x (tq - δq) ≤ -(3 / 10)) (hkP : -(3 / 5) ≤ x (tP + δP))
    (hkeep : ∀ t ∈ Icc (tP + δP) (tq - δq + 2 * Real.pi), -(3 / 5) ≤ x t ∧ x t ≤ -(3 / 10))
    (hu : u ∈ Ioo (Real.arccos (-(7 / 25))) (Real.arccos (-(13 / 20)))) :
    -(7 / 10) ≤ x (φ u) ∧ x (φ u) ≤ -(1 / 4) := by
  have hlo : b' < φ u + 2 * Real.pi := by
    rw [← hφper, ← hφB]
    exact hφ (by linarith [hu.1])
  have hhi : φ u < a' := hφA ▸ hφ hu.2
  rcases le_or_gt (φ u + 2 * Real.pi) (tP + δP) with h | h
  · have hmem : φ u + 2 * Real.pi ∈ Icc tP (tP + δP) := ⟨by linarith [hb'.1], h⟩
    have h4 := hm₃ ⟨hb'.1.le, hb'.2.le⟩ hmem hlo
    have h5 := hm₃.antitoneOn hmem (right_mem_Icc.2 (by linarith [hmem.1])) h
    rw [hxb', hxper] at h4
    rw [hxper] at h5
    constructor <;> linarith
  rcases lt_or_ge (φ u) (tq - δq) with h' | h'
  · have h4 := hkeep (φ u + 2 * Real.pi) ⟨h.le, by linarith⟩
    rw [hxper] at h4
    constructor <;> linarith [h4.1, h4.2]
  · have hmem : φ u ∈ Icc (tq - δq) tq := ⟨h', by linarith [ha'.2]⟩
    have h4 := hm₁ hmem ⟨ha'.1.le, ha'.2.le⟩ hhi
    have h5 := hm₁.antitoneOn (left_mem_Icc.2 (by linarith [hmem.2])) hmem h'
    rw [hxa'] at h4
    constructor <;> linarith

/-- Above the window the two points of a level lie on the finger at the largest value. -/
theorem separated_top {x φ T : ℝ → ℝ} {tq tP δP b' u : ℝ} (hφ : StrictMono φ)
    (hφπ : φ Real.pi = tq) (hφ2π : φ (2 * Real.pi) = tP)
    (hφB : φ (2 * Real.pi + Real.arccos (-(7 / 25))) = b') (hb' : b' < tP + δP)
    (hm₂ : StrictMonoOn x (Icc tq tP)) (hq : tq ≤ tP - δP) (hkP : x (tP - δP) ≤ -(3 / 10))
    (hφx : ∀ s ∈ Icc Real.pi (2 * Real.pi), x (φ s) = Real.cos s)
    (hT : StrictMonoOn T (Icc (tP - δP) (tP + δP))) (hu : u ∈ Ioo 0 Real.pi)
    (hc : -(1 / 4) ≤ Real.cos u) :
    T (φ (2 * Real.pi - u)) < T (φ (2 * Real.pi + u)) := by
  have huB : u < Real.arccos (-(7 / 25)) := by
    rw [← Real.arccos_cos hu.1.le hu.2.le]
    exact Real.arccos_lt_arccos (by norm_num) (by linarith) (Real.cos_le_one u)
  have h1 : tP < φ (2 * Real.pi + u) := hφ2π ▸ hφ (by linarith [hu.1])
  have h2 : φ (2 * Real.pi + u) < b' := hφB ▸ hφ (by linarith)
  have h3 : φ (2 * Real.pi - u) < tP := hφ2π ▸ hφ (by linarith [hu.1])
  have h4 : tq < φ (2 * Real.pi - u) := hφπ ▸ hφ (by linarith [hu.2])
  have h5 : tP - δP ≤ φ (2 * Real.pi - u) := by
    by_contra hcon
    have := hm₂ ⟨h4.le, h3.le⟩ ⟨hq, by linarith⟩ (not_le.1 hcon)
    rw [hφx _ ⟨by linarith [hu.2], by linarith [hu.1]⟩, Real.cos_two_pi_sub] at this
    linarith
  exact hT ⟨h5, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)

/-- Below the window the two points of a level lie on the finger at the minimum. -/
theorem separated_bottom {x φ T : ℝ → ℝ} {tq tP δq a' u : ℝ} (hφ : StrictMono φ)
    (hφA : φ (Real.arccos (-(13 / 20))) = a') (hφπ : φ Real.pi = tq)
    (hφ2π : φ (2 * Real.pi) = tP) (ha' : tq - δq < a') (hm₂ : StrictMonoOn x (Icc tq tP))
    (hP : tq + δq ≤ tP) (hkq : -(3 / 5) ≤ x (tq + δq))
    (hφx : ∀ s ∈ Icc Real.pi (2 * Real.pi), x (φ s) = Real.cos s)
    (hT : StrictAntiOn T (Icc (tq - δq) (tq + δq))) (hu : u ∈ Ioo 0 Real.pi)
    (hc : Real.cos u ≤ -(7 / 10)) :
    T (φ (2 * Real.pi - u)) < T (φ u) := by
  have huA : Real.arccos (-(13 / 20)) < u := by
    rw [← Real.arccos_cos hu.1.le hu.2.le]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos u) (by linarith) (by norm_num)
  have h1 : a' < φ u := hφA ▸ hφ huA
  have h2 : φ u < tq := hφπ ▸ hφ hu.2
  have h3 : tq < φ (2 * Real.pi - u) := hφπ ▸ hφ (by linarith [hu.2])
  have h3' : φ (2 * Real.pi - u) < tP := hφ2π ▸ hφ (by linarith [hu.1])
  have h5 : φ (2 * Real.pi - u) ≤ tq + δq := by
    by_contra hcon
    have := hm₂ ⟨by linarith, hP⟩ ⟨h3.le, h3'.le⟩ (not_le.1 hcon)
    rw [hφx _ ⟨by linarith [hu.2], by linarith [hu.1]⟩, Real.cos_two_pi_sub] at this
    linarith
  exact hT ⟨by linarith, by linarith⟩ ⟨by linarith, h5⟩ (by linarith)

/-- A critical point of the first coordinate with a value in `(-1, 1)` is off both fingers. -/
theorem cos_sub_lt_of_deriv_eq_zero {x : ℝ → ℝ} {tq tP δq δP t : ℝ}
    (hxper : Function.Periodic x (2 * Real.pi)) (hδq : 0 ≤ δq) (hδP : 0 ≤ δP)
    (hgap : tq + δq < tP - δP) (hxq : x tq = -1) (hxP : x tP = 1)
    (hdown : ∀ t ∈ Ico (tq - δq) tq, deriv x t < 0) (hup : ∀ t ∈ Ioo tq tP, 0 < deriv x t)
    (hdown' : ∀ t ∈ Ioc tP (tP + δP), deriv x t < 0) (hd : deriv x t = 0) (hlo : -1 < x t)
    (hhi : x t < 1) :
    Real.cos (t - tP) < Real.cos δP ∧ Real.cos (t - tq) < Real.cos δq := by
  obtain ⟨j, hj⟩ : ∃ j : ℤ, t - j * (2 * Real.pi) ∈
      Ico (tq - δq) (tq - δq + 2 * Real.pi) := by
    refine ⟨toIcoDiv (show 0 < 2 * Real.pi by positivity) (tq - δq) t, ?_⟩
    have h := toIcoMod_mem_Ico (show 0 < 2 * Real.pi by positivity) (tq - δq) t
    rw [toIcoMod] at h
    simpa using h
  obtain ⟨r, hr⟩ : ∃ r, r = t - j * (2 * Real.pi) := ⟨_, rfl⟩
  rw [← hr] at hj
  have hxr : x r = x t := by rw [hr, hxper.sub_int_mul_eq]
  have hdr : deriv x r = 0 := by
    rw [hr, (StandardCap.periodic_deriv hxper).sub_int_mul_eq, hd]
  have hout : tP + δP < r := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases lt_trichotomy r tq with h | h | h
    · exact (hdown r ⟨hj.1, h⟩).ne hdr
    · rw [h, hxq] at hxr
      linarith
    rcases lt_trichotomy r tP with h' | h' | h'
    · exact (hup r ⟨h, h'⟩).ne' hdr
    · rw [h', hxP] at hxr
      linarith
    · exact (hdown' r ⟨h', hcon⟩).ne hdr
  rw [show t = r + j * (2 * Real.pi) by linarith, add_sub_right_comm,
    Real.cos_add_int_mul_two_pi, add_sub_right_comm, Real.cos_add_int_mul_two_pi]
  exact ⟨cos_lt_cos_of_mem_Ioo hδP ⟨by linarith, by linarith [hj.2]⟩,
    cos_lt_cos_of_mem_Ioo hδq ⟨by linarith, by linarith [hj.2]⟩⟩

/-- The second derivative after a change of parameter at a critical point. -/
theorem deriv_deriv_comp_ne_zero {x φ : ℝ → ℝ} (hx : ContDiff ℝ ∞ x) (hφ : ContDiff ℝ ∞ φ)
    {s : ℝ} (hφ' : deriv φ s ≠ 0) (hd : deriv x (φ s) = 0) (hdd : deriv (deriv x) (φ s) ≠ 0) :
    deriv (deriv fun t => x (φ t)) s ≠ 0 := by
  have hφd : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    (hφ.differentiable (by simp) t).hasDerivAt
  have hfun : deriv (fun t => x (φ t)) = fun t => deriv x (φ t) * deriv φ t := funext fun t =>
    (((hx.differentiable (by simp) _).hasDerivAt).comp t (hφd t)).deriv
  have hxd : HasDerivAt (deriv x) (deriv (deriv x) (φ s)) (φ s) :=
    (((contDiff_infty_iff_deriv.1 hx).2).differentiable (by simp) _).hasDerivAt
  have hφdd : HasDerivAt (deriv φ) (deriv (deriv φ) s) s :=
    (((contDiff_infty_iff_deriv.1 hφ).2).differentiable (by simp) _).hasDerivAt
  have h4 : HasDerivAt (fun t => deriv x (φ t) * deriv φ t)
      (deriv (deriv x) (φ s) * deriv φ s * deriv φ s + deriv x (φ s) * deriv (deriv φ) s) s :=
    (hxd.comp s (hφd s)).mul hφdd
  rw [hfun, h4.deriv, hd, zero_mul, add_zero]
  exact mul_ne_zero (mul_ne_zero hdd hφ') hφ'

/-- **Top-standard position.**  A normalised Morse knot with `n` local maxima of the first
coordinate is isotopic to a knot which is the unit circle outside a window of the upper left
quadrant, where the first coordinate is Morse, negative and has at most `n - 1` local maxima. -/
theorem exists_topStandard_of_normal
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {tq tP : ℝ} {n : ℕ}
    (hrange : ∀ t, -(3 / 5) ≤ (L 0 t) 0 ∧ (L 0 t) 0 ≤ -(3 / 10))
    (hnd : ∀ t, deriv (fun t => (L 0 t) 0) t = 0 → deriv (deriv fun t => (L 0 t) 0) t ≠ 0)
    (hqP : tq < tP) (hPq : tP < tq + 2 * Real.pi) (hmax : ∀ t, (L 0 t) 0 ≤ (L 0 tP) 0)
    (hdP : deriv (fun t => (L 0 t) 0) tP = 0)
    (hd2P : deriv (deriv fun t => (L 0 t) 0) tP < 0)
    (hdq : deriv (fun t => (L 0 t) 0) tq = 0)
    (hd2q : 0 < deriv (deriv fun t => (L 0 t) 0) tq)
    (hM : ∀ t ∈ Ioo tq tP, 0 < deriv (fun t => (L 0 t) 0) t)
    (hfree : ∀ t, (L 0 t) 1 = (L 0 tq) 1 → (L 0 t) 2 = (L 0 tq) 2 → (L 0 t) 0 ≤ (L 0 tq) 0 →
      ∃ k : ℤ, t - tq = k * (2 * Real.pi))
    (hn : {t | t ∈ Ico 0 (2 * Real.pi) ∧ IsLocalMax (fun t => (L 0 t) 0) t}.encard = n) :
    ∃ k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1, L.IsotopicB k ∧
      (∀ s, ¬(Real.cos s < 0 ∧ 3 / 5 < Real.sin s ∧ Real.sin s < 99 / 100) →
        k 0 s = unknotCurve s) ∧
      (∀ s, Real.cos s < 0 → 3 / 5 < Real.sin s → Real.sin s < 99 / 100 →
        -(4 / 5) < (k 0 s) 0 ∧ (k 0 s) 0 < 0) ∧
      (∀ s, Real.cos s < 0 → 3 / 5 < Real.sin s → Real.sin s < 99 / 100 →
        deriv (fun t => (k 0 t) 0) s = 0 → deriv (deriv fun t => (k 0 t) 0) s ≠ 0) ∧
      {s | s ∈ Ico 0 (2 * Real.pi) ∧ Real.cos s < 0 ∧ 3 / 5 < Real.sin s ∧
        Real.sin s < 99 / 100 ∧ IsLocalMax (fun t => (k 0 t) 0) s}.encard ≤ (n - 1 : ℕ) := by
  have hπ := Real.pi_pos
  obtain ⟨L₂, δP, δq, P, Q, hiso, hδP, hδq, hδPπ, hδqπ, hgap, hgap', hsame, hevP, hevq, hdown,
    hup, hdown', hmonoP, hderP, hantiQ, hderQ⟩ :=
    exists_two_fingers L hrange hqP hPq hmax hdP hd2P hdq hd2q hM hfree
  obtain ⟨x, hx⟩ : ∃ x : ℝ → ℝ, x = fun t => (L₂ 0 t) 0 := ⟨_, rfl⟩
  have hxs : ContDiff ℝ ∞ x := hx ▸ contDiff_euclidean.1 (L₂.contDiff 0) 0
  have hxper : Function.Periodic x (2 * Real.pi) := fun t => by simp only [hx, L₂.periodic 0 t]
  rw [← hx] at hdown hup hdown'
  have hxq : x tq = -1 := by
    rw [hx]
    simpa using hevq.self_of_nhds
  have hxP : x tP = 1 := by
    rw [hx]
    simpa using hevP.self_of_nhds
  -- the parameters where the two fingers do not act
  have hkeep : ∀ t ∈ Icc (tP + δP) (tq - δq + 2 * Real.pi) ∪ Icc (tq + δq) (tP - δP),
      -(3 / 5) ≤ x t ∧ x t ≤ -(3 / 10) := by
    intro t ht
    obtain ⟨hP, hq⟩ := cos_sub_le_of_mem hδq.le hδP.le hδqπ hδPπ hgap.le hgap'.le ht
    rw [hx]
    simp only [hsame t hP hq]
    exact hrange t
  have hkq : -(3 / 5) ≤ x (tq - δq) ∧ x (tq - δq) ≤ -(3 / 10) := by
    rw [← hxper (tq - δq)]
    exact hkeep _ (Or.inl ⟨by linarith, le_rfl⟩)
  have hkP := hkeep (tP + δP) (Or.inl ⟨le_rfl, by linarith⟩)
  have hkq' := hkeep (tq + δq) (Or.inr ⟨le_rfl, hgap.le⟩)
  have hkP' := hkeep (tP - δP) (Or.inr ⟨hgap.le, le_rfl⟩)
  have m₁ : StrictAntiOn x (Icc (tq - δq) tq) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hxs.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hdown t (Ioo_subset_Ico_self ht)
  have m₂ : StrictMonoOn x (Icc tq tP) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hxs.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hup t ht
  have m₃ : StrictAntiOn x (Icc tP (tP + δP)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hxs.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hdown' t (Ioo_subset_Ioc_self ht)
  obtain ⟨a', ha', hxa'⟩ : ∃ a' ∈ Ioo (tq - δq) tq, x a' = -(13 / 20) := by
    obtain ⟨a', h1, h2⟩ := intermediate_value_Icc' (show tq - δq ≤ tq by linarith)
      hxs.continuous.continuousOn (show -(13 / 20) ∈ Icc (x tq) (x (tq - δq)) from
        ⟨by rw [hxq]; norm_num, by linarith⟩)
    refine ⟨a', ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩, h2⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  obtain ⟨b', hb', hxb'⟩ : ∃ b' ∈ Ioo tP (tP + δP), x b' = -(7 / 25) := by
    obtain ⟨b', h1, h2⟩ := intermediate_value_Icc' (show tP ≤ tP + δP by linarith)
      hxs.continuous.continuousOn (show -(7 / 25) ∈ Icc (x (tP + δP)) (x tP) from
        ⟨by linarith, by rw [hxP]; norm_num⟩)
    refine ⟨b', ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩, h2⟩
    · rintro rfl
      linarith
    · rintro rfl
      linarith
  obtain ⟨φ, hφs, hφpos, hφper, hφA, hφπ, hφ2π, hφB, hφx⟩ := exists_angle_reparam hxs
    (a := tq - δq) (b := tP + δP) (by linarith) ha'.1 ha'.2 hqP hb'.1 hb'.2 (by linarith)
    (by linarith) hxa' hxb' (hx ▸ hevq) (hx ▸ hevP) hdown hup hdown'
  have hφmono : StrictMono φ := strictMono_of_deriv_pos hφpos
  have hφd : ∀ s, HasDerivAt φ (deriv φ s) s := fun s =>
    (hφs.differentiable (by simp) s).hasDerivAt
  obtain ⟨L₃, hiso₃, hL₃⟩ : ∃ L₃ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      L₂.IsotopicB L₃ ∧ ∀ s, L₃ 0 s = L₂ 0 (φ s) :=
    ⟨_, Link.isotopic_reparam L₂ (fun _ => φ) (fun _ => hφs) (fun _ => hφpos) (fun _ => hφper),
      fun s => Link.reparam_apply L₂ _ _ _ _ 0 s⟩
  have hx₃ : ∀ s, (L₃ 0 s) 0 = x (φ s) := fun s => by rw [hL₃, hx]
  have hA : Real.arccos (-(13 / 20)) < Real.pi := by
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl (by norm_num) (by norm_num)
  have hA0 := Real.arccos_nonneg (-(13 / 20))
  have hB0 := Real.arccos_nonneg (-(7 / 25))
  have hcos : ∀ s, ¬(0 < Real.sin s ∧ -(13 / 20) < Real.cos s ∧ Real.cos s < -(7 / 25)) →
      (L₃ 0 s) 0 = Real.cos s := by
    intro s hs
    obtain ⟨m, hm⟩ := exists_sub_mem_of_not_window hs
    have h := hφx _ hm
    rw [Real.cos_sub_int_mul_two_pi, ← hx₃, (L₃.periodic 0).sub_int_mul_eq m] at h
    exact h
  have hwin : ∀ s, 0 < Real.sin s → -(13 / 20) < Real.cos s → Real.cos s < -(7 / 25) →
      -(7 / 10) ≤ (L₃ 0 s) 0 ∧ (L₃ 0 s) 0 ≤ -(1 / 4) := by
    intro s h1 h2 h3
    obtain ⟨m, hm⟩ := exists_arccos_cos_sub h1.le
    rw [show (L₃ 0 s) 0 = x (φ (Real.arccos (Real.cos s))) by
      rw [← hm, ← hx₃, (L₃.periodic 0).sub_int_mul_eq m]]
    exact mem_window_range hxper hφmono hφper hφA hφB ha' hb' hxa' hxb' m₁ m₃ hkq.2 hkP.1
      (fun t ht => hkeep t (Or.inl ht))
      ⟨Real.arccos_lt_arccos (Real.neg_one_le_cos s) h3 (by norm_num),
        Real.arccos_lt_arccos (by norm_num) h2 (Real.cos_le_one s)⟩
  have hneg : ∀ s, L₃ 0 (-s) = L₂ 0 (φ (2 * Real.pi - s)) := fun s => by
    rw [← hL₃, ← L₃.periodic 0 (-s)]
    congr 1
    ring
  have hhalf : ∀ s, 0 < Real.sin s → ∃ u ∈ Ioo 0 Real.pi, Real.cos u = Real.cos s ∧
      L₃ 0 s = L₂ 0 (φ u) ∧ L₃ 0 s = L₂ 0 (φ (2 * Real.pi + u)) ∧
      L₃ 0 (-s) = L₂ 0 (φ (2 * Real.pi - u)) := by
    intro s hs
    obtain ⟨m, hm⟩ := exists_arccos_cos_sub hs.le
    refine ⟨s - m * (2 * Real.pi), ?_, Real.cos_sub_int_mul_two_pi s m, ?_, ?_, ?_⟩
    · rw [hm]
      refine ⟨Real.arccos_pos.2 ?_, ?_⟩
      · nlinarith [Real.sin_sq_add_cos_sq s, Real.cos_le_one s]
      · rw [← Real.arccos_neg_one]
        refine Real.arccos_lt_arccos le_rfl ?_ (Real.cos_le_one s)
        nlinarith [Real.sin_sq_add_cos_sq s, Real.neg_one_le_cos s]
    · rw [← hL₃, (L₃.periodic 0).sub_int_mul_eq]
    · rw [← hL₃, show 2 * Real.pi + (s - m * (2 * Real.pi)) =
          s - ((m - 1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        (L₃.periodic 0).sub_int_mul_eq]
    · rw [← hneg, show -(s - m * (2 * Real.pi)) = -s + m * (2 * Real.pi) by ring]
      exact ((L₃.periodic 0).int_mul m _).symm
  have hφx' : ∀ s ∈ Icc Real.pi (2 * Real.pi), x (φ s) = Real.cos s := fun s hs =>
    hφx s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have htop : ∀ s, 0 < Real.sin s → -(1 / 4) ≤ Real.cos s →
      tilt P (L₃ 0 (-s)) < tilt P (L₃ 0 s) := by
    intro s hs hc
    obtain ⟨u, hu, hcu, -, h1, h2⟩ := hhalf s hs
    rw [h1, h2]
    exact separated_top (T := fun t => tilt P (L₂ 0 t)) hφmono hφπ hφ2π hφB hb'.2 m₂
      (by linarith) hkP'.2 hφx' hmonoP hu (hcu ▸ hc)
  have hbot : ∀ s, 0 < Real.sin s → Real.cos s ≤ -(7 / 10) →
      tilt Q (L₃ 0 (-s)) < tilt Q (L₃ 0 s) := by
    intro s hs hc
    obtain ⟨u, hu, hcu, h1, -, h2⟩ := hhalf s hs
    rw [h1, h2]
    exact separated_bottom (T := fun t => tilt Q (L₂ 0 t)) hφmono hφA hφπ hφ2π ha'.1 m₂
      (by linarith) hkq'.1 hφx' hantiQ hu (hcu ▸ hc)
  have hchain : ∀ α s, HasDerivAt (fun s => tilt α (L₃ 0 s))
      (deriv (fun t => tilt α (L₂ 0 t)) (φ s) * deriv φ s) s := fun α s => by
    simp only [hL₃]
    exact (((contDiff_tilt α (L₂.contDiff 0)).differentiable (by simp) _).hasDerivAt).comp s
      (hφd s)
  have hP0 : 0 < deriv (fun s => tilt P (L₃ 0 s)) 0 := by
    have hper : Function.Periodic (fun s => tilt P (L₃ 0 s)) (2 * Real.pi) := fun s => by
      simp only [L₃.periodic 0 s]
    rw [← (StandardCap.periodic_deriv hper).eq, (hchain P _).deriv, hφ2π]
    exact mul_pos hderP (hφpos _)
  have hQ0 : deriv (fun s => tilt Q (L₃ 0 s)) Real.pi < 0 := by
    rw [(hchain Q _).deriv, hφπ]
    exact mul_neg_of_neg_of_pos hderQ (hφpos _)
  obtain ⟨k, hk, hkx, hkstd⟩ := exists_round_of_capped L₃ P Q hcos hwin htop hbot hP0 hQ0
  have hkfun : (fun t => (k 0 t) 0) = fun t => x (φ t) :=
    funext fun t => (hkx t).trans (hx₃ t)
  have hslab : ∀ s, Real.cos s < 0 → 3 / 5 < Real.sin s → Real.sin s < 99 / 100 →
      -(4 / 5) < (k 0 s) 0 ∧ (k 0 s) 0 < 0 := by
    intro s h1 h2 h3
    rw [hkx s]
    by_cases hw : 0 < Real.sin s ∧ -(13 / 20) < Real.cos s ∧ Real.cos s < -(7 / 25)
    · obtain ⟨h4, h5⟩ := hwin s hw.1 hw.2.1 hw.2.2
      constructor <;> linarith
    · rw [hcos s hw]
      exact ⟨by nlinarith [Real.sin_sq_add_cos_sq s], h1⟩
  -- a critical point of the first coordinate in the window is one of the old coordinate
  have hcrit : ∀ s, Real.cos s < 0 → 3 / 5 < Real.sin s → Real.sin s < 99 / 100 →
      deriv (fun t => x (φ t)) s = 0 → x =ᶠ[𝓝 (φ s)] (fun t => (L 0 t) 0) ∧
        Real.cos (φ s - tP) ≠ 1 ∧ deriv x (φ s) = 0 := by
    intro s h1 h2 h3 hd
    have hd0 : deriv x (φ s) = 0 := by
      have h4 : deriv (fun t => x (φ t)) s = deriv x (φ s) * deriv φ s :=
        (((hxs.differentiable (by simp) _).hasDerivAt).comp s (hφd s)).deriv
      rw [h4] at hd
      exact (mul_eq_zero.1 hd).resolve_right (hφpos s).ne'
    obtain ⟨h5, h6⟩ := hslab s h1 h2 h3
    have hval : (k 0 s) 0 = x (φ s) := congrFun hkfun s
    obtain ⟨hcP, hcq⟩ := cos_sub_lt_of_deriv_eq_zero hxper hδq.le hδP.le hgap hxq hxP hdown hup
      hdown' hd0 (by linarith) (by linarith)
    refine ⟨?_, (hcP.trans_le (Real.cos_le_one _)).ne, hd0⟩
    rw [hx]
    have hopen : IsOpen {u : ℝ | Real.cos (u - tP) < Real.cos δP ∧
        Real.cos (u - tq) < Real.cos δq} :=
      (isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const))
        continuous_const).inter
        (isOpen_lt (Real.continuous_cos.comp (continuous_id.sub continuous_const)) continuous_const)
    filter_upwards [hopen.mem_nhds ⟨hcP, hcq⟩] with u hu using hsame u hu.1.le hu.2.le
  refine ⟨k, hiso.trans (hiso₃.trans hk), hkstd, hslab, fun s h1 h2 h3 hd => ?_, ?_⟩
  · rw [hkfun] at hd ⊢
    obtain ⟨hev, -, hd0⟩ := hcrit s h1 h2 h3 hd
    have hd1 : deriv (fun t => (L 0 t) 0) (φ s) = 0 := hev.deriv_eq.symm.trans hd0
    refine deriv_deriv_comp_ne_zero hxs hφs (hφpos s).ne' hd0 ?_
    rw [hev.deriv.deriv_eq]
    exact hnd _ hd1
  · refine encard_le_sub_one_of_maxima (x := fun t => (L 0 t) 0)
      (fun t => by simp only [L.periodic 0 t]) hφmono hφper hn
      (Filter.Eventually.of_forall hmax) fun s hs => ?_
    obtain ⟨hs0, h1, h2, h3, hloc⟩ := hs
    rw [hkfun] at hloc
    obtain ⟨hev, hne, -⟩ := hcrit s h1 h2 h3 hloc.deriv_eq_zero
    refine ⟨hs0, ?_, hne⟩
    have hmap : Filter.map φ (𝓝 s) = 𝓝 (φ s) :=
      (hφs.contDiffAt.hasStrictDerivAt (by simp)).map_nhds_eq (hφpos s).ne'
    have hlocx : IsLocalMax x (φ s) := by
      rw [IsLocalMax, IsMaxFilter, ← hmap, Filter.eventually_map]
      exact hloc
    exact hlocx.congr hev

end BridgePosition

end Knot
