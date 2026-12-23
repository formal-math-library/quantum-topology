/-
The separation of deep horoballs of cusps.
-/
import Canon.Lemmas.Hyperbolic.Branched.CuspEnd

/-!
# Deep horoballs are separated

Deep horoballs of cusp functions that have no common point are far apart, deep horoballs made of
points away from the singular set are far from it, and isometries carry the horoballs of cusp
functions to those of the conjugate meridians.

## Main results

* `Hyperbolic.Branched.IsCuspFun.le_dist`: deep horoballs are far apart.
* `Hyperbolic.Branched.IsCuspFun.le_dist_sing`: deep horoballs are far from the singular set.
* `Hyperbolic.Branched.IsCuspFun.image_sublevel`: isometries permute the horoballs.
-/

open Real Set Metric Filter Topology HypConvex

noncomputable section

namespace Hyperbolic.Branched

variable {X : Type*} [MetricSpace X]

namespace IsCuspFun

variable {m : X ≃ᵢ X} {δ : ℝ} {h : X → ℝ}

/-- The inverse has the same cusp function. -/
theorem inv (hc : IsCuspFun m δ h) : IsCuspFun m⁻¹ δ h := by
  have hd : ∀ x, dist x (m⁻¹ x) = dist x (m x) := fun x => by
    have hi : ∀ y, h (m⁻¹ y) = h y := fun y => by
      rw [← hc.map_mer (m⁻¹ y), IsometryEquiv.apply_inv_self]
    rw [← m.isometry.dist_eq x (m⁻¹ x), IsometryEquiv.apply_inv_self, dist_comm]
  exact ⟨hc.pos, hc.horo, fun y => by rw [← hc.map_mer (m⁻¹ y), IsometryEquiv.apply_inv_self],
    fun x => by rw [hd]; exact hc.le x, fun x hx => by rw [hd]; exact hc.eq x hx⟩

/-- A deep point is moved less than `δ`. -/
theorem dist_lt_of_exp_lt (hc : IsCuspFun m δ h) {x : X} (hx : exp (h x) < δ / 4) :
    dist x (m x) < δ := by
  have h1 := self_le_sinh_iff.2 (show 0 ≤ dist x (m x) / 2 by positivity)
  rw [hc.eq x hx] at h1
  linarith [hc.pos]

variable {m' : X ≃ᵢ X} {h' : X → ℝ} (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r)
include hX

/-- **Deep horoballs without common points are far apart.** -/
theorem le_dist (hc : IsCuspFun m δ h) (hc' : IsCuspFun m' δ h') {c : ℝ}
    (hdis : ∀ x, h x ≤ c → h' x ≤ c → False) {a b : X} (ha : h a ≤ c) (hb : h' b ≤ c) :
    (c - h a) + (c - h' b) ≤ dist a b := by
  obtain ⟨σ, hσ, -⟩ := (hX a _ (show 0 < dist a b + 1 by positivity)).segment a
    (mem_ball_self (by positivity)) b (mem_ball.2 (by rw [dist_comm]; linarith))
  -- a point of the segment outside both horoballs
  obtain ⟨t, ht, hti, htj⟩ : ∃ t ∈ Icc (0 : ℝ) 1, c ≤ h (σ t) ∧ c ≤ h' (σ t) := by
    have hcont : ∀ {k : X → ℝ}, IsHoro k → ContinuousOn (fun t => k (σ t)) (Icc 0 1) := fun hk =>
      (LipschitzWith.of_le_add hk.lipschitz).continuous.comp_continuousOn hσ.continuousOn
    by_contra hne
    push Not at hne
    obtain ⟨t, -, h1, h2⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc
      (Icc 0 1 ∩ (fun t => h (σ t)) ⁻¹' Iic c) (Icc 0 1 ∩ (fun t => h' (σ t)) ⁻¹' Iic c)
      ((hcont hc.horo).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      ((hcont hc'.horo).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
      (fun t ht => by
        by_cases hti : c ≤ h (σ t)
        · exact Or.inr ⟨ht, (hne t ht hti).le⟩
        · exact Or.inl ⟨ht, (not_le.1 hti).le⟩)
      ⟨0, by simp, by simp, by simpa [hσ.zero] using ha⟩
      ⟨1, by simp, by simp, by simpa [hσ.one] using hb⟩
    exact hdis _ h1.2 h2.2
  have e0 := hσ.dist_eq 0 (by simp) t ht
  have e1 := hσ.dist_eq t ht 1 (by simp)
  rw [hσ.zero, zero_sub, abs_neg, abs_of_nonneg ht.1] at e0
  rw [hσ.one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)] at e1
  have h1 := hc.horo.lipschitz (σ t) a
  have h2 := hc'.horo.lipschitz (σ t) b
  rw [dist_comm, e0] at h1
  rw [e1] at h2
  linarith

/-- **A deep horoball is far from the singular set.** -/
theorem le_dist_sing (hc : IsCuspFun m δ h) {Sing : Set X} {c : ℝ}
    (hfree : ∀ x, h x ≤ c → ball x δ ⊆ Singᶜ) {a s : X} (ha : h a ≤ c) (hs : s ∈ Sing) :
    (c - h a) + δ ≤ dist a s := by
  set d := c - h a
  obtain ⟨σ, hσ, -⟩ := (hX a _ (show 0 < dist a s + 1 by positivity)).segment a
    (mem_ball_self (by positivity)) s (mem_ball.2 (by rw [dist_comm]; linarith))
  have hdeep : ∀ x, dist a x ≤ d → δ ≤ dist x s := fun x hx => by
    by_contra hxs
    have h1 := hc.horo.lipschitz x a
    rw [dist_comm] at h1
    exact hfree x (by simp only [d] at hx; linarith) (mem_ball'.2 (not_le.1 hxs)) hs
  have hd : 0 ≤ d := sub_nonneg.2 ha
  rcases le_or_gt (dist a s) d with hle | hgt
  · exact absurd (hdeep s hle) (by rw [dist_self]; linarith [hc.pos])
  · have h0 : 0 < dist a s := hd.trans_lt hgt
    have ht : d / dist a s ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hd h0.le, (div_le_one h0).2 hgt.le⟩
    have e0 := hσ.dist_eq 0 (by simp) _ ht
    have e1 := hσ.dist_eq _ ht 1 (by simp)
    rw [hσ.zero, zero_sub, abs_neg, abs_of_nonneg ht.1, div_mul_cancel₀ _ h0.ne'] at e0
    rw [hσ.one, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2), sub_mul, one_mul,
      div_mul_cancel₀ _ h0.ne'] at e1
    have := hdeep _ e0.le
    linarith

omit hX in
/-- **Deep horoballs are permuted.**  A conjugate meridian, or its inverse, carries the horoball. -/
theorem image_sublevel {n g : X ≃ᵢ X}
    (hm : IsCuspFun m δ h) (hn : IsCuspFun n δ h') (hg : g * m * g⁻¹ = n ∨ g * m * g⁻¹ = n⁻¹)
    (c : ℝ) : g '' {x | h x ≤ c} = {x | h' x ≤ c} := by
  have h1 : (fun x => h (g⁻¹ x)) = h' := by
    rcases hg with e | e
    · exact (e ▸ hm.map g).unique hn
    · exact (e ▸ hm.map g).unique hn.inv
  subst h1
  ext x
  exact ⟨fun ⟨y, hy, e⟩ => e ▸ by simpa using hy,
    fun hx => ⟨g⁻¹ x, hx, IsometryEquiv.apply_inv_self g x⟩⟩

end IsCuspFun

end Hyperbolic.Branched
