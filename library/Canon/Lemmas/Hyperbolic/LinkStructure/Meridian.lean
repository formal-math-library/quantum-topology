/-
The meridian holonomy of deformed link structures.
-/
import Canon.Hyperbolic.LinkConeVolume
import Canon.Lemmas.Hyperbolic.LinkStructure.ConeMeridian

/-!
# The meridian holonomy of deformed link structures

A meridian about a singular point of cone angle `2π|a|` has the holonomy that belongs to the
parameter `a`, and to the parameter `-a`: the sign depends on the orientation of the meridian.

## Main results

* `Hyperbolic.IsDeformedLinkStructure.HasMeridianHolonomy.neg`.
* `Hyperbolic.IsDeformedLinkStructure.hasMeridianHolonomy_of_hasConeChart`.
-/

open Set Metric Filter Topology Real

noncomputable section

namespace Hyperbolic.IsDeformedLinkStructure

open ConeModel

variable {N : Type*} [TopologicalSpace N] {L : Set N} {m : MetricSpace ↥Lᶜ} {y : N} {a : ℝ}

/-- The opposite parameter: turn the meridian round. -/
theorem HasMeridianHolonomy.neg (h : HasMeridianHolonomy L m y a) :
    HasMeridianHolonomy L m y (-a) := by
  obtain ⟨φ, dev, g, hy, ht, hL, hdev, h10, h00, hg, hζ⟩ := h
  let c : ℂ × ℝ ≃ₜ ℂ × ℝ := Complex.conjCLE.toHomeomorph.prodCongr (Homeomorph.refl ℝ)
  have hc : ∀ w s, (φ.transHomeomorph c).symm (Complex.exp w, s) =
      φ.symm (Complex.exp (starRingEnd ℂ w), s) := fun w s => by
    show φ.symm (starRingEnd ℂ (Complex.exp w), s) = _
    rw [Complex.exp_conj]
  have hi : ∀ w : ℂ, starRingEnd ℂ w =
      starRingEnd ℂ (w + 2 * π * Complex.I) + 2 * π * Complex.I := fun w => by
    simp [map_add, map_ofNat]
  have hdet : g 0 0 * g 1 1 = 1 := by
    have := g.2
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
    exact this
  have hcont : Continuous fun p : ℂ × ℝ => (starRingEnd ℂ p.1, p.2) :=
    (Complex.continuous_conj.comp continuous_fst).prodMk continuous_snd
  refine ⟨φ.transHomeomorph c, fun p => dev (starRingEnd ℂ p.1, p.2), g⁻¹, hy, ?_, fun x hx => ?_,
    fun p => ?_, ?_, ?_, fun w s => ?_, fun ha => ?_⟩
  · show c.symm ⁻¹' φ.target = univ
    rw [ht, preimage_univ]
  · refine (hL x hx).trans ?_
    show _ ↔ starRingEnd ℂ (φ x).1 = 0
    rw [map_eq_zero]
  · obtain ⟨U, hU, hd⟩ := hdev (starRingEnd ℂ p.1, p.2)
    refine ⟨_, hcont.continuousAt.preimage_mem_nhds hU, fun q hq q' hq' x x' hx hx' => ?_⟩
    rw [hc] at hx hx'
    exact hd _ hq _ hq' x x' hx hx'
  · rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    simp [h10]
  · rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    show g 1 1 = _
    rw [eq_inv_of_mul_eq_one_right hdet, h00, ← Complex.exp_neg]
    push_cast
    ring_nf
  · have h1 := hg (starRingEnd ℂ (w + 2 * π * Complex.I)) s
    rw [← hi] at h1
    show dev _ = moebius g⁻¹ (dev (starRingEnd ℂ w, s))
    rw [h1, map_inv]
    exact (IsometryEquiv.inv_apply_self _ _).symm
  · obtain ⟨ζ, hζc, hζ1, hζ2⟩ := hζ (neg_ne_zero.1 ha)
    refine ⟨fun p => ζ (starRingEnd ℂ p.1, p.2), hζc.comp hcont, fun p => hζ1 _, fun w s => ?_⟩
    have h1 := hζ2 (starRingEnd ℂ (w + 2 * π * Complex.I)) s
    rw [← hi] at h1
    show ζ _ = ζ (starRingEnd ℂ w, s) + _
    rw [h1]
    push_cast
    ring

/-- **The meridian at a cone axis.** On the space `N` without a closed set `K` let a metric be
given that agrees with `m` near each point, also near the points of `L`.  About a point of `L` of
cone angle `2π|a|` the meridian has the holonomy of the parameter `a`. -/
theorem hasMeridianHolonomy_of_hasConeChart {K : Set N} (hK : IsClosed K) {Y : Type*}
    [MetricSpace Y] (e : ↥Kᶜ ≃ₜ Y) (hm : ∀ z : Y, ∃ r > 0, ∀ (x x' : ↥Lᶜ) (u u' : ↥Kᶜ),
      (u : N) = x → (u' : N) = x' → e u ∈ ball z r → e u' ∈ ball z r →
        m.dist x x' = dist (e u) (e u'))
    (y : ↥Kᶜ) (hy : (y : N) ∈ L) (ha : a ≠ 0)
    (hc : HasConeChart Y (e '' {u | (u : N) ∈ L}) (2 * π * |a|) (e y)) :
    HasMeridianHolonomy L m y a := by
  have key : HasMeridianHolonomy L m y |a| := by
    obtain ⟨φ, dev, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
      hc.exists_meridian hK e hm y hy (abs_pos.2 ha)
    exact ⟨φ, dev, g, h1, h2, h3, h4, h5, h6, h7, fun _ => h8⟩
  rcases abs_choice a with h | h <;> rw [h] at key
  · exact key
  · rw [← neg_neg a]
    exact key.neg

end Hyperbolic.IsDeformedLinkStructure
