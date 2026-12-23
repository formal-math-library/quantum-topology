/-
Lemmas only: the values of a function on both sides of the shifted longitude on a radius.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossingPaths
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Family

/-!
# Across the shifted longitude on a radius

In the band of the meridian a radius crosses the shifted longitude wherever the shift is steep.  A
function that is constant on the regions changes there by its jump, with the sign of the slope.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.sub_eq_of_radius`: the change.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily Manifold3

noncomputable section

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  (F : WindingFrame S d) {δ : ℝ} {f : ℝ → ℝ}

/-- **Across the shifted longitude on a radius.**  A function that is constant on the regions has
above the longitude its value below it and the jump, if the longitude turns to greater angles
there, and less the jump if it turns to smaller ones. -/
theorem sub_eq_of_radius (hf : IsShift δ f) {C C' : Set S} (hC : IsClosed C) (hC' : IsClosed C')
    (hCC' : C ⊆ range (F.wound f F.μ) ∪ C') {g : S → ℤ}
    (hg : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, g v = g u) {t : ℝ} (ht : |t| < 1) {n : ℤ}
    (hn : HasJump g (F.wound f F.μ) t n) (hnot : F.band F.μ (F.s₀ + f t, t) ∉ C') {τ : ℝ}
    (hτ : 0 < τ)
    (hoff : ∀ u ∈ Icc (-τ) τ, u ≠ 0 → F.band F.μ (F.s₀ + f t, t + u) ∉ C) :
    (0 < deriv f t → g (F.band F.μ (F.s₀ + f t, t + τ)) -
        g (F.band F.μ (F.s₀ + f t, t - τ)) = n) ∧
      (deriv f t < 0 → g (F.band F.μ (F.s₀ + f t, t + τ)) -
        g (F.band F.μ (F.s₀ + f t, t - τ)) = -n) := by
  have hw := F.isCurveFamily_wound hf
  set x := F.band F.μ (F.s₀ + f t, t) with hx
  have hxt : F.wound f F.μ (Circle.exp t) = x := F.wound_self_exp f ht
  set D := Isotopy.bandDeriv (F.band F.μ) (F.s₀ + f t, t) with hD
  have hvel : coordVelocity (F.wound f F.μ) x (Circle.exp t) = D (deriv f t, 1) := by
    rw [← hxt, (hasDerivAt_coordVelocity (hw.contMDiff F.μ) (mem_chart_source ℂ _)).unique
      (hasDerivAt_velocity (hw.contMDiff F.μ) t), F.velocity_wound hf ht]
  have hσd : HasDerivAt (fun u : ℝ => chartAt ℂ x (F.band F.μ (F.s₀ + f t, t + u))) (D (0, 1)) 0 :=
    ((F.isBand F.μ).hasFDerivAt_bandDeriv (F.s₀ + f t, t)).comp_hasDerivAt_of_eq
      (f := fun u : ℝ => (F.s₀ + f t, t + u)) 0
      ((hasDerivAt_const (0 : ℝ) _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)) (by simp)
  have him : (conj (coordVelocity (F.wound f F.μ) x (Circle.exp t)) * D (0, 1)).im =
      deriv f t * signedArea (D (1, 0)) (D (0, 1)) := by
    have e : ∀ u w : ℂ, (conj u * w).im = signedArea u w := fun u w => by
      simp [signedArea, Complex.mul_im]; ring
    rw [hvel, e, Isotopy.signedArea_map]
    simp
  have hpos : 0 < signedArea (D (1, 0)) (D (0, 1)) := F.band_pos F.μ (F.s₀ + f t, t) ht
  have hloc : ∀ᶠ y in 𝓝 (F.wound f F.μ (Circle.exp t)), y ∈ C → y ∈ range (F.wound f F.μ) := by
    filter_upwards [hC'.isOpen_compl.mem_nhds (show F.wound f F.μ (Circle.exp t) ∉ C' by rwa [hxt])]
      with y hy hyC
    exact (hCC' hyC).resolve_right hy
  have key := HS.sub_eq_of_crossing_path hC hg (hw.injective F.μ) (hw.contMDiff F.μ)
    (hw.velocity_ne_zero F.μ) hn hloc (x₀ := x) (by rw [hxt]; exact mem_chart_source ℂ _) hτ
    (σ := fun u => F.band F.μ (F.s₀ + f t, t + u))
    (((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn)
    (by simp only [add_zero]; exact hxt.symm) hoff hσd
  rw [him] at key
  simp only [← sub_eq_add_neg] at key
  exact ⟨fun h => key.1 (mul_pos h hpos), fun h => key.2 (mul_neg_of_neg_of_pos h hpos)⟩

end FloerAnalysis.Surgery.WindingFrame

end
