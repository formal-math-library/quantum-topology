/-
The index on a punctured surface when an eigenvalue of an end crosses zero.
-/
import Canon.Lemmas.FloerApplications.Taubes.Surface.Deformation
import Canon.Lemmas.FloerApplications.Taubes.Surface.WeightedIndex

/-!
# Crossings

If the loop of an operator of Cauchy–Riemann type at a puncture moves through a loop with a kernel
of dimension one, the index of the operator changes by one.

## Main result

* `FarFloer.Taubes.HasSurfaceIndex.cross`
-/

universe u

open EmbeddedContact EmbeddedContact.Ends Filter Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} {v : Parametrisation M} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ} {T T' : v.Domain → ℂ →L[ℝ] ℂ} {n : ℤ}

/-- Operators with the same limits have the same index. -/
theorem hasSurfaceIndex_congr [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}
    (hT : IsSurfacePotential v σ l T A) (hT' : IsSurfacePotential v σ l T' A)
    (hA : ∀ p ∈ v.punctures, IsNondegeneratePotential (A p)) :
    HasSurfaceIndex v σ X T n ↔ HasSurfaceIndex v σ X T' n := by
  have h1 (q : v.Domain) (hq : q ∈ v.punctures) : Continuous fun z : ℝ × ℝ => A q z.2 :=
    (hT.isSymmetricLoop q hq).contDiff.continuous.comp continuous_snd
  have h2 (q : v.Domain) (hq : q ∈ v.punctures) (r : ℝ) (_ : r ∈ Icc (0 : ℝ) 1) :=
    And.intro (hT.isSymmetricLoop q hq) (hA q hq)
  exact ⟨.deform (A := fun _ => A) hX hT hT' h1 h2, .deform (A := fun _ => A) hX hT' hT h1 h2⟩

/-- **Crossings.**  When an eigenvalue of the loop at a puncture crosses zero, the index changes by
the sign of the end. -/
theorem HasSurfaceIndex.cross [CompactSpace v.Domain] [T2Space v.Domain]
    [IsManifold 𝓘(ℂ) ω v.Domain] (hX : IsSurfaceField v σ l X) {p : v.Domain}
    (hp : p ∈ v.punctures) {B : ℝ → ℂ →L[ℝ] ℂ} (hB : IsSymmetricLoop B)
    (hk : Module.finrank ℝ (LinearMap.ker (loopOperator hB)) = 1) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ c : ℝ, c ≠ 0 → |c| ≤ ε → IsNondegeneratePotential fun t => B t + c • .id ℝ ℂ)
    {A A' : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT : IsSurfacePotential v σ l T A)
    (hT' : IsSurfacePotential v σ l T' A') (hA : A p = fun t => B t + (-ε) • .id ℝ ℂ)
    (hA' : A' p = fun t => B t + ε • .id ℝ ℂ)
    (hq : ∀ q ∈ v.punctures, q ≠ p → A' q = A q ∧ IsNondegeneratePotential (A q)) :
    HasSurfaceIndex v σ X T n ↔ HasSurfaceIndex v σ X T' (n + σ p) := by
  classical
  -- a potential with the degenerate loop at the puncture
  obtain ⟨T₀, hT₀, h1⟩ := exists_isSurfacePotential σ l (A := Function.update A p B) fun q hq' => by
    by_cases hqp : q = p
    · subst hqp
      rwa [Function.update_self]
    · rw [Function.update_of_ne hqp]
      exact hT.isSymmetricLoop q hq'
  have h2 := h1 p hp
  rw [Function.update_self] at h2
  -- the index on the functions with a weight at the puncture
  have key {c : ℝ} (hc : c ≠ 0) (hcε : |c| ≤ ε) {T₁ : v.Domain → ℂ →L[ℝ] ℂ}
      {A₁ : v.Domain → ℝ → ℂ →L[ℝ] ℂ} (hT₁ : IsSurfacePotential v σ l T₁ A₁)
      (h3 : A₁ p = fun t => B t + c • .id ℝ ℂ) (h4 : ∀ q ∈ v.punctures, q ≠ p → A₁ q = A q)
      {H : v.Domain → ℝ} (hH : IsHeight v σ (Function.update 0 p c) H) {m : ℤ} :
      HasSurfaceIndex v σ X T₁ m ↔ HasIndexOn (weightedSpace v σ H) (surfaceOperator v X T₀) m := by
    refine (hasSurfaceIndex_congr hX hT₁ ?_ fun q hq' => ?_).trans
      (hasSurfaceIndex_add_height_iff hH)
    · have h5 := hT₀.add_height hX hH
      refine ⟨h5.contMDiffOn, hT₁.isSymmetricLoop, fun q hq' => ?_⟩
      have h6 (t : ℝ) : A₁ q t = Function.update A p B q t +
          (Function.update 0 p c : v.Domain → ℝ) q • .id ℝ ℂ := by
        by_cases hqp : q = p
        · subst hqp
          rw [h3, Function.update_self, Function.update_self]
        · rw [h4 q hq' hqp, Function.update_of_ne hqp, Function.update_of_ne hqp, Pi.zero_apply]
          exact ((congrArg (A q t + ·) (zero_smul ℝ _)).trans (add_zero _)).symm
      simpa only [h6] using h5.tendsto q hq'
    · by_cases hqp : q = p
      · subst hqp
        exact h3 ▸ hg c hc hcε
      · exact h4 q hq' hqp ▸ (hq q hq' hqp).2
  obtain ⟨H, hH⟩ := exists_isHeight v σ (Function.update 0 p (-ε))
  obtain ⟨H', hH'⟩ := exists_isHeight v σ (Function.update 0 p ε)
  rw [key (neg_ne_zero.2 hε.ne') (by rw [abs_neg, abs_of_pos hε]) hT hA (fun _ _ _ => rfl) hH,
    key hε.ne' (abs_of_pos hε).le hT' hA' (fun q hq' hqp => (hq q hq' hqp).1) hH']
  rcases Int.units_eq_one_or (σ p) with hσ | hσ
  · rw [hσ]
    exact (hasIndexOn_weightedSpace_add_one hX hp hB hk hε hg hT₀.contMDiffOn h2 hH hH'
      (by simp [hσ]) (by simp [hσ]) fun q hqp => by simp [hqp]).symm
  · have h3 := hasIndexOn_weightedSpace_add_one hX hp hB hk hε hg hT₀.contMDiffOn h2 hH' hH
      (by simp [hσ]) (by simp [hσ]) (fun q hqp => by simp [hqp]) (k := n - 1)
    rw [hσ, Units.val_neg, Units.val_one, ← sub_eq_add_neg, ← h3, sub_add_cancel]

end FarFloer.Taubes
