/-
The ends of currents between admissible orbit sets.
-/
import Canon.FloerApplications.TaubesIsomorphism.Orientation
import Canon.Lemmas.EmbeddedContact.End

/-!
# Ends of currents between admissible orbit sets

An admissible orbit set has hyperbolic orbits once.  So at most one end of a current to or from it
lies at a hyperbolic orbit, and it covers the orbit once.

## Main result

* `FarFloer.Taubes.EndLabels.IsLabelling.isEndCover`
-/

open EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {p m : Set M →₀ ℕ}
  {𝒞 : Set (ℝ × M) →₀ ℕ} {u : ↥𝒞.support → Parametrisation M}

/-- **Ends of currents between admissible orbit sets** are covers that occur in orientation data,
and a hyperbolic orbit is an end of each sign at most once. -/
theorem EndLabels.IsLabelling.isEndCover [T2Space M] {d : OrientationData α J}
    (hp : IsAdmissibleOrbitSet α p) (hm : IsAdmissibleOrbitSet α m) (hu : Parametrises α J p m 𝒞 u)
    {lab : EndLabels u} (h : lab.IsLabelling d) :
    (∀ k, ∀ q ∈ (u k).punctures, IsEndCover α (lab.orbit k q) (lab.cover k q)) ∧
      ∀ e e' : Σ k, (u k).Domain, e.2 ∈ (u e.1).punctures → e'.2 ∈ (u e'.1).punctures →
        lab.sign e.1 e.2 = lab.sign e'.1 e'.2 → lab.orbit e.1 e.2 = lab.orbit e'.1 e'.2 →
          IsHyperbolicOrbit α (lab.orbit e.1 e.2) → e = e' := by
  classical
  let E (s : ℤˣ) : Finset (Σ k, (u k).Domain) :=
    Finset.univ.sigma fun k => {q ∈ (u k).punctures | lab.sign k q = s}
  let F (C : Set M) (e : Σ k, (u k).Domain) : ℕ :=
    𝒞 (e.1 : Set (ℝ × M)) * Finsupp.single (lab.orbit e.1 e.2) (lab.cover e.1 e.2) C
  have hE (s : ℤˣ) (C : Set M) (hC : IsHyperbolicOrbit α C) : ∑ e ∈ E s, F C e ≤ 1 := by
    obtain ⟨P, N, hPN, h1, h2⟩ := hu.exists_ends
    have h3 (k) := (hPN k).unique ⟨lab.sign k, lab.orbit k, lab.cover k, fun q hq => (h k q hq).1,
      rfl, rfl⟩
    have h4 (n : Set M →₀ ℕ) (hn : n = ∑ k : ↥𝒞.support, 𝒞 (k : Set (ℝ × M)) •
        ∑ q ∈ (u k).punctures with lab.sign k q = s,
          Finsupp.single (lab.orbit k q) (lab.cover k q)) : ∑ e ∈ E s, F C e = n C := by
      simp [hn, E, F, Finset.sum_sigma, Finset.mul_sum]
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact (h4 p (h1.trans (by simp only [h3]))).trans_le (hp.2 C hC)
    · exact (h4 m (h2.trans (by simp only [h3]))).trans_le (hm.2 C hC)
  have hF (e : Σ k, (u k).Domain) (he : e.2 ∈ (u e.1).punctures) :
      0 < lab.cover e.1 e.2 ∧ lab.cover e.1 e.2 ≤ F (lab.orbit e.1 e.2) e := by
    refine ⟨(h e.1 e.2 he).1.1, ?_⟩
    simp only [F, Finsupp.single_eq_same]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 e.1.2))
  refine ⟨fun k q hq => ⟨(h k q hq).1.1, fun hC => ?_⟩, fun e e' he he' hs ho hC => ?_⟩
  · have h1 := Finset.single_le_sum (f := F (lab.orbit k q)) (fun e _ => zero_le)
      (show (⟨k, q⟩ : Σ k, (u k).Domain) ∈ E (lab.sign k q) by simp [E, hq])
    have h2 := hF ⟨k, q⟩ hq
    have h3 := hE (lab.sign k q) _ hC
    simp only at h2
    omega
  · by_contra hne
    have h1 : ({e, e'} : Finset (Σ k, (u k).Domain)) ⊆ E (lab.sign e.1 e.2) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp [E, he]
      · obtain rfl := Finset.mem_singleton.1 hx
        simp [E, he', hs]
    have h2 := (Finset.sum_le_sum_of_subset h1).trans (hE _ _ hC)
    rw [Finset.sum_pair hne] at h2
    have h3 := hF e he
    have h4 := ho ▸ hF e' he'
    omega

end FarFloer.Taubes
