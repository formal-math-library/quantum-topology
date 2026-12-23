/-
Multiples of a periodic domain: the first Chern class and maps with connected fibre.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.Additive
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.ConnectedFibre

/-!
# Multiples of a periodic domain

On a pointed Heegaard diagram with one basepoint the pairing with the first Chern class takes on
the multiples of a periodic domain the multiples of its value.  A map to the circle that is dual to
the `m`-th multiple of a periodic domain is, up to a real exponential, the `|m|`-th power of another
map; so `m = ±1` when its fibre is connected.

## Main results

* `FurtherProofs.OpenBook.chernPairing_eq_mul`: the pairing.
* `FurtherProofs.OpenBook.natAbs_eq_one_of_isDual`: maps with a connected fibre.
-/

open scoped Manifold ContDiff Real
open Set Manifold Manifold3 HeegaardFloer HeegaardFloer.HasChernPairing FloerAnalysis

noncomputable section

namespace FurtherProofs.OpenBook

/-- The multiples of a periodic domain are periodic. -/
theorem isPeriodicDomain_mul {M : Type*} [TopologicalSpace M] {S A B b : Set M} {φ : M → ℤ}
    (h : IsPeriodicDomain S A B b φ) (n : ℤ) : IsPeriodicDomain S A B b fun y => n * φ y :=
  ⟨fun x hx y hy => congrArg (n * ·) (h.1 x hx y hy), fun y hy => by
      show n * φ y = 0
      rw [h.2.1 y hy, mul_zero], fun p hp c hc q hq => by
      simp only [mul_left_comm _ n, ← Finset.mul_sum]
      rw [h.2.2 p hp c hc q hq, mul_zero]⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + 1 - 1) → Circle → M} {w : Fin 1 → M} {φ ψ : M → ℤ}
  {o : Manifold.Orientation (𝓡 3) M}

/-- A pairing sees a domain only on the surface off the circles. -/
theorem hasChernPairing_congr {s : Manifold.VectorFieldClass (𝓡 3) M} {k : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s k)
    (he : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), ψ y = φ y) :
    HasChernPairing o H₁ H₂ α β ψ s k := by
  obtain ⟨e, hf, u, hu, θ, ho, hs, hu', hθ, hθ1, hd, hk⟩ := h
  exact ⟨e, hf, u, hu, θ, ho, hs, hu', hθ, hθ1, Orientation.isDual_congr hd he, hk⟩

/-- **The pairing of a multiple** is the multiple of the pairing. -/
theorem chernPairing_eq_mul (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    {s : Manifold.VectorFieldClass (𝓡 3) M} {k l n : ℤ}
    (hφ : HasChernPairing o H₁ H₂ α β φ s k) (hψ : HasChernPairing o H₁ H₂ α β ψ s l)
    (hn : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = n * ψ y) : k = n * l := by
  have hex (m : ℤ) : ∃ r, HasChernPairing o H₁ H₂ α β (fun y => m * ψ y) s r := by
    obtain ⟨e, he, -, -, θ, ho, -, -, hθ, hθ1, hd, -⟩ := id hψ
    obtain ⟨η, hη⟩ := Orientation.exists_isDual_of_isPeriodicDomain o hD (isPeriodicDomain_mul
      (SpinAdmissible.isPeriodicDomain_of_isDual hθ.continuous hθ1 hd (b := ∅) (by simp)) m)
    exact SpinAdmissible.exists_hasChernPairing o he ho (continuous_subtype_val.comp η.continuous)
      (fun y => Circle.norm_coe _) hη s
  choose r hr using hex
  have hadd (m m' : ℤ) : r (m + m') = r m + r m' :=
    SpinAdmissible.hasChernPairing_add hD (hr m) (hr m') (by simpa only [add_mul] using hr (m + m'))
  have hmul : r n = n * r 1 := by
    simpa using map_zsmul (AddMonoidHom.mk' r hadd) n 1
  rw [SpinAdmissible.hasChernPairing_unique hD (hasChernPairing_congr (hr n) hn) hφ |>.symm, hmul,
    SpinAdmissible.hasChernPairing_unique hD (hr 1) (by simpa using hψ)]

/-- The powers of a map are dual to the multiples of the domain. -/
theorem isDual_pow (o : Manifold.Orientation (𝓡 3) M)
    (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {θ : C(M, Circle)}
    (h : IsDual H₁ H₂ α β φ fun y => (θ y : ℂ)) (m : ℕ) :
    IsDual H₁ H₂ α β (fun y => m * φ y) fun y => ((θ ^ m) y : ℂ) := by
  induction m with
  | zero =>
    refine Orientation.isDual_of_surface_lifts o hD (θ ^ 0) (f₁ := fun _ => 0) (f₂ := fun _ => 0)
      continuousOn_const continuousOn_const ?_ ?_ ?_ <;> simp
  | succ m ih =>
    simpa only [pow_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul] using
      Orientation.isDual_mul o hD ih h

/-- **A map with a connected fibre is dual to no proper multiple.** -/
theorem natAbs_eq_one_of_isDual (o : Manifold.Orientation (𝓡 3) M)
    (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w) {ρ : M → ℂ} (hρ : Continuous ρ)
    (hρ1 : ∀ x, ‖ρ x‖ = 1) (hd : IsDual H₁ H₂ α β φ ρ) {b : Set M}
    (hψ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) b ψ) {m : ℤ}
    (hm : ∀ y ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β), φ y = m * ψ y)
    (hfib : IsPreconnected {x | ρ x = 1})
    (hlift : ¬ ∃ f : M → ℝ, Continuous f ∧ ∀ x, ρ x = Complex.exp (2 * π * f x * Complex.I)) :
    m.natAbs = 1 := by
  obtain ⟨θ, hθ⟩ := Orientation.exists_isDual_of_isPeriodicDomain o hD
    (isPeriodicDomain_mul hψ m.sign)
  obtain ⟨f, hf, hfρ⟩ := SpinAdmissible.exists_lift_of_isDual hD hρ
    (θ' := fun y => ((θ ^ m.natAbs) y : ℂ))
    (continuous_subtype_val.comp (θ ^ m.natAbs).continuous) hρ1 (fun y => Circle.norm_coe _) hd
    (Orientation.isDual_congr (isDual_pow o hD hθ m.natAbs) fun y hy => by
      rw [hm y hy, ← mul_assoc, mul_comm (m.natAbs : ℤ), Int.sign_mul_natAbs])
  rcases Nat.eq_zero_or_pos m.natAbs with h0 | h0
  · refine (hlift ⟨f, hf, fun x => ?_⟩).elim
    rw [hfρ x, h0, pow_zero]
    exact one_mul _
  refine eq_one_of_eq_pow
    (σ := fun x => θ x * Complex.exp (2 * π * (f x / m.natAbs : ℝ) * Complex.I))
    ?_ (fun x => ?_) h0 (fun x => ?_) hfib hlift
  · fun_prop
  · rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_exp]
    simp
  · have h1 : (m.natAbs : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
    have h2 : (m.natAbs : ℂ) * (2 * π * (f x / m.natAbs : ℝ) * Complex.I) =
        2 * π * f x * Complex.I := by
      push_cast
      field_simp
    rw [hfρ x, mul_pow, ← Complex.exp_nat_mul, h2]
    rfl

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
