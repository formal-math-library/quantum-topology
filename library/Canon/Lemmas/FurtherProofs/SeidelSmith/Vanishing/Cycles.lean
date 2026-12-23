/-
The relative vanishing cycles of a fold as a smooth family.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.PotentialCycles
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatLines

/-!
# The vanishing cycles of a fold

At a time close to the collision the points that horizontal transport carries into a subset `A` of
the critical set form the image of `A × S²` under a smooth map, which depends smoothly on the
parameters too and pulls the Liouville form back to that of `A`, up to a differential.  This is the
case of the potential `‖y‖² / 4`.

## Main results

* `FurtherProofs.SeidelSmith.IsFold.exists_vanishingCycles`
-/

open EmbeddedKahler Function Metric Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace

namespace FurtherProofs.SeidelSmith.IsFold

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ} {κ : P × E → E}
  {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K : Set (P × E)} (h : IsFold g B o ρ κ N K) {e : ℝ}
  (htan : ∀ z ∈ K, ∀ s ∈ Ico e 1, ∀ y ∈ foldFibre g B o ρ z.1 s, ∀ v,
    slope g (z.1, y) v = 0 → B z.1 (y - o z.1) v = 0 → v ∈ tangent (foldFibre g B o ρ z.1 s) y)
include h htan

/-- In the fibres of a fold the lines for the flat potential are those of the Hermitian metric. -/
theorem isTransportLine_flat_iff {z : P × E} (hz : z ∈ K) {s₀ : ℝ} (hs₀ : e ≤ s₀) {u : ℝ → E} :
    KahlerPotential.IsTransportLine (fun y => ‖y‖ ^ 2 / 4) (foldFibre g B o ρ z.1) 0 u (Ico s₀ 1) ↔
      IsTransportLine (foldFibre g B o ρ z.1) 0 u (Ico s₀ 1) := by
  refine forall₂_congr fun s hs => and_congr_right fun hu => exists_congr fun V =>
    and_congr_right fun _ => ?_
  simp only [KahlerPotential.kahlerForm_add_mul_flat]
  refine KahlerPotential.forall_symplecticForm_iff fun v hv => ?_
  obtain ⟨h1, h2⟩ := h.of_mem_tangent_foldFibre hu hv
  exact htan z hz s ⟨hs₀.trans hs.1, hs.2⟩ _ hu _ (by rw [map_smul, h1, smul_zero])
    (by rw [map_smul, h2, smul_zero])

variable [FiniteDimensional ℝ P] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]

/-- **The vanishing cycles of a fold form a smooth family**, near the time of the collision. -/
theorem exists_vanishingCycles (he1 : e < 1) :
    ∃ s₁ ∈ Ico e 1, ∃ (Ξ : (P × E) × EuclideanSpace ℝ (Fin 3) → E)
      (m : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ ∞ Ξ ∧ ContDiff ℝ ∞ m ∧
      ∀ p A, (∀ k ∈ A, (p, k) ∈ K) →
        vanishingSet (foldFibre g B o ρ p) A s₁ =
          (fun x : E × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) '' (A ×ˢ sphere 0 1) ∧
        InjOn (fun x : E × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) (A ×ˢ sphere 0 1) ∧
        ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k' ∈ tangent A k, ∀ v',
          ⟪v, v'⟫_ℝ = 0 →
            (fderiv ℝ Ξ ((p, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
            liouvilleForm (Ξ ((p, k), v)) (fderiv ℝ Ξ ((p, k), v) ((0, k'), v')) =
              liouvilleForm k k' + fderiv ℝ m ((p, k), v) ((0, k'), v') := by
  have hψ := KahlerPotential.isKahlerPotential_flat (E := E)
  obtain ⟨s₀, hs₀, hc⟩ := h.exists_potentialCycles (Φ := fun _ y => ‖y‖ ^ 2 / 4)
    (hψ.contDiff.comp contDiff_snd) (fun z _ v hv => by
      rw [← KahlerPotential.kahlerForm_self_smul_I (contDiff_infty.1 hψ.contDiff 2)]
      exact hψ.pos z.2 v hv) htan he1
  obtain ⟨Ξ, m, hΞ, hm, hV⟩ := hc s₀ ⟨le_rfl, hs₀.2⟩
  refine ⟨s₀, hs₀, Ξ, m, hΞ, hm, fun p A hA => ?_⟩
  obtain ⟨h1, h2, -, h3⟩ := hV p A hA
  refine ⟨h1 ▸ ?_, h2, fun k hk v hv k' hk' v' hv' => ?_⟩
  · refine Set.ext fun y => exists_congr fun u => and_congr_right fun _ =>
      ⟨fun hu => ?_, fun hu => ?_⟩
    · obtain ⟨hu, k, hk, hlim⟩ := hu
      exact ⟨(h.isTransportLine_flat_iff htan (hA k hk) hs₀.1).2 hu, k, hk, hlim⟩
    · obtain ⟨hu, k, hk, hlim⟩ := hu
      exact ⟨(h.isTransportLine_flat_iff htan (hA k hk) hs₀.1).1 hu, k, hk, hlim⟩
  · simp only [← KahlerPotential.liouvilleForm_flat]
    exact h3 k hk v hv k' hk' v' hv'

end FurtherProofs.SeidelSmith.IsFold
