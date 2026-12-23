/-
The relative vanishing cycles of a fold for a potential as a smooth family.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Moser
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.GradientFamily
import Canon.Lemmas.FurtherProofs.SeidelSmith.Vanishing.HorizontalLines
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.VanishingCycle

/-!
# The vanishing cycles of a fold for potentials

At each time close to the collision the points that horizontal transport, for the Kähler form of a
potential, carries into a subset `A` of the critical set form the image of `A × S²` under a smooth
map, which depends smoothly on the parameters too and pulls the primitive of the Kähler form back to
that on `A`, up to a differential.

## Main results

* `FurtherProofs.SeidelSmith.IsFold.exists_potentialCycles`
-/

open EmbeddedKahler Filter Function Metric Set SeidelSmith SeidelSmith.Transport
open scoped ContDiff InnerProductSpace Topology

noncomputable section

namespace FurtherProofs.SeidelSmith

variable {P E W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {g : P × E → W} {B : P → E →L[ℂ] E →L[ℂ] ℂ} {o : P → E} {ρ : P → ℝ} {κ : P × E → E}
  {N : P × E → E →L[ℂ] Fin 3 → ℂ} {K : Set (P × E)}

/-- The exterior derivatives of the primitives are the Kähler forms of the potentials. -/
theorem kahlerForm_of_potential {Φ : P → E → ℝ} {η : P × E → E →L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η)
    (hηΦ : ∀ p y v, η (p, y) v = potentialForm (Φ p) y v) (p : P) (y v w : E) :
    kahlerForm η (p, y) v w = KahlerPotential.kahlerForm (Φ p) y v w := by
  have h1 : ∀ v w, fderiv ℝ (fun z => KahlerPotential.liouvilleForm (Φ p) z w) y v =
      fderiv ℝ η (p, y) (0, v) w := fun v w => by
    have h2 : (fun z => KahlerPotential.liouvilleForm (Φ p) z w) = fun z => η (p, z) w :=
      funext fun z => (hηΦ p z w).symm
    have h3 : DifferentiableAt ℝ (fun z => η (p, z)) y :=
      (hη.comp (contDiff_prodMk_right p)).differentiable (by simp) y
    rw [h2, ← fderiv_section (hη.differentiable (by simp) _),
      fderiv_clm_apply h3 (differentiableAt_const w)]
    simp
  rw [KahlerPotential.kahlerForm, h1, h1, kahlerForm]

namespace IsFold

variable [FiniteDimensional ℝ P] [FiniteDimensional ℂ E] [FiniteDimensional ℂ W]
  (h : IsFold g B o ρ κ N K)
include h

/-- **The vanishing cycles of a fold for potentials form a smooth family** at each time near the
collision, and no line to the critical points is lost. -/
theorem exists_potentialCycles {Φ : P → E → ℝ} (hΦ : ContDiff ℝ ∞ (uncurry Φ))
    (hpos : ∀ z ∈ K, ∀ v ≠ 0, 0 < levi (Φ z.1) z.2 v) {e : ℝ}
    (htan : ∀ z ∈ K, ∀ s ∈ Ico e 1, ∀ y ∈ foldFibre g B o ρ z.1 s, ∀ v,
      slope g (z.1, y) v = 0 → B z.1 (y - o z.1) v = 0 → v ∈ tangent (foldFibre g B o ρ z.1 s) y)
    (he1 : e < 1) :
    ∃ s₀ ∈ Ico e 1, ∀ s₁ ∈ Ico s₀ 1,
      ∃ (Ξ : (P × E) × EuclideanSpace ℝ (Fin 3) → E) (m : (P × E) × EuclideanSpace ℝ (Fin 3) → ℝ),
      ContDiff ℝ ∞ Ξ ∧ ContDiff ℝ ∞ m ∧ ∀ p A, (∀ k ∈ A, (p, k) ∈ K) →
        KahlerPotential.vanishingSet (Φ p) (foldFibre g B o ρ p) A s₁ =
          (fun x : E × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) '' (A ×ˢ sphere 0 1) ∧
        InjOn (fun x : E × EuclideanSpace ℝ (Fin 3) => Ξ ((p, x.1), x.2)) (A ×ˢ sphere 0 1) ∧
        (∀ y ∈ KahlerPotential.vanishingSet (Φ p) (foldFibre g B o ρ p) A s₁, ∃ u : ℝ → E,
          u s₁ = y ∧ KahlerPotential.IsTransportLine (Φ p) (foldFibre g B o ρ p) 0 u (Ico s₀ 1)) ∧
        ∀ k ∈ A, ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ∀ k' ∈ tangent A k, ∀ v',
          ⟪v, v'⟫_ℝ = 0 →
            (fderiv ℝ Ξ ((p, k), v) ((0, k'), v') = 0 → k' = 0 ∧ v' = 0) ∧
            potentialForm (Φ p) (Ξ ((p, k), v)) (fderiv ℝ Ξ ((p, k), v) ((0, k'), v')) =
              potentialForm (Φ p) k k' + fderiv ℝ m ((p, k), v) ((0, k'), v') := by
  obtain ⟨η, hη, hηΦ, hηl⟩ := exists_potentialForm hΦ
  have hk := kahlerForm_of_potential hη hηΦ
  have htr : ∀ {p s₀ u}, KahlerPotential.IsTransportLine (Φ p) (foldFibre g B o ρ p) 0 u
      (Ico s₀ 1) ↔ IsHorizontalLine g B o ρ η p s₀ u := by
    simp only [KahlerPotential.IsTransportLine, IsHorizontalLine, hk, zero_mul, add_zero,
      implies_true]
  obtain ⟨Y, U, hKU, hY⟩ := h.exists_isFoldGradient (η := η) ⟨hη, fun z v w => by
    have h1 : ContDiff ℝ ∞ (Φ z.1) := hΦ.comp (contDiff_prodMk_right z.1)
    rw [hk, hk, KahlerPotential.kahlerForm_smul_I (contDiff_infty.1 h1 2)], fun z hz v hv =>
      (hpos z hz v hv).trans_eq (hηl z.1 z.2 v).symm⟩
  obtain ⟨M, hM, s₀, hs₀, hline⟩ := hY.exists_lineBound h hKU he1 htan
  obtain ⟨r, hr, hcyc⟩ := hY.exists_vanishingCycles h hKU hM (r₀ := 1 - s₀) (sub_pos.2 hs₀.2)
    fun z hz τ hτ u hu huU hlim s hs => ((hline z hz (1 - τ)
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ u (hY.isHorizontalLine_of_isGradientLine h hu huU)
        hlim).2.1 s hs).2
  have hs : max s₀ (1 - r / 2) < 1 := max_lt hs₀.2 (sub_lt_self 1 (half_pos hr))
  refine ⟨max s₀ (1 - r / 2), ⟨hs₀.1.trans (le_max_left _ _), hs⟩, fun s₁ hs₁ => ?_⟩
  have hs₁' : s₁ ∈ Ico s₀ 1 := ⟨(le_max_left _ _).trans hs₁.1, hs₁.2⟩
  obtain ⟨Ξ, m, hΞ, hm, hV⟩ := hcyc (1 - s₁)
    ⟨sub_pos.2 hs₁.2, by linarith [(le_max_right _ _).trans hs₁.1]⟩
  rw [sub_sub_cancel] at hV
  refine ⟨Ξ, m, hΞ, hm, fun p A hA => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hV p A hA
  refine ⟨(Subset.antisymm ?_ ?_).trans h1, h2, ?_, fun k hk v hv k' hk' v' hv' => ?_⟩
  · rintro _ ⟨u, rfl, hu, k, hk, hlim⟩
    obtain ⟨h4, h5, -⟩ := hline (p, k) (hA k hk) s₁ hs₁' u (htr.1 hu) hlim
    exact ⟨u, rfl, h4, fun s hs => (h5 s hs).1, k, hk, hlim⟩
  · rintro _ ⟨u, rfl, hu, huU, k, hk, hlim⟩
    exact ⟨u, rfl, htr.2 (hY.isHorizontalLine_of_isGradientLine (z := (p, k)) h hu huU), k, hk,
      hlim⟩
  · rintro _ ⟨u, rfl, hu, k, hk, hlim⟩
    obtain ⟨-, -, u', hu', hl⟩ := hline (p, k) (hA k hk) s₁ hs₁' u (htr.1 hu) hlim
    refine ⟨u', hu' ⟨le_rfl, hs₁.2⟩, fun s hs => ?_⟩
    obtain ⟨h4, V, hV, h5⟩ := htr.2 hl s ⟨(le_max_left _ _).trans hs.1, hs.2⟩
    exact ⟨h4, V, hV.mono (Ico_subset_Ico_left (le_max_left _ _)), h5⟩
  · rw [← hηΦ, ← hηΦ]
    exact h3 k hk v hv k' hk' v' hv'

end IsFold

end FurtherProofs.SeidelSmith

end
