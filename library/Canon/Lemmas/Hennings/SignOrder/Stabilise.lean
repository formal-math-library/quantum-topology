/-
The sign of two families of curves on a Heegaard surface with one more handle.
-/
import Canon.Lemmas.Hennings.KernelSignBlock
import Canon.Lemmas.Hennings.SignOrder.Positive
import Canon.Lemmas.Hennings.SignOrder.PairSign

/-!
# The sign and stabilisation

A Heegaard surface gets one more handle, and the diagram on it one more lower and one more upper
circle, which cross each other once and meet no other circle. If the crossing is positive, the order
of the circles stays positive or stays not positive.

## Main results

* `AdditionalLemmas.SignOrder.areHomologous_tail`: homologous combinations of circles on the new surface
  which do not contain the new circles are homologous on the old surface.
* `AdditionalLemmas.SignOrder.pairSign_cons`: the sign for the new diagram.
-/

open Kuperberg Set AdditionalLemmas.Hennings
open scoped Manifold ContDiff

namespace AdditionalLemmas.SignOrder

section Homology

variable {M : Type*} [TopologicalSpace M] {R R' : Set M} {g : ℕ} {α β : Fin g → Circle → M}
  {a b : Circle → M} {q : M → M} {u v : Fin (g + 1) → ℝ}

/-- Two families of closed curves on the surface `R'` consist of curves of the surface `R` and of
one more curve each. If a map of `R'` to `R` fixes the points of the curves of `R`, then
combinations without the new curves which are homologous in `R'` are homologous in `R`. -/
theorem areHomologous_tail (h : AreHomologous R' (Fin.cons a α) (Fin.cons b β) u v) (hu : u 0 = 0)
    (hv : v 0 = 0) (hq : ContinuousOn q R') (hR : MapsTo q R' R) (hα : ∀ i z, q (α i z) = α i z)
    (hβ : ∀ j z, q (β j z) = β j z) (ha : Continuous a) (hb : Continuous b) (haR : ∀ z, a z ∈ R')
    (hbR : ∀ z, b z ∈ R') : AreHomologous R α β (Fin.tail u) (Fin.tail v) := by
  intro f k l hf hk hl
  have hfq : ContinuousOn (f ∘ q) R' := hf.comp hq hR
  obtain ⟨k₀, hk₀⟩ := exists_hasWinding hfq ha haR
  obtain ⟨l₀, hl₀⟩ := exists_hasWinding hfq hb hbR
  have hc : ∀ {γ : Circle → M} {w : ℤ}, (∀ z, q (γ z) = γ z) → HasWinding f γ w →
      HasWinding (f ∘ q) γ w := by
    rintro γ w h1 ⟨φ, h2, h3, h4⟩
    exact ⟨φ, h2, fun s => by rw [Function.comp_apply, h1, h3], h4⟩
  have h1 := h (f ∘ q) (Fin.cons k₀ k) (Fin.cons l₀ l) hfq
    (Fin.cases hk₀ fun i => hc (hα i) (hk i)) (Fin.cases hl₀ fun j => hc (hβ j) (hl j))
  simpa [Fin.sum_univ_succ, Fin.tail, hu, hv] using h1

end Homology

/-- The intersection numbers of the circles with one more pair which meets in one point. -/
theorem intersectionMatrix_cons {g c : ℕ} (lower upper : Fin g → List (Fin c)) (ε : Fin c → ℤˣ)
    (η : ℤˣ) : intersectionMatrix (Fin.cons [0] fun i => (lower i).map Fin.succ)
      (Fin.cons [0] fun j => (upper j).map Fin.succ) (Fin.cons η ε) =
        Matrix.of (Fin.cons (Fin.cons ((η : ℤ) : ℝ) 0)
          fun i => Fin.cons 0 (intersectionMatrix lower upper ε i)) := by
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [intersectionMatrix, Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_ne_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {M : Type*}
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Manifold.Orientation 𝓘(ℝ, E) M} {g c : ℕ} {H₁ H₂ H₁' H₂' : Set M}
  {α β : Fin g → Circle → M} {lower upper : Fin g → List (Fin c)} {ε : Fin c → ℤˣ}
  {a b : Circle → M} {q : M → M}

/-- **The sign after a stabilisation.** The new Heegaard surface is mapped to the old one by a map
which fixes the points of the old circles, and the two new circles have one positive crossing. -/
theorem pairSign_cons (h : HasSmoothCode o H₁ H₂ α β lower upper ε)
    (h' : HasSmoothCode o H₁' H₂' (Fin.cons a α) (Fin.cons b β)
      (Fin.cons [0] fun i => (lower i).map Fin.succ) (Fin.cons [0] fun j => (upper j).map Fin.succ)
      (Fin.cons 1 ε))
    (hq : ContinuousOn q (H₁' ∩ H₂')) (hR : MapsTo q (H₁' ∩ H₂') (H₁ ∩ H₂))
    (hα : ∀ i z, q (α i z) = α i z) (hβ : ∀ j z, q (β j z) = β j z) (ha : Continuous a)
    (hb : Continuous b) (haR : ∀ z, a z ∈ H₁' ∩ H₂') (hbR : ∀ z, b z ∈ H₁' ∩ H₂') :
    pairSign o H₁' H₂' (Fin.cons a α) (Fin.cons b β) = pairSign o H₁ H₂ α β := by
  refine pairSign_eq_of_iff ?_
  obtain ⟨N, hN, e⟩ := h.exists_matchesKernels
  obtain ⟨N', hN', e'⟩ := h'.exists_matchesKernels
  have hA := intersectionMatrix_cons lower upper ε 1
  have h00 : intersectionMatrix (Fin.cons [0] fun i => (lower i).map Fin.succ)
      (Fin.cons [0] fun j => (upper j).map Fin.succ) (Fin.cons 1 ε) 0 0 = 1 := by simp [hA]
  rw [h.isPositivePair_iff, h'.isPositivePair_iff, e, e',
    hasKernelSign_cons_iff hN hN' (by simp [h00]) (fun j => by simp [hA])
      (fun i => by simp [hA]) (by ext i j; simp [hA]) fun p hp h1 h2 => ?_, h00, mul_one]
  rw [← SetLike.mem_coe, ← e'] at hp
  rw [← SetLike.mem_coe, ← e]
  exact areHomologous_tail hp h1 h2 hq hR hα hβ ha hb haR hbR

end AdditionalLemmas.SignOrder
