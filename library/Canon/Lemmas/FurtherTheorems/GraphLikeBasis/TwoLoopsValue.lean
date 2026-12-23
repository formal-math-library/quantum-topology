/-
The sum of the coefficients of a coloured graph of two loops and a stick.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.Link
import Canon.Lemmas.Skein.LollipopTwoGraph
import Canon.Lemmas.TemperleyLieb.JonesWenzlTwoSum
import Canon.WRT.LollipopTree

/-!
# Two loops and a stick where each link counts one

The graph-like vector of loops coloured one and a stick coloured two is a sum over the two diagrams
on the stick, with the coefficients `1` and `-δ⁻¹` of the Jones–Wenzl idempotent.

## Main results

* `FurtherTheorems.GraphLikeBasis.TwoLoops.apply_sum_eq`: the value of this sum under a functional that
  is `1` on both diagrams.
-/

open WRT Skein TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.TwoLoops

/-- The stick of two loops is the same at both. -/
theorem stickColour_graph (σ : Fin 3 → ℕ) (i : Fin 2) :
    stickColour LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) σ i = σ 2 := by
  have h : ∀ i : Fin 2, (LollipopTwoGraph.graph.halfEdges (LollipopTwoGraph.graph.ends
      ((![0, 1] : Fin 2 → Fin 3) i) false)).filter (fun h => h.1 ≠ (![0, 1] : Fin 2 → Fin 3) i) =
        {(2, decide (i = 1))} := by
    simp only [StripGraph.halfEdges, LollipopTwoGraph.graph]
    decide
  rw [stickColour, h, Finset.sum_singleton]

/-- Loops coloured one with a stick coloured two keep their colours. -/
theorem halfStickColouring_graph :
    halfStickColouring LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2] =
      ![1, 1, 2] := by
  funext e
  unfold halfStickColouring
  fin_cases e
  · rw [dif_pos ⟨0, rfl⟩, stickColour_graph]; simp
  · rw [dif_pos ⟨1, rfl⟩, stickColour_graph]; simp
  · rw [dif_neg (by rintro ⟨i, hi⟩; fin_cases i <;> simp [Fin.ext_iff] at hi)]

/-- Their power of `1 - A²` is `-1`. -/
theorem relLollipopFactor_graph (A : ℂˣ) :
    relLollipopFactor LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) A ![1, 1, 2] =
      (1 - (A : ℂ) ^ 2)⁻¹ := by
  rw [relLollipopFactor, trunkHalf, if_neg (by
    simp only [StripGraph.halfEdges, LollipopTwoGraph.graph]
    decide)]
  simp [stickColour_graph]

/-- **The value of loops coloured one and a stick coloured two where each link counts one.** -/
theorem apply_sum_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (φ : V →ₗ[ℂ] ℂ) (A : ℂˣ) (δ x : ℂ) :
    let σ' := halfStickColouring LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2]
    let b := loopExponent LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) ![1, 1, 2]
    ∀ w : (∀ e, Diagram (σ' e) (σ' e)) → Finset (Σ i, Fin (b i)) → V, (∀ D s, φ (w D s) = 1) →
      φ (relLollipopFactor LollipopTwoGraph.graph (![0, 1] : Fin 2 → Fin 3) A ![1, 1, 2] •
        ∑ D, ∑ s, (x ^ (∑ i, b i) * 2 ^ sᶜ.card *
          ∏ e, (TL.basis ℂ δ (σ' e)).repr (jonesWenzl ℂ δ (σ' e)) (D e)) • w D s) =
        (1 - (A : ℂ) ^ 2)⁻¹ * (1 - δ⁻¹) := by
  intro σ' b w hw
  have hb : ∀ i, b i = 0 := fun i => by
    simp only [b, loopExponent, stickColour_graph]
    fin_cases i <;> rfl
  have : IsEmpty (Σ i, Fin (b i)) := ⟨fun q => (q.2.cast (hb q.1)).elim0⟩
  have h1 : ∀ {n : ℕ}, n ≤ 1 →
      ∑ d, (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) d = 1 := fun {n} hn => by
    have := FurtherTheory.subsingleton_diagram hn
    rw [Fintype.sum_subsingleton _ (Diagram.id n), FurtherTheory.repr_jonesWenzl_le_one δ hn]
  have h2 : ∑ d, (TL.basis ℂ δ 2).repr (jonesWenzl ℂ δ 2) d = 1 - δ⁻¹ := by
    rw [← Ring.inverse_eq_inv', ← sum_repr_jonesWenzl_two, ← Fintype.piFinset_univ,
      ← Finset.prod_univ_sum, Fin.prod_univ_one]
  simp only [map_smul, map_sum, hw, smul_eq_mul, mul_one, relLollipopFactor_graph]
  congr 1
  simp only [Fintype.sum_subsingleton _ (∅ : Finset (Σ i, Fin (b i))), hb, Finset.sum_const_zero,
    pow_zero, one_mul, Finset.eq_empty_of_isEmpty (∅ᶜ : Finset (Σ i, Fin (b i))),
    Finset.card_empty]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum, Fin.prod_univ_three]
  let f : ℕ → ℂ := fun n => ∑ d, (TL.basis ℂ δ n).repr (jonesWenzl ℂ δ n) d
  show f (σ' 0) * f (σ' 1) * f (σ' 2) = _
  rw [show σ' = ![1, 1, 2] from halfStickColouring_graph]
  show f 1 * f 1 * f 2 = _
  rw [show f 1 = 1 from h1 le_rfl, show f 2 = _ from h2, one_mul, one_mul]

end FurtherTheorems.GraphLikeBasis.TwoLoops
