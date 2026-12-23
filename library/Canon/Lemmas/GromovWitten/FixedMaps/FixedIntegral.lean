/-
The invariants of torus-knot branes as integrals over the space of fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BraneIntegral
import Canon.Lemmas.GromovWitten.FixedMaps.FixedOrbifold
import Canon.Lemmas.FurtherNotions.TorusKnotBrane.FixedIntegral

/-!
# Integrals over the space of fixed maps

The equivariant integral `fixedIntegral` is a sum over numbered graphs.  We show that it is the
integral of one class on the space of fixed maps.

## Main result

* `GromovWitten.FixedMaps.fixedIntegral_eq_integral`
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- A cover ends at every vertex that is a point, if constant maps are stable or there are none. -/
theorem exists_slotVertex_eq_of_isPoint (hst : 0 < d ∨ 2 < 2 * g + (h + n)) {v : Fin a ⊕ Fin b}
    (hv : IsPoint Γ m v) : ∃ s, slotVertex Γ m (.inl s) = v := by
  rcases e.eq_zero_or_pos with rfl | he
  · have hd : d = 0 := by simpa using Γ.degree_sum.symm
    have h1 (w) : w = v := by
      obtain ⟨p⟩ := Γ.connected.preconnected w v
      cases p with
      | nil => rfl
      | cons hadj _ =>
        obtain ⟨-, ⟨k, -⟩ | ⟨k, -⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hadj <;>
          exact k.elim0
    have h2 : (slots Γ m v).length = h + n := by
      rw [length_eq_card nodup_slots (S := univ) fun y => by simp [h1 (slotVertex Γ m y)]]
      simp
    have h3 := Γ.genus_eq
    have h4 := Fintype.card_eq_one_iff.2 ⟨v, h1⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h4
    rw [sum_eq_single v (fun w _ hw => absurd (h1 w) hw) (by simp)] at h3
    rw [IsPoint, h2] at hv
    omega
  · exact exists_slotVertex_eq ⟨0, he⟩ v

/-- **The equivariant integral over the fixed maps** is that of one class on their space, times the
factors of the discs. -/
theorem fixedIntegral_eq_integral {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0)
    {μ : Fin h → ℕ} (hμ : ∀ i, 0 < μ i) {γ : List (ℕ × (Fin 2 → ℂ))}
    (hst : 0 < d ∨ 2 < 2 * g + (h + γ.length))
    {x : ComplexCohomology (FixedSpace g h γ.length d)}
    (hx : ∀ Γ : NumberedGraph g h γ.length d,
      ComplexCohomology.pullback ⟨Γ.glue, Γ.continuous_glue⟩ x =
        (∏ k, (γ.get k).2 (vertexPlace (Γ.mark k))) • (graphClass Γ.graph Γ.mark
          (fun i => u / μ i) (-(P + Q) * u) (braneWeights P Q u) fun k => (γ.get k).1).1) :
    fixedIntegral P Q g d u μ γ =
      (∏ i, discClass P Q (μ i) u / μ i) * FixedSpace.integral x := by
  rw [fixedIntegral, FixedSpace.integral_eq_sumFixedGraph, ← sumFixedGraph_mul]
  refine sum_congr rfl fun e _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    congrArg (· / _) (sum_congr rfl fun Γ _ => ?_)
  refine (sum_congr rfl fun m _ => ?_).trans (mul_sum _ _ _).symm
  have hpt (v) := exists_slotVertex_eq_of_isPoint (Γ := Γ) (m := m) (v := v) hst
  rw [dif_pos hpt, hx, map_smul, smul_eq_mul, inv_mul_eq_div, mul_div_assoc, mul_left_comm]
  exact congrArg _ (braneIntegral_eq_graphClass hP hQ hu hμ hpt _)

end GromovWitten.FixedMaps
