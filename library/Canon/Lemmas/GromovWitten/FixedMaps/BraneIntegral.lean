/-
The part of a graph in the invariants of the brane of a torus knot.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.VirtualNormal

/-!
# Fixed maps to the resolved conifold with the brane of a torus knot

The circle that preserves the brane acts on the tangent space of the resolved conifold at `0` with
the weights `-(P + Q)`, `P` and `Q`.

## Main results

* `GromovWitten.FixedMaps.braneIntegral_eq_graphClass`: the integral over the fixed maps with one
  numbered graph and discs.
* `GromovWitten.FixedMaps.graphClass_braneWeights`: its integrand in terms of the virtual class and
  the virtual normal bundle.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e P Q : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}

/-- The weights of the circle on the tangent space of the resolved conifold at `0`. -/
def braneWeights (P Q : ℕ) (u : ℂ) : Fin 3 → ℂ :=
  ![-(P + Q) * u, P * u, Q * u]

theorem tangentWeights_mul (P Q : ℕ) (u : ℂ) (v : Fin a ⊕ Fin b) (i : Fin 3) :
    tangentWeights P Q (vertexPlace v) i * u =
      conifoldWeight (-(P + Q) * u) (braneWeights P Q u) v i := by
  rcases v with v | v <;> fin_cases i <;>
    simp [tangentWeights, vertexPlace, conifoldWeight, frameWeight, lineDegree, braneWeights] <;>
      ring

/-- The weights of the circle at the fixed points are not `0`. -/
theorem conifoldWeight_braneWeights_ne_zero (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0)
    (v : Fin a ⊕ Fin b) (i : Fin 3) :
    conifoldWeight (-(P + Q) * u) (braneWeights P Q u) v i ≠ 0 := by
  rw [← tangentWeights_mul]
  refine mul_ne_zero ?_ hu
  rcases v with v | v <;> fin_cases i <;>
    simp [tangentWeights, vertexPlace, hP.ne', hQ.ne'] <;> norm_cast <;> omega

/-- The virtual class is `0` if the degree of a cover is a multiple of `P + Q`, as then the circle
fixes an obstruction of this cover. -/
theorem virtualClass_braneWeights_eq_zero (hP : 0 < P) (hQ : 0 < Q) (u : ℂ) {k : Fin e} {l : ℕ}
    (hk : (Γ.degree k : ℕ) = (P + Q) * l) :
    virtualClass Γ m (-(P + Q) * u) (braneWeights P Q u) = 0 := by
  have hl : 0 < l := Nat.pos_of_mul_pos_left (hk ▸ Γ.degree_pos k)
  refine virtualClass_eq_zero Γ m (k := k) (r := P * l) (mod_cast Nat.mul_pos hP hl)
    (by rw [hk]; exact_mod_cast Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right hQ) hl) ?_
  have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hl.ne'
  have hPQ : (P + Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.add_pos_left hP Q).ne'
  rw [hk]
  change (P : ℂ) * u + ((P * l : ℤ) : ℂ) * _ = 0
  push_cast
  field_simp
  ring

/-- The integrand is that of the virtual class and the virtual normal bundle: if the circle fixes
the smoothing of the node of a disc with a cover, it fixes an obstruction of this cover too. -/
theorem graphClass_braneWeights (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0) {μ : Fin h → ℕ}
    (hμ : ∀ i, 0 < μ i) (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (κ : Fin n → ℕ) :
    graphClass Γ m (fun i => u / μ i) (-(P + Q) * u) (braneWeights P Q u) κ =
      virtualClass Γ m (-(P + Q) * u) (braneWeights P Q u) *
        Ring.inverse (normalClass Γ m (fun i => u / μ i) (-(P + Q) * u) (braneWeights P Q u)) *
        ∏ y, (-(markBundle Γ m (-(P + Q) * u) (y.natAdd h)).eulerClass
          (two_lt_numPoints Γ m)) ^ κ y := by
  have hPQ : (P + Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.add_pos_left hP Q).ne'
  refine graphClass_eq Γ m _ (mul_ne_zero (neg_ne_zero.2 hPQ) hu)
    (fun i => conifoldWeight_braneWeights_ne_zero (b := b) hP hQ hu (.inl (Γ.leg i)))
    (fun i => div_ne_zero hu (Nat.cast_ne_zero.2 (hμ i).ne')) (or_iff_not_imp_left.2 fun hn => ?_) κ
  push Not at hn
  obtain ⟨i, hi, h0⟩ := hn
  have hμ' : (μ i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hμ i).ne'
  obtain ⟨s, hs⟩ : ∃ s, coverEnds Γ m (.inl (Γ.leg i)) = {s} := by
    obtain ⟨s, hs⟩ := hpt _ hi
    have h1 : 0 < (coverEnds Γ m (.inl (Γ.leg i))).card := card_pos.2 ⟨s, by simpa [coverEnds]⟩
    have h2 : 0 < #{j | (.inl (Γ.leg j) : Fin a ⊕ Fin b) = .inl (Γ.leg i)} :=
      card_pos.2 ⟨i, by simp⟩
    have h3 := length_weightsAt (r := 3) Γ m (fun _ _ => 0) (fun _ => 0) (.inl (Γ.leg i))
    have h4 := length_slots_eq (r := 3) Γ m (fun _ _ => 0) (fun _ => 0) κ (.inl (Γ.leg i))
    have h5 : 2 * (Γ.genus (.inl (Γ.leg i)) : ℕ) + (slots Γ m (.inl (Γ.leg i))).length ≤ 2 := hi
    exact card_eq_one.1 (by omega)
  have hs1 : s.2 = false := by
    have h1 : s ∈ coverEnds Γ m (.inl (Γ.leg i)) := hs ▸ mem_singleton_self s
    rw [← isRight_slotVertex (Γ := Γ) (m := m), (mem_filter.1 h1).2]
    rfl
  have hd : ((Γ.degree s.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos s.1).ne'
  rw [hs, sum_singleton, endWeight, hs1, if_neg Bool.false_ne_true] at h0
  have h1 : ((Γ.degree s.1 : ℕ) : ℂ) = (P + Q) * μ i := by
    field_simp at h0
    linear_combination (mul_eq_zero.1 (h0.trans (mul_zero _))).resolve_left hu
  exact virtualClass_braneWeights_eq_zero hP hQ u (k := s.1) (l := μ i) (by exact_mod_cast h1)

/-- The **integral over the fixed maps with one numbered graph** and discs of windings `μ`, for the
equivariant parameter `u`, is that of the classes over the Euler class of the virtual normal bundle.
-/
theorem braneIntegral_eq_graphClass (hP : 0 < P) (hQ : 0 < Q) {u : ℂ} (hu : u ≠ 0) {μ : Fin h → ℕ}
    (hμ : ∀ i, 0 < μ i) (hpt : ∀ v, IsPoint Γ m v → ∃ s, slotVertex Γ m (.inl s) = v)
    (κ : Fin n → ℕ) :
    Γ.integral P Q u μ (fun v => ((List.finRange n).filter fun k => m k = v).map κ) =
      (∏ i, discClass P Q (μ i) u / μ i) *
        (graphIntegral (fun v => Γ.genus v) (numPoints Γ m) (graphClass Γ m (fun i => u / μ i)
          (-(P + Q) * u) (braneWeights P Q u) κ).1 / ∏ k, ((Γ.degree k : ℕ) : ℂ)) := by
  have hPQ : (P + Q : ℂ) ≠ 0 := by exact_mod_cast (Nat.add_pos_left hP Q).ne'
  rw [FixedGraph.integral]
  simp only [tangentWeights_mul]
  exact congrArg _ (integral_eq_graphClass (fun i => u / μ i) hpt
    (mul_ne_zero (neg_ne_zero.2 hPQ) hu) rfl
      (fun _ => conifoldWeight_braneWeights_ne_zero hP hQ hu)
      (fun i => div_ne_zero hu (Nat.cast_ne_zero.2 (hμ i).ne')) κ)

end GromovWitten.FixedMaps
