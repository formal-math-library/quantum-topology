/-
The pentagon maps of the complex of all rectangles and the Maslov functions of placements.
-/
import Canon.Lemmas.Grid.CommutationDegree
import Canon.Lemmas.Grid.StabilizationMaslov
import Canon.Lemmas.Grid.Torsion.WeightedPentagon
import Canon.Lemmas.Grid.Weight.Universal

/-!
# Commutation without marks

With all variables equal to one the pentagon maps through the bottoms of two rows `ra`, `rb` at
the circle between two adjacent columns are chain maps of the sum of all empty rectangles, and
their composite is homotopic to the identity.  The first does not lower the Maslov count of a
placement whose marks in the two columns are separated by the two rows.

## Main results

* `Grid.rectSum_pentagon`: the pentagons give a chain map.
* `Grid.pentagon_pentagon`: the composite of the two is homotopic to the identity.
* `Grid.maslovSum_le_of_pentCond`: the count of a placement across a pentagon.
-/

open Finset

namespace Grid

variable {n : ℕ} {i j : Fin n}

/-- Two rectangle sums in a row on a state. -/
theorem rectSumOn_rectSumOn_single (cond₁ cond₂ : RectB n → Prop) [DecidablePred cond₁]
    [DecidablePred cond₂] (x : Equiv.Perm (Fin n)) :
    rectSumOn cond₂ (rectSumOn cond₁ (Finsupp.single x 1)) =
      ∑ r₁ ∈ univ.filter (fun r : EmptyRectB n => r.src = x),
        ∑ r₂ ∈ univ.filter (fun r : EmptyRectB n => r.src = r₁.tgt),
          if cond₁ r₁.rect ∧ cond₂ r₂.rect then Finsupp.single r₂.tgt (1 : ZMod 2) else 0 := by
  rw [rectSumOn_single, map_sum]
  refine sum_congr rfl fun r₁ _ => ?_
  by_cases h : cond₁ r₁.rect
  · simp [h, rectSumOn_single]
  · simp [h]

/-- **The pentagons give a chain map.** -/
theorem rectSum_pentagon (hij : (i : ℕ) + 1 = j) (ra : Fin n)
    (v : Equiv.Perm (Fin n) →₀ ZMod 2) :
    rectSum n (rectSumOn (PentCond j ra) v) = rectSumOn (PentCond j ra) (rectSum n v) := by
  refine LinearMap.congr_fun (f := rectSum n ∘ₗ rectSumOn (PentCond j ra))
    (g := rectSumOn (PentCond j ra) ∘ₗ rectSum n) (Finsupp.lhom_ext fun x a => ?_) v
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  have key := sum_pent_terms_weighted (M := Equiv.Perm (Fin n) →₀ ZMod 2) hij ra (fun _ => 1)
    (fun _ z => Finsupp.single z 1) x
  simp only [one_smul, CharTwo.add_self_eq_zero, zero_smul, sum_add_distrib] at key
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← rectSumOn_true, rectSumOn_rectSumOn_single,
    rectSumOn_rectSumOn_single]
  simp only [and_true, true_and]
  rw [← sub_eq_zero, ZModModule.sub_eq_add, add_comm]
  exact key

/-- **The two pentagon maps are inverse up to homotopy.** -/
theorem pentagon_pentagon (hij : (i : ℕ) + 1 = j) {ra rb : Fin n} (hab : ra ≠ rb)
    (v : Equiv.Perm (Fin n) →₀ ZMod 2) :
    rectSumOn (PentCond j rb) (rectSumOn (PentCond j ra) v) =
      v + (rectSum n (rectSumOn (HexCond j ra rb) v) +
        rectSumOn (HexCond j ra rb) (rectSum n v)) := by
  refine LinearMap.congr_fun (f := rectSumOn (PentCond j rb) ∘ₗ rectSumOn (PentCond j ra))
    (g := LinearMap.id + (rectSum n ∘ₗ rectSumOn (HexCond j ra rb) +
      rectSumOn (HexCond j ra rb) ∘ₗ rectSum n)) (Finsupp.lhom_ext fun x a => ?_) v
  rw [← mul_one a, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul]
  congr 1
  have h2 : ∀ m : Equiv.Perm (Fin n) →₀ ZMod 2, m + m = 0 := ZModModule.add_self
  have key := sum_hex_terms_signed (fun _ => 1) (Or.inl h2) hij hab
    (fun _ z => Finsupp.single z (1 : ZMod 2)) x
  have hs : ∀ r r' : RectB n, ∀ m : Equiv.Perm (Fin n) →₀ ZMod 2,
      (sideSign j r * sideSign j r') • m = m := fun r r' m => by
    unfold sideSign
    split_ifs <;> simp [ZModModule.neg_eq_self]
  simp only [mul_one, Units.val_one, one_smul, hs, sum_add_distrib, ZModModule.neg_eq_self] at key
  rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.id_apply, ← rectSumOn_true, rectSumOn_rectSumOn_single,
    rectSumOn_rectSumOn_single, rectSumOn_rectSumOn_single]
  simp only [and_true, true_and]
  ext y
  have hy := DFunLike.congr_fun key y
  have haux : ∀ a b c d : ZMod 2, a + b + c = d → c = d + (b + a) := by decide
  simp only [Finsupp.add_apply] at hy ⊢
  exact haux _ _ _ _ hy

/-- Every placement is that of the `O`s of a diagram. -/
theorem exists_diagram_O (hn : 2 ≤ n) (π : Equiv.Perm (Fin n)) : ∃ G : Diagram n, G.O = π := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 2 := ⟨n - 2, by omega⟩
  refine ⟨⟨π, π * finRotate (N + 2), fun k h => ?_⟩, rfl⟩
  have h1 := π.injective h
  rw [finRotate_apply] at h1
  simp at h1

/-- **The count of a placement across a pentagon.** -/
theorem maslovSum_le_of_pentCond (hij : (i : ℕ) + 1 = j) {ra rb : Fin n}
    (σ : Equiv.Perm (Fin n)) (hσj : InArc ra rb (σ j)) (hσi : InArc rb ra (σ i))
    (r : EmptyRectB n) (hr : PentCond j ra r.rect) :
    maslovSum σ r.src ≤ maslovSum (σ * Equiv.swap i j : Equiv.Perm (Fin n)) r.tgt := by
  have hn : 2 ≤ n := by have := j.isLt; omega
  obtain ⟨G, hG⟩ := exists_diagram_O hn σ
  obtain ⟨G', hG'⟩ := exists_diagram_O hn (σ * Equiv.swap i j)
  have h := Diagram.maslov_tgt_of_pentCond hij G G' (by rw [hG', hG]) r hr (by rwa [hG])
    (by rwa [hG])
  rw [Diagram.maslov_eq_maslovSum, Diagram.maslov_eq_maslovSum, hG, hG'] at h
  have h0 : 0 ≤ ∑ c, pentChain j i ra r.rect (c, G.O c) :=
    Finset.sum_nonneg fun c _ => pentChain_nonneg _ _ _ _ _
  rw [hG] at h0
  linarith

end Grid
