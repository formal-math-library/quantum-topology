/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.SweepShapes
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.NestedSum

/-!
# The state sum of a system with some labels and states frozen

If some labels and states of a system of tetrahedra are prescribed, then its state sum is one over
the others.

## Main results

* `FurtherTheorems.GraphHQFT.systemSumWith_ite`: the sum over the other labels and states.
* `FurtherTheorems.GraphHQFT.mul_assignSum_pair`: the sum over one label and two states.
-/

open Function Set StateSum DefectTQFT DefectTQFT.SurgeryHQFT DefectTQFT.TetraSystem
  FieldTheoryResults.RimSystem
open scoped Classical

universe w'

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {W : Type} [TopologicalSpace W] {B : Set W} {G : Type w'} [Group G] {ρ : PathDegree W G}
  {k : Type*} [Field k] {J I₀ : Type*} (gp gn : TetWeights k J I₀) (col : G → Finset J)
  (st : J → J → J → Finset I₀) (d : J → k) (c : k) [Nonempty J] [Nonempty I₀] (T : TetraSystem W B)
  {K K' : Finset W} {κ : W → J} {τ : W → I₀} {Φ : (W → J) → (W → I₀) → k}

/-- **The sum with some labels and states frozen** is one over the others. -/
theorem systemSumWith_ite [i₀ : DecidableEq W] (hK : K ⊆ T.edgeCentres) (hK' : K' ⊆ T.faceCentres)
    (hκ : ∀ x ∈ K, κ x ∈ col (colourDeg ρ T x))
    (hτ : ∀ χ : W → J, (∀ x ∈ K, χ x = κ x) → ∀ x ∈ K', τ x ∈ stateSet T st χ x)
    (hΦ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres → Φ χ s = Φ χ' s') :
    systemSumWith ρ T gp gn col st d c (fun χ s =>
        (if (∀ x ∈ K, χ x = κ x) ∧ ∀ x ∈ K', s x = τ x then 1 else 0) * Φ χ s) =
      c⁻¹ ^ T.vertexPoints.card * assignSum (fun p => col (colourDeg ρ T p)) (T.edgeCentres \ K) κ
        fun χ => (∏ p ∈ T.edgeCentres, d (χ p)) *
          assignSum (stateSet T st χ) (T.faceCentres \ K') τ fun s =>
            Φ χ s * ∏ t, cellWeight T gp gn t χ s := by
  obtain rfl : i₀ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hin : ∀ χ : W → J, (∀ x ∈ K, χ x = κ x) → ∀ b : W → I₀,
      (assignSum (stateSet T st χ) T.faceCentres b fun s =>
        (if (∀ x ∈ K, χ x = κ x) ∧ ∀ x ∈ K', s x = τ x then 1 else 0) * Φ χ s *
          ∏ t, cellWeight T gp gn t χ s) =
        assignSum (stateSet T st χ) (T.faceCentres \ K') τ fun s =>
          Φ χ s * ∏ t, cellWeight T gp gn t χ s := fun χ hχ b => by
    refine (assignSum_congr_of_eqOn (A := T.faceCentres) (b' := τ) (fun s s' hs => ?_)
      fun x hx hx' => absurd hx hx').trans (Eq.trans ?_ (assignSum_ite_eq_sdiff hK'
        (fun s => Φ χ s * ∏ t, cellWeight T gp gn t χ s) (hτ χ hχ) fun _ _ => rfl))
    · rw [hΦ (fun _ _ => rfl) hs, prod_cellWeight_congr_centres gp gn (fun _ _ => rfl) hs]
      refine congrArg (· * _ * _)
        (if_congr (and_congr_right' (forall₂_congr fun x hx => ?_)) rfl rfl)
      rw [hs (hK' hx)]
    · refine assignSum_congr fun s _ _ => ?_
      by_cases h : ∀ x ∈ K', s x = τ x
      · rw [if_pos ⟨hχ, h⟩, if_pos h, one_mul]
      · rw [if_neg fun h' => h h'.2, if_neg h, zero_mul, zero_mul]
  refine congrArg (c⁻¹ ^ T.vertexPoints.card * ·) ((assignSum_congr_of_eqOn (A := T.edgeCentres)
    (b' := κ) (fun χ χ' hχ => ?_) fun x hx hx' => absurd hx hx').trans (Eq.trans ?_
      (assignSum_ite_eq_sdiff hK (fun χ => (∏ p ∈ T.edgeCentres, d (χ p)) *
        assignSum (stateSet T st χ) (T.faceCentres \ K') τ fun s =>
          Φ χ s * ∏ t, cellWeight T gp gn t χ s) hκ fun _ _ => rfl)))
  · refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => by rw [hχ hp]) ?_
    refine (assignSum_congr_col (fun x hx => stateSet_congr_edgeCentres st hχ hx) _ _).trans
      (assignSum_congr fun s _ _ => ?_)
    dsimp only
    rw [hΦ hχ fun _ _ => rfl, prod_cellWeight_congr_centres gp gn hχ fun _ _ => rfl]
    refine congrArg (· * _ * _) (if_congr (and_congr_left' (forall₂_congr fun x hx => ?_)) rfl rfl)
    rw [hχ (hK hx)]
  · refine assignSum_congr fun χ _ _ => ?_
    by_cases h : ∀ x ∈ K, χ x = κ x
    · rw [if_pos h, hin χ h]
    · rw [if_neg h]
      refine mul_eq_zero_of_right _ ((assignSum_congr (F' := fun _ => 0) fun s _ _ => ?_).trans
        (Finset.sum_eq_zero fun _ _ => rfl))
      dsimp only
      rw [if_neg fun h' => h h'.1, zero_mul, zero_mul]

omit [Nonempty J] [Nonempty I₀] in
variable {c d T} in
/-- **The sum over one label and two states**, without the factors of the others. -/
theorem mul_assignSum_pair [i₀ : DecidableEq W] {n : ℕ} (hn : T.vertexPoints.card = n) (hc : c ≠ 0)
    (hK : K ⊆ T.edgeCentres) (hd : ∀ x ∈ K, d (κ x) ≠ 0) {y p q : W}
    (hE : T.edgeCentres \ K = {y}) (hF : T.faceCentres \ K' = {p, q}) (hpq : p ≠ q)
    (col' : W → Finset J) :
    c ^ n * (∏ x ∈ K, d (κ x))⁻¹ * (c⁻¹ ^ T.vertexPoints.card *
        assignSum col' (T.edgeCentres \ K) κ fun χ => (∏ x ∈ T.edgeCentres, d (χ x)) *
          assignSum (stateSet T st χ) (T.faceCentres \ K') τ fun s => Φ χ s) =
      ∑ j ∈ col' y, d j * ∑ i ∈ stateSet T st (update κ y j) p,
        ∑ i' ∈ stateSet T st (update κ y j) q,
          Φ (update κ y j) (update (update τ p i) q i') := by
  obtain rfl : i₀ = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  have hy : y ∉ K := fun h => (Finset.mem_sdiff.1 (hE ▸ Finset.mem_singleton_self y)).2 h
  have hprod : ∀ j, ∏ x ∈ T.edgeCentres, d (update κ y j x) = d j * ∏ x ∈ K, d (κ x) := fun j => by
    rw [← Finset.prod_sdiff hK, hE, Finset.prod_singleton, update_self]
    exact congrArg (d j * ·) (Finset.prod_congr rfl fun x hx => by
      rw [update_of_ne fun e : x = y => hy (e ▸ hx)])
  rw [hn, hE, assignSum_singleton, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hprod, hF, assignSum_insert (by simpa using hpq)]
  simp only [assignSum_singleton]
  have h₁ := Finset.prod_ne_zero_iff.2 hd
  field_simp
  rw [one_div, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]

end FurtherTheorems.GraphHQFT

end
