/-
The collapsed complexes of two diagrams with the same `X`s.
-/
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.Grid.Torsion.CollapsedModel

/-!
# The same `X`s

With all variables equal the differential of the collapsed complex sees the `O`s only through the
number of them in each rectangle.  By the Maslov formula for a rectangle, this number changes by
the difference of a function of the states when the `O`s are moved and the `X`s are kept.  So the
diagonal maps by powers of `v` are chain maps both ways, with composites one power of `v`.

## Main results

* `Grid.Diagram.exists_weights_of_rectNumO`: the function of the states.
* `Grid.Diagram.exists_maps_collapsedHomology_of_X_eq`: the maps of the collapsed homologies.
-/

open MonomialGenerators

namespace Grid

namespace Diagram

variable {n l : ℕ}

/-- The Maslov formula for a rectangle in terms of the number of the `O`s in it. -/
theorem maslov_eq_of_emptyAt (G : Diagram n) {x : Equiv.Perm (Fin n)} {a b : Fin n} (hab : a ≠ b)
    (h : EmptyAt x a b) :
    G.maslov x = G.maslov (x * Equiv.swap a b) + 1 - 2 * (G.rectNumO x a b : ℤ) := by
  have hr := G.maslov_src (EmptyRectB.ofCols x a b hab h)
  have hs : ∑ i, (EmptyRectB.ofCols x a b hab h).rect.chain (i, G.O i) =
      (G.rectNumO x a b : ℤ) := by
    simp only [EmptyRectB.chain_ofCols, rectNumO, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
  rw [hs] at hr
  exact hr

/-- **The change of the numbers of `O`s in rectangles is the difference of a bounded function of
the states.** -/
theorem exists_weights_of_rectNumO (G G' : Diagram n) :
    ∃ (N : ℕ) (α β : Equiv.Perm (Fin n) → ℕ), (∀ x, α x + β x = N) ∧
      ∀ x a b, a ≠ b → EmptyAt x a b →
        α (x * Equiv.swap a b) + G.rectNumO x a b = α x + G'.rectNumO x a b ∧
        β (x * Equiv.swap a b) + G'.rectNumO x a b = β x + G.rectNumO x a b := by
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max fun x => G.maslov x - G'.maslov x
  let α : Equiv.Perm (Fin n) → ℕ := fun x =>
    (((G.maslov x₀ - G'.maslov x₀) - (G.maslov x - G'.maslov x)) / 2).toNat
  obtain ⟨x₁, hx₁⟩ := Finite.exists_max α
  refine ⟨α x₁, α, fun x => α x₁ - α x, fun x => Nat.add_sub_of_le (hx₁ x),
    fun x a b hab h => ?_⟩
  have h1 : α (x * Equiv.swap a b) + G.rectNumO x a b = α x + G'.rectNumO x a b := by
    have hG := G.maslov_eq_of_emptyAt hab h
    have hG' := G'.maslov_eq_of_emptyAt hab h
    have hx := hx₀ x
    have hy := hx₀ (x * Equiv.swap a b)
    simp only [α]
    omega
  have h2 := hx₁ x
  have h3 := hx₁ (x * Equiv.swap a b)
  refine ⟨h1, ?_⟩
  beta_reduce
  omega

/-- A diagonal map by powers of `v` that changes the exponents by the right amount commutes with
the counts of rectangles. -/
private theorem diagonal_totalOp (G G' : Diagram n) (hX : G'.X = G.X)
    (α : Equiv.Perm (Fin n) → ℕ)
    (hα : ∀ x a b, a ≠ b → EmptyAt x a b →
      α (x * Equiv.swap a b) + G.rectNumO x a b = α x + G'.rectNumO x a b)
    (f : States n →ₗ[Polynomial (ZMod 2)] States n)
    (hf : ∀ x p, f (Finsupp.single x p) = Finsupp.single x (Polynomial.X ^ α x * p))
    (v : Fin n → ℤ) (z : States n) : f (G.totalOp v z) = G'.totalOp v (f z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | single x p =>
    rw [hf, totalOp_single, totalOp_single, map_smul, mul_comm, mul_smul, Finset.smul_sum]
    congr 1
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hX]
    by_cases h : a ≠ b ∧ (∀ i, InOpenArc a b i → ¬ InOpenArc (x a) (x b) (x i)) ∧
        rectVec G.X x a b = v
    · rw [if_pos h, if_pos h, hf, Finsupp.smul_single, smul_eq_mul, ← pow_add, ← pow_add,
        hα x a b h.1 h.2.1]
    · rw [if_neg h, if_neg h, map_zero, smul_zero]

/-- A chain map of the models gives a map of collapsed homology, induced by a lift of it. -/
private theorem exists_isInduced_model (G G' : Diagram (l + 1))
    (f : States (l + 1) →ₗ[Polynomial (ZMod 2)] States (l + 1))
    (hf : ∀ z, f (G.totalOp 0 z) = G'.totalOp 0 (f z)) :
    ∃ (φ : Gens (l + 1) →ₗ[ZMod 2] Gens (l + 1))
      (F : G.collapsedHomology id →ₗ[ZMod 2] G'.collapsedHomology id),
      IsInduced G id G' id φ F ∧ (∀ z, statesMap (l + 1) (φ z) = f (statesMap (l + 1) z)) ∧
      ∀ ξ, F (G.collapsedVar id ξ) = G'.collapsedVar id (F ξ) := by
  obtain ⟨s, hs⟩ := (statesMap (l + 1)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 statesMap_surjective)
  replace hs : ∀ w, statesMap (l + 1) (s w) = w := LinearMap.congr_fun hs
  let φ : Gens (l + 1) →ₗ[ZMod 2] Gens (l + 1) :=
    s ∘ₗ f.restrictScalars (ZMod 2) ∘ₗ statesMap (l + 1)
  have hφ : ∀ z, statesMap (l + 1) (φ z) = f (statesMap (l + 1) z) := fun z => hs _
  have hrel : ∀ {z w : Gens (l + 1)}, z - w ∈ collapseRel id ↔
      statesMap (l + 1) z = statesMap (l + 1) w := fun {z w} => by
    rw [← ker_statesMap, LinearMap.mem_ker, map_sub, sub_eq_zero]
  obtain ⟨F, hF, -⟩ := G.existsUnique_isInduced id G' id φ
    (fun z hz => by
      rw [Submodule.mem_comap, ← ker_statesMap, LinearMap.mem_ker, hφ,
        LinearMap.mem_ker.1 ((ker_statesMap l).ge hz), map_zero])
    (fun z => hrel.2 (by rw [hφ, G.statesMap_countOp, G'.statesMap_countOp, hφ, hf]))
  have hFF : (G'.collapsedVar id) ∘ₗ F = F ∘ₗ G.collapsedVar id :=
    ((G'.isInduced_collapsedVar id).comp hF).eq_of_homotopic
      (hF.comp (G.isInduced_collapsedVar id)) (H := 0) (by simp) fun z => by
        simp only [LinearMap.zero_apply, map_zero, add_zero, sub_zero]
        exact hrel.2 (by simp only [LinearMap.comp_apply, hφ, statesMap_mulVar, map_smul])
  exact ⟨φ, F, hF, hφ, fun ξ => (LinearMap.congr_fun hFF ξ).symm⟩

/-- The powers of the common variable are induced by those of the variable of the first
column. -/
private theorem isInduced_collapsedVar_pow (G : Diagram (l + 1)) (N : ℕ) :
    IsInduced G id G id ((mulVar (ZMod 2) (Equiv.Perm (Fin (l + 1))) 0) ^ N)
      (G.collapsedVar id ^ N) := by
  induction N with
  | zero => exact isInduced_id
  | succ N ih =>
    rw [pow_succ', pow_succ']
    exact (G.isInduced_collapsedVar id).comp ih

/-- **Two diagrams with the same `X`s** have collapsed homologies related both ways by maps that
commute with the variable and compose to one power of it. -/
theorem exists_maps_collapsedHomology_of_X_eq (G G' : Diagram (l + 1)) (hX : G'.X = G.X) :
    ∃ (N : ℕ) (F : G.collapsedHomology id →ₗ[ZMod 2] G'.collapsedHomology id)
      (E : G'.collapsedHomology id →ₗ[ZMod 2] G.collapsedHomology id),
      (∀ ξ, F (G.collapsedVar id ξ) = G'.collapsedVar id (F ξ)) ∧
      (∀ η, E (G'.collapsedVar id η) = G.collapsedVar id (E η)) ∧
      (∀ ξ, E (F ξ) = (G.collapsedVar id ^ N) ξ) ∧
      ∀ η, F (E η) = (G'.collapsedVar id ^ N) η := by
  obtain ⟨N, α, β, hN, hαβ⟩ := exists_weights_of_rectNumO G G'
  let diag : (Equiv.Perm (Fin (l + 1)) → ℕ) →
      States (l + 1) →ₗ[Polynomial (ZMod 2)] States (l + 1) := fun γ =>
    Finsupp.linearCombination (Polynomial (ZMod 2)) fun x =>
      Finsupp.single x (Polynomial.X ^ γ x)
  have hdiag : ∀ γ x p, diag γ (Finsupp.single x p) =
      Finsupp.single x (Polynomial.X ^ γ x * p) := fun γ x p => by
    simp only [diag, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_comm p]
  have hcomp : ∀ γ δ : Equiv.Perm (Fin (l + 1)) → ℕ, (∀ x, γ x + δ x = N) →
      ∀ z, diag γ (diag δ z) = (Polynomial.X : Polynomial (ZMod 2)) ^ N • z := fun γ δ h z => by
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add z w hz hw => simp only [map_add, hz, hw, smul_add]
    | single x p =>
      rw [hdiag, hdiag, Finsupp.smul_single, smul_eq_mul, ← mul_assoc, ← pow_add, h x]
  obtain ⟨φ, F, hF, hφ, hFv⟩ := exists_isInduced_model G G' (diag α) fun z =>
    diagonal_totalOp G G' hX α (fun x a b hab h => (hαβ x a b hab h).1) _ (hdiag α) 0 z
  obtain ⟨ψ, E, hE, hψ, hEv⟩ := exists_isInduced_model G' G (diag β) fun z =>
    diagonal_totalOp G' G hX.symm β (fun x a b hab h => (hαβ x a b hab h).2) _ (hdiag β) 0 z
  have hpow : ∀ (k : ℕ) z,
      statesMap (l + 1) (((mulVar (ZMod 2) (Equiv.Perm (Fin (l + 1))) 0) ^ k) z) =
        (Polynomial.X : Polynomial (ZMod 2)) ^ k • statesMap (l + 1) z := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro z
      rw [pow_succ', Module.End.mul_apply, statesMap_mulVar, ih, smul_smul, ← pow_succ']
  have key : ∀ {z w : Gens (l + 1)}, statesMap (l + 1) z = statesMap (l + 1) w →
      z - w ∈ collapseRel id := fun {z w} h => by
    rw [← ker_statesMap, LinearMap.mem_ker, map_sub, h, sub_self]
  have hEF : E ∘ₗ F = G.collapsedVar id ^ N :=
    (hE.comp hF).eq_of_homotopic (isInduced_collapsedVar_pow G N) (H := 0) (by simp) fun z => by
      simp only [LinearMap.zero_apply, map_zero, add_zero, sub_zero, LinearMap.comp_apply]
      exact key (by rw [hψ, hφ, hpow, hcomp β α fun x => (add_comm _ _).trans (hN x)])
  have hFE : F ∘ₗ E = G'.collapsedVar id ^ N :=
    (hF.comp hE).eq_of_homotopic (isInduced_collapsedVar_pow G' N) (H := 0) (by simp) fun z => by
      simp only [LinearMap.zero_apply, map_zero, add_zero, sub_zero, LinearMap.comp_apply]
      exact key (by rw [hφ, hψ, hpow, hcomp α β hN])
  exact ⟨N, F, E, hFv, hEv, fun ξ => LinearMap.congr_fun hEF ξ,
    fun η => LinearMap.congr_fun hFE η⟩

end Diagram

end Grid
