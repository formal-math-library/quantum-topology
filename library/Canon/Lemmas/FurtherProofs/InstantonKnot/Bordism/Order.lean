/-
The matrices of a bordism for different orders of its ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrix
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Multiple

/-!
# The order of the ends

The signs of the matrix of a bordism depend on the order of the incoming and of the outgoing ends.
If two ends on one side are exchanged, coherent orientations are multiplied by the sign of the
product of the degrees of the limits at these two ends.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsCoherent.exists_order`: coherent
  orientations for another order.
* `FurtherProofs.InstantonKnot.Bordism.IsMatrix.exists_order`: the matrix for another order.
-/

open scoped Manifold ContDiff Matrix
open Set Function Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The sum of the products of the degrees at the pairs of ends whose order is changed. -/
private theorem exists_quadratic {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ℝ}
    {r r₁ : κ → ℕ} (hr : ∀ i j, ε i = ε j → r i = r j → i = j)
    (hr₁ : ∀ i j, ε i = ε j → r₁ i = r₁ j → i = j) :
    ∃ Q : (κ → ZMod 2) → ZMod 2, ∀ p k t, Q (update p k t) + Q p +
      (p k + t) * ∑ j, (if ε j = ε k ∧ r k < r j then p j else 0) =
        (p k + t) * ∑ j, if ε j = ε k ∧ r₁ k < r₁ j then p j else 0 := by
  let A : Matrix κ κ (ZMod 2) := .of fun i j => if ε i = ε j ∧ r i < r j ∧ r₁ j < r₁ i then 1 else 0
  refine ⟨fun p => p ⬝ᵥ A *ᵥ p, fun p k t => ?_⟩
  have h1 : update p k t = p + Pi.single k (p k + t) := by
    funext j
    by_cases h : j = k
    · subst h
      rw [update_self, Pi.add_apply, Pi.single_eq_same, ← add_assoc, CharTwo.add_self_eq_zero,
        zero_add]
    · rw [update_of_ne h, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have h2 : A k k = 0 := if_neg fun h => lt_irrefl _ h.2.1
  have h3 (j : κ) : A k j * p j + p j * A j k + (if ε j = ε k ∧ r k < r j then p j else 0) =
      if ε j = ε k ∧ r₁ k < r₁ j then p j else 0 := by
    by_cases hε : ε j = ε k
    · by_cases hj : j = k
      · simp [hj, h2]
      · rcases lt_or_gt_of_ne fun h => hj (hr j k hε h) with h | h <;>
          rcases lt_or_gt_of_ne fun h => hj (hr₁ j k hε h) with h' | h' <;>
            simp [A, hε, h, h', h.not_gt, h'.not_gt, CharTwo.add_self_eq_zero]
    · simp [A, hε, Ne.symm hε]
  rw [h1, ← Finset.sum_congr rfl fun j _ => h3 j]
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
    Finset.sum_add_distrib, mul_add]
  have h4 (u : ZMod 2) : p ⬝ᵥ A *ᵥ Pi.single k u = u * ∑ x, p x * A x k := by
    rw [Matrix.mulVec_single, dotProduct_smul]
    exact mul_comm _ _
  have h5 (u : ZMod 2) : (A *ᵥ Pi.single k u) k = 0 := by
    rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, h2, smul_zero]
  rw [h4, h5]
  change _ + (p k + t) * ∑ x, A k x * p x + _ + _ + _ = _
  linear_combination CharTwo.add_self_eq_zero (p ⬝ᵥ A *ᵥ p)

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {r r₁ : κ → ℕ}
  {d : ∀ k, (N k).CriticalClass → ZMod 2} {o₀ : ∀ k, (N k).Signs} {P : Family F Λ}
  {o : ∀ x, P.Signs (W.withLimits x)}

/-- **Coherent orientations for another order of the ends.** -/
theorem IsCoherent.exists_order [Finite κ] (h : W.IsCoherent r d o₀ P o)
    (hr : ∀ i j, ε i = ε j → r i = r j → i = j) (hr₁ : ∀ i j, ε i = ε j → r₁ i = r₁ j → i = j) :
    ∃ σ : (κ → ZMod 2) → ℤˣ,
      W.IsCoherent r₁ d o₀ P fun x => σ (fun k => d k (x k)) • o x := by
  classical
  have := Fintype.ofFinite κ
  obtain ⟨Q, hQ⟩ := exists_quadratic hr hr₁
  have h1 (a : ZMod 2) : (-1 : ℤ) ^ a.val = ((-1 : ℤˣ) ^ a : ℤˣ) := by
    fin_cases a <;> rfl
  have h2 (r : κ → ℕ) (x : ∀ k, (N k).CriticalClass) (k : κ) (s : (N k).CriticalClass) :
      W.changeSign r d x k s = ((-1 : ℤˣ) ^ ((d k (x k) + d k s) *
        ∑ j, if ε j = ε k ∧ r k < r j then d j (x j) else 0) : ℤˣ) := by
    rw [changeSign, h1]
    simp only [finsum_eq_if, finsum_eq_sum_of_fintype]
  have h3 (x : ∀ k, (N k).CriticalClass) (k : κ) (s : (N k).CriticalClass) :
      (((-1 : ℤˣ) ^ Q fun j => d j (update x k s j) : ℤˣ) : ℤ) *
        ((-1 : ℤˣ) ^ Q fun j => d j (x j) : ℤˣ) * W.changeSign r d x k s =
          W.changeSign r₁ d x k s := by
    simp only [h2, apply_update d, ← Units.val_mul, ← uzpow_add]
    rw [hQ]
  have h4 (B : ∀ k, {B // (N k).term.IsCritical B}) (k : κ) (C : {B // (N k).term.IsCritical B}) :
      (fun j => (⟦update B k C j⟧ : (N j).CriticalClass)) = update (fun j => ⟦B j⟧) k ⟦C⟧ :=
    funext fun j => apply_update (fun j B => (⟦B⟧ : (N j).CriticalClass)) B k C j
  refine ⟨fun p => (-1) ^ Q p, fun x g z z' hz hz' p q L hL hL' => ?_, fun l B k C hk => ?_,
    fun l B k C hk => ?_⟩
  · exact congrArg (fun a : ℤ => ((-1 : ℤˣ) ^ Q fun k => d k (x k) : ℤˣ) * a)
      (h.isInvariant x g z z' hz hz' hL hL')
  · obtain ⟨U, hU, h5⟩ := h.incoming l B C hk
    refine ⟨U, hU, ?_⟩
    have h6 := h5.smul_left ((-1) ^ Q fun j => d j ⟦update B k C j⟧) ((-1) ^ Q fun j => d j ⟦B j⟧)
    simp only [← h3, ← h4]
    exact h6
  · obtain ⟨U, hU, h5⟩ := h.outgoing l B C hk
    refine ⟨U, hU, ?_⟩
    have h6 := h5.smul_right ((-1) ^ Q fun j => d j ⟦update B k C j⟧) ((-1) ^ Q fun j => d j ⟦B j⟧)
    simp only [← h3, ← h4]
    exact h6

end QuaternionBundle.Ends

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice}
  {o₀ : ∀ N : FloerSlice, N.datum.Signs}

/-- The degrees of the limits are those of the generators. -/
theorem degree_limits (x : ∀ i, (N i).Generator) (y : ∀ k, (N' k).Generator) :
    (fun e => (Sum.elim N N' e).degree (limits x y e)) = Sum.elim (degrees x) (degrees y) :=
  funext fun
    | .inl i => congrArg (N i).parity ((N i).classEquiv.apply_symm_apply (x i))
    | .inr k => congrArg (N' k).parity ((N' k).classEquiv.apply_symm_apply (y k))

/-- Another order of the ends changes the signs of the numbers of solutions. -/
theorem IsCount.exists_order [Finite ι] [Finite κ] {X : Bordism N N'} {r r' c}
    (h : IsCount o₀ X r r' c) {r₁ r₁'} (hr : Injective r₁) (hr' : Injective r₁') :
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℤˣ,
      IsCount o₀ X r₁ r₁' fun x y => (σ (degrees x) (degrees y) : ℤ) * c x y := by
  obtain ⟨h₁, h₁', m, P, o, h1, hs, hP, ho, rfl⟩ := h
  have hi {r : ι → ℕ} {r' : κ → ℕ} (hr : Injective r) (hr' : Injective r') (i j : ι ⊕ κ)
      (he : endSign ι κ i = endSign ι κ j) (h : Sum.elim r r' i = Sum.elim r r' j) : i = j := by
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg _ (hr h)
    · norm_num [endSign] at he
    · norm_num [endSign] at he
    · exact congrArg _ (hr' h)
  obtain ⟨σ, hσ⟩ := QuaternionBundle.Ends.IsCoherent.exists_order ho (hi h₁ h₁') (hi hr hr')
  refine ⟨fun p q => σ (Sum.elim p q), hr, hr', m, P, _, h1, hs, hP, hσ, ?_⟩
  funext x y
  simp only [entries, Problem.number_smul, degree_limits, Int.cast_mul]

/-- **Another order of the ends** changes the signs. -/
theorem IsMatrix.exists_order [Finite ι] [Finite κ] {X : Bordism N N'} {r r' c}
    (h : IsMatrix o₀ X r r' c) {r₁ r₁'} (hr : Injective r₁) (hr' : Injective r₁') :
    ∃ σ : (ι → ZMod 2) → (κ → ZMod 2) → ℂ, (∀ p q, σ p q ≠ 0) ∧
      IsMatrix o₀ X r₁ r₁' fun x y => σ (degrees x) (degrees y) * c x y := by
  obtain ⟨a, ha, c, hc, rfl⟩ := h
  obtain ⟨σ, hσ⟩ := hc.exists_order hr hr'
  exact ⟨fun p q => (σ p q : ℤ), fun p q => by simp, a, ha, _, hσ,
    funext₂ fun x y => mul_left_comm _ _ _⟩

end Bordism

end FurtherProofs.InstantonKnot
