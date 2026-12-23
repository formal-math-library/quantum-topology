import Canon.Lemmas.Jacobi.GaussianParts.GluedIntegral
import Canon.Lemmas.Jacobi.WheelsPairing.Inverse

/-!
# Operators of balanced series on series without struts

Without a quadratic the operator of a balanced diagram is the first stage alone, and it keeps
series without struts. So the wheeling maps keep them and reflect them, and the operator of a
balanced series makes a Gaussian out of any series without struts times the exponential of the
quadratic.

## Main results

* `Jacobi.GaussianParts.colouredDiffOp_eq_firstStageMap`: the operator as a first stage.
* `Jacobi.GaussianParts.mem_strutFreePart_of_wheelingOver`: wheeling reflects strut-freeness.
* `Jacobi.GaussianParts.isGaussian_of_colouredDiffOp_of_strutFree`: the Gaussian.
-/

noncomputable section

namespace Jacobi

namespace GaussianParts

open Diagram TangleSpace TangleDiagram

variable {k : Type*} [Field k] [CharZero k] {p q : ℕ}

omit [CharZero k] in
/-- Strutless combinations are strut-free. -/
theorem strutlessPart_le_strutFreePart (S : Set (Colour q)) (d : ℕ) :
    strutlessPart k S d ≤ strutFreePart k q :=
  Submodule.span_mono fun _ ⟨D, hD, _, _, hx⟩ => ⟨D, hD, hx⟩

omit [CharZero k] in
/-- A change of colours makes no struts. -/
theorem recolourHom_mem_strutFreePart (f : Colour p → Colour q)
    {x : TangleSpace k (colourKinds p)} (hx : x ∈ strutFreePart k p) :
    recolourHom f x ∈ strutFreePart k q := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    exact strutlessPart_le_strutFreePart Set.univ (Fintype.card D.V)
      (recolourHom_mem_strutlessPart f
      (Submodule.subset_span ⟨D, hD, rfl, fun _ => Set.mem_univ _, rfl⟩))
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

omit [CharZero k] in
/-- A product of strut-free combinations is strut-free. -/
theorem mul_mem_strutFreePart {x y : TangleSpace k (colourKinds p)} (hx : x ∈ strutFreePart k p)
    (hy : y ∈ strutFreePart k p) : x * y ∈ strutFreePart k p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨E, hE, rfl⟩ := hy
      rw [colouredOpenAlgebra.of_mul_of]
      exact Submodule.subset_span ⟨_, hD.sum hE, rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha

/-- The exponential of the zero quadratic is one. -/
theorem quadraticExp_zero :
    quadraticExp (0 : Matrix (Colour p) (Colour p) k) = 1 := by
  rw [quadraticExp]
  refine (congrArg GradedCompletion.exp (GradedCompletion.ext fun d => ?_)).trans
    GradedCompletion.exp_zero
  rw [GradedCompletion.component_ofHomogeneous]
  simp

/-- **Without a quadratic the operator is the first stage.** -/
theorem colouredDiffOp_eq_firstStageMap {i : ℕ} {a b : TangleSpace k (colourKinds p)}
    (ha : a ∈ balancedPart k p i) (hb : b ∈ strutFreePart k p) :
    colouredDiffOp k a b =
      firstStageMap (0 : Matrix (Colour p) (Colour p) k) (barPlain a b) := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨E, hE, rfl⟩ := hb
    have hΛ : (0 : Matrix (Colour p) (Colour p) k).IsSymm := Matrix.isSymm_zero
    have hv : of k (colourKinds p) E ∈ strutlessDegreePart k p 0 E.degree :=
      Submodule.subset_span ⟨E, hE, Nat.zero_le _, rfl, rfl⟩
    have hop := colouredDiffOp_balanced hΛ ha hv
    simp only [quadraticExp_zero, GradedCompletion.component_one] at hop
    set y := firstStageMap (0 : Matrix (Colour p) (Colour p) k) (barPlain a (of k _ E))
    have h0 : colouredDiffOp k a (of k _ E) = degreeTerm E.degree y := by
      simpa using hop 0
    have hne : ∀ n, n ≠ E.degree → degreeTerm n y = 0 := fun n hn => by
      rcases lt_or_gt_of_ne hn with h | h
      · exact degreeTerm_firstStageMap_eq_zero hΛ ha hv (Or.inl h)
      · have h' := hop (n - E.degree)
        rw [if_neg (by omega), mul_zero, map_zero, Finset.sum_eq_single (n - E.degree)] at h'
        · rw [Nat.sub_self, if_pos rfl, mul_one, Nat.add_sub_cancel' h.le] at h'
          exact h'.symm
        · intro u hu hne
          rw [if_neg (by simp only [Finset.mem_range] at hu; omega), mul_zero]
        · exact fun h'' => absurd (Finset.mem_range.mpr (by omega)) h''
    have hy : y ∈ strutlessPart k Set.univ (i + Fintype.card E.V) :=
      firstStageMap_mem_strutlessPart _ (mul_mem_strutlessPart
        (recolourHom_mem_strutlessPart _ (balancedPart_le_strutlessPart i ha))
        (recolourHom_mem_strutlessPart _
          (Submodule.subset_span ⟨E, hE, rfl, fun _ => Set.mem_univ _, rfl⟩)))
    refine (h0.trans ?_).trans
      (sum_degreeTerm (N := E.degree + 2 * (i + Fintype.card E.V) + 1) (by omega) hy)
    rw [Finset.sum_eq_single E.degree (fun n _ hn => hne n hn)]
    exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  | zero => simp [barPlain]
  | add x y _ _ hx hy =>
    simp only [barPlain, map_add, mul_add] at hx hy ⊢
    rw [hx, hy]
  | smul c x _ hx =>
    simp only [barPlain, map_smul, mul_smul_comm] at hx ⊢
    rw [hx]

/-- **The operator of balanced combinations makes no struts.** -/
theorem colouredDiffOp_mem_strutFreePart {i : ℕ} {a b : TangleSpace k (colourKinds p)}
    (ha : a ∈ balancedPart k p i) (hb : b ∈ strutFreePart k p) :
    colouredDiffOp k a b ∈ strutFreePart k p := by
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨E, hE, rfl⟩ := hb
    rw [colouredDiffOp_eq_firstStageMap ha (Submodule.subset_span ⟨E, hE, rfl⟩)]
    exact strutlessPart_le_strutFreePart Set.univ (i + Fintype.card E.V)
      (firstStageMap_mem_strutlessPart _ (mul_mem_strutlessPart
        (recolourHom_mem_strutlessPart _ (balancedPart_le_strutlessPart i ha))
        (recolourHom_mem_strutlessPart _
          (Submodule.subset_span ⟨E, hE, rfl, fun _ => Set.mem_univ _, rfl⟩))))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **Wheeling at a colour reflects strut-freeness.** -/
theorem mem_strutFreePart_of_wheelingOver (s : Colour p) {d : ℕ}
    {x : TangleSpace k (colourKinds p)} (hx : x ∈ degreePart k (colourKinds p) d)
    (h : wheelingOver k (colourKinds p) [s] (fun _ _ => Or.inl rfl) x ∈ strutFreePart k p) :
    x ∈ strutFreePart k p := by
  set C := invWheelsColour k s
  set N := 2 * d + 1
  have hy : ∑ j ∈ Finset.range N, colouredDiffOp k (GradedCompletion.component _ j C)
      (wheelingOver k (colourKinds p) [s] (fun _ _ => Or.inl rfl) x) = x := by
    rw [wheelingOver_eq_sum [s] _ hx, List.map_singleton, List.prod_singleton]
    simp only [map_sum, ← colouredDiffOp_mul]
    rw [← Finset.sum_range_sum_antidiagonal_eq_sum_range_sum_range
      (fun j i => colouredDiffOp k (GradedCompletion.component _ j C *
        GradedCompletion.component _ i (wheelsColour k s)) x) _ fun j i _ hji => ?_]
    · rw [Finset.sum_eq_single 0]
      · have h0 := congrArg (GradedCompletion.component _ 0)
          (invWheelsColour_mul_wheelsColour (k := k) s)
        rw [GradedCompletion.component_zero_one, GradedCompletion.component_mul,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h0
        rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, h0, colouredDiffOp_one]
      · intro n _ hn
        rw [← LinearMap.sum_apply, ← map_sum]
        have h0 := congrArg (GradedCompletion.component _ n)
          (invWheelsColour_mul_wheelsColour (k := k) s)
        rw [GradedCompletion.component_mul, GradedCompletion.component_one, if_neg hn] at h0
        rw [h0, map_zero, LinearMap.zero_apply]
      · exact fun h => absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    · exact colouredDiffOp_eq_zero (SetLike.mul_mem_graded (A := balancedPart k p)
        (invWheelsColour_mem_balancedSeries s j) (wheelsColour_mem_balancedSeries s i)) hx hji
  rw [← hy]
  exact Submodule.sum_mem _ fun j _ =>
    colouredDiffOp_mem_strutFreePart (invWheelsColour_mem_balancedSeries s j) h

/-- **The operator of a balanced series makes a Gaussian** out of a series without struts times
the exponential of the quadratic. -/
theorem isGaussian_of_colouredDiffOp_of_strutFree {Λ : Matrix (Colour p) (Colour p) k}
    (hΛ : Λ.IsSymm) {C P W : GradedCompletion (degreePart k (colourKinds p))}
    (hC : C ∈ balancedSeries k p)
    (hP : ∀ e, GradedCompletion.component _ e P ∈ strutFreePart k p)
    (hW : ∀ d, GradedCompletion.component _ d W = ∑ i ∈ Finset.range (2 * d + 1),
      colouredDiffOp k (GradedCompletion.component _ i C)
        (GradedCompletion.component _ d (quadraticExp Λ * P))) :
    IsGaussian Λ W := by
  refine ⟨hΛ, fun d => ?_⟩
  rw [component_gaussianPerturbation_of_colouredDiffOp C P W hΛ hC (v := fun _ => 0)
    (fun e => mem_strutlessDegreePart (hP e) (GradedCompletion.component_mem e P)) hW]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun e _ =>
    degreeTerm_firstStageMap_mem_strutFreePart (mul_mem_strutFreePart
      (recolourHom_mem_strutFreePart _ (balancedPart_le_strutFreePart i (hC i)))
      (recolourHom_mem_strutFreePart _ (hP e)))

end GaussianParts

end Jacobi

end
