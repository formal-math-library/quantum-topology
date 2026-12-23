import Canon.Jacobi.Stack

/-!
# Laws of the stacking product of Jacobi diagrams

The stacking product is associative, the class of the empty diagram is a unit on both sides, and
degrees add.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)
  (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)

@[simp]
theorem stackRight_of (D E : TangleDiagram S) :
    stackRight k κ hκ D (of k κ E) = of k κ (D.stack E) := by
  rw [stackRight, lift_of]

@[simp]
theorem stack_of (D : TangleDiagram S) : stack k κ hκ (of k κ D) = stackRight k κ hκ D := by
  rw [stack, lift_of]

/-- The stacking product of the classes of two diagrams is the class of the stacked diagram. -/
theorem stack_of_of (D E : TangleDiagram S) :
    stack k κ hκ (of k κ D) (of k κ E) = of k κ (D.stack E) := by
  rw [stack_of, stackRight_of]

/-- The class of the empty diagram is a left unit. -/
theorem stack_empty_left (x : TangleSpace k κ) : stack k κ hκ (of k κ (empty S)) x = x := by
  induction x using induction_on with
  | h0 => simp
  | hof E =>
    rw [stack_of_of]
    exact (of_iso (iso_empty_stack E)).symm
  | hadd x y hx hy => rw [map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, hx]

/-- The class of the empty diagram is a right unit. -/
theorem stack_empty_right (x : TangleSpace k κ) : stack k κ hκ x (of k κ (empty S)) = x := by
  induction x using induction_on with
  | h0 => simp
  | hof E =>
    rw [stack_of_of]
    exact (of_iso (iso_stack_empty E)).symm
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy]
  | hsmul r x hx => rw [map_smul, LinearMap.smul_apply, hx]

/-- The stacking product is associative. -/
theorem stack_assoc (a b c : TangleSpace k κ) :
    stack k κ hκ (stack k κ hκ a b) c = stack k κ hκ a (stack k κ hκ b c) := by
  induction a using induction_on with
  | h0 => simp
  | hof D =>
    induction b using induction_on with
    | h0 => simp
    | hof E =>
      induction c using induction_on with
      | h0 => simp
      | hof F =>
        rw [stack_of_of, stack_of_of, stack_of_of, stack_of_of]
        exact (of_iso (iso_stack_assoc D E F)).symm
      | hadd c c' hc hc' => simp only [map_add, hc, hc']
      | hsmul r c hc => simp only [map_smul, hc]
    | hadd b b' hb hb' => simp only [map_add, LinearMap.add_apply, hb, hb']
    | hsmul r b hb => simp only [map_smul, LinearMap.smul_apply, hb]
  | hadd a a' ha ha' => simp only [map_add, LinearMap.add_apply, ha, ha']
  | hsmul r a ha => simp only [map_smul, LinearMap.smul_apply, ha]

/-- The classes of two diagrams that have no site in common commute. -/
theorem stack_of_of_comm_of_disjoint (D E : TangleDiagram S)
    (h : ∀ s, D.legs s = [] ∨ E.legs s = []) :
    stack k κ hκ (of k κ D) (of k κ E) = stack k κ hκ (of k κ E) (of k κ D) := by
  rw [stack_of_of, stack_of_of]
  exact (of_iso (iso_stack_comm_of_disjoint D E h)).symm

/-- Degrees add under the stacking product. -/
theorem stack_mem_degreePart {i j : ℕ} {a b : TangleSpace k κ} (ha : a ∈ degreePart k κ i)
    (hb : b ∈ degreePart k κ j) : stack k κ hκ a b ∈ degreePart k κ (i + j) := by
  refine Submodule.span_induction
    (p := fun a _ => stack k κ hκ a b ∈ degreePart k κ (i + j)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => stack k κ hκ (of k κ D) b ∈ degreePart k κ (D.degree + j)) ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨E, rfl, rfl⟩
      rw [stack_of_of, ← degree_stack]
      exact of_mem_degreePart k κ _
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      rw [map_add]
      exact Submodule.add_mem _ hx hy
    · intro r x _ hx
      rw [map_smul]
      exact Submodule.smul_mem _ r hx
  · rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hx

end TangleSpace

end Jacobi

end
