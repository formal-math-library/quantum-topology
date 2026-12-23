import Canon.Jacobi.Stack
import Canon.Lemmas.Jacobi.StackLaws

/-!
# Laws of the pairing of Jacobi diagrams along a concatenation of skeletons

The value of the pairing `Jacobi.TangleSpace.compose` on the classes of two diagrams, the
addition of degrees, the independence of the point at which the list of the pieces of a circle
begins, and the stacking product as the pairing for a skeleton of strands.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S₁ S₂ S T : Type}

section join

variable (κT : T → SiteKind) (κ : S → SiteKind) (c : S → List T) (hc : IsJoining κT κ c)

@[simp]
theorem join_of (D : TangleDiagram T) :
    join k κT κ c hc (of k κT D) = of k κ (D.join c hc.toIsCutting) := by
  rw [join, lift_of]

/-- Closing a strand into a circle takes the class of a diagram on the strand to the class of the
same diagram on the circle. -/
theorem join_closure_of (D : TangleDiagram Unit) :
    join k (fun _ : Unit => SiteKind.interval) (fun _ : Unit => SiteKind.circle) (fun _ => [()])
        isJoining_closure (of k _ D)
      = of k (fun _ : Unit => SiteKind.circle) D := by
  rw [join_of]
  refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
  exact List.flatMap_singleton ..

end join

section beside

variable (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind) (h₁ : ∀ s, κ₁ s ≠ SiteKind.circledAsterisk)
  (h₂ : ∀ s, κ₂ s ≠ SiteKind.circledAsterisk)

@[simp]
theorem besideRight_of (D : TangleDiagram S₁) (E : TangleDiagram S₂) :
    besideRight k κ₁ κ₂ h₂ D (of k κ₂ E) = of k (Sum.elim κ₁ κ₂) (D.beside E) := by
  rw [besideRight, lift_of]

@[simp]
theorem beside_of (D : TangleDiagram S₁) :
    beside k κ₁ κ₂ h₁ h₂ (of k κ₁ D) = besideRight k κ₁ κ₂ h₂ D := by
  rw [beside, lift_of]

/-- The classes of two diagrams placed side by side give the class of the diagram of both. -/
theorem beside_of_of (D : TangleDiagram S₁) (E : TangleDiagram S₂) :
    beside k κ₁ κ₂ h₁ h₂ (of k κ₁ D) (of k κ₂ E) = of k (Sum.elim κ₁ κ₂) (D.beside E) := by
  rw [beside_of, besideRight_of]

end beside

section compose

variable (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind) (κ : S → SiteKind) (c : S → List (S₁ ⊕ S₂))
  (hc : IsConcatenation κ₁ κ₂ κ c)

/-- The pairing of the classes of two diagrams is the class of the two diagrams side by side,
with the pieces of every component joined. -/
theorem compose_of_of (D : TangleDiagram S₁) (E : TangleDiagram S₂) :
    compose k κ₁ κ₂ κ c hc (of k κ₁ D) (of k κ₂ E)
      = of k κ ((D.beside E).join c hc.toIsCutting) := by
  rw [compose, LinearMap.compr₂_apply, beside_of_of, join_of]

/-- Degrees add under the pairing. -/
theorem compose_mem_degreePart {i j : ℕ} {a : TangleSpace k κ₁} {b : TangleSpace k κ₂}
    (ha : a ∈ degreePart k κ₁ i) (hb : b ∈ degreePart k κ₂ j) :
    compose k κ₁ κ₂ κ c hc a b ∈ degreePart k κ (i + j) := by
  refine Submodule.span_induction
    (p := fun a _ => compose k κ₁ κ₂ κ c hc a b ∈ degreePart k κ (i + j)) ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨D, rfl, rfl⟩
    refine Submodule.span_induction
      (p := fun b _ => compose k κ₁ κ₂ κ c hc (of k κ₁ D) b ∈ degreePart k κ (D.degree + j))
      ?_ ?_ ?_ ?_ hb
    · rintro _ ⟨E, rfl, rfl⟩
      rw [compose_of_of]
      have h : ((D.beside E).join c hc.toIsCutting).degree = D.degree + E.degree :=
        degree_stack _ _
      rw [← h]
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

/-- The pairing does not depend on the piece with which the list of the pieces of a circle
begins: two presentations of a concatenation that list the pieces of every interval in the same
order and those of every circle in the same cyclic order give the same pairing. -/
theorem compose_eq_of_sameLegs {c' : S → List (S₁ ⊕ S₂)} (hc' : IsConcatenation κ₁ κ₂ κ c')
    (h : ∀ s, (κ s).SameLegs (c' s) (c s)) :
    compose k κ₁ κ₂ κ c hc = compose k κ₁ κ₂ κ c' hc' :=
  hom_ext fun D => hom_ext fun E => by
    rw [compose_of_of, compose_of_of]
    exact (of_iso (iso_join_of_sameLegs _ hc.toIsCutting hc'.toIsCutting
      hc.toIsJoining.kind_site h)).symm

/-- When nothing is joined, every component of the two skeletons being a component of the
concatenation, the pairing places the two diagrams side by side. -/
theorem compose_singleton (hc : IsConcatenation κ₁ κ₂ (Sum.elim κ₁ κ₂) fun p => [p]) :
    compose k κ₁ κ₂ (Sum.elim κ₁ κ₂) (fun p => [p]) hc = beside k κ₁ κ₂ hc.left_ne hc.right_ne :=
  hom_ext fun D => hom_ext fun E => by
    rw [compose_of_of, beside_of_of]
    refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
    exact List.flatMap_singleton ..

end compose

section strands

/-- The stacking product on a skeleton of strands is the pairing for the concatenation of the
skeleton with itself in which every strand is the strand of the first factor followed by that of
the second. -/
theorem stack_eq_compose (S : Type) (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    stack k (fun _ : S => SiteKind.interval) (fun _ => Or.inl rfl) x y
      = compose k (fun _ : S => SiteKind.interval) (fun _ : S => SiteKind.interval)
        (fun _ : S => SiteKind.interval) (fun s => [Sum.inl s, Sum.inr s])
        (isConcatenation_strands S) x y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E =>
      rw [stack_of_of, compose_of_of]
      refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
      change (D.legs t).map Sum.inl ++ (E.legs t).map Sum.inr
        = [Sum.inl t, Sum.inr t].flatMap (D.beside E).legs
      change _ = (([t].flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
          ++ (([] : List S).flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L))
        ++ (((([] : List S).flatMap D.legs).map (Sum.inl : D.L → D.L ⊕ E.L)
          ++ ([t].flatMap E.legs).map (Sum.inr : E.L → D.L ⊕ E.L)) ++ [])
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_nil,
        List.nil_append]
      rfl
    | hadd y y' hy hy' => rw [map_add, map_add, hy, hy']
    | hsmul r y hy => rw [map_smul, map_smul, hy]
  | hadd x x' hx hx' => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | hsmul r x hx => rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx]

end strands

end TangleSpace

end Jacobi

end
