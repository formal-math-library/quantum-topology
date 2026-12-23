/-
Balls with strands of the patterns `{0, 1}` and `{3, 4}`.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedMaps
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedStrands
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.TurnedValues

/-!
# Balls with strands of the turned patterns

The coupons of one side of the pattern `{0, 1}` or `{3, 4}` have partners on the other side such
that both sides are equal in `C_A`.  With the strands both sides are equal too, up to the weights
`ψ` of the regions, which are moved to the ends of the lines.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isStrandValue_zeroOne`, `isStrandValue_threeFour` and their
  partners in the opposite sign: the colours of the patterns, from the identities of `C_A`.
* `FurtherTheorems.GeneralisedOrbifolds.hasStrandBall_zeroOne`, `hasStrandBall_threeFour`: the patterns
  have balls with strands.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isStrandBall_zeroOne`: the first has one in which two
  tetrahedra give way to three with a unit colour.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory BraidedCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
  DefectTQFT.SpecialOrbifoldDatum.CrossingObject FieldTheoryResults.Orbifold
open DefectTQFT.MoveBall (triangleColours)

/-- The colours of a side are those of ten triangles. -/
theorem IsSide.exists_triangleColours {C : Type u} [Category.{v} C] [MonoidalCategory C] {σ : Bool}
    {P R : Finset (Fin 5)} {X : Fin 5 → Fin 4 → C} {c : Fin 5 → Arrow C} (h : IsSide σ P R X c) :
    ∃ a b e f g q s t v z, ∀ l ∈ R, X l = triangleColours a b e f g q s t v z l := by
  let Y : Fin 5 → Fin 4 → C := fun l j => if l ∈ R then X l j else
    if l.succAbove j ∈ R then X (l.succAbove j) (TetraSystem.place (l.succAbove j) l) else X 0 0
  have hY : IsMatching Y := fun l m hlm => by
    have e := TetraSystem.succAbove_place hlm.symm
    have e' := TetraSystem.succAbove_place hlm
    simp only [Y]
    rw [e, e']
    split_ifs with hl hm hm
    exacts [h.matching l hl m hm hlm, rfl, rfl, rfl]
  obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := hY.exists_eq
  refine ⟨a, b, e, f, g, q, s, t, v, z, fun l hl => ?_⟩
  rw [← hX]
  exact funext fun j => (if_pos hl).symm

/-- The exponents of the coupons are balanced for the pattern `{0, 1}`. -/
theorem isBalanced_zeroOne : IsBalanced {0, 1}
    ![bentExponent false, vertexExponent, vertexExponent, closedExponent, closedExponent] := by
  unfold IsBalanced
  decide

/-- The exponents of the coupons are balanced for the pattern `{3, 4}`. -/
theorem isBalanced_threeFour : IsBalanced {3, 4}
    ![closedExponent, closedExponent, vertexExponent, vertexExponent, bentExponent true] := by
  unfold IsBalanced
  decide

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  CrossingObject.rightRigidCategory CrossingObject.monoidalPreadditive

variable (hθ : TensorCat.IsRibbon θ) (hθ' : TensorCat.IsRibbon (orbifoldTwist D))
  {a b e f g q s t v z : D.CrossingObject}

/-- **The colours of `{0, 1}`** with strands, from the identity of a turned pattern in `C_A`. -/
theorem isStrandValue_zeroOne {t₁ : e ⊗ z ⟶ g ⊗ t} {t₂ : g ⊗ s ⟶ a ⊗ f} {t₃ : f ⊗ q ⟶ b ⊗ z}
    {u₁ : s ⊗ q ⟶ t ⊗ v} {u₂ : e ⊗ v ⟶ a ⊗ b}
    (h : IsTurned (orbifoldTwist D) false t₁ t₂ t₃ u₁ u₂) :
    IsStrandValue hθ hθ' {0, 1} zeroOneBall (triangleColours a b e f g q s t v z)
      ![Arrow.mk u₁, Arrow.mk u₂, Arrow.mk t₂, Arrow.mk t₁, Arrow.mk t₃] := by
  refine ⟨isMatching_triangleColours _ _ _ _ _ _ _ _ _ _, hasValue_zeroOne_of_isTurned hθ' h,
    fun m₀ => ?_⟩
  obtain ⟨m, hm, hbal⟩ := exists_isBalanced (P := {0, 1}) (by decide) m₀
  obtain ⟨w, hw, hw'⟩ := exists_weights true isBalanced_zeroOne hbal
  obtain ⟨A, B, E, F, G, Q, S, T, V, Z, rfl⟩ := hw.exists_eq
  refine ⟨m, ![Arrow.mk (strandPoint u₁ false fun x y => m 0 x y),
    Arrow.mk (strandPoint u₂ true fun x y => m 1 x y),
    Arrow.mk (strandPoint t₂ true fun x y => m 2 x y),
    Arrow.mk (strandPoint t₁ false fun x y => m 3 x y),
    Arrow.mk (strandPoint t₃ true fun x y => m 4 x y)], hm, hbal, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨u₁, rfl, rfl⟩, ⟨u₂, rfl, rfl⟩, ⟨t₂, rfl, rfl⟩, ⟨t₁, rfl, rfl⟩, ⟨t₃, rfl, rfl⟩]
  · rw [strandLine_triangleColours]
    exact hasValue_zeroOne_of_isTurned hθ ((isTurned_strandPoint false h).map
      (a := strandWeight a A) (b := strandWeight b B) (e := strandWeight e E)
      (f := strandWeight f F) (g := strandWeight g G) (q := strandWeight q Q)
      (r := strandWeight t T) (s := strandWeight s S) (v := strandWeight v V)
      (z := strandWeight z Z) (strandWeight_comp_strandPoint (p := false) (hw' 3) t₁)
      (strandWeight_comp_strandPoint (p := true) (hw' 2) t₂)
      (strandWeight_comp_strandPoint (p := true) (hw' 4) t₃)
      (strandWeight_comp_strandPoint (p := false) (hw' 0) u₁)
      (strandWeight_comp_strandPoint (p := true) (hw' 1) u₂))

/-- **The colours of `{3, 4}` in the opposite sign** with strands, from the identity of a turned
pattern in `C_A`. -/
theorem isStrandValue_threeFour_opposite {t₁ : e ⊗ v ⟶ a ⊗ b} {t₂ : a ⊗ f ⟶ g ⊗ s}
    {t₃ : s ⊗ q ⟶ t ⊗ v} {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : e ⊗ z ⟶ g ⊗ t}
    (h : IsTurned (orbifoldTwist D) true t₁ t₂ t₃ u₁ u₂) :
    IsStrandValue hθ hθ' {3, 4} threeFourBallMirror (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₃, Arrow.mk t₁, Arrow.mk t₂, Arrow.mk u₂, Arrow.mk u₁] := by
  refine ⟨isMatching_triangleColours _ _ _ _ _ _ _ _ _ _, hasValue_threeFour_of_isTurned hθ' h,
    fun m₀ => ?_⟩
  obtain ⟨m, hm, hbal⟩ := exists_isBalanced (P := {3, 4}) (by decide) m₀
  obtain ⟨w, hw, hw'⟩ := exists_weights false isBalanced_threeFour hbal
  obtain ⟨A, B, E, F, G, Q, S, T, V, Z, rfl⟩ := hw.exists_eq
  refine ⟨m, ![Arrow.mk (strandPoint t₃ false fun x y => m 0 x y),
    Arrow.mk (strandPoint t₁ true fun x y => m 1 x y),
    Arrow.mk (strandPoint t₂ false fun x y => m 2 x y),
    Arrow.mk (strandPoint u₂ false fun x y => m 3 x y),
    Arrow.mk (strandPoint u₁ true fun x y => m 4 x y)], hm, hbal, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨t₃, rfl, rfl⟩, ⟨t₁, rfl, rfl⟩, ⟨t₂, rfl, rfl⟩, ⟨u₂, rfl, rfl⟩, ⟨u₁, rfl, rfl⟩]
  · rw [strandLine_triangleColours]
    exact hasValue_threeFour_of_isTurned hθ ((isTurned_strandPoint true h).map
      (a := strandWeight g G) (b := strandWeight t T) (e := strandWeight e E)
      (f := strandWeight s S) (g := strandWeight a A) (q := strandWeight q Q)
      (r := strandWeight b B) (s := strandWeight f F) (v := strandWeight z Z)
      (z := strandWeight v V) (strandWeight_comp_strandPoint (p := true) (hw' 1) t₁)
      (strandWeight_comp_strandPoint (p := false) (hw' 2) t₂)
      (strandWeight_comp_strandPoint (p := false) (hw' 0) t₃)
      (strandWeight_comp_strandPoint (p := true) (hw' 4) u₁)
      (strandWeight_comp_strandPoint (p := false) (hw' 3) u₂))

section Back

variable [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)

include hD

/-- **The colours of `{3, 4}`** with strands, from the identity of a turned pattern in `C_A`. -/
theorem isStrandValue_threeFour {t₁ : t ⊗ v ⟶ s ⊗ q} {t₂ : g ⊗ s ⟶ a ⊗ f} {t₃ : a ⊗ b ⟶ e ⊗ v}
    {u₁ : g ⊗ t ⟶ e ⊗ z} {u₂ : b ⊗ z ⟶ f ⊗ q}
    (h : IsTurnedBack (orbifoldTwist D) false t₁ t₂ t₃ u₁ u₂) :
    IsStrandValue hθ hθ' {3, 4} threeFourBall (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₁, Arrow.mk t₃, Arrow.mk t₂, Arrow.mk u₁, Arrow.mk u₂] := by
  refine ⟨isMatching_triangleColours _ _ _ _ _ _ _ _ _ _, hasValue_threeFour_of_isTurnedBack hθ' h,
    fun m₀ => ?_⟩
  obtain ⟨m, hm, hbal⟩ := exists_isBalanced (P := {3, 4}) (by decide) m₀
  obtain ⟨w, hw, hw'⟩ := exists_weights true isBalanced_threeFour hbal
  obtain ⟨A, B, E, F, G, Q, S, T, V, Z, rfl⟩ := hw.exists_eq
  refine ⟨m, ![Arrow.mk (strandPoint t₁ true fun x y => m 0 x y),
    Arrow.mk (strandPoint t₃ false fun x y => m 1 x y),
    Arrow.mk (strandPoint t₂ true fun x y => m 2 x y),
    Arrow.mk (strandPoint u₁ true fun x y => m 3 x y),
    Arrow.mk (strandPoint u₂ false fun x y => m 4 x y)], hm, hbal, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨t₁, rfl, rfl⟩, ⟨t₃, rfl, rfl⟩, ⟨t₂, rfl, rfl⟩, ⟨u₁, rfl, rfl⟩, ⟨u₂, rfl, rfl⟩]
  · rw [strandLine_triangleColours]
    exact hasValue_threeFour_of_isTurnedBack hθ ((isTurnedBack_strandPoint hD false h).map
      (a := strandWeight g G) (b := strandWeight t T) (e := strandWeight e E)
      (f := strandWeight s S) (g := strandWeight a A) (q := strandWeight q Q)
      (r := strandWeight b B) (s := strandWeight f F) (v := strandWeight z Z)
      (z := strandWeight v V) (strandWeight_comp_strandPoint (p := true) (hw' 0) t₁)
      (strandWeight_comp_strandPoint (p := true) (hw' 2) t₂)
      (strandWeight_comp_strandPoint (p := false) (hw' 1) t₃)
      (strandWeight_comp_strandPoint (p := true) (hw' 3) u₁)
      (strandWeight_comp_strandPoint (p := false) (hw' 4) u₂))

/-- **The colours of `{0, 1}` in the opposite sign** with strands, from the identity of a turned
pattern in `C_A`. -/
theorem isStrandValue_zeroOne_opposite {t₁ : b ⊗ z ⟶ f ⊗ q} {t₂ : a ⊗ f ⟶ g ⊗ s}
    {t₃ : g ⊗ t ⟶ e ⊗ z} {u₁ : a ⊗ b ⟶ e ⊗ v} {u₂ : t ⊗ v ⟶ s ⊗ q}
    (h : IsTurnedBack (orbifoldTwist D) true t₁ t₂ t₃ u₁ u₂) :
    IsStrandValue hθ hθ' {0, 1} zeroOneBallMirror (triangleColours a b e f g q s t v z)
      ![Arrow.mk u₂, Arrow.mk u₁, Arrow.mk t₂, Arrow.mk t₃, Arrow.mk t₁] := by
  refine ⟨isMatching_triangleColours _ _ _ _ _ _ _ _ _ _, hasValue_zeroOne_of_isTurnedBack hθ' h,
    fun m₀ => ?_⟩
  obtain ⟨m, hm, hbal⟩ := exists_isBalanced (P := {0, 1}) (by decide) m₀
  obtain ⟨w, hw, hw'⟩ := exists_weights false isBalanced_zeroOne hbal
  obtain ⟨A, B, E, F, G, Q, S, T, V, Z, rfl⟩ := hw.exists_eq
  refine ⟨m, ![Arrow.mk (strandPoint u₂ true fun x y => m 0 x y),
    Arrow.mk (strandPoint u₁ false fun x y => m 1 x y),
    Arrow.mk (strandPoint t₂ false fun x y => m 2 x y),
    Arrow.mk (strandPoint t₃ true fun x y => m 3 x y),
    Arrow.mk (strandPoint t₁ false fun x y => m 4 x y)], hm, hbal, fun l => ?_, ?_⟩
  · fin_cases l
    exacts [⟨u₂, rfl, rfl⟩, ⟨u₁, rfl, rfl⟩, ⟨t₂, rfl, rfl⟩, ⟨t₃, rfl, rfl⟩, ⟨t₁, rfl, rfl⟩]
  · rw [strandLine_triangleColours]
    exact hasValue_zeroOne_of_isTurnedBack hθ ((isTurnedBack_strandPoint hD true h).map
      (a := strandWeight a A) (b := strandWeight b B) (e := strandWeight e E)
      (f := strandWeight f F) (g := strandWeight g G) (q := strandWeight q Q)
      (r := strandWeight t T) (s := strandWeight s S) (v := strandWeight v V)
      (z := strandWeight z Z) (strandWeight_comp_strandPoint (p := false) (hw' 4) t₁)
      (strandWeight_comp_strandPoint (p := false) (hw' 2) t₂)
      (strandWeight_comp_strandPoint (p := true) (hw' 3) t₃)
      (strandWeight_comp_strandPoint (p := false) (hw' 1) u₁)
      (strandWeight_comp_strandPoint (p := true) (hw' 0) u₂))

/-- **The pattern `{0, 1}` has balls with strands**, and the two tetrahedra give way to three with
the colour `𝟙` at the triangle `{0, 1, 2}`. -/
theorem exists_isStrandBall_zeroOne (σ : Bool) : ∃ Q : PatternBall σ {0, 1},
    IsStrandBall hθ hθ' {0, 1} Q ∧ ∀ X g₀, IsSide σ {0, 1} {0, 1} X g₀ →
      ∃ X' g', (∀ l ∈ ({0, 1} : Finset (Fin 5)), X' l = X l ∧ g' l = g₀ l) ∧ X' 3 3 = 𝟙_ _ ∧
        IsStrandValue hθ hθ' {0, 1} Q X' g' := by
  suffices key : ∃ Q : PatternBall σ {0, 1}, (∀ X g₀, IsSide σ {0, 1} {0, 1} X g₀ →
      ∃ X' g', (∀ l ∈ ({0, 1} : Finset (Fin 5)), X' l = X l ∧ g' l = g₀ l) ∧ X' 3 3 = 𝟙_ _ ∧
        IsStrandValue hθ hθ' {0, 1} Q X' g') ∧ ∀ X g₀, IsSide σ {0, 1} {0, 1}ᶜ X g₀ →
      ∃ X' g', (∀ l ∈ ({0, 1} : Finset (Fin 5))ᶜ, X' l = X l ∧ g' l = g₀ l) ∧
        IsStrandValue hθ hθ' {0, 1} Q X' g' by
    obtain ⟨Q, h₁, h₂⟩ := key
    refine ⟨Q, ?_, h₁⟩
    rintro R (rfl | rfl) X g₀ h
    · obtain ⟨X', g', hX', -, h'⟩ := h₁ X g₀ h
      exact ⟨X', g', hX', h'⟩
    · exact h₂ X g₀ h
  cases σ
  · refine ⟨zeroOneBallMirror, fun X g₀ h => ?_, fun X g₀ h => ?_⟩
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h0 : X 0 = ![v, s, t, q] := hX 0 (by decide)
      have h1 : X 1 = ![v, a, e, b] := hX 1 (by decide)
      obtain ⟨u₂ : t ⊗ v ⟶ s ⊗ q, k0⟩ := h.exists_eq (l := 0) (by decide) h0
      obtain ⟨u₁ : a ⊗ b ⟶ e ⊗ v, k1⟩ := h.exists_eq (l := 1) (by decide) h1
      obtain ⟨t₁, t₃, ht⟩ := exists_isTurnedBack_of_two (A := a) (B := b) (E := e) (Q := q) (R := t)
        s true hθ'
      refine ⟨_, _, fun l hl => ?_, rfl, isStrandValue_zeroOne_opposite hθ hθ' hD (ht u₁ u₂)⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h0.symm, k0.symm⟩, ⟨h1.symm, k1.symm⟩]
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h2 : X 2 = ![s, a, g, f] := hX 2 (by decide)
      have h3 : X 3 = ![t, e, g, z] := hX 3 (by decide)
      have h4 : X 4 = ![q, b, f, z] := hX 4 (by decide)
      obtain ⟨t₂ : a ⊗ f ⟶ g ⊗ s, k2⟩ := h.exists_eq (l := 2) (by decide) h2
      obtain ⟨t₃ : g ⊗ t ⟶ e ⊗ z, k3⟩ := h.exists_eq (l := 3) (by decide) h3
      obtain ⟨t₁ : b ⊗ z ⟶ f ⊗ q, k4⟩ := h.exists_eq (l := 4) (by decide) h4
      obtain ⟨v, u₁, u₂, ht⟩ := exists_isTurnedBack_of_three true hθ' t₁ t₂ t₃
      refine ⟨_, _, fun l hl => ?_, isStrandValue_zeroOne_opposite hθ hθ' hD ht⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h2.symm, k2.symm⟩, ⟨h3.symm, k3.symm⟩, ⟨h4.symm, k4.symm⟩]
  · refine ⟨zeroOneBall, fun X g₀ h => ?_, fun X g₀ h => ?_⟩
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h0 : X 0 = ![v, s, t, q] := hX 0 (by decide)
      have h1 : X 1 = ![v, a, e, b] := hX 1 (by decide)
      obtain ⟨u₁ : s ⊗ q ⟶ t ⊗ v, k0⟩ := h.exists_eq (l := 0) (by decide) h0
      obtain ⟨u₂ : e ⊗ v ⟶ a ⊗ b, k1⟩ := h.exists_eq (l := 1) (by decide) h1
      obtain ⟨t₁, t₃, ht⟩ := exists_isTurned_of_two (A := a) (B := b) (E := e) (Q := q) (R := t) s
        false hθ'
      refine ⟨_, _, fun l hl => ?_, rfl, isStrandValue_zeroOne hθ hθ' (ht u₁ u₂)⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h0.symm, k0.symm⟩, ⟨h1.symm, k1.symm⟩]
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h2 : X 2 = ![s, a, g, f] := hX 2 (by decide)
      have h3 : X 3 = ![t, e, g, z] := hX 3 (by decide)
      have h4 : X 4 = ![q, b, f, z] := hX 4 (by decide)
      obtain ⟨t₂ : g ⊗ s ⟶ a ⊗ f, k2⟩ := h.exists_eq (l := 2) (by decide) h2
      obtain ⟨t₁ : e ⊗ z ⟶ g ⊗ t, k3⟩ := h.exists_eq (l := 3) (by decide) h3
      obtain ⟨t₃ : f ⊗ q ⟶ b ⊗ z, k4⟩ := h.exists_eq (l := 4) (by decide) h4
      obtain ⟨v, u₁, u₂, ht⟩ := exists_isTurned_of_three (θ := orbifoldTwist D) false t₁ t₂ t₃
      refine ⟨_, _, fun l hl => ?_, isStrandValue_zeroOne hθ hθ' ht⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h2.symm, k2.symm⟩, ⟨h3.symm, k3.symm⟩, ⟨h4.symm, k4.symm⟩]

/-- **The pattern `{0, 1}` has balls with strands.** -/
theorem hasStrandBall_zeroOne (σ : Bool) : HasStrandBall D hθ hθ' σ {0, 1} :=
  let ⟨Q, hQ, _⟩ := exists_isStrandBall_zeroOne hθ hθ' hD σ
  ⟨Q, hQ⟩

/-- **The pattern `{3, 4}` has balls with strands.** -/
theorem hasStrandBall_threeFour (σ : Bool) : HasStrandBall D hθ hθ' σ {3, 4} := by
  cases σ
  · refine ⟨threeFourBallMirror, ?_⟩
    rintro R (rfl | rfl) X g₀ h
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h3 : X 3 = ![t, e, g, z] := hX 3 (by decide)
      have h4 : X 4 = ![q, b, f, z] := hX 4 (by decide)
      obtain ⟨u₂ : e ⊗ z ⟶ g ⊗ t, k3⟩ := h.exists_eq (l := 3) (by decide) h3
      obtain ⟨u₁ : f ⊗ q ⟶ b ⊗ z, k4⟩ := h.exists_eq (l := 4) (by decide) h4
      obtain ⟨t₁, t₃, ht⟩ := exists_isTurned_of_two (A := g) (B := t) (E := e) (Q := q) (R := b) f
        true hθ'
      refine ⟨_, _, fun l hl => ?_, isStrandValue_threeFour_opposite hθ hθ' (ht u₁ u₂)⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h3.symm, k3.symm⟩, ⟨h4.symm, k4.symm⟩]
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h0 : X 0 = ![v, s, t, q] := hX 0 (by decide)
      have h1 : X 1 = ![v, a, e, b] := hX 1 (by decide)
      have h2 : X 2 = ![s, a, g, f] := hX 2 (by decide)
      obtain ⟨t₃ : s ⊗ q ⟶ t ⊗ v, k0⟩ := h.exists_eq (l := 0) (by decide) h0
      obtain ⟨t₁ : e ⊗ v ⟶ a ⊗ b, k1⟩ := h.exists_eq (l := 1) (by decide) h1
      obtain ⟨t₂ : a ⊗ f ⟶ g ⊗ s, k2⟩ := h.exists_eq (l := 2) (by decide) h2
      obtain ⟨z, u₁, u₂, ht⟩ := exists_isTurned_of_three (θ := orbifoldTwist D) true t₁ t₂ t₃
      refine ⟨_, _, fun l hl => ?_, isStrandValue_threeFour_opposite hθ hθ' ht⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h0.symm, k0.symm⟩, ⟨h1.symm, k1.symm⟩, ⟨h2.symm, k2.symm⟩]
  · refine ⟨threeFourBall, ?_⟩
    rintro R (rfl | rfl) X g₀ h
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h3 : X 3 = ![t, e, g, z] := hX 3 (by decide)
      have h4 : X 4 = ![q, b, f, z] := hX 4 (by decide)
      obtain ⟨u₁ : g ⊗ t ⟶ e ⊗ z, k3⟩ := h.exists_eq (l := 3) (by decide) h3
      obtain ⟨u₂ : b ⊗ z ⟶ f ⊗ q, k4⟩ := h.exists_eq (l := 4) (by decide) h4
      obtain ⟨t₁, t₃, ht⟩ := exists_isTurnedBack_of_two (A := g) (B := t) (E := e) (Q := q) (R := b)
        f false hθ'
      refine ⟨_, _, fun l hl => ?_, isStrandValue_threeFour hθ hθ' hD (ht u₁ u₂)⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h3.symm, k3.symm⟩, ⟨h4.symm, k4.symm⟩]
    · obtain ⟨a, b, e, f, g, q, s, t, v, z, hX⟩ := h.exists_triangleColours
      have h0 : X 0 = ![v, s, t, q] := hX 0 (by decide)
      have h1 : X 1 = ![v, a, e, b] := hX 1 (by decide)
      have h2 : X 2 = ![s, a, g, f] := hX 2 (by decide)
      obtain ⟨t₁ : t ⊗ v ⟶ s ⊗ q, k0⟩ := h.exists_eq (l := 0) (by decide) h0
      obtain ⟨t₃ : a ⊗ b ⟶ e ⊗ v, k1⟩ := h.exists_eq (l := 1) (by decide) h1
      obtain ⟨t₂ : g ⊗ s ⟶ a ⊗ f, k2⟩ := h.exists_eq (l := 2) (by decide) h2
      obtain ⟨z, u₁, u₂, ht⟩ := exists_isTurnedBack_of_three false hθ' t₁ t₂ t₃
      refine ⟨_, _, fun l hl => ?_, isStrandValue_threeFour hθ hθ' hD ht⟩
      fin_cases l <;> first | exact absurd hl (by decide) | skip
      exacts [⟨h0.symm, k0.symm⟩, ⟨h1.symm, k1.symm⟩, ⟨h2.symm, k2.symm⟩]

end Back

end FurtherTheorems.GeneralisedOrbifolds
