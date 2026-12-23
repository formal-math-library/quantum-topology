/-
Signs of operators over a line which turns of the values keep.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PartTurns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.StaticSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SummandChanges
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedClasses

/-!
# Signs which turns of the values keep

A path of isomorphisms of the values begins at the identity and carries the limits of operators over
a line to other limits.  Coherent signs which the last isomorphism keeps do not jump along the path
of limits.  It is enough to know this for one limit, and for complex linear limits this is a
property of their complex signs.

## Main result

* `FurtherProofs.InstantonKnot.IsGreenLine.isStaticSign_of_turned`: **signs which turns keep.**
-/

open MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H} {σ : ℝ}
  {J C : H →L[ℝ] H}

/-- The limit `β`, turned by `g`. -/
private def turnedTerm (g c β : H →L[ℝ] H) : H →L[ℝ] H := (g ∘L β - c) ∘L g.inverse

private theorem turnedTerm_eq {g c β β' : H →L[ℝ] H} (hg : g.IsInvertible)
    (h : g ∘L β = c + β' ∘L g) : turnedTerm g c β = β' := by
  rw [turnedTerm, h, add_sub_cancel_left, ContinuousLinearMap.comp_assoc, hg.self_comp_inverse,
    ContinuousLinearMap.comp_id]

private theorem comp_eq_add {g : H →L[ℝ] H} (hg : g.IsInvertible) (c β : H →L[ℝ] H) :
    g ∘L β = c + turnedTerm g c β ∘L g := by
  rw [turnedTerm, ContinuousLinearMap.comp_assoc, hg.inverse_comp_self, ContinuousLinearMap.comp_id,
    add_sub_cancel]

/-- Complex linear limits stay complex linear. -/
private theorem conjugateTerm_turnedTerm {g c β : H →L[ℝ] H} (hJ : IsComplexFor R J C)
    (hR : Function.Injective R) (hRd : DenseRange R) (hg : IsTurn R (.const ℝ g) (.const ℝ c))
    (hgJ : J ∘L g = g ∘L J) (hβ : conjugateTerm J C β = β) :
    conjugateTerm J C (turnedTerm g c β) = turnedTerm g c β := by
  have h1 (x : H) : J (J x) = -x := DFunLike.congr_fun hJ.comp_self x
  have h2 (x : H) : J (c x) + C (g x) = g (C x) + c (J x) :=
    DFunLike.congr_fun (hJ.comp_add_eq hR hRd hg hgJ) x
  have h3 (x : H) : J (g x) = g (J x) := DFunLike.congr_fun hgJ x
  have h4 (x : H) : -(J (β (J x)) + J (C x)) = β x := DFunLike.congr_fun hβ x
  have h5 (x : H) : turnedTerm g c β (g x) = g (β x) - c x :=
    congrArg (fun x => g (β x) - c x) (hg.isInvertible.inverse_apply_self x)
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := hg.isInvertible.surjective v
  change -(J (turnedTerm g c β (J (g x))) + J (C (g x))) = turnedTerm g c β (g x)
  have h6 := congrArg J (h2 x)
  rw [map_add, map_add, h1, h3] at h6
  rw [h3, h5, h5, ← h4 x, map_sub, h3, map_neg, map_add]
  linear_combination (norm := module) -h6

/-- Operators whose limits are equal to their conjugates are almost complex linear. -/
private theorem isAlmostComplex_of_mem_greenHull {β₀ β₁ : H →L[ℝ] H} {T : PathOperator H}
    (hJ : IsComplexFor R J C) (h : IsOperatorClass (greenHull σ R β₀ β₁))
    (h₀ : conjugateTerm J C β₀ = β₀) (h₁ : conjugateTerm J C β₁ = β₁)
    (hT : T ∈ greenHull σ R β₀ β₁) :
    FurtherProofs.PropertyP.IsAlmostComplex (onUnknowns R J C) (J.compLpL 2 volume) T := by
  have h1 := hJ.neg_comp_comp_mem_greenHull hT
  rw [h₀, h₁] at h1
  have h2 := FurtherProofs.PropertyP.comp_mem_approximable (J.compLpL 2 volume)
    (h.sub_mem hT h1)
  have h3 : J.compLpL 2 volume ∘L (-(J.compLpL 2 volume ∘L T ∘L onUnknowns R J C) - T) =
      T ∘L onUnknowns R J C - J.compLpL 2 volume ∘L T := by
    refine ContinuousLinearMap.ext fun f => ?_
    change J.compLpL 2 volume (-J.compLpL 2 volume (T (onUnknowns R J C f)) - T f) =
      T (onUnknowns R J C f) - J.compLpL 2 volume (T f)
    rw [map_sub, map_neg, hJ.apply_apply, neg_neg]
  rwa [h3] at h2

private theorem eq_one_of_eq_mul {a t : ℤ} (ht : t * t = 1) (h : t = a * t) : a = 1 := by
  linear_combination -t * h - (a - 1) * ht

variable [CompleteSpace H] {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)} {x x' y y' : 𝓛}

/-- **Signs which turns keep** do not jump along the turned limits if this is so for one complex
linear limit `y`. -/
theorem IsGreenLine.isStaticSign_of_turned (h : IsGreenLine hσ R β τ) (hR : Function.Injective R)
    (hRd : DenseRange R) (hJ : IsComplexFor R J C) {g c : unitInterval → H →L[ℝ] H}
    (hg : Continuous g) (hc : Continuous c) (hg0 : g 0 = .id ℝ H) (hc0 : c 0 = 0)
    (hgc : ∀ z, IsTurn R (.const ℝ (g z)) (.const ℝ (c z))) (hgJ : ∀ z, J ∘L g z = g z ∘L J)
    {q : unitInterval → H →L[ℝ] H} (hq : ∀ z, g z ∘L β x = c z + q z ∘L g z) (hq1 : q 1 = β x')
    (hy : g 1 ∘L β y = c 1 + β y' ∘L g 1) (hyJ : conjugateTerm J C (β y) = β y)
    (hy1 : IsMultiple 1 (greenHull σ R (β y) (β y'))
      (complexSigns (onUnknowns R J C) (J.compLpL 2 volume)) (τ y y'))
    (hτ : ∀ {p q : ℕ} {T T' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
      corner T ∈ greenHull σ R (β x) (β y) → T.IsInvertible →
      ((g 1).compLpL 2 volume).prodMap (.id ℝ _) ∘L T =
        T' ∘L (turnUnknowns R (.const ℝ (g 1)) (.const ℝ (c 1))).prodMap (.id ℝ _) →
      τ x' y' T' = τ x y T) :
    IsStaticSign σ R q (τ x x') := by
  have : ContractibleSpace unitInterval := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hi (z : unitInterval) : (g z).IsInvertible := (hgc z).isInvertible
  -- The limits `x` and `y`, and the same limits, which are turned.
  let b (z : unitInterval) (s : Bool × Bool) : H →L[ℝ] H :=
    cond s.1 (turnedTerm (g z) (c z) (β (cond s.2 y x))) (β (cond s.2 y x))
  have hb0 : b 0 = fun s => β (cond s.2 y x) := by
    funext ⟨i, j⟩
    cases i
    · rfl
    · refine turnedTerm_eq (hi 0) ?_
      rw [hg0, hc0, zero_add]
      rfl
  have hb1 : b 1 = fun s => β (cond s.1 (cond s.2 y' x') (cond s.2 y x)) := by
    funext ⟨i, j⟩
    cases i
    · rfl
    · cases j
      · exact turnedTerm_eq (hi 1) (hq1 ▸ hq 1)
      · exact turnedTerm_eq (hi 1) hy
  have hbc (s : Bool × Bool) : Continuous fun z => b z s := by
    obtain ⟨i, j⟩ := s
    cases i
    · exact continuous_const
    · exact ((hg.clm_comp continuous_const).sub hc).clm_comp (continuous_iff_continuousAt.2 fun z =>
        ((hi z).contDiffAt_map_inverse (n := 0)).continuousAt.comp hg.continuousAt)
  have hbi (s : Bool × Bool) (z : unitInterval) :
      (greenOperator R (.const ℝ (b z s))).IsInvertible := by
    obtain ⟨i, j⟩ := s
    cases i
    · exact h.isInvertible _
    · obtain ⟨e, he⟩ := (hgc z).isInvertible_turnUnknowns
      have h1 := (hgc z).comp_greenOperator (b := .const ℝ (b z (true, j)))
        (b' := .const ℝ (β (cond j y x))) fun _ => comp_eq_add (hi z) (c z) (β (cond j y x))
      rw [← he] at h1
      exact ContinuousLinearMap.isInvertible_comp_equiv.1
        (h1 ▸ (hgc z).isInvertible_fibreMul.comp (h.isInvertible _))
  obtain ⟨ς, hς, h2, h3⟩ := IsGreenLine.exists_orientsMoving (R := fun _ => R) (β := b) (z₀ := 0)
    continuous_const (fun _ => h.isGreen) (hb0 ▸ h.comp fun s : Bool × Bool => cond s.2 y x) hbc hbi
  have h4 := h.comp fun s : Bool × Bool => cond s.1 (cond s.2 y' x') (cond s.2 y x)
  rw [← hb1] at h4
  obtain ⟨n, -, h5⟩ := h4.isSignedLine.exists_isMultiple (hς 1).isSignedLine
  obtain ⟨_, _, S, hS, i⟩ := (h.isSignedLine.isOperatorClass x y).exists_isInvertible
  have h6 := (h.isSignedLine.orients x y).mul_self hS i
  have e1 : n (false, false) * n (false, true) = 1 := by
    obtain ⟨D, hD⟩ := h3 (false, false) (false, true)
    have k1 := hD.eq_of_continuous continuous_const (fun _ => hS) (fun _ => i) 1 0
    have k2 := h5 (false, false) (false, true) S hS i
    rw [k1, h2 (false, false) (false, true) S hS i, one_mul] at k2
    exact eq_one_of_eq_mul h6 k2
  have e2 : n (true, false) * n (true, true) = 1 := by
    obtain ⟨D, hD⟩ := h3 (true, false) (true, true)
    have k1 := hD.apply_turnedOperator hg hc hgc (fun z => comp_eq_add (hi z) _ _)
      (fun z => comp_eq_add (hi z) _ _) hS i 1 0
    have k2 := h5 (true, false) (true, true) _ ((hgc 1).corner_turnedOperator_mem
      (comp_eq_add (hi 1) _ _) (comp_eq_add (hi 1) _ _) hS) ((hgc 1).isInvertible_turnedOperator i)
    change _ = n (true, false) * n (true, true) * τ x' y' (turnedOperator R (g 1) (c 1) S) at k2
    rw [k1, hg0, hc0, turnedOperator_id, h2 (true, false) (true, true) S (by rwa [hb0]) i, one_mul,
      hτ hS i ((hgc 1).comp_eq_turnedOperator_comp S)] at k2
    exact eq_one_of_eq_mul h6 k2
  have e3 : n (false, true) * n (true, true) = 1 := by
    obtain ⟨D, hD⟩ := h3 (false, true) (true, true)
    have k1 := hD.toIsMoving.orientsMoving_complexSigns (J := onUnknowns R J C)
      (J' := J.compLpL 2 volume) (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply) fun z T hT => isAlmostComplex_of_mem_greenHull hJ
        (hD.isOperatorClass z) hyJ (conjugateTerm_turnedTerm hJ hR hRd (hgc z) (hgJ z) hyJ) hT
    obtain ⟨ρ, hρ, k2⟩ := (h.comp fun _ : Unit => y).exists_isMultiple_complexSigns hJ fun _ => hyJ
    have k3 := k1.isMultiple hD (c := 1) (z₀ := 0) (fun _ _ S hS i => by
      have k4 := h2 (false, true) (true, true) S hS i
      rw [hb0] at hS
      have k6 := k2 () () S hS i
      rw [hρ, one_mul] at k6
      exact k4.trans ((one_mul _).trans (k6.symm.trans (one_mul _).symm))) 1
    obtain ⟨_, _, S, hS, i⟩ := (hD.isOperatorClass 1).exists_isInvertible
    have k4 := h5 (false, true) (true, true) S hS i
    have k5 := (k1.orients 1).mul_self hS i
    rw [k3 S hS i, one_mul] at k4
    rw [hb1] at hS
    change _ = n (false, true) * n (true, true) * τ y y' S at k4
    rw [hy1 S hS i, one_mul] at k4
    exact eq_one_of_eq_mul k5 k4
  obtain ⟨D, hD⟩ := h3 (false, false) (true, false)
  have hq0 : q 0 = β x := (turnedTerm_eq (hi 0) (hq 0)).symm.trans (congrFun hb0 (true, false))
  have h7 (z : unitInterval) : greenHull σ R (b z (false, false)) (b z (true, false)) =
      greenHull σ R (q 0) (q z) :=
    congrArg₂ (greenHull σ R) hq0.symm (turnedTerm_eq (hi z) (hq z))
  refine ⟨D, fun z => ς z (false, false) (true, false), by simpa only [h7] using hD, ?_,
    fun _ _ S hS i => ?_⟩
  · refine (h2 (false, false) (true, false) _ ?_ ?_).trans ?_
    · rw [h7]
      exact subset_hull _ (const_mem_greenOperators σ R _)
    · exact isInvertible_withoutBorder (hq0 ▸ h.isInvertible x)
    · rw [hq0]
      exact (one_mul _).trans (h.apply_const x)
  · rw [← h7] at hS
    refine (h5 (false, false) (true, false) S hS i).trans (congrArg (· * τ x x' S) ?_)
    linear_combination n (true, false) * n (true, true) * e1 + e2 -
      n (false, false) * n (true, false) * e3

end FurtherProofs.InstantonKnot
