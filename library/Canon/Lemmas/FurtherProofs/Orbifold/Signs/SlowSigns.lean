/-
The signs of trajectories over an orbifold, by framings on slow paths.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTrajectories
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowVelocity

/-!
# Signs of trajectories on slow paths

A trajectory over a closed three-orbifold compares framings of its two limits.  It does so with the
product of their signs and of the sign of the linearised equation, which the velocity orients.

## Main result

* `FurtherProofs.Orbifold.SlowOperators.isTrajectorySign_iff`: **the sign of a trajectory**.
-/

open scoped BoundedContinuousFunction Manifold Quaternion Topology
open Filter MeasureTheory Set
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.Orbifold.SlowOperators

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm OrientsMoving diagonal diagonal_apply
  isFraming_of_isComplexFraming pathVelocity switchTime)
open SliceDatum (AreEndSigns endLines)

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth} {X : Type*} [AddCommGroup X]
  [Module ℝ X] {𝒮 : SlowOperators hv X} {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0)
  {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreEndSigns v (Ioc 0 ε₀) ς)
  {A B : {B // N.term.IsCritical B}} {b b' : Border X X} {s s' τ : ℤ} (hN : N.term.IsRegular)
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : N.term.IsTrajectory A.1 B.1 a)
  (hς' : ∃ D, OrientsMoving D (fun ε : Icc 0 ε₀ => endLines v ε (.inl B) (.inl A))
    fun ε => ς ε (.inl B) (.inl A)) {j : N.bundle.cylinder.imaginaryForms.jets}
  {S : N.bundle.cylinder.imaginaryForms.jets × (Fin 0 → ℝ) →L[ℝ]
    Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin 1 → ℝ)}
  (hS : N.IsVelocityOperator a j S) {w : 𝒮.space}
  (hw : ∀ t x, (𝒮.path w t x).1 = WithLp.toLp 2 (0, pathVelocity a t x))

private theorem one_sub_smul_add {Z : Type*} [AddCommGroup Z] [Module ℝ Z] (x y : Z) :
    (1 - (0 : ℝ)) • x + (0 : ℝ) • y = x ∧ (1 - (1 : ℝ)) • x + (1 : ℝ) • y = y := by
  simp

include ha in
/-- The terms along a trajectory and their complex linear parts. -/
private theorem exists_terms (hv : v.IsSmooth) : ∃ c₀ c₁ : ℝ →ᵇ N.ZeroTerm,
    (∀ t (h : N.bundle.IsConnection (a t)), c₀ t = N.term.limitTerm h) ∧
      ∀ t, c₁ t = v.complexPart (c₀ t) := by
  obtain ⟨K, hK⟩ := hv.exists_isTrajectoryTerm ha
  have h1 (p q : EReal) (t : ℝ) (hp : t + p = q) : diagonal K p 0 t = K (q, t) := by
    rw [diagonal_apply, hp, add_zero]
  have h2 (t : ℝ) : diagonal K ⊤ 0 t = N.term.limitTerm (ha.isConnection_withEnds t) :=
    (h1 ⊤ ⊤ t (EReal.coe_add_top t)).trans ((hK.apply_eq ⊤ t).trans (one_sub_smul_add _ _).1)
  have h3 (t : ℝ) :
      diagonal K ⊥ 0 t = v.complexPart (N.term.limitTerm (ha.isConnection_withEnds t)) :=
    (h1 ⊥ ⊥ t (EReal.add_bot t)).trans ((hK.apply_eq ⊥ t).trans (one_sub_smul_add _ _).2)
  exact ⟨diagonal K ⊤ 0, diagonal K ⊥ 0, fun t _ => h2 t, fun t =>
    (h3 t).trans (congrArg v.complexPart (h2 t).symm)⟩

include hl hε₀ hς hN ha hς' hS hw

/-- **The sign of a trajectory** is the product of the signs of the framings of its limits and the
sign of the linearised equation, which the velocity orients. -/
theorem isTrajectorySign_iff (hb : b.IsFraming (𝒮.endOperator A.1) 𝒮.space 𝒮.space 𝒮.forms)
    (hb' : b'.IsFraming (𝒮.endOperator B.1) 𝒮.space 𝒮.space 𝒮.forms)
    (hs : 𝒮.HasSign l (v.switch (N.term.limitTerm A.2.1)) (fun ε => ς ε (.inl A) (.inr A)) b s)
    (hs' : 𝒮.HasSign l (v.switch (N.term.limitTerm B.2.1)) (fun ε => ς ε (.inl B) (.inr B)) b' s') :
    𝒮.IsTrajectorySign a w b b' τ ↔ τ = s * s' * ς 0 (.inl B) (.inl A) S := by
  obtain ⟨c₀, c₁, hc₀, hc₁⟩ := exists_terms ha hv
  have h0 := isPositiveFraming hl hε₀ hN ha hc₀ hς' hS hw
  have h1 := isComplexFraming (𝒮 := 𝒮) hl hε₀ hς ha hc₀ hc₁
  have h2 {e c : Border X X} (he) (hc) := transportSign_iff (𝒮 := 𝒮) (τ := τ) hl hε₀ hς hN ha
    hc₀ hc₁ hs hs' (h0.2 e he) (h1.2 c hc) hb.2.1 hb'.2.1 he.2.2.1.2.1
    (isFraming_of_isComplexFraming hc).2.1 he.1 (even_of_isComplexFraming hc).1
    (even_of_isComplexFraming hc).2
  rw [← mul_one (ς 0 _ _ S)]
  constructor
  · rintro ⟨e, c, he, hc, h3⟩
    exact (h2 he hc).1 h3
  · intro h3
    obtain ⟨⟨e, he⟩, c, hc⟩ := And.intro h0.1 h1.1
    exact ⟨e, c, he, hc, (h2 he hc).2 h3⟩

end FurtherProofs.Orbifold.SlowOperators
