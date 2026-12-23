/-
Families of ends of coupled operators which are carried along isometries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CarriedLegs
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SquarePartners

/-!
# Families of carried ends

Isometries carry the end of a coupled operator along a path of spaces.  In each space the terms move
from one operator to another one.

## Main result

* `FurtherProofs.InstantonKnot.exists_carriesEnd`: **the family of ends.**
-/

open ContinuousLinearMap (adjoint)
open private continuous_apply_of_strong from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SquarePartners

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- Ends with the same couplings and the same terms. -/
private theorem MovedEnd.eq_of_terms_eq {H S : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [NormedAddCommGroup S] [InnerProductSpace ℝ S] {s t : MovedEnd H S}
    (h₁ : s.β₁ = t.β₁) (hn : s.n = t.n) (hn' : s.n' = t.n') (h : ∀ θ, s.terms θ = t.terms θ) :
    s = t := by
  obtain ⟨⟨a, b, n, n'⟩, c, p⟩ := s
  obtain ⟨⟨a', b', m, m'⟩, c', p'⟩ := t
  obtain rfl : a = a' := h₁
  obtain rfl : n = m := hn
  obtain rfl : n' = m' := hn'
  obtain rfl : c = c' := p.source.symm.trans ((h 0).trans p'.source)
  obtain rfl : b = b' := p.target.symm.trans ((h 1).trans p'.target)
  obtain rfl : p = p' := Path.ext (funext h)
  rfl

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [CompleteSpace K] {S : unitInterval → Type u}
  [∀ v, NormedAddCommGroup (S v)] [∀ v, InnerProductSpace ℝ (S v)] [∀ v, CompleteSpace (S v)]
  {G : ∀ v, PathOperator (S v)} {A : ∀ v, S v ≃L[ℝ] K} {c : ∀ v, S v →L[ℝ] S v}

/-- **Families of ends**: isometries `L v` carry the operators with the terms `c v`, and other ones
`N v θ` lead to them from those with the terms `b v θ`. -/
theorem exists_carriesEnd {b : ∀ v, unitInterval → S v →L[ℝ] S v}
    (hb : ∀ v θ, adjoint (b v θ) = b v θ) (hb₀ : ∀ v, b v 0 = c v)
    (hbc : Continuous fun y : unitInterval × unitInterval =>
      (A y.1).arrowCongr (A y.1) (b y.1 y.2)) {N : ∀ v, unitInterval → S v ≃L[ℝ] S v}
    (hN : ∀ v θ, TakesOperator (G v) (G v) (N v θ) (b v θ) (c v)) (hN1 : ∀ v x, ‖N v 1 x‖ = ‖x‖)
    {B : unitInterval → K →L[ℝ] K} (hB : ∀ v x, B v (A v x) = A v (N v 1 x)) (hBc : Continuous B)
    {B' : unitInterval → K →L[ℝ] K} (hB' : ∀ v x, B' v (A v x) = A v ((N v 1).symm x))
    (hBc' : Continuous B') {L : ∀ v, S 0 ≃ₗᵢ[ℝ] S v} (hL₀ : ∀ x, L 0 x = x)
    (hL : ∀ v, TakesOperator (G 0) (G v) (L v).toContinuousLinearEquiv (c 0) (c v))
    (hLc : ∀ x, Continuous fun v => A v (L v x))
    (hLc' : ∀ k, Continuous fun v => (L v).symm ((A v).symm k)) {a : MovedEnd H (S 0)}
    (ha : ∀ θ, a.terms θ = b 0 θ) :
    ∃ (U : ∀ v, unitInterval → S 0 ≃L[ℝ] S v) (e : ∀ v, MovedEnd H (S v)), e 0 = a ∧
      (∀ v, CarriesEnd (G 0) (G v) (U v) (e 0) (e v)) ∧ (∀ x, Continuous fun v => A v (U v 1 x)) ∧
      (∀ k, Continuous fun v => (U v 1).symm ((A v).symm k)) ∧
      (Continuous fun y : unitInterval × unitInterval =>
        (A y.1).arrowCongr (A y.1) (adjoint ((e y.1).terms y.2))) ∧ (∀ v, (e v).start = c v) ∧
      (∀ v θ, (e v).terms θ = b v θ) ∧ ∀ v x, U v 1 x = (N v 1).symm (L v (N 0 1 x)) := by
  have hbv (v : unitInterval) : Continuous (b v) := by
    have h1 := ((A v).symm.arrowCongr (A v).symm).continuous.comp
      (hbc.comp (continuous_const.prodMk continuous_id : Continuous fun θ => (v, θ)))
    refine h1.congr fun θ => ContinuousLinearMap.ext fun x => ?_
    simp
  let p (v : unitInterval) : Path (c v) (b v 1) := ⟨⟨b v, hbv v⟩, hb₀ v, rfl⟩
  let U (v θ : unitInterval) : S 0 ≃L[ℝ] S v :=
    ((N 0 θ).trans (L v).toContinuousLinearEquiv).trans (N v θ).symm
  let e (v : unitInterval) : MovedEnd H (S v) :=
    a.toCoupledEnd.moved (U v 1 : S 0 →L[ℝ] S v) (p v)
  have hU (v θ : unitInterval) (x : S 0) : U v θ x = (N v θ).symm (L v (N 0 θ x)) := rfl
  have h0 (x : S 0) : U 0 1 x = x := by
    rw [hU, hL₀, ContinuousLinearEquiv.symm_apply_apply]
  have h1 : e 0 = a := MovedEnd.eq_of_terms_eq rfl (ContinuousLinearMap.ext fun x => h0 (a.n x))
    (ContinuousLinearMap.ext fun x => h0 (a.n' x)) fun θ => (ha θ).symm
  have h2 (v : unitInterval) (x : S v) : ‖(N v 1).symm x‖ = ‖x‖ := by
    rw [← hN1, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨U, e, h1, fun v => ?_, fun x => ?_, fun k => ?_, ?_, fun v => rfl, fun v θ => rfl,
    fun v => hU v 1⟩
  · rw [h1]
    refine ⟨rfl, rfl, rfl, fun x => ?_, fun θ => ?_⟩
    · rw [hU, h2, LinearIsometryEquiv.norm_map, hN1]
    · rw [ha, hb]
      exact (congrArg (TakesOperator (G 0) (G v) (U v θ) (b 0 θ)) (hb v θ)).mpr
        (((hN 0 θ).trans (hL v)).trans (hN v θ).symm)
  · refine (hBc'.clm_apply (hLc (N 0 1 x))).congr fun v => ?_
    rw [hB', hU]
  · have h3 (v : unitInterval) : (U v 1).symm ((A v).symm k) =
        (N 0 1).symm ((L v).symm ((A v).symm (B v k))) := by
      have h3 : (A v).symm (B v k) = N v 1 ((A v).symm k) := by
        rw [ContinuousLinearEquiv.symm_apply_eq, ← hB, ContinuousLinearEquiv.apply_symm_apply]
      rw [h3]
      rfl
    simp only [h3]
    exact (N 0 1).symm.continuous.comp (continuous_apply_of_strong
      (X := fun v => ((L v).symm.toContinuousLinearEquiv : S v →L[ℝ] S 0) ∘L
        ((A v).symm : K →L[ℝ] S v)) hLc' (hBc.clm_apply continuous_const))
  · refine hbc.congr fun y => congrArg _ (hb y.1 y.2).symm

end FurtherProofs.InstantonKnot
