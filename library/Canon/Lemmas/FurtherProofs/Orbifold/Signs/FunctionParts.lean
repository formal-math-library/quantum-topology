/-
Values of the linearised equation of anti-self-duality without a self-dual part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugeRange
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LimitClasses

/-!
# Values in the direction of the gauge group

Over an orbifold with ends all square integrable function parts are values of the linearised
equation with gauge fixing at a solution.

## Main result

* `FurtherProofs.Orbifold.Family.exists_operator_eq_of_scalarPart`
-/

open MeasureTheory Set
open scoped Manifold
open FurtherProofs.InstantonKnot (ImaginaryForm scalarPart scalarPart_apply toForm)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] [T2Space X] {T : MetricFrame I X 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ]
  {N : κ → SliceDatum (𝓡 3)} {ε : κ → ℝ} {W : F.Ends N ε}

/-- **All function parts are values** of the linearised equation at a solution over a connected
orbifold with ends. -/
theorem Family.exists_operator_eq_of_scalarPart [ConnectedSpace X] [Nonempty κ]
    [∀ k, Nonempty (N k).Slice] {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {P : Family F Λ} {l : Λ} (hP : P.IsCylindrical W)
    (hl : ∀ x, (P.metric l).toFun x = 1) (hN : ∀ k, (N k).term.IsRegular)
    {a : X → PropertyP.FormSpace} (ha : (P.problem fun _ _ => ()).IsSolution (l, a))
    {x : ∀ k, (N k).CriticalClass} (hx : a ∈ W.withLimits x)
    {y : Lp (ImaginaryForm 4) 2 T.volume}
    (hy : ∀ᵐ x ∂T.volume, scalarPart (toForm (y x)) = toForm (y x)) :
    ∃ J, P.operator l a J = y := by
  have := Fintype.ofFinite κ
  obtain ⟨C, hC⟩ := W.exists_isEmbedded
  obtain ⟨L, hL, h⟩ := P.exists_operator_eq l ha.isField hC
  have h1 : IsClosed (range (P.operator l a)) :=
    (QuaternionBundle.Ends.isFredholm_operator_of_mem_withLimits hP hN
      (fun x => by rw [hl]; exact .one) ha.isField hx).closedComplemented_range.isClosed
  have h2 : range (fun K => L (0, K)) = Prod.fst ⁻¹' range (P.operator l a) := by
    ext v
    simp [h, Prod.ext_iff]
  have h3 (U : Set X) (hU : IsClopen U) (hne : U.Nonempty) : ∃ y ∈ U, 0 < W.time y := by
    obtain ⟨k⟩ := ‹Nonempty κ›
    obtain ⟨y⟩ : Nonempty (N k).Slice := inferInstance
    have h3 : 0 < ε k * ε k := (W.sign_mul_self k).symm ▸ one_pos
    rw [hU.eq_univ hne]
    exact ⟨_, mem_univ _, h3.trans_eq (W.time_map k (p := (ε k, y)) h3).symm⟩
  obtain ⟨K, hK⟩ := exists_linearization_eq W h3 ha hL (h2 ▸ h1.preimage continuous_fst)
    (hy.mono fun x hx i => by rw [← hx, scalarPart_apply]; rfl)
  exact ⟨K, (h K).trans (congrArg Prod.fst hK)⟩

end FurtherProofs.Orbifold
