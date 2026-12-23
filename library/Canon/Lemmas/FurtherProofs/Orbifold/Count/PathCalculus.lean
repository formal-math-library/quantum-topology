/-
The numbers of solutions along paths of metrics and perturbations, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Comparison

/-!
# The calculus of paths over orbifolds

Two regular data on a bordism, each a metric and a perturbation, are joined by regular paths.  The
number of solutions on a path is a matrix.  Its boundary is the difference of the numbers of the two
data.

## Main definition

* `FurtherProofs.Orbifold.Bordism.IsPathNumber σ 𝒟 p q a`: the matrix `a` belongs to a path
  from `p` to `q`.

## Main results

* `FurtherProofs.Orbifold.Bordism.ComparisonLaws.exists_isPathNumber`: paths exist.
* `FurtherProofs.Orbifold.Bordism.ComparisonLaws.number_sub_eq`: the boundary.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

namespace Bordism

variable [T2Space M] {ι κ : Type}
  {N : ι → FloerSlice} {N' : κ → FloerSlice} {W : F.Ends (slice N N') (endSign ι κ)}
  {Q : Perturbation F} {r : ι → ℕ} {r' : κ → ℕ}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

/-- The matrix `a` is the number of solutions on a regular path from `p` to `q`. -/
def IsPathNumber (σ : SignSystem W Q r r')
    (𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))) (p q : Family F Unit)
    (a : Entries N N') : Prop :=
  ∃ (P : Family F (Unit × ℝ)) (hP : P.IsRegularIn W Q 𝒟 1),
    (∀ t ≤ -1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m p ()) ∧
      (∀ t ≥ 1, ∀ᶠ m in 𝓝 ((), t), P.AgreesAt m q ()) ∧
        a = fun x y => σ.number hP.toIsOver univ (limits x y)

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {σ : SignSystem W Q r r'}
  (h : ComparisonLaws σ 𝒟) {p q s : Family F Unit}
include h

namespace ComparisonLaws

/-- **Two regular data are joined by a regular path.** -/
theorem exists_isPathNumber (hp : p.IsRegularIn W Q 𝒟 0) (hq : q.IsRegularIn W Q 𝒟 0) :
    ∃ a, IsPathNumber σ 𝒟 p q a := by
  obtain ⟨P, hP, h1⟩ := h.exists_isPathTo hp hq
  exact ⟨_, P, hP, h1.agreesAt_left, h1.agreesAt_right, rfl⟩

/-- **The boundary of a path** is the difference of the numbers of the two data. -/
theorem number_sub_eq (hp : p.IsOver W Q) (hq : q.IsOver W Q) {a : Entries N N'}
    (ha : IsPathNumber σ 𝒟 p q a) (x y) :
    σ.number hq univ (limits x y) - σ.number hp univ (limits x y) =
      homotopySign Unit * (a.differentialRight r x y + a.differentialLeft r' x y) := by
  obtain ⟨R, hR, hRp, hRq, rfl⟩ := ha
  obtain ⟨P, rfl, rfl⟩ : ∃ P : ℤˣ → Family F Unit, P (-1) = p ∧ P 1 = q :=
    ⟨fun i => if i = 1 then q else p, if_neg (by decide), if_pos rfl⟩
  have hP (i : ℤˣ) : (P i).IsOver W Q := by
    rcases Int.units_eq_one_or i with rfl | rfl
    exacts [hq, hp]
  have h1 : R.IsPathTo (P (-1)) (P 1) := ⟨hRp, hRq⟩
  have h2 := (h.sub_eq_of_homotopy hR.toIsOver hP h1.eventually_agreesAt hR.isRegularTo one_pos
    (fun x z hz d hd hzd => ?_) (fun x z hz h0 => h1.abs_lt_one (hR.isRegularTo x) hz h0) x y).2
  · have h3 : (-1 : ℤ) ^ finrank ℝ Unit = 1 := by rw [finrank_zero_of_subsingleton, pow_zero]
    exact h2.trans (congrArg (_ * ·) (congrArg (_ + ·) ((congrArg (· * _) h3).trans (one_mul _))))
  · rw [Subsingleton.elim z.1.1 0, norm_zero]
    exact one_pos

end ComparisonLaws

end Bordism

end FurtherProofs.Orbifold
