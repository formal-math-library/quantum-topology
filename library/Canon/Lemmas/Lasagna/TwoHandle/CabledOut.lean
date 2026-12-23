/-
The value of a transverse filling as a function of one label.
-/
import Canon.Lemmas.Lasagna.TwoHandle.ValueClass

/-!
# Values are linear in the label of a ball

The class of the value of a diagram is a linear function of the value, so the value of a transverse
filling is linear in each label.

## Main results

* `Lasagna.insertLabel`: the labels with a given one on the first ball.
* `Lasagna.HandleChart.HasValue.exists_linear`: the values form a linear function of one label.
-/

open scoped Manifold ContDiff DirectSum
open Metric Set Function

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}
  {A : Theory.{v} R N} {ι : Type} [Fintype ι] {K : SphereLink} {Ls : ι → SphereLink}

/-- The labels with `x` on the ball `none`. -/
def insertLabel {d : ι → ℤ × ℤ} (v : ∀ j, A.space (Ls j) (d j)) {p : ℤ × ℤ} (x : A.space K p) :
    ∀ i : Option ι, A.space (i.elim K Ls) (i.elim p d)
  | none => x
  | some j => v j

omit [Fintype ι] in
theorem update_insertLabel [DecidableEq (Option ι)] {d : ι → ℤ × ℤ}
    (v : ∀ j, A.space (Ls j) (d j)) {p : ℤ × ℤ} (x y : A.space K p) :
    update (insertLabel v y) none x = insertLabel v x := by
  funext i
  match i with
  | none => exact update_self ..
  | some j => exact update_of_ne (by simp) ..

namespace HandleChart

/-- **Values are linear in a label.**  If a filling with a further ball has a value for some
labels, it has values for all, and they form a linear function of the label of that ball. -/
theorem HasValue.exists_linear [LinearOrder (Option ι)]
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun i : Option ι => i.elim K Ls}
    {d₀ : Option ι → ℤ × ℤ} {v₀ : ∀ i, A.space (i.elim K Ls) (d₀ i)} {x₀}
    (h : H.HasValue A F d₀ v₀ x₀) (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)) :
    ∃ Φ : (⨁ p, A.space K p) →ₗ[R] ⨁ α : Fin m → ℤ, CabledHomology A T α,
      ∀ p (x : A.space K p), H.HasValue A F (fun i : Option ι => i.elim p d) (insertLabel v x)
        (Φ (DirectSum.of (fun q => A.space K q) p x)) := by
  classical
  obtain ⟨k, r, D, G, hFG, hG, -⟩ := h
  have hu : ∀ p (x : A.space K p),
      update (insertLabel v (0 : A.space K p)) none x = insertLabel v x := fun p x =>
    update_insertLabel v x 0
  let ev : ∀ p, A.space K p →ₗ[R]
      A.space (cable T k) (D.surface.degree N fun i : Option ι => i.elim p d) := fun p =>
    (A.evaluate D fun i : Option ι => i.elim p d).toLinearMap (insertLabel v 0) none
  refine ⟨(cableClass A T k).comp (DirectSum.toModule R (ℤ × ℤ) _ fun p =>
    (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) _).comp (ev p)), fun p x => ?_⟩
  refine ⟨k, r, D, G, hFG, hG, ?_⟩
  rw [cabledValue_eq, LinearMap.comp_apply]
  refine congrArg (cableClass A T k) ?_
  refine (DirectSum.toModule_lof (M := fun q => A.space K q) R p x).trans ?_
  refine congrArg (DirectSum.lof R (ℤ × ℤ) (fun q => A.space (cable T k) q) _) ?_
  exact congrArg (A.evaluate D _) (hu p x)

end HandleChart

end Lasagna

end
