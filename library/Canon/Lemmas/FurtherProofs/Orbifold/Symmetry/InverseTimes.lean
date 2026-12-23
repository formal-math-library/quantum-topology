/-
Two-forms of slices at inverted times.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.TimedForms

/-!
# Two-forms at inverted times

A neck of finite length becomes two ends if its times are inverted.  This keeps the two-forms of
slices.

## Main definition

* `FurtherProofs.Orbifold.inverseTime`: the inversion of the times.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.Symmetry.IsFormNear.comp_inv`
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace FurtherProofs.Orbifold

/-- The inversion of the times, moved on by `c`. -/
def inverseTime (c : ℝ) : OpenPartialHomeomorph ℝ ℝ where
  toFun s := c - s⁻¹
  invFun t := (c - t)⁻¹
  source := {0}ᶜ
  target := {c}ᶜ
  map_source' s hs h := hs (inv_eq_zero.1 (sub_eq_self.1 h))
  map_target' t ht h := ht (sub_eq_zero.1 (inv_eq_zero.1 h)).symm
  left_inv' s _ := by simp
  right_inv' t _ := by simp
  open_source := isOpen_compl_singleton
  open_target := isOpen_compl_singleton
  continuousOn_toFun := continuousOn_const.sub continuousOn_inv₀
  continuousOn_invFun := (continuousOn_const.sub continuousOn_id).inv₀ fun t ht h =>
    ht (sub_eq_zero.1 h).symm

variable {c : ℝ}

theorem contDiffOn_inverseTime : ContDiffOn ℝ ∞ (inverseTime c) (inverseTime c).source :=
  contDiffOn_const.sub (contDiffOn_id.inv fun _ h => h)

theorem contDiffOn_inverseTime_symm :
    ContDiffOn ℝ ∞ (inverseTime c).symm (inverseTime c).target :=
  (contDiffOn_const.sub contDiffOn_id).inv fun _ ht h => ht (sub_eq_zero.1 h).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {N : FloerSlice} {S : N.Symmetry} {T : MetricFrame I M 4}
  {a : M → Matrix (Fin 4) (Fin 4) ℝ} {f : ℝ × N.Space → M} {p : ℝ × N.Space}

/-- The times may be inverted. -/
theorem FloerSlice.Symmetry.IsFormNear.comp_inv (h : S.IsFormNear T f a ((c - p.1)⁻¹, p.2))
    (ha : T.IsOrientingForm a) (hp : p.1 ≠ c) :
    S.IsFormNear T (fun q => f ((c - q.1)⁻¹, q.2)) a p := by
  refine h.comp_time (τ := (inverseTime c).symm) ha contDiffOn_inverseTime_symm
    contDiffOn_inverseTime (fun t ht => ?_) hp
  have h1 : c - t ≠ 0 := fun h => ht (sub_eq_zero.1 h).symm
  have h2 : HasDerivAt (fun t => (c - t)⁻¹) (-(-1) / (c - t) ^ 2) t :=
    ((hasDerivAt_id t).const_sub c).fun_inv h1
  refine h2.deriv.symm ▸ ?_
  rw [neg_neg]
  positivity

end FurtherProofs.Orbifold
