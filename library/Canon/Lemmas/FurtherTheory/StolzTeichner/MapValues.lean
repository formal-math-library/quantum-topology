import Canon.Lemmas.FurtherTheory.StolzTeichner.ConstantMap
import Canon.Lemmas.FurtherTheory.StolzTeichner.OpenUnion
import Canon.Lemmas.FurtherTheory.StolzTeichner.SmoothMaps

/-!
# Points under a map to a manifold

## Main definitions

* `FurtherTheory.CSManifold.SmoothMap.SendsTo u x p`: the smooth map `u` sends the point `x` of a
  supermanifold to the point `p` of a manifold.

## Main results

* `FurtherTheory.CSManifold.Germ.IsOver.sendsTo_iff`: maps that are compatible with a germ send its
  points to the same points.
* `FurtherTheory.CSManifold.Germ.isOver_const_iff`: a germ is compatible with the constant maps to
  two points only if the points are equal.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.CSManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] {M N : CSManifold.{0}} {A : Set M.space} {B : Set N.space}
  {φ : Germ A B} {x x' : X}

/-- The smooth map `u` sends the point `y` to `x`: the pullback of a function `a` has the value
`a(x)` at `y`. -/
def SmoothMap.SendsTo (u : M.SmoothMap I X) (y : M.space) (x : X) : Prop :=
  ∀ a, M.HasValue (u.pullback a) y ((a x : ℝ) : ℂ)

theorem SmoothMap.SendsTo.unique {u : M.SmoothMap I X} {y : M.space} (h : u.SendsTo y x)
    (h' : u.SendsTo y x') : x = x' :=
  (u.existsUnique_point y).unique h h'

theorem SmoothMap.sendsTo_const (x : X) (y : M.space) : (SmoothMap.const M I x).SendsTo y x := by
  refine fun a => Eq.mp (congrArg (M.HasValue · y _) ?_) (M.hasValue_algebraMap (U := ⊤) trivial _)
  rw [Algebra.algebraMap_eq_smul_one, (M.functions ⊤).coe_smul]
  exact (Algebra.algebraMap_eq_smul_one _).symm

/-- Maps that are compatible with a germ send its points to the same points. -/
theorem Germ.IsOver.sendsTo_iff {v' : M.SmoothMap I X} {v : N.SmoothMap I X} (h : φ.IsOver v' v)
    (y : A) : v.SendsTo (φ.toFun y).1 x ↔ v'.SendsTo y.1 x := by
  obtain ⟨ψ, rfl, h⟩ := h
  refine forall_congr' fun a => ?_
  exact (hasValue_onGlobal_iff ψ.1.map (x := ⟨y, ψ.2.1 y.2⟩)).symm.trans ((iff_of_eq (congrArg
    (fun v => (M.sub ψ.1.domain).HasValue (SmoothMap.pullback v a) _ (a x : ℝ)) h)).trans
      (hasValue_onGlobal_iff (M.incl ψ.1.domain)))

/-- A germ along a nonempty set is compatible with the constant maps to two points if and only if
the points are equal. -/
theorem Germ.isOver_const_iff [Nonempty A] :
    φ.IsOver (.const M I x) (.const N I x') ↔ x = x' := by
  refine ⟨fun h => ?_, by rintro rfl; exact φ.isOver_const x⟩
  exact (SmoothMap.sendsTo_const x _).unique
    ((h.sendsTo_iff (Classical.arbitrary A)).1 (SmoothMap.sendsTo_const x' _))

end FurtherTheory.CSManifold

end
