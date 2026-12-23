/-
Line bundles from units on the overlap of two charts.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Universal.Coefficients
import Canon.Lemmas.ClassicalLanglands.Coherent.Projective.CocycleTwist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Geometry.BundleLine
import Canon.Lemmas.ClassicalLanglands.FrameRank
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists

/-!
# Line bundles with a given transition function

A unit on the overlap of two open subsets that cover a scheme is the transition function of a line
bundle with a generator on each of them.  On a curve in two charts the powers of the coordinate give
the twists of the structure sheaf at the points outside the first chart.

## Main definitions

* `AlgebraicGeometry.TransitionCocycle.ofUnit`: the cocycle of a unit.

## Main results

* `BundleQuotient.exists_twistModule`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open Scheme.Modules (isLocallyFreeOfRank_of_frames isGenerator_iff_isFrame)
open ClassicalLanglands ClassicalLanglands.Picard

/-- The cocycle of a unit on the overlap of two open subsets. -/
def AlgebraicGeometry.TransitionCocycle.ofUnit {X : Scheme.{u}} {U₀ U₁ : X.Opens}
    (e : Γ(X, U₀ ⊓ U₁)ˣ) :
    TransitionCocycle fun b : Bool => cond b U₁ U₀ where
  g
    | false, false => 1
    | true, true => 1
    | false, true => e.val
    | true, false => X.presheaf.map (homOfLE (inf_comm _ _).le).op e.inv
  self
    | false => rfl
    | true => rfl
  mul := by
    rintro (_ | _) (_ | _) (_ | _) <;> simp [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← op_comp, ← map_mul]

namespace BundleQuotient

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom)

/-- The line bundle with the transition function `t ^ m` between the charts. -/
theorem exists_twistModule (m : ℤ) :
    ∃ (N : X.left.Modules) (l₀ : Γ(N, C.U₀)) (l₁ : Γ(N, C.U₁)),
      Scheme.Modules.IsLocallyFreeOfRank 1 N ∧ Scheme.Modules.IsGenerator N l₀ ∧
        Scheme.Modules.IsGenerator N l₁ ∧ N.res inf_le_right l₁ =
          (show Γ(X.left, C.U₀ ⊓ C.U₁) from (C.toTwoChartCurve.overlapUnit ^ m).val) •
            N.res inf_le_left l₀ := by
  let e : Γ(X.left, C.U₀ ⊓ C.U₁)ˣ := C.toTwoChartCurve.overlapUnit ^ m
  let D := TransitionCocycle.ofUnit e
  have h : ∀ b, Scheme.Modules.IsGenerator D.module (D.generator b) := fun b _ h =>
    D.bijective_smul_generator h
  refine ⟨D.module, D.generator false, D.generator true, ?_, h false, h true, ?_⟩
  · refine isLocallyFreeOfRank_of_frames fun x => ?_
    rcases Opens.mem_sup.1 (C.sup_eq_top.ge (Opens.mem_top x)) with hx | hx
    exacts [⟨_, _, hx, isGenerator_iff_isFrame.1 (h false)⟩,
      ⟨_, _, hx, isGenerator_iff_isFrame.1 (h true)⟩]
  · exact (D.res_generator (j := false) (l := true) inf_le_left inf_le_right).trans <|
      congrArg (· • _) (ConcreteCategory.congr_hom (X.left.presheaf.map_id _) e.val)

end BundleQuotient
