/-
The orientation of the quotient of the three-torus by a half turn.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusEquation
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The orientation of the quotient

## Main definition

* `FurtherProofs.SkeinTriangle.torusOrientation`: the orientation which the quotient map keeps.
-/

open scoped Manifold ContDiff
open Set Function Manifold Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold

theorem torusTurn_proj (y : EuclideanSpace ℝ (Fin 3)) :
    torusTurn (FlatTorus.proj y) = FlatTorus.proj !₂[y 0, -y 1, -y 2] := by
  funext i
  fin_cases i <;> rfl

theorem torusTurn_proj_eq_iff {y : EuclideanSpace ℝ (Fin 3)} :
    torusTurn (FlatTorus.proj y) = FlatTorus.proj y ↔
      (∃ m : ℤ, 2 * y 1 = m) ∧ ∃ n : ℤ, 2 * y 2 = n := by
  rw [torusTurn_proj, FlatTorus.proj_eq_proj_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [two_mul, ← sub_neg_eq_add]
  exact and_iff_right ⟨0, by simp⟩

/-- The complement of the fixed circles is connected. -/
theorem isPreconnected_setOf_torusTurn_ne : IsPreconnected {x | torusTurn x ≠ x} := by
  let q (p : ℝ × ℂ) : FlatTorus 3 := FlatTorus.proj !₂[p.1, p.2.re, p.2.im]
  let C : Set ℂ := {w | (∃ m : ℤ, 2 * w.re = m) ∧ ∃ n : ℤ, 2 * w.im = n}
  have hC : C.Countable := by
    refine (countable_range fun p : ℤ × ℤ => (⟨p.1 / 2, p.2 / 2⟩ : ℂ)).mono ?_
    rintro w ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨(m, n), Complex.ext (by linarith) (by linarith)⟩
  have h1 : q '' univ ×ˢ Cᶜ = {x | torusTurn x ≠ x} := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact fun h => hp.2 (torusTurn_proj_eq_iff.1 h)
    · obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective x
      exact fun h => ⟨(y 0, ⟨y 1, y 2⟩), ⟨mem_univ _, fun h' => h (torusTurn_proj_eq_iff.2 h')⟩,
        congrArg FlatTorus.proj (by ext i; fin_cases i <;> rfl)⟩
  have hq : Continuous q := (FlatTorus.contMDiff_proj 1).continuous.comp (by fun_prop)
  rw [← h1]
  exact (isPreconnected_univ.prod (Set.Countable.isConnected_compl_of_one_lt_rank
    (by simp) hC).isPreconnected).image q hq.continuousOn

theorem isLocalDiffeomorphAt_torusFold {x : FlatTorus 3} (hx : torusTurn x ≠ x) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ torusFold x :=
  (isRootAt_torusFold x).isLocalDiffeomorphAt_proj rfl
    (contMDiff_torusEquation.mdifferentiable (by simp) _)
    ((torusEquation_torusFold_eq_zero_iff x).not.2 hx)

theorem exists_orientation : ∃ o : Manifold.Orientation (𝓡 3) CircleSphere, ∀ x, torusTurn x ≠ x →
    (FlatTorus.orientation 3).PreservesAt o torusFold x := by
  let o : Manifold.Orientation (𝓡 3) CircleSphere :=
    (Surface.circleOrientation.prod (sphereOrientation 2)).comap
      (Remodel.diffeomorph productChange _)
      ((Remodel.diffeomorph productChange _).contMDiff.of_le (by simp)) fun x =>
        ((Remodel.diffeomorph productChange _).isLocalDiffeomorph
          x).mfderivToContinuousLinearEquiv (by simp) |>.bijective
  rcases (FlatTorus.orientation 3).forall_preservesAt_or_forall_neg o (n := ∞) (by simp)
    isPreconnected_setOf_torusTurn_ne fun x hx => isLocalDiffeomorphAt_torusFold hx with h | h
  exacts [⟨o, h⟩, ⟨-o, h⟩]

/-- The orientation of the quotient. -/
def torusOrientation : Manifold.Orientation (𝓡 3) CircleSphere :=
  exists_orientation.choose

/-- The quotient map keeps the orientation. -/
theorem preservesAt_torusFold {x : FlatTorus 3} (hx : torusTurn x ≠ x) :
    (FlatTorus.orientation 3).PreservesAt torusOrientation torusFold x :=
  exists_orientation.choose_spec x hx

end FurtherProofs.SkeinTriangle
