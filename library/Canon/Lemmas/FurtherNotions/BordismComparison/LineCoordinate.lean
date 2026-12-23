import Canon.Lemmas.FurtherTheory.BordismLooping.SplitPoints
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Heights in an open interval as coordinates on the line

The diffeomorphism of the line with an open interval has a smooth inverse. So a smooth map to
`ℝ^r × ℝ^(d+k)` whose heights in `k` first directions stay in given open intervals comes from a
smooth map to `ℝ^(k+r) × ℝ^d`, and if it is an immersion so is that map.

## Main results

* `FurtherNotions.BordismComparison.exists_eq_splitPair`
-/

open HigherBord FurtherTheory Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.BordismComparison

section Line

variable {k l : ℕ} (I : IntSimplex k l) (s : ExtSimplex l)

/-- The inverse of the diffeomorphism from the line onto the open interval. -/
def toLine (t : ℝ) : ℝ :=
  Real.log ((t - I.a 0 s) / (I.b (Fin.last k) s - t)) / steepness I s

variable {I s} {t : ℝ} (h0 : I.a 0 s < t) (h1 : t < I.b (Fin.last k) s)

include h0 h1

/-- It is a right inverse on the interval. -/
theorem ofLine_toLine : ofLine I s (toLine I s t) = t := by
  have hp := sub_pos.2 h0
  have hq := sub_pos.2 h1
  rw [ofLine, toLine, mul_div_cancel₀ _ (steepness_pos I s).ne', Real.sigmoid, Real.exp_neg,
    Real.exp_log (div_pos hp hq)]
  field_simp
  ring

/-- It is smooth on the interval. -/
theorem contDiffAt_toLine : ContDiffAt ℝ ∞ (toLine I s) t := by
  have hp := (sub_pos.2 h0).ne'
  have hq := (sub_pos.2 h1).ne'
  have h : ContDiffAt ℝ ∞ (fun t => (t - I.a 0 s) / (I.b (Fin.last k) s - t)) t :=
    (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_const.sub contDiffAt_id) hq
  exact (ContDiffAt.log h (div_ne_zero hp hq)).div_const _

end Line

variable {r d k : ℕ} {K : Fin (d + k) → ℕ} (I : ∀ i, IntSimplex (K i) 0)

/-- The first `k` coordinates of a point of `ℝ^(k+r) × ℝ^d` as heights in `k` first directions. -/
def splitPair (e : (Fin (k + r) → ℝ) × (Fin d → ℝ)) : (Fin r → ℝ) × (Fin (d + k) → ℝ) :=
  ((splitTotal I (e.1, e.2, ExtSimplex.vertex 0)).1,
    (splitTotal I (e.1, e.2, ExtSimplex.vertex 0)).2.1)

/-- The two maps of points agree. -/
theorem toInf_splitPair (e : (Fin (k + r) → ℝ) × (Fin d → ℝ)) :
    Total.toInf ((splitPair I e).1, (splitPair I e).2, ExtSimplex.vertex 0) =
      splitPoint I (Total.toInf (e.1, e.2, ExtSimplex.vertex 0)) :=
  toInf_splitTotal I (e.1, e.2, ExtSimplex.vertex 0)

/-- The map is smooth. -/
theorem contDiff_splitPair : ContDiff ℝ ∞ (splitPair (r := r) I) := by
  refine (contDiff_pi.2 fun b => contDiff_pi.1 contDiff_fst _).prodMk (contDiff_pi.2 fun i => ?_)
  unfold splitTotal
  dsimp only
  split_ifs with h
  · exact contDiff_pi.1 contDiff_snd _
  · exact contDiff_const.add (contDiff_const.mul ((contDiff_sigmoid.of_le le_top).comp
      (contDiff_const.mul (contDiff_pi.1 contDiff_fst _))))

variable {I}

/-- A smooth map to `ℝ^r × ℝ^(d+k)` with heights in the open intervals comes from a smooth map to
`ℝ^(k+r) × ℝ^d`. -/
theorem exists_eq_splitPair {EM H X : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace H] {J : ModelWithCorners ℝ EM H} [TopologicalSpace X] [ChartedSpace H X]
    {g : X → (Fin r → ℝ) × (Fin (d + k) → ℝ)}
    (hg : ContMDiff J 𝓘(ℝ, (Fin r → ℝ) × (Fin (d + k) → ℝ)) ∞ g)
    (hI : ∀ x, ∀ i : Fin (d + k), (i : ℕ) < k → (I i).a 0 (ExtSimplex.vertex 0) < (g x).2 i ∧
      (g x).2 i < (I i).b (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ f : X → (Fin (k + r) → ℝ) × (Fin d → ℝ),
      ContMDiff J 𝓘(ℝ, (Fin (k + r) → ℝ) × (Fin d → ℝ)) ∞ f ∧ splitPair I ∘ f = g ∧
      ∀ x, Injective (mfderiv J 𝓘(ℝ, (Fin r → ℝ) × (Fin (d + k) → ℝ)) g x) →
        Injective (mfderiv J 𝓘(ℝ, (Fin (k + r) → ℝ) × (Fin d → ℝ)) f x) := by
  let P : (Fin r → ℝ) × (Fin (d + k) → ℝ) → (Fin (k + r) → ℝ) × (Fin d → ℝ) := fun e =>
    (Fin.append (fun a => toLine (I (newDir d a.rev)) (ExtSimplex.vertex 0) (e.2 (newDir d a.rev)))
      e.1, fun j => e.2 (j.addNat k))
  have hP : ∀ x, ContDiffAt ℝ ∞ P (g x) := fun x => by
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun b => ?_) (contDiffAt_pi.2 fun j => ?_)
    · induction b using Fin.addCases with
      | left a =>
        simp only [Fin.append_left]
        exact (contDiffAt_toLine (hI x (newDir d a.rev) a.rev.isLt).1
          (hI x (newDir d a.rev) a.rev.isLt).2).comp (g x)
          (contDiffAt_pi.1 contDiffAt_snd _)
      | right b =>
        simp only [Fin.append_right]
        exact contDiffAt_pi.1 contDiffAt_fst _
    · exact contDiffAt_pi.1 contDiffAt_snd _
  have hf : ContMDiff J 𝓘(ℝ, (Fin (k + r) → ℝ) × (Fin d → ℝ)) ∞ (P ∘ g) := fun x =>
    (hP x).contMDiffAt.comp x (hg x)
  have hPg : splitPair I ∘ P ∘ g = g := funext fun x => by
    refine Prod.ext (funext fun b => ?_) (funext fun i => ?_)
    · exact Fin.append_right (fun a : Fin k => toLine (I (newDir d a.rev)) (ExtSimplex.vertex 0)
        ((g x).2 (newDir d a.rev))) (g x).1 b
    · by_cases hi : (i : ℕ) < k
      · refine (dif_neg (not_le.2 hi)).trans ?_
        have h := hI x i hi
        have e : newDir d (Fin.rev (Fin.rev ⟨i, hi⟩)) = i := by rw [Fin.rev_rev]; rfl
        have hl : (P (g x)).1 (Fin.castAdd r (Fin.rev ⟨i, hi⟩)) =
            toLine (I i) (ExtSimplex.vertex 0) ((g x).2 i) := by
          change Fin.append (fun a : Fin k => toLine (I (newDir d a.rev)) (ExtSimplex.vertex 0)
            ((g x).2 (newDir d a.rev))) (g x).1 (Fin.castAdd r _) = _
          rw [Fin.append_left, e]
        exact (congrArg _ hl).trans (ofLine_toLine h.1 h.2)
      · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
        refine (dif_pos (not_lt.1 hi)).trans (congrArg (g x).2 (Fin.ext (by simp)))
  refine ⟨P ∘ g, hf, hPg, fun x hx => ?_⟩
  have h := mfderiv_comp x ((contDiff_splitPair I).differentiable (by simp) _).mdifferentiableAt
    ((hf x).mdifferentiableAt (by simp))
  rw [hPg] at h
  rw [h] at hx
  exact Injective.of_comp (f := mfderiv _ _ (splitPair I) ((P ∘ g) x)) hx

end FurtherNotions.BordismComparison
