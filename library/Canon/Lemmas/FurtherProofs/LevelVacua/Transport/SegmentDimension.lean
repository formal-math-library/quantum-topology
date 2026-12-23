/-
Segments in holomorphic families between curves with the same germs at the points.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Based
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicCurves
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.SegmentDimension
import Canon.Lemmas.FurtherProofs.LevelVacua.PointedPropagation
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Dimension
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.NormalForm
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Vacua

/-!
# The dimension of the vacua along a segment

Two pointed curves with the same germs of coordinates at the same points are the ends of a segment
in a holomorphic family: the Beltrami coefficient of the second against the first vanishes near
the points, so its complex multiples of modulus a little over one still are coefficients of
structures with these coordinates.  Where the expansions along the segment move in families
analytic in the parameter the dimension of the vacua is constant.  With the normal form at the
points this gives one dimension for all pointed curves on a marked surface.

## Main results

* `LevelVacua.finrank_vacua_eq_of_preconnected`: locally analytic motions give
  constant dimension.
* `LevelVacua.finrank_vacua_eq_of_holomorphicFamilies`: one dimension.
-/

open BordismB CFT Complex Set Filter Topology Function Metric Module
open StableMappingClass.Moduli FarTopology.ConformalBlocks
open FarTopology.Beltrami (coefficientOf)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace LevelVacua

variable (D : LevelData) {S : MarkedSurface}

/-- **Constant dimension along a line**: when near each parameter of a preconnected set the
expansions move in analytic families with motion series. -/
theorem finrank_vacua_eq_of_preconnected {m : ℕ} [DecidableEq (PointIndex S m)]
    {l : S.points → D.Label} {c : ℝ → PointedCurve S m} {A : Set ℝ} (hA : IsPreconnected A)
    (h : ∀ t ∈ A, ∃ (I : Set ℝ) (ℓ : ℝ → PointIndex S m → LaurentSeries ℂ), IsOpen I ∧ t ∈ I ∧
      IsPreconnected I ∧ HasFunctionFamilies ω I (fun s => (c s).insertion.expansions) ∧
      IsMotionSeries ω I 1 (fun s => (c s).insertion.expansions) ℓ) {s t : ℝ} (hs : s ∈ A)
    (ht : t ∈ A) : finrank ℂ (vacua D (c s) l) = finrank ℂ (vacua D (c t) l) := by
  refine hA.induction₂ (fun x y => finrank ℂ (vacua D (c x) l) = finrank ℂ (vacua D (c y) l))
    (fun x hx => ?_) (fun x y z _ _ _ => Eq.trans) (fun x y _ _ => Eq.symm) hs ht
  obtain ⟨I, ℓ, hI, hxI, hIc, hX, hℓ⟩ := h x hx
  exact eventually_of_mem (mem_nhdsWithin_of_mem_nhds (hI.mem_nhds hxI)) fun y hy =>
    finrank_vacua_eq (D := D) hI hIc hX hℓ hxI hy

/-- **One dimension of the vacua for all pointed curves on a marked surface**, from analytic
families and motion series along the real lines of holomorphic families. -/
theorem finrank_vacua_eq_of_holomorphicFamilies
    (hline : ∀ {n : ℕ} [DecidableEq (PointIndex S n)] {c : ℂ → PointedCurve S n}
      {C₀ : ComplexStructure S.surface} {U : Set ℂ}, PointedCurve.IsHolomorphicFamily c C₀ U →
      ∀ t : ℝ, (t : ℂ) ∈ U →
      ∃ (I : Set ℝ) (ℓ : ℝ → PointIndex S n → LaurentSeries ℂ), IsOpen I ∧ t ∈ I ∧
        IsPreconnected I ∧
        HasFunctionFamilies ω I (fun s : ℝ => (c s).insertion.expansions) ∧
        IsMotionSeries ω I 1 (fun s : ℝ => (c s).insertion.expansions) ℓ) {m m' : ℕ}
    (c : PointedCurve S m) (c' : PointedCurve S m') (l : S.points → D.Label) :
    finrank ℂ (vacua D c l) = finrank ℂ (vacua D c' l) := by
  refine finrank_vacua_eq_of_point_eq D (fun {n} a b l hab => ?_) c c' l
  classical
  obtain ⟨b', hb'p, hb'c, hb'd⟩ := exists_pointedCurve_coord_eventuallyEq D hab
  obtain ⟨γ, U, hγ, hIcc, h0, h1⟩ :=
    PointedCurve.exists_holomorphicFamily_segment hb'p hb'c
  have h := finrank_vacua_eq_of_preconnected D (c := fun s : ℝ => γ s) (l := l)
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) (fun t ht => hline hγ t (hIcc t ht))
    (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  simp only [Complex.ofReal_zero, Complex.ofReal_one] at h
  exact (exists_vacua_equiv_isPropagation D h0 (l := l)).choose.finrank_eq.symm.trans
    (h.trans ((exists_vacua_equiv_isPropagation D h1 (l := l)).choose.finrank_eq.trans (hb'd l)))

end LevelVacua

end
