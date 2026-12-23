/-
Fuchsian surface groups are quasi-Fuchsian.
-/
import Canon.Hyperbolic.QuasiFuchsian
import Canon.Lemmas.Hyperbolic.FuchsianSurfaceExample
import Canon.Lemmas.Hyperbolic.QuasiFuchsianExamples

/-!
# Fuchsian surface groups as quasi-Fuchsian groups

The Fuchsian group of the closed surface of each genus at least two is quasi-Fuchsian, with limit
set the extended real line.

This file contains examples and lemmas only.
-/

noncomputable section

open Filter Topology Matrix
open scoped MatrixGroups OnePoint

namespace Hyperbolic.QuasiFuchsianExamples

/-- For every genus at least two some group of isometries is a closed surface group and
quasi-Fuchsian with limit set the extended real line. -/
theorem exists_surfaceGroup_isQuasiFuchsian {g : ℕ} (hg : 2 ≤ g) :
    ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Nonempty (H ≃* SurfaceGroup g) ∧ IsSurfaceGroup H ∧ IsQuasiFuchsian H ∧
        limitSet H = realCircle := by
  obtain ⟨H, he, hle, hreal, -, hpd, -, hlim⟩ := FuchsianSurface.exists_surfaceGroup hg
  have hb : Pleated.verticalPlane UpperHalfPlane.I = UpperHalfSpace.mk 0 1 one_pos :=
    UpperHalfSpace.ext (by simp [Pleated.verticalPlane]) (by simp [Pleated.verticalPlane])
  have hL : limitSet H = realCircle := by
    ext w
    refine Iff.trans ?_ (hlim w)
    rw [← frequently_mem_iff_neBot, hb]
    refine frequently_congr (Eventually.of_forall fun x => ?_)
    simp only [Set.mem_range, Subtype.exists, exists_prop]
  refine ⟨H, he, ⟨g, hg, he⟩, ⟨hle, hpd, hL ▸ isSimpleClosedCurve_realCircle,
    fun a ha p hp => ?_⟩, hL⟩
  rw [hL] at hp ⊢
  obtain ⟨A, hA, e⟩ := hreal _ ha
  refine component_eq_of_real (fun i j => ?_) hp
  rcases eq_or_eq_neg e with rfl | rfl
  · exact hA i j
  · simpa using hA i j

end Hyperbolic.QuasiFuchsianExamples

end
