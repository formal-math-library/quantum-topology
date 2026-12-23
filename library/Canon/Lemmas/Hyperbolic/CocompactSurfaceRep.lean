/-
Faithful, discrete and cocompact representations of closed surface groups in PSL(2, ℝ).
-/
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Surface
import Canon.Lemmas.Hyperbolic.UniqueRoots
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Cocompact representations of surface groups

The group of a closed surface of genus `g ≥ 2` has a faithful representation in `PSL(2, ℝ)` with
discrete image and compact quotient, that of the symmetric polygon: it is cocompact because the
surface group has no torsion and a non-zero second homology class.

## Main result

* `Hyperbolic.FuchsianSurface.exists_cocompact_rep`: a discrete faithful cocompact representation.
-/

open Matrix Set
open scoped MatrixGroups

namespace Hyperbolic.FuchsianSurface

/-- **A cocompact Fuchsian representation of the group of every closed surface of genus at least
two.** -/
theorem exists_cocompact_rep {g : ℕ} (hg : 2 ≤ g) :
    ∃ ρ : PresentedGroup {Surface.surfaceRelator g} →* PSL(2, ℝ),
      Function.Injective ρ ∧ DiscreteTopology ρ.range ∧
      ∃ C : Set SL(2, ℝ), IsCompact C ∧ ∀ e : SL(2, ℝ),
        ∃ (γ : PresentedGroup {Surface.surfaceRelator g}) (M c : SL(2, ℝ)),
          c ∈ C ∧ (M : PSL(2, ℝ)) = ρ γ ∧ e = M * c := by
  obtain ⟨r, rfl⟩ : ∃ r, g = r + 2 := ⟨g - 2, by omega⟩
  obtain ⟨e⟩ := GarsideBaxter.HigherTeichmuller.nonempty_presentedGroup_symmetricWord_mulEquiv
    (r + 2)
  rw [show 2 * (r + 2) = 2 * r + 3 + 1 by ring] at e
  obtain ⟨ρ, ⟨hinj, hdisc⟩, -⟩ := GarsideBaxter.HigherTeichmuller.exists_surfaceModel r e.symm
  have := isMulTorsionFree_of_injective ρ hinj fun x n hn hx =>
    Surface.eq_one_of_pow_eq_one_surfaceRelator hg hn hx
  obtain ⟨z, A, B, -, hz, -⟩ := Surface.exists_cycle_homPairing_eq_one (g := r + 2) (by omega)
  exact ⟨ρ, hinj, hdisc, GarsideBaxter.Fuchsian.exists_isCompact_cover_of_cycle ρ hinj hdisc
    z A B (hz ▸ one_ne_zero)⟩

end Hyperbolic.FuchsianSurface
