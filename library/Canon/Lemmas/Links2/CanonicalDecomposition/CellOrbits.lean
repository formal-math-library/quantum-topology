/-
The canonical cells of a cusped structure: existence, and the action of the group.
-/
import Canon.Lemmas.Hyperbolic.CuspModel
import Canon.Lemmas.Hyperbolic.PicardCanonicalCell
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.SpineCalculus.EpsteinPenner.Conjugation

/-!
# The orbits of canonical cells

A structure with cusps has a canonical cell, and the Möbius transformations of its group move the
cells to cells.  The congruence subgroup of level `2 + i` of the Picard group contains translations
of the plane by arbitrarily large numbers.  Such a translation moves a cell to one that has at most
the vertex `∞` in common with it.

## Main results

* `Published2.CanonicalDecomposition.exists_isCanonicalCell`
* `Published2.CanonicalDecomposition.isCanonicalCell_image`
* `Published2.CanonicalDecomposition.exists_isCanonicalCell_inter_subset`
-/

namespace Published2.CanonicalDecomposition

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.Picard Hyperbolic.SiteCells
open SpineCalculus.EpsteinPenner
open Matrix MatrixGroups Set
open scoped OnePoint

section

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {g : Fin k → SL(2, ℂ)} (hS : S.Γ ≤ orientationPreserving)
include hS

/-- **A structure with cusps has a canonical cell.** -/
theorem exists_isCanonicalCell (hg : S.IsEqualVolumeSystem g) (hk : 0 < k) :
    ∃ P, S.IsCanonicalCell g P := by
  obtain ⟨m, l, a, b, h⟩ := exists_isCuspCoordinates hg
  obtain ⟨x, hx, -⟩ := exists_isVertex_combination (S := cuspSites (hΓ := hS) hk h)
    (y := (1, 1, 0)) ⟨one_pos, by simp [quad]⟩
  exact ⟨_, (isCanonicalCell_iff_exists_isVertex (hΓ := hS) h hk hg _).2 ⟨x, hx, rfl⟩⟩

/-- **The group moves canonical cells to canonical cells.** -/
theorem isCanonicalCell_image {A : SL(2, ℂ)} (hA : moebius A ∈ S.Γ) {P : Set (OnePoint ℂ)}
    (hP : S.IsCanonicalCell g P) : S.IsCanonicalCell g (moebiusAtInfinity A '' P) := by
  refine (isCanonicalCell_image_iff_of_conj (S := S) (Subgroup.ext fun γ => ?_) hS hP.1 hP.1 P).2 hP
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, Subgroup.mul_mem_cancel_right _ hA,
    Subgroup.mul_mem_cancel_left _ (inv_mem hA)]

end

/-- **There are two canonical cells with at most the vertex `∞` in common.** -/
theorem exists_isCanonicalCell_inter_subset :
    ∃ (g : Fin 6 → SL(2, ℂ)) (P P' : Set (OnePoint ℂ)), picardModel.IsCanonicalCell g P ∧
      picardModel.IsCanonicalCell g P' ∧ P ≠ P' ∧ P ∩ P' ⊆ {∞} := by
  have hS : picardModel.Γ ≤ orientationPreserving := by
    rintro _ ⟨γ, -, rfl⟩
    exact ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := exists_isEqualVolumeSystem (S := picardModel)
    ⟨isomMeridian, isomLongitude, exists_cusp_data⟩
  obtain ⟨P, hP⟩ := exists_isCanonicalCell hS hg (by norm_num)
  obtain ⟨hfin, hcard⟩ := finite_canonicalCell hS hP
  -- a bound for the vertices, and a translation by more than twice that
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ z : ℂ, (z : OnePoint ℂ) ∈ P → ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ :=
      ((hfin.preimage OnePoint.coe_injective.injOn).image (‖·‖ : ℂ → ℝ)).bddAbove
    exact ⟨r, fun z hz => hr ⟨z, hz, rfl⟩⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * r)
  set A : SL(2, GaussianInt) := ⟨!![1, n * ⟨2, 1⟩; 0, 1], by simp⟩
  set B : SL(2, ℂ) := SpecialLinearGroup.map GaussianInt.toComplex A
  have hB : moebius B ∈ picardModel.Γ := (mem_isomGamma_iff _).2
    ⟨A, ⟨by simp [A], Dvd.intro_left _ rfl, by simp [A], by simp [A]⟩, rfl⟩
  have hBA : ∀ i j, B i j = GaussianInt.toComplex (A i j) := fun _ _ => rfl
  have hinf : moebiusAtInfinity B ∞ = ∞ := moebiusAtInfinity_infty_of_eq (by simp [hBA, A])
  have hcoe : ∀ z : ℂ, moebiusAtInfinity B z =
      ((z + n * (2 + Complex.I) : ℂ) : OnePoint ℂ) := fun z => by
    rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite]
    change (if B 1 0 * z + B 1 1 = 0 then ∞ else
      (((B 0 0 * z + B 0 1) / (B 1 0 * z + B 1 1) : ℂ) : OnePoint ℂ)) = _
    simp only [hBA]
    simp [A, GaussianInt.toComplex_def, mul_add]
  have hsub : P ∩ moebiusAtInfinity B '' P ⊆ {∞} := by
    rintro p ⟨hp, q, hq, rfl⟩
    induction q using OnePoint.rec with
    | infty => exact hinf
    | coe z =>
      rw [hcoe] at hp
      have h₁ := hr _ hq
      have h₂ := hr _ hp
      have h₃ := norm_sub_le (z + n * (2 + Complex.I)) z
      rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at h₃
      have h₄ := Complex.abs_re_le_norm (2 + Complex.I)
      simp at h₄
      nlinarith
  refine ⟨g, P, _, hP, isCanonicalCell_image hS hB hP, fun e => ?_, hsub⟩
  rw [← e, inter_self] at hsub
  have := ncard_le_ncard hsub
  rw [ncard_singleton] at this
  omega

end Published2.CanonicalDecomposition
