/-
The loci of double eigenvalues as a tame family.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Family
import Canon.Lemmas.FurtherProofs.SeidelSmith.BoundedCriticalPoints
import Canon.Lemmas.FurtherProofs.SeidelSmith.ExtendByZero

/-!
# The double loci form a tame family

The matrices of the slice with a two-dimensional eigenspace for the double eigenvalue `d` have
parallel transport along all paths of `d` and of the other, distinct eigenvalues.

## Main result

* `SeidelSmith.Transport.exists_isTameFamily_doubleLocus`
-/

open Function Set FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff InnerProductSpace

namespace SeidelSmith.Transport

variable {n : ℕ}

/-- The double loci of matrices with at least four eigenvalues. -/
theorem isTameFamily_locusEquation (hn : 1 ≤ n) :
    IsTameFamily (locusEquation n) {p | Injective p.2} where
  isOpen := by
    have h : {p : ℂ × (Fin (2 * n) → ℂ) | Injective p.2} =
        ⋂ i, ⋂ j, ⋂ _ : i ≠ j, {p | p.2 i ≠ p.2 j} := by
      ext p
      simp [Injective, not_imp_not]
    rw [h]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) (by fun_prop)
  contDiff := (contDiff_locusEquation n).restrict_scalars ℝ |>.of_le le_top
  differentiable p := ((contDiff_locusEquation n).comp (contDiff_prodMk_right p)).differentiable
    (by simp)
  surjective p hp y hy := surjective_fderiv_locusEquation hn hp hy
  exists_lift K _ hK := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_lift_locusEquation hn R
    refine ⟨C, fun p hp y hy w => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hC p (hR p hp) y hy w
    rw [((contDiff_locusEquation n).differentiable (by simp) (p, y)).fderiv_restrictScalars ℝ]
    exact ⟨v, hv, hv'⟩
  exists_bound K _ hK := by
    have h := exists_norm_le_locusEquation hn hK
    exact h

/-- A single point is a tame family. -/
theorem isTameFamily_snd (B E : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    IsTameFamily (fun p : B × E => p.2) univ where
  isOpen := isOpen_univ
  contDiff := contDiff_snd
  differentiable _ := differentiable_id
  surjective b _ y _ := by
    rw [show slope (fun p : B × E => p.2) (b, y) = .id ℂ E from fderiv_id]
    exact surjective_id
  exists_lift _ _ _ := ⟨0, fun b _ y _ w => ⟨0, by rw [fderiv_snd]; rfl, by simp⟩⟩
  exists_bound _ _ _ := ⟨0, fun b _ y hy _ => by
    rw [show y = 0 from hy, norm_zero]⟩

/-- **The double loci form a tame family.** -/
theorem exists_isTameFamily_doubleLocus (n : ℕ) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℂ W) (_ : FiniteDimensional ℂ W)
      (G : (ℂ × (Fin (2 * n) → ℂ)) × Slice (n + 1) → W),
      IsTameFamily G {p | Injective p.2} ∧
        ∀ p : ℂ × (Fin (2 * n) → ℂ), 2 * p.1 + ∑ k, p.2 k = 0 →
          level G p = doubleLocus n p.1 p.2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Slice 1, inferInstance, inferInstance, inferInstance, fun p => p.2, ?_, fun p hp => ?_⟩
    · have h := isTameFamily_snd (ℂ × (Fin (2 * 0) → ℂ)) (Slice 1)
      rwa [← eq_univ_of_forall (s := {p : ℂ × (Fin (2 * 0) → ℂ) | Injective p.2}) fun p i =>
        i.elim0] at h
    · have h1 : p.1 = 0 := by simpa using hp
      have h2 : fibre 0 p.2 = univ := eq_univ_of_forall fun y => by simp [fibre, Matrix.charpoly]
      have h3 : ∀ y : Slice 0, extendByZero 0 y = 0 := fun y =>
        Subtype.ext (PiLp.ext fun p => by simp [extendByZero])
      rw [h1, ← image_extendByZero_fibre (n := 0) (μ := p.2) (by simp), h2]
      ext y
      exact ⟨fun h => ⟨0, trivial, (h3 0).trans h.symm⟩, fun ⟨z, _, hz⟩ => hz ▸ h3 z⟩
  · refine ⟨_, inferInstance, inferInstance, inferInstance, locusEquation n,
      isTameFamily_locusEquation hn, fun p hp => Set.ext fun y => ?_⟩
    have h := mem_doubleLocus_iff_locusEquation p y
    rw [locusMean, hp, zero_div] at h
    simp only [sub_zero] at h
    exact h.symm

end SeidelSmith.Transport
