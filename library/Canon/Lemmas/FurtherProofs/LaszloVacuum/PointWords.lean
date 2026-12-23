/-
Words over all points of the moduli space from a comparison.
-/
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Continuation

/-!
# Words over all points

A comparison of the values of vacua with sections gives words over all points, if all
representations are glued by words.  If the vacua of one level have no common zero and separate the
classes of representations, so do their values at these words.

## Main definition

* `LaszloVacuum.SeparatesClasses`: levels at which the vacua separate the classes.

## Main results

* `LaszloVacuum.exists_valueSystem`: the words.
* `LaszloVacuum.SeparatesClasses.isAmple`: separation of points.
-/

noncomputable section

open FlatConnection LaszloRoute Module QuantumRep.SUn
open scoped MatrixGroups

namespace LaszloVacuum

variable {g N : ℕ} {Q : QuantumModuli g N 0} {hN : 2 ≤ N} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h}

/-- **A comparison gives words over all points**, if all representations are glued by words. -/
theorem exists_valueSystem {κ : Q.Total → List (RootFactor N) → ℂ} (hκ : IsComparison Q hN h hh κ)
    (hglue : ∀ ρ : Rep g N, ∃ w, Glues h ρ w) :
    ∃ W : ValueSystem Q hN h hh, ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total),
      Glues h ρ w → Q.proj p = ρ.toModuli → W.IsOver w p (κ p w)⁻¹ := by
  choose ρ hρ using fun p => Quotient.exists_rep (Q.proj p)
  choose w hw using hglue
  have hF : ∀ K : ℕ+, ∀ φ ∈ vacuaFibre hN K (mirrorMarking h), ∃ F ∈ Q.globalSections K h hh,
      (F = fun p => κ p (w (ρ p)) ^ (K : ℕ) * φ (loopOrbitVector hN K (w (ρ p)))) ∧
      ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total), Glues h ρ w →
        Q.proj p = ρ.toModuli → F p = κ p w ^ (K : ℕ) * φ (loopOrbitVector hN K w) :=
    fun K φ hφ => by
      obtain ⟨F, hF, hFφ⟩ := hκ.exists_section K φ hφ
      exact ⟨F, hF, funext fun p => hFφ (ρ p) _ p (hw _) (hρ p).symm, hFφ⟩
  refine ⟨⟨fun p => w (ρ p), fun p => κ p (w (ρ p)), fun K φ hφ => ?_⟩, fun ρ' w' p hw' hp =>
    ⟨inv_ne_zero (hκ.ne_zero ρ' w' p hw' hp), fun K φ hφ => ?_⟩⟩
  · obtain ⟨F, hF, rfl, -⟩ := hF K φ hφ
    exact hF
  · obtain ⟨F, -, rfl, hFφ⟩ := hF K φ hφ
    rw [inv_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (hκ.ne_zero ρ' w' p hw' hp))]
    exact (hFφ ρ' w' p hw' hp).symm

/-- At the words that glue the bundles of representations the vacua of level `m` have no common
zero, and they separate the classes of the representations. -/
structure SeparatesClasses (hN : 2 ≤ N) (h : SurfaceGroupExtension g →* SL(2, ℝ)) (m : ℕ) :
    Prop where
  exists_ne_zero : ∀ (ρ : Rep g N) (w : List (RootFactor N)), Glues h ρ w →
    ∃ φ ∈ vacuaFibre hN m (mirrorMarking h), φ (loopOrbitVector hN m w) ≠ 0
  separates : ∀ (ρ ρ' : Rep g N) (w w' : List (RootFactor N)), Glues h ρ w → Glues h ρ' w' →
    ρ.toModuli ≠ ρ'.toModuli → ∃ φ ∈ vacuaFibre hN m (mirrorMarking h),
      φ (loopOrbitVector hN m w) = 0 ∧ φ (loopOrbitVector hN m w') ≠ 0

section

variable {κ : Q.Total → List (RootFactor N) → ℂ} {W : ValueSystem Q hN h hh}
  (hW : ∀ (ρ : Rep g N) (w : List (RootFactor N)) (p : Q.Total),
    Glues h ρ w → Q.proj p = ρ.toModuli → W.IsOver w p (κ p w)⁻¹)
  (hglue : ∀ ρ : Rep g N, ∃ w, Glues h ρ w)

include hW hglue

/-- The values of the vacua of a level that separates the classes. -/
theorem SeparatesClasses.isAmple {M : ℕ+} (hM : SeparatesClasses hN h M) : W.IsAmple M where
  exists_ne_zero p := by
    obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p)
    obtain ⟨w, hw⟩ := hglue ρ
    obtain ⟨φ, hφ, h0⟩ := hM.exists_ne_zero ρ w hw
    exact ⟨φ, hφ, right_ne_zero_of_mul ((hW ρ w p hw hρ.symm).apply_eq M φ hφ ▸ h0)⟩
  separates p q hpq := by
    obtain ⟨ρ, hρ⟩ := Quotient.exists_rep (Q.proj p)
    obtain ⟨ρ', hρ'⟩ := Quotient.exists_rep (Q.proj q)
    obtain ⟨w, hw⟩ := hglue ρ
    obtain ⟨w', hw'⟩ := hglue ρ'
    obtain ⟨φ, hφ, h0, h1⟩ := hM.separates ρ ρ' w w' hw hw' fun e => hpq (by
      rw [← hρ, ← hρ']
      exact e)
    have h2 := hW ρ w p hw hρ.symm
    exact ⟨φ, hφ, (mul_eq_zero.1 ((h2.apply_eq M φ hφ).symm.trans h0)).resolve_left
      (pow_ne_zero _ h2.ne_zero),
        right_ne_zero_of_mul ((hW ρ' w' q hw' hρ'.symm).apply_eq M φ hφ ▸ h1)⟩

end

end LaszloVacuum

end
