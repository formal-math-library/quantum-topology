/-
Every class of flat connections in SU(n) has a conical chart.
-/
import Canon.Lemmas.FurtherProofs.LaszloCone.Chart
import Canon.Lemmas.FurtherProofs.LaszloCone.ConeConnected
import Canon.Lemmas.FurtherProofs.LaszloCone.Nondegenerate
import Canon.Lemmas.FurtherProofs.LaszloCone.Phases
import Canon.Lemmas.FurtherProofs.LaszloCone.Slice

/-!
# Conical charts of the moduli space

## Main result

* `LaszloCone.hasConeCharts`: near every class, reducible or not, the moduli space of flat
  connections is a cone whose irreducible part is smooth and connected.
-/

open Matrix FlatConnection FurtherTheory.Faithful

noncomputable section

namespace LaszloCone

variable {g n : ℕ} {d : ZMod n}

/-- A scalar value at a word acts trivially on the matrices. -/
theorem wordAd_of_eq_smul_one {a : Tuple g n} {w : FreeGroup (Fin g × Fin 2)} {z : ℂ}
    (hz : (FreeGroup.lift a w).1 = z • 1) (X : Matrix (Fin n) (Fin n) ℂ) : wordAd a w X = X := by
  have h := su_mul_star (FreeGroup.lift a w)
  rw [wordAd_apply]
  rw [hz, smul_mul_assoc, one_mul] at h ⊢
  rw [smul_mul_assoc, ← mul_smul_comm, h, mul_one]

/-- **Every class of flat connections has a conical chart.** -/
theorem hasConeCharts (hg : 2 ≤ g) (hn : 0 < n) : HasConeCharts g n d := fun m => by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ρ, rfl⟩ := Quotient.mk''_surjective m
  let a : Tuple g n := fun x => ρ.1 (some x)
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (FreeGroup.lift a (FreeGroup.mk (surfaceWord g))).1 = z • 1 :=
    ⟨_, congrArg Subtype.val (lift_variety ρ)⟩
  have hr := wordAd_of_eq_smul_one hz
  obtain ⟨σ, m, h⟩ := exists_isSlice hz
  have hK := isConnected_cone hg hr
  exact hasConeChart_of_isSlice hn ρ h (fun _ => eq_zero_of_cupForm hr) hK.isPreconnected
    hK.nonempty

end LaszloCone

end
