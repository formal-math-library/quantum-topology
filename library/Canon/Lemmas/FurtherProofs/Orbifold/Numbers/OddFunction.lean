/-
Functions which change their sign under an involution and have no degenerate zeros.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.SignedFunction
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Odd functions without degenerate zeros

Let `σ` be a smooth involution of a closed manifold, such that at each fixed point fewer directions
are fixed than reversed.  Then some smooth function changes its sign under `σ` and its derivative is
different from zero at each of its zeros.  It can be made even under another involution.

## Main results

* `FurtherProofs.Orbifold.exists_odd_regular`: an odd function without degenerate zeros.
* `FurtherProofs.Orbifold.exists_odd_even_regular`: one which is even under another involution.
-/

open scoped Manifold ContDiff
open Manifold Module Function MulAction

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H N]

namespace SignedFunction

/-- The sign of an element of the group with two elements. -/
def sign : ℤˣ →* ℝ := (Int.castRingHom ℝ : ℤ →* ℝ).comp (Units.coeHom ℤ)

/-- An involution, as an action of the group with two elements. -/
def involution {σ : N → N} (hσ : Involutive σ) : ℤˣ →* Equiv.Perm N where
  toFun u := if u = 1 then 1 else hσ.toPerm
  map_one' := if_pos rfl
  map_mul' u v := by
    have h : hσ.toPerm * hσ.toPerm = 1 := Equiv.ext hσ
    obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;>
      simp [h]

end SignedFunction

open SignedFunction

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N] [T2Space N] [CompactSpace N]

/-- **An odd function without degenerate zeros.**  At each fixed point of the involution `σ` fewer
directions are fixed than reversed.  Then some smooth function changes its sign under `σ` and has a
derivative different from zero at each of its zeros. -/
theorem exists_odd_regular {σ : N → N} (hσ : ContMDiff I I ∞ σ) (hσσ : ∀ y, σ (σ y) = y)
    (hfix : ∀ y, σ y = y → 2 * finrank ℝ
      (LinearMap.eqLocus (mfderiv I I σ y : E →L[ℝ] E).toLinearMap LinearMap.id) < finrank ℝ E) :
    ∃ f : N → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ y, f (σ y) = -f y) ∧
      ∀ y, f y = 0 → mfderiv I 𝓘(ℝ) f y ≠ 0 := by
  let _ : MulAction ℤˣ N := MulAction.compHom N (involution hσσ)
  have h₁ (y : N) : (-1 : ℤˣ) • y = σ y := rfl
  have hG (g : ℤˣ) : ContMDiff I I ∞ (g • · : N → N) := by
    obtain rfl | rfl := Int.units_eq_one_or g
    · exact contMDiff_id.congr (one_smul ℤˣ)
    · exact hσ
  obtain ⟨f, hf, hf', hf₀⟩ := exists_signed_regular hG sign fun y => by
    by_cases hy : σ y = y
    · exact .inr (finrank_eigenspace_one_lt (g := ⟨-1, mem_stabilizer_iff.2 ((h₁ y).trans hy)⟩)
        (fun h => (Int.units_eq_one_or h.1).imp Subtype.ext Subtype.ext) (by simp [sign])
        (hfix y hy))
    · refine .inl (MonoidHom.ext fun g => ?_)
      obtain h | h := Int.units_eq_one_or g.1
      · simp [h]
      · exact (hy ((h ▸ mem_stabilizer_iff.1 g.2 :))).elim
  exact ⟨f, hf, fun y => by rw [← h₁, hf']; simp [sign], hf₀⟩

/-- **A function without degenerate zeros which is odd under one involution and even under
another.**  The involutions commute and have no common fixed points. -/
theorem exists_odd_even_regular {σ τ : N → N} (hσ : ContMDiff I I ∞ σ) (hσσ : ∀ y, σ (σ y) = y)
    (hτ : ContMDiff I I ∞ τ) (hττ : ∀ y, τ (τ y) = y) (hστ : ∀ y, σ (τ y) = τ (σ y))
    (h0 : ∀ y, σ y = y → τ y ≠ y)
    (hfix : ∀ y, σ y = y → 2 * finrank ℝ
      (LinearMap.eqLocus (mfderiv I I σ y : E →L[ℝ] E).toLinearMap LinearMap.id) < finrank ℝ E)
    (hfix' : ∀ y, σ (τ y) = y → 2 * finrank ℝ (LinearMap.eqLocus
      (mfderiv I I (σ ∘ τ) y : E →L[ℝ] E).toLinearMap LinearMap.id) < finrank ℝ E) :
    ∃ f : N → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ (∀ y, f (σ y) = -f y) ∧ (∀ y, f (τ y) = f y) ∧
      ∀ y, f y = 0 → mfderiv I 𝓘(ℝ) f y ≠ 0 := by
  let φ : ℤˣ × ℤˣ →* Equiv.Perm N := (involution hσσ).noncommCoprod (involution hττ) fun u v => by
    obtain rfl | rfl := Int.units_eq_one_or u
    · exact .one_left _
    obtain rfl | rfl := Int.units_eq_one_or v
    · exact .one_right _
    exact Equiv.ext hστ
  let _ : MulAction (ℤˣ × ℤˣ) N := MulAction.compHom N φ
  have h₁ (y : N) : ((-1, 1) : ℤˣ × ℤˣ) • y = σ y := rfl
  have h₂ (y : N) : ((1, -1) : ℤˣ × ℤˣ) • y = τ y := rfl
  have h₃ (y : N) : ((-1, -1) : ℤˣ × ℤˣ) • y = σ (τ y) := rfl
  have h₄ {P : ℤˣ × ℤˣ → Prop} (a : P 1) (b : P (-1, 1)) (c : P (1, -1)) (d : P (-1, -1)) (g) :
      P g := by
    obtain ⟨u, v⟩ := g
    obtain rfl | rfl := Int.units_eq_one_or u <;> obtain rfl | rfl := Int.units_eq_one_or v <;>
      assumption
  have hG (g : ℤˣ × ℤˣ) : ContMDiff I I ∞ (g • · : N → N) := by
    refine h₄ (P := fun g => ContMDiff I I ∞ (g • · : N → N)) ?_ hσ hτ (hσ.comp hτ) g
    exact contMDiff_id.congr (one_smul _)
  obtain ⟨f, hf, hf', hf₀⟩ := exists_signed_regular hG (sign.comp (MonoidHom.fst _ _)) fun y => by
    have h₅ {a : ℤˣ × ℤˣ} (h : ∀ g : ℤˣ × ℤˣ, g • y = y → g = 1 ∨ g = a) (ha : a • y = y)
        (g : stabilizer (ℤˣ × ℤˣ) y) : g = 1 ∨ g = ⟨a, ha⟩ :=
      (h g g.2).imp Subtype.ext Subtype.ext
    by_cases hy : σ y = y
    · exact .inr (finrank_eigenspace_one_lt (h₅ (h₄ (fun _ => .inl rfl) (fun _ => .inr rfl)
        (fun h => (h0 y hy h).elim) fun h => (h0 y hy (by rwa [h₃, hστ, hy] at h)).elim) hy)
        (by simp [sign]) (hfix y hy))
    by_cases hy' : σ (τ y) = y
    · exact .inr (finrank_eigenspace_one_lt (h₅ (h₄ (fun _ => .inl rfl) (fun h => (hy h).elim)
        (fun h => (hy (by rwa [← h₂, h] at hy')).elim) fun _ => .inr rfl) hy')
        (by simp [sign]) (hfix' y hy'))
    · exact .inl (MonoidHom.ext fun g => h₄ (P := fun g => g • y = y → sign g.1 = 1)
        (fun _ => map_one _) (fun h => (hy h).elim) (fun _ => map_one _) (fun h => (hy' h).elim)
        g g.2)
  exact ⟨f, hf, fun y => by rw [← h₁, hf']; simp [sign], fun y => by rw [← h₂, hf']; simp, hf₀⟩

end FurtherProofs.Orbifold
