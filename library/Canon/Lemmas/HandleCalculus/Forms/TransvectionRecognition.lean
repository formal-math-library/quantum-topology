/-
Isometries which are transvections.
-/
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Recognising an Eichler transvection

Let `f` be a vector of a lattice with a symmetric form and `B e f = 1`.  An isometry which moves
each vector orthogonal to `f` by a multiple of `f`, and `e` by a vector `d` orthogonal to `f`, is
the transvection `y ↦ y + (y, f) d - (y, d) f - k (y, f) f`, where `d` has square `2 k`.

## Main results

* `HandleCalculus.eq_transvection_of_isometry`.
-/

namespace HandleCalculus

variable {V : Type*} [AddCommGroup V]

/-- An isometry which moves the orthogonal of `f` along `f` is the transvection of `f` and the
displacement of a vector which pairs to one with `f`. -/
theorem eq_transvection_of_isometry (B : V →+ V →+ ℤ) (hB : ∀ y z, B y z = B z y) {f e : V}
    (φ : V →+ V) (hφ : ∀ y z, B (φ y) (φ z) = B y z) (he : B e f = 1) (hd : B (φ e - e) f = 0)
    (hK : ∀ y, B y f = 0 → ∃ n : ℤ, φ y = y + n • f) :
    ∃ k : ℤ, B (φ e - e) (φ e - e) = 2 * k ∧
      ∀ y, φ y = y + B y f • (φ e - e) - B y (φ e - e) • f - (k * B y f) • f := by
  set d := φ e - e with hdef
  have hφe : φ e = e + d := by rw [hdef, add_sub_cancel]
  refine ⟨-B e d, ?_, fun y => ?_⟩
  · have h := hφ e e
    simp only [hφe, map_add, AddMonoidHom.add_apply, hB d e] at h
    linarith
  · have hy' : B (y - B y f • e) f = 0 := by simp [he]
    obtain ⟨n, hn⟩ := hK _ hy'
    have hn' : n = -B (y - B y f • e) d := by
      have h := hφ (y - B y f • e) e
      rw [hn, hφe] at h
      simp [hB f e, he, hB f d, hd] at h ⊢
      linarith
    have key : φ y = y - B y f • e + n • f + B y f • (e + d) := by
      rw [← hn, ← hφe, map_sub, map_zsmul, sub_add_cancel]
    rw [key, hn']
    simp only [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    module

end HandleCalculus
