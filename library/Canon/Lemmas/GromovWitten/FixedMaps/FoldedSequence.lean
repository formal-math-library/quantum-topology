/-
The linear isomorphism of a folded exact sequence.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Folded exact sequences

A finite exact sequence gives two linear maps `d` and `d'` between the sum of its even terms and the
sum of its odd terms, each with the range of the other as its kernel.  If the spaces have positive
forms, then they are isomorphic by a linear map which is `d` on the complement of the kernel of `d`
and inverse to `d'` on this kernel.

## Main results

* `GromovWitten.FixedMaps.existsUnique_of_exact`, `GromovWitten.FixedMaps.exists_equiv_of_exact`
-/

open ComplexOrder Function

noncomputable section

namespace GromovWitten.FixedMaps

variable {E E' : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup E'] [Module ℂ E']

/-- A sesquilinear form with positive values is Hermitian. -/
theorem star_apply_eq_of_pos {s : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ} (hs : ∀ x ≠ 0, 0 < s x x) (x y : E) :
    starRingEnd ℂ (s y x) = s x y := by
  have h0 (x) : (s x x).im = 0 := by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    · exact ((Complex.pos_iff.1 (hs x hx)).2).symm
  have h1 := h0 (x + y)
  have h2 := h0 (x + Complex.I • y)
  simp [h0, LinearMap.map_smulₛₗ] at h1 h2
  refine Complex.ext ?_ ?_
  · simpa using (by linarith : (s y x).re = (s x y).re)
  · simpa using (by linarith : -(s y x).im = (s x y).im)

/-- Orthogonal projections for a positive sesquilinear form. -/
theorem exists_mem_orthogonal [FiniteDimensional ℂ E] {s : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
    (hs : ∀ x ≠ 0, 0 < s x x) (K : Submodule ℂ E) (x : E) : ∃ y ∈ K, ∀ z ∈ K, s z (x - y) = 0 := by
  let c : InnerProductSpace.Core ℂ E :=
    { inner := fun x y => s x y
      conj_inner_symm := star_apply_eq_of_pos hs
      re_inner_nonneg := fun x => by
        obtain rfl | hx := eq_or_ne x 0
        · simp
        · exact (Complex.pos_iff.1 (hs x hx)).1.le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp [LinearMap.map_smulₛₗ]
      definite := fun x hx => by_contra fun h => (hs x h).ne' hx }
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  obtain ⟨y, hy, z, hz, rfl⟩ := K.exists_add_mem_mem_orthogonal x
  exact ⟨y, hy, fun w hw => by rw [add_sub_cancel_left]; exact (K.mem_orthogonal z).1 hz w hw⟩

variable [FiniteDimensional ℂ E] [FiniteDimensional ℂ E'] {s : E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ}
  (hs : ∀ x ≠ 0, 0 < s x x) {s' : E' →ₗ⋆[ℂ] E' →ₗ[ℂ] ℂ} (hs' : ∀ y ≠ 0, 0 < s' y y)
  {d : E →ₗ[ℂ] E'} {d' : E' →ₗ[ℂ] E} (h : Exact d d') (h' : Exact d' d)
include hs hs' h

/-- Two linear maps, each with the range of the other as its kernel: every `x` has one `y` such that
`y - d x` and `x - d' y` are orthogonal to the ranges. -/
theorem existsUnique_of_exact (x : E) :
    ∃! y, (∀ a, s' (d a) (y - d x) = 0) ∧ ∀ b, s (d' b) (x - d' y) = 0 := by
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := exists_mem_orthogonal hs (LinearMap.range d') x
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_mem_orthogonal hs' (LinearMap.range d) b
  have h1 (a' : E) : s' (d a') (d x + (b - d a) - d x) = 0 := by
    rw [add_sub_cancel_left]
    exact ha _ ⟨a', rfl⟩
  have h2 (b' : E') : s (d' b') (x - d' (d x + (b - d a))) = 0 := by
    have h3 : d' (d x + (b - d a)) = d' b := by
      simp only [map_add, map_sub, h.apply_apply_eq_zero, zero_add, sub_zero]
    rw [h3]
    exact hb _ ⟨b', rfl⟩
  refine ⟨_, ⟨h1, h2⟩, fun y ⟨h3, h4⟩ => ?_⟩
  rw [← sub_eq_zero]
  set v := y - (d x + (b - d a))
  have h5 : d' v = 0 := by_contra fun h6 => (hs _ h6).ne' (by
    have h7 := (congrArg₂ (· - ·) (h2 v) (h4 v)).trans (sub_zero 0)
    rwa [← map_sub, sub_sub_sub_cancel_left, ← map_sub] at h7)
  obtain ⟨a', ha'⟩ := (h v).1 h5
  refine by_contra fun h6 => (hs' v h6).ne' ?_
  have h7 := (congrArg₂ (· - ·) (h3 a') (h1 a')).trans (sub_zero 0)
  rwa [← map_sub, sub_sub_sub_cancel_right, ha'] at h7

include h'

/-- **The linear isomorphism of a folded exact sequence**: two linear maps `d` and `d'`, each with
the range of the other as its kernel, give an isomorphism, which is `d` on the complement of its
kernel and inverse to `d'` on the kernel. -/
theorem exists_equiv_of_exact : ∃ δ : E ≃ₗ[ℂ] E', ∀ x y, δ x = y ↔
    (∀ a, s' (d a) (y - d x) = 0) ∧ ∀ b, s (d' b) (x - d' y) = 0 := by
  have h1 := existsUnique_of_exact hs hs' h
  have h2 := existsUnique_of_exact hs' hs h'
  choose f hf hf' using h1
  let δ : E →ₗ[ℂ] E' :=
    { toFun := f
      map_add' := fun x y => (hf' _ _ ⟨fun a => by
        have := (congrArg₂ (· + ·) ((hf x).1 a) ((hf y).1 a)).trans (add_zero 0)
        rwa [← map_add, sub_add_sub_comm, ← map_add] at this, fun b => by
        have := (congrArg₂ (· + ·) ((hf x).2 b) ((hf y).2 b)).trans (add_zero 0)
        rwa [← map_add, sub_add_sub_comm, ← map_add] at this⟩).symm
      map_smul' := fun c x => (hf' _ _ ⟨fun a => by
        rw [RingHom.id_apply, map_smul, ← smul_sub, map_smul, (hf x).1, smul_zero], fun b => by
        rw [RingHom.id_apply, map_smul, ← smul_sub, map_smul, (hf x).2, smul_zero]⟩).symm }
  refine ⟨.ofBijective δ ⟨fun x y hxy => (h2 (f x)).unique (hf x).symm ?_, fun y => ?_⟩,
    fun x y => ⟨?_, fun hy => (hf' x y hy).symm⟩⟩
  · have := (hf y).symm
    rwa [← show f x = f y from hxy] at this
  · obtain ⟨x, hx, -⟩ := h2 y
    exact ⟨x, (hf' x y hx.symm).symm⟩
  · rintro rfl
    exact hf x

end GromovWitten.FixedMaps
