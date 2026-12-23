import Canon.Other.Proofs.Lemmas.Topology.SurfaceBand
import Canon.Published2.Bicollars.Closed

/-!
# Bands of a surface

The proofs use product neighbourhoods `S × [-2, 2]` of a surface, `Canon.SurfaceBand`. They are the
official closed bicollars `S × [-1, 1]` with the heights doubled.

## Main definition

* `Published2.Links.SurfaceBand.equiv`: bands are closed bicollars.
-/

open Set Topology
open Canon (SurfaceBand)
open Published2.Bicollars

noncomputable section

namespace Published2.Links.SurfaceBand

/-- Doubling the heights of a bicollar. -/
def double : Icc (-1 : ℝ) 1 ≃ₜ Icc (-2 : ℝ) 2 where
  toFun t := ⟨2 * t, by constructor <;> linarith [t.2.1, t.2.2]⟩
  invFun t := ⟨t / 2, by constructor <;> linarith [t.2.1, t.2.2]⟩
  left_inv t := by ext; simp
  right_inv t := by ext; simp; ring

/-- The part between the outer levels does not depend on the choice of the heights. -/
theorem image_double {M : Type*} {S : Set M} (f : S × Icc (-2 : ℝ) 2 → M) :
    (fun p : S × Icc (-1 : ℝ) 1 => f (p.1, double p.2)) '' {p | |(p.2 : ℝ)| < 1} =
      f '' {q | |(q.2 : ℝ)| < 2} := by
  have h : {p : S × Icc (-1 : ℝ) 1 | |(p.2 : ℝ)| < 1} =
      Prod.map id double ⁻¹' {q | |(q.2 : ℝ)| < 2} := by
    ext p
    simp [double, abs_mul]
  rw [h]
  exact (image_image f _ _).symm.trans
    (congrArg _ (image_preimage_eq _ (Function.surjective_id.prodMap double.surjective)))

variable {M : Type*} [TopologicalSpace M] {A S : Set M}

/-- **The bands of a surface are its closed bicollars**, with the heights doubled. -/
@[simps apply_coe]
def equiv : SurfaceBand A S ≃ {c : S × Icc (-1 : ℝ) 1 → M // IsClosedBicollar A S c} where
  toFun b := ⟨fun p => b.band (p.1, double p.2),
    { isClosedEmbedding := b.isClosedEmbedding.comp
        ((Homeomorph.refl S).prodCongr double).isClosedEmbedding
      isOpen_image := image_double b.band ▸ b.isOpen_inside
      apply_zero := fun x t ht => by
        simpa [double, ht] using b.band_zero x
      mem_iff := fun x t => b.band_mem_iff _ }⟩
  invFun c :=
    { band := fun q => c.1 (q.1, double.symm q.2)
      isClosedEmbedding := c.2.isClosedEmbedding.comp
        ((Homeomorph.refl S).prodCongr double.symm).isClosedEmbedding
      isOpen_inside := by
        rw [← image_double]
        simpa using c.2.isOpen_image
      band_zero := fun x => c.2.apply_zero _ _ (by simp [double])
      band_mem_iff := fun q => c.2.mem_iff _ _ }
  left_inv b := by
    cases b
    simp
  right_inv c := by
    ext
    simp

end Published2.Links.SurfaceBand
