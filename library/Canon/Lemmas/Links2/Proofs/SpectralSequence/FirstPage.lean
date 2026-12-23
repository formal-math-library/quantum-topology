import Canon.Homology.SpectralSequence
import Canon.Lemmas.FloerLinks.Detection.Degeneration.Decalage

/-!
# The first page of a filtered module with a differential

The proof that Khovanov homology detects the unknot divides the cycles up to the next step of a
filtration by the elements that vanish on the first page.

* `Published2.Links.SpectralSequence.pageKernel_eq_boundaries`,
  `Published2.Links.SpectralSequence.mem_pageKernel_iff`: these are the elements with class zero in
  the official first page.
-/

open FloerLinks.Detection

namespace Published2.Links.SpectralSequence

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C] {H : ℤ → Submodule R C}
  {d : C →ₗ[R] C}

/-- The submodule of the proof is the one by which the cycles are divided to form the first page,
for every filtration that the differential respects. -/
theorem pageKernel_eq_boundaries (h : ∀ n, H n ≤ (H n).comap d) (n : ℤ) :
    pageKernel H d n = FilteredComplex.boundaries d d H H H 1 n := by
  have h' (m : ℤ) : FilteredComplex.cycles d H H 0 m = H m := by
    rw [FilteredComplex.cycles, add_zero, inf_eq_left]
    exact h m
  rw [FilteredComplex.boundaries, sub_self, h', sub_add_cancel, h', pageKernel]

/-- **The elements that vanish on the first page** are the ones whose class in the official first
page is zero, for every filtration that the differential respects. -/
theorem mem_pageKernel_iff (h : ∀ n, H n ≤ (H n).comap d) (n : ℤ)
    (x : FilteredComplex.cycles d H H 1 n) :
    x.1 ∈ pageKernel H d n ↔
      (Submodule.Quotient.mk x : FilteredComplex.page d d H H H 1 n) = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, pageKernel_eq_boundaries h]
  rfl

end Published2.Links.SpectralSequence
