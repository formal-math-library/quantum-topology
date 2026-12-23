import Canon.Lemmas.FurtherNotions.DerivedSchemes.FiniteSubcover
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedPlane

/-!
# Infinite-dimensional space without its origin

Infinitely many coordinates are needed to cover the complement of the origin in the affine space of
infinite dimension.  So this complement is an open subscheme that is not quasi-compact.

## Main results

* `FurtherNotions.not_hasFiniteAffineOpenCover_iSup_basicOpen`: the criterion.
* `FurtherNotions.not_hasFiniteAffineOpenCover_puncturedSpace`: the punctured space.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry

noncomputable section

namespace FurtherNotions

/-- Isomorphic algebras have the same elements of the ground ring as units. -/
theorem isUnit_algebraMap_iff_of_iso {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} (i : A ≅ B)
    (f : k) : IsUnit (algebraMap k A f) ↔ IsUnit (algebraMap k B f) := by
  rw [← (CommAlgCat.algEquivOfIso i).commutes]
  exact (isUnit_map_iff (CommAlgCat.algEquivOfIso i) _).symm

/-- An infinite union of basic opens is not quasi-compact if each of them has a point that lies in
no other. -/
theorem not_hasFiniteAffineOpenCover_iSup_basicOpen {k : Type u} [CommRing k] {ι : Type*}
    [Infinite ι] {r : ι → k} {R : ι → CommAlgCat.{u} k} (hR : ∀ i, IsField (R i))
    (h : ∀ i j, IsUnit (algebraMap k (R j) (r i)) ↔ i = j) :
    ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero k)
      (openLocus (⨆ i, PrimeSpectrum.basicOpen (r i))).proj := fun hfc => by
  let U := ⨆ i, PrimeSpectrum.basicOpen (r i)
  have hU (i : ι) : Set.range (PrimeSpectrum.comap (algebraMap k (R i))) ⊆ U :=
    (range_comap_algebraMap_subset_basicOpen_iff.2 ((h i i).2 rfl)).trans
      (le_iSup (fun i => PrimeSpectrum.basicOpen (r i)) i)
  have hC (i j : ι) : openPoint (hU j) ∈ openChart U (r i) ↔ i = j :=
    (isUnit_algebraMap_iff_of_iso (openPointRing (hU j)) _).trans (h i j)
  obtain ⟨𝒱, h𝒱, hfin, hcov⟩ := exists_finite_subcover hfc
    (𝒰 := Set.range fun i => openChart U (r i))
    (by rintro _ ⟨i, rfl⟩; exact isZariskiOpen_openChart U _) fun x hx => by
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_isUnit_algebraMap_of_isField (t := Set.range r) hx
        (((vertex_mem_fullSubcomplex_iff _).1 x.2).trans fun q hq hq' => by
          obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hq
          exact hi (hq' ⟨i, rfl⟩))
      exact ⟨_, ⟨i, rfl⟩, hi⟩
  refine Set.infinite_of_injective_forall_mem (f := fun i => openChart U (r i))
    (fun i j hij => (hC i j).1 (hij.symm.subset ((hC j j).2 rfl))) (fun j => ?_) hfin
  obtain ⟨V, hV, hj⟩ := hcov _
    ((CommAlgCat.algEquivOfIso (openPointRing (hU j))).toMulEquiv.isField (hR j))
  obtain ⟨i, rfl⟩ := h𝒱 hV
  exact (hC i j).1 hj ▸ hV

/-- **The complement of the origin in the affine space of infinite dimension is not
quasi-compact.** -/
theorem not_hasFiniteAffineOpenCover_puncturedSpace : ¬ HasFiniteAffineOpenCover
    (animatedAlgebras.piZero (MvPolynomial ℕ ℚ))
      (openLocus (⨆ n, PrimeSpectrum.basicOpen (MvPolynomial.X n))).proj := by
  let f (n : ℕ) := MvPolynomial.eval (Pi.single n (1 : ℚ))
  refine not_hasFiniteAffineOpenCover_iSup_basicOpen
    (R := fun n => letI := (f n).toAlgebra; CommAlgCat.of _ ℚ) (fun _ => Field.toIsField ℚ)
    fun m n => ?_
  change IsUnit (f n (MvPolynomial.X m)) ↔ _
  rw [MvPolynomial.eval_X, Pi.single_apply]
  split_ifs with h <;> simp [h]

end FurtherNotions

end
