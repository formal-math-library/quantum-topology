/-
Coboundaries and quasi-isomorphisms of cochain complexes, element by element.
-/
import Canon.Lemmas.Algebra.FilteredCohomology
import Mathlib.LinearAlgebra.Pi

/-!
# Quasi-isomorphisms, element by element

A cochain complex is given here by modules `X q` and linear maps `d q : X q → X (q + 1)`.

## Main definitions

* `FurtherNotions.WeightFiltration.IsQuasiIso d e f`: the maps `f q : X q → Y q` are bijective on the
  cohomology.

## Main results

* `FurtherNotions.WeightFiltration.IsQuasiIso.pi`: a product of quasi-isomorphisms is one.
* `FurtherNotions.WeightFiltration.IsQuasiIso.comp`: so is a composite.
-/

open FilteredCohomology (coboundaries)

namespace FurtherNotions.WeightFiltration

universe u v v' v'' w

variable {k : Type u} [CommRing k]

section

variable {X : ℕ → Type v} [∀ q, AddCommGroup (X q)] [∀ q, Module k (X q)]
  {d : ∀ q, X q →ₗ[k] X (q + 1)}

/-- In degree zero the only coboundary is zero. -/
theorem mem_coboundaries_zero {x : X 0} : x ∈ coboundaries d 0 ↔ x = 0 := Iff.rfl

variable {Y : ℕ → Type v'} [∀ q, AddCommGroup (Y q)] [∀ q, Module k (Y q)]
  {e : ∀ q, Y q →ₗ[k] Y (q + 1)} {f : ∀ q, X q →ₗ[k] Y q}

/-- A map of complexes takes coboundaries to coboundaries. -/
theorem map_mem_coboundaries (hf : ∀ q x, f (q + 1) (d q x) = e q (f q x)) {q : ℕ} {x : X q}
    (hx : x ∈ coboundaries d q) : f q x ∈ coboundaries e q := by
  rcases q with _ | q
  · rw [mem_coboundaries_zero.1 hx, map_zero]
    exact zero_mem _
  · obtain ⟨y, rfl⟩ := hx
    exact ⟨f q y, (hf q y).symm⟩

variable (d e f) in
/-- The maps `f q : X q → Y q` are a **quasi-isomorphism** from the complex with the differentials
`d` to the one with the differentials `e`: a cocycle is exact if its image is, and each cocycle of
`Y` is, up to a coboundary, the image of a cocycle. -/
structure IsQuasiIso : Prop where
  mem_coboundaries : ∀ q x, d q x = 0 → f q x ∈ coboundaries e q → x ∈ coboundaries d q
  exists_lift : ∀ q y, e q y = 0 → ∃ x, d q x = 0 ∧ y - f q x ∈ coboundaries e q

variable {Z : ℕ → Type v''} [∀ q, AddCommGroup (Z q)] [∀ q, Module k (Z q)]
  {h : ∀ q, Z q →ₗ[k] Z (q + 1)} {g : ∀ q, Y q →ₗ[k] Z q}

/-- The composite of two quasi-isomorphisms is one. -/
theorem IsQuasiIso.comp (hg : IsQuasiIso e h g) (hf : IsQuasiIso d e f)
    (hfd : ∀ q x, f (q + 1) (d q x) = e q (f q x)) (hge : ∀ q y, g (q + 1) (e q y) = h q (g q y)) :
    IsQuasiIso d h fun q => g q ∘ₗ f q where
  mem_coboundaries q x hx hx' :=
    hf.mem_coboundaries q x hx (hg.mem_coboundaries q _ (by rw [← hfd, hx, map_zero]) hx')
  exists_lift q z hz := by
    obtain ⟨y, hy, hy'⟩ := hg.exists_lift q z hz
    obtain ⟨x, hx, hx'⟩ := hf.exists_lift q y hy
    refine ⟨x, hx, ?_⟩
    have := add_mem hy' (map_mem_coboundaries hge hx')
    rwa [map_sub, sub_add_sub_cancel] at this

end

section

variable {ι : Type w} {X : ι → ℕ → Type v} [∀ i q, AddCommGroup (X i q)] [∀ i q, Module k (X i q)]
  {Y : ι → ℕ → Type v'} [∀ i q, AddCommGroup (Y i q)] [∀ i q, Module k (Y i q)]

/-- A family is a coboundary of the product complex if each of its members is one. -/
theorem mem_coboundaries_pi {d : ∀ i q, X i q →ₗ[k] X i (q + 1)} {q : ℕ} {x : ∀ i, X i q} :
    x ∈ coboundaries (C := fun q => ∀ i, X i q) (fun q => LinearMap.piMap fun i => d i q) q ↔
      ∀ i, x i ∈ coboundaries (d i) q := by
  rcases q with _ | q
  · exact funext_iff
  · constructor
    · rintro ⟨y, rfl⟩ i
      exact ⟨y i, rfl⟩
    · intro h
      choose y hy using h
      exact ⟨y, funext hy⟩

/-- A product of quasi-isomorphisms is a quasi-isomorphism. -/
theorem IsQuasiIso.pi {d : ∀ i q, X i q →ₗ[k] X i (q + 1)} {e : ∀ i q, Y i q →ₗ[k] Y i (q + 1)}
    {f : ∀ i q, X i q →ₗ[k] Y i q} (h : ∀ i, IsQuasiIso (d i) (e i) (f i)) :
    IsQuasiIso (X := fun q => ∀ i, X i q) (Y := fun q => ∀ i, Y i q)
      (fun q => LinearMap.piMap fun i => d i q) (fun q => LinearMap.piMap fun i => e i q)
      fun q => LinearMap.piMap fun i => f i q where
  mem_coboundaries q x hx hx' := mem_coboundaries_pi.2 fun i =>
    (h i).mem_coboundaries q (x i) (congrFun hx i) (mem_coboundaries_pi.1 hx' i)
  exists_lift q y hy := by
    choose x hx hx' using fun i => (h i).exists_lift q (y i) (congrFun hy i)
    exact ⟨x, funext hx, mem_coboundaries_pi.2 hx'⟩

end

end FurtherNotions.WeightFiltration
