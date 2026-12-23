import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.LanglandsSpectral.HK.RootCoordinates

/-!
# Morphisms of square roots

A semilinear map of roots that respects the pairings spans, so it is a morphism of square roots.
Forms extend along semilinear maps with spanning image, and with them coordinates.

## Main results

* `LanglandsSpectral.exists_dual_extension`
* `LanglandsSpectral.exists_coordinates_extension`
* `LanglandsSpectral.exists_squareRootPoint_hom`
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsSpectral

section Semilinear

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* S} {M N : Type u} [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Module.Invertible R M] [Module.Invertible S N]

/-- A form extends along a semilinear map with spanning image. -/
theorem exists_dual_extension (f : M →+ N) (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) (ψ : Module.Dual R M) :
    ∃ Ψ : Module.Dual S N, ∀ x, Ψ (f x) = σ (ψ x) := by
  obtain ⟨h, ⟨hs, hh⟩, -⟩ := existsUnique_semilinear_factor (τ := RingHom.id S) f hf hspan
    (σ.toAddMonoidHom.comp ψ.toAddMonoidHom : M →+ S) fun r x => by simp
  exact ⟨{ h with map_smul' := hs }, hh⟩

/-- Coordinates extend along a semilinear map with spanning image. -/
theorem exists_coordinates_extension (f : M →+ N) (hf : ∀ r x, f (r • x) = σ r • f x)
    (hspan : Submodule.span S (Set.range f) = ⊤) {ι : Type*} [Fintype ι] {e : ι → M}
    {ψ : ι → Module.Dual R M} (h : ∑ i, ψ i (e i) = 1) :
    ∃ Ψ : ι → Module.Dual S N, (∀ i x, Ψ i (f x) = σ (ψ i x)) ∧
      (∑ i, Ψ i (f (e i)) = 1) ∧ ∀ y, ∑ i, Ψ i y • f (e i) = y := by
  choose Ψ hΨ using fun i => exists_dual_extension f hf hspan (ψ i)
  have h1 : ∑ i, Ψ i (f (e i)) = 1 := by simp_rw [hΨ, ← map_sum, h, map_one]
  exact ⟨Ψ, hΨ, h1, sum_apply_smul_eq h1⟩

end Semilinear

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- A semilinear map of roots that respects the pairings is a morphism of square roots. -/
theorem exists_squareRootPoint_hom {P Q : SquareRootPoint L} (χ : P.point ⟶ Q.point)
    (f : P.root →+ Q.root) (hf : ∀ r x, f (r • x) = (X.p.map χ).hom r • f x)
    (hsq : ∀ x y, L.map χ (P.square x y) = Q.square (f x) (f y)) :
    ∃ m : P ⟶ Q, m.point = χ ∧ m.root = f := by
  refine ⟨{ point := χ, root := f, root_smul := hf, span_range_root := ?_, map_square := hsq },
    rfl, rfl⟩
  refine eq_top_of_pairing_mem_span Q.square Q.square_surjective _ fun z => ?_
  have hz : z ∈ Submodule.span (X.p.obj Q.point) (Set.range (L.map χ)) :=
    L.span_range_map χ ▸ Submodule.mem_top
  refine Submodule.span_le.2 ?_ hz
  rintro _ ⟨w, rfl⟩
  obtain ⟨t, rfl⟩ := P.square_surjective w
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [lift.tmul, hsq]
    exact Submodule.apply_mem_map₂ _ (Submodule.subset_span ⟨x, rfl⟩)
      (Submodule.subset_span ⟨y, rfl⟩)
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

end LanglandsSpectral
