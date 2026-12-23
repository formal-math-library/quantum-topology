import Canon.Lemmas.GeometricCanonicalBasis.ClosedFiltration

/-!
# The reduced subscheme on a locally closed set

A locally closed subset of a scheme is the range of an immersion of a reduced scheme, through which
all morphisms from reduced schemes into the subset factor.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Scheme IdealSheafData

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- A locally closed subset carries a reduced subscheme, and a morphism from a reduced scheme with
values in the subset is a morphism to this subscheme. -/
theorem exists_isImmersion_range_eq {X : Scheme.{u}} {K : Set X} (hK : IsLocallyClosed K) :
    ∃ (C : Scheme.{u}) (u : C ⟶ X), IsReduced C ∧ IsImmersion u ∧ Set.range u = K ∧
      ∀ ⦃T : Scheme.{u}⦄ [IsReduced T] (f : T ⟶ X), (∀ t, f t ∈ K) →
        ∃ g : T ⟶ C, g ≫ u = f := by
  obtain ⟨W, Z, hW, hZ, rfl⟩ := hK
  let U : X.Opens := ⟨W, hW⟩
  let D : Closeds U := ⟨U.ι ⁻¹' Z, hZ.preimage U.ι.continuous⟩
  refine ⟨(vanishingIdeal D).subscheme, (vanishingIdeal D).subschemeι ≫ U.ι, inferInstance,
    inferInstance, ?_, fun T _ f hf => ?_⟩
  · have h : Set.range (vanishingIdeal D).subschemeι = U.ι ⁻¹' Z := by
      rw [range_subschemeι, coe_support_vanishingIdeal]
      rfl
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, h, Set.image_preimage_eq_inter_range,
      Scheme.Opens.range_ι, Set.inter_comm]
    rfl
  · have hU : Set.range f ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      exact (hf t).1
    obtain ⟨g, hg⟩ := exists_lift_vanishingIdeal (IsOpenImmersion.lift U.ι f hU) D fun t => by
      change U.ι (IsOpenImmersion.lift U.ι f hU t) ∈ Z
      rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac]
      exact (hf t).2
    exact ⟨g, by rw [← Category.assoc, hg, IsOpenImmersion.lift_fac]⟩

/-- Let the parts `R i` lie in closed subsets `D i` that meet, outside the closed subset `E` and
besides `R i`, only parts of larger height. Then the parts can be numbered such that `E` and the
first `n` of them form a closed subset, for every `n`. -/
theorem exists_closed_enumeration {Z ι : Type*} [TopologicalSpace Z] [Finite ι] {E : Set Z}
    (hE : IsClosed E) {R D : ι → Set Z} (h : ι → ℕ) (hD : ∀ i, IsClosed (D i))
    (hRD : ∀ i, R i ⊆ D i) (H : ∀ i, ∀ z ∈ D i, z ∈ E ∨ ∃ j, z ∈ R j ∧ (h i < h j ∨ i = j)) :
    ∃ (N : ℕ) (e : Fin N ≃ ι), ∀ n : ℕ, IsClosed (E ∪ {z | ∃ j : Fin N, j < n ∧ z ∈ R (e j)}) := by
  let e₀ : Fin (Nat.card ι) ≃ ι := (Finite.equivFin ι).symm
  let e : Fin (Nat.card ι) ≃ ι := (Tuple.sort (OrderDual.toDual ∘ h ∘ e₀)).trans e₀
  have he : Monotone (OrderDual.toDual ∘ h ∘ e) := Tuple.monotone_sort (OrderDual.toDual ∘ h ∘ e₀)
  refine ⟨_, e, fun n => ?_⟩
  have : E ∪ {z | ∃ j : Fin (Nat.card ι), j < n ∧ z ∈ R (e j)} =
      E ∪ ⋃ j : {j : Fin (Nat.card ι) // j < n}, D (e j) := by
    refine (Set.union_subset_union_right E ?_).antisymm (Set.union_subset Set.subset_union_left ?_)
    · rintro z ⟨j, hj, hz⟩
      exact Set.mem_iUnion.2 ⟨⟨j, hj⟩, hRD _ hz⟩
    refine Set.iUnion_subset fun ⟨j, hj⟩ z hz => (H _ z hz).imp id fun ⟨l, hl, hjl⟩ => ?_
    obtain ⟨l, rfl⟩ := e.surjective l
    refine ⟨l, ?_, hl⟩
    obtain hlt | heq := hjl
    · exact (Fin.lt_def.1 (he.reflect_lt hlt)).trans hj
    · rwa [← e.injective heq]
  rw [this]
  exact hE.union (isClosed_iUnion_of_finite fun j => hD _)

end ComparisonTheorems.GeometricCanonicalBasis
