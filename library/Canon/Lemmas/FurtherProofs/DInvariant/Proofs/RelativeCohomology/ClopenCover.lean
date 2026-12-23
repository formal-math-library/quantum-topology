import Canon.AlgebraicTopology.RelativeSum

/-!
# Relative classes of a union of two open and closed pieces

Let `f₁ : X₁ → Y` and `f₂ : X₂ → Y` be embeddings onto disjoint open and closed subsets that
cover `Y`.  Every singular simplex of `Y` comes from exactly one of the two pieces, so a cochain
of `Y` is the sum of the extensions by zero of its restrictions to the pieces, and a relative
class of `Y` is determined by its restrictions.

* `FurtherProofs.DInvariant.AlgebraicTopology.singularCochainExtend_add_singularCochainExtend`:
  the decomposition of a cochain.
* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.extend_map_add_extend_map`: the
  decomposition of a relative class.
* `FurtherProofs.DInvariant.AlgebraicTopology.relativeCohomology.eq_of_map_eq_of_map_eq`: two
  relative classes with the same restrictions to the two pieces are equal. -/

universe u v w

open CategoryTheory Simplicial Opposite

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

variable {R : Type w} [CommRing R] {X₁ X₂ Y : Type u} [TopologicalSpace X₁]
  [TopologicalSpace X₂] [TopologicalSpace Y] {A : Type v} [AddCommGroup A] [Module R A]

/-- A cochain of a space covered by the disjoint images of two embeddings onto open and closed
subsets is the sum of the extensions by zero of its restrictions to the two pieces. -/
theorem singularCochainExtend_add_singularCochainExtend (n : ℕ) (f₁ : C(X₁, Y)) (f₂ : C(X₂, Y))
    (hf₁ : Topology.IsEmbedding f₁) (hcl₁ : IsClopen (Set.range f₁))
    (hf₂ : Topology.IsEmbedding f₂) (hcl₂ : IsClopen (Set.range f₂))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcover : ∀ y, y ∈ Set.range f₁ ∨ y ∈ Set.range f₂) (φ : singularCochain Y A n) :
    singularCochainExtend R A n f₁ (singularCochainMap R A n f₁ φ) +
      singularCochainExtend R A n f₂ (singularCochainMap R A n f₂ φ) = φ := by
  funext σ
  obtain ⟨s₀⟩ : Nonempty (stdSimplex ℝ (Fin (n + 1))) := inferInstance
  rw [Pi.add_apply]
  rcases hcover (SingularSimplex.toMap σ s₀) with h | h
  · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range f₁ hf₁ hcl₁ σ ⟨s₀, h⟩
    rw [singularCochainExtend_apply_map n f₁ hf₁.injective, singularCochainMap_apply,
      singularCochainExtend_apply_of_not_exists n f₂, add_zero]
    rintro ⟨τ', hτ'⟩
    refine Set.disjoint_left.1 hdisj h ?_
    rw [← hτ', toMap_toSSet_map]
    exact ⟨_, rfl⟩
  · obtain ⟨τ, rfl⟩ := exists_toSSet_map_eq_of_mem_range f₂ hf₂ hcl₂ σ ⟨s₀, h⟩
    rw [singularCochainExtend_apply_map n f₂ hf₂.injective, singularCochainMap_apply,
      singularCochainExtend_apply_of_not_exists n f₁, zero_add]
    rintro ⟨τ', hτ'⟩
    refine Set.disjoint_right.1 hdisj h ?_
    rw [← hτ', toMap_toSSet_map]
    exact ⟨_, rfl⟩

/-- A relative class of a space covered by the disjoint images of two embeddings onto open and
closed subsets is the sum of the extensions by zero of its restrictions to the two pieces. -/
theorem relativeCohomology.extend_map_add_extend_map {S₁ : Set X₁} {S₂ : Set X₂} {T : Set Y}
    (n : ℕ) (f₁ : C(X₁, Y)) (f₂ : C(X₂, Y))
    (hf₁ : Topology.IsEmbedding f₁) (hcl₁ : IsClopen (Set.range f₁))
    (hf₂ : Topology.IsEmbedding f₂) (hcl₂ : IsClopen (Set.range f₂))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcover : ∀ y, y ∈ Set.range f₁ ∨ y ∈ Set.range f₂)
    (h₁ : Set.MapsTo f₁ S₁ T) (h₁' : f₁ ⁻¹' T ⊆ S₁) (h₂ : Set.MapsTo f₂ S₂ T)
    (h₂' : f₂ ⁻¹' T ⊆ S₂) (c : relativeCohomology R Y A T n) :
    relativeCohomology.extend R A n f₁ hf₁ hcl₁ h₁' (relativeCohomology.map R A n f₁ h₁ c) +
      relativeCohomology.extend R A n f₂ hf₂ hcl₂ h₂' (relativeCohomology.map R A n f₂ h₂ c) =
        c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  change Submodule.Quotient.mk
    (relativeCocycleExtend R A n f₁ hf₁ hcl₁ h₁' (relativeCocycleMap R A n f₁ h₁ φ) +
      relativeCocycleExtend R A n f₂ hf₂ hcl₂ h₂' (relativeCocycleMap R A n f₂ h₂ φ)) =
    Submodule.Quotient.mk φ
  exact congrArg _ (Subtype.ext (singularCochainExtend_add_singularCochainExtend (R := R) n f₁ f₂
    hf₁ hcl₁ hf₂ hcl₂ hdisj hcover (φ : singularCochain Y A n)))

/-- Two relative classes of a space covered by the disjoint images of two embeddings onto open
and closed subsets are equal if they have the same restrictions to the two pieces. -/
theorem relativeCohomology.eq_of_map_eq_of_map_eq {S₁ : Set X₁} {S₂ : Set X₂} {T : Set Y}
    (n : ℕ) (f₁ : C(X₁, Y)) (f₂ : C(X₂, Y))
    (hf₁ : Topology.IsEmbedding f₁) (hcl₁ : IsClopen (Set.range f₁))
    (hf₂ : Topology.IsEmbedding f₂) (hcl₂ : IsClopen (Set.range f₂))
    (hdisj : Disjoint (Set.range f₁) (Set.range f₂))
    (hcover : ∀ y, y ∈ Set.range f₁ ∨ y ∈ Set.range f₂)
    (h₁ : Set.MapsTo f₁ S₁ T) (h₁' : f₁ ⁻¹' T ⊆ S₁) (h₂ : Set.MapsTo f₂ S₂ T)
    (h₂' : f₂ ⁻¹' T ⊆ S₂) {c d : relativeCohomology R Y A T n}
    (e₁ : relativeCohomology.map R A n f₁ h₁ c = relativeCohomology.map R A n f₁ h₁ d)
    (e₂ : relativeCohomology.map R A n f₂ h₂ c = relativeCohomology.map R A n f₂ h₂ d) :
    c = d := by
  rw [← relativeCohomology.extend_map_add_extend_map n f₁ f₂ hf₁ hcl₁ hf₂ hcl₂ hdisj hcover h₁
      h₁' h₂ h₂' c,
    ← relativeCohomology.extend_map_add_extend_map n f₁ f₂ hf₁ hcl₁ hf₂ hcl₂ hdisj hcover h₁
      h₁' h₂ h₂' d, e₁, e₂]

end FurtherProofs.DInvariant.AlgebraicTopology
