/-
The weight polynomials of projective varieties are additive.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.RegularSpace.Projective

/-!
# Additivity of the weight polynomial

Let `f : Z' → Z` be a regular map of projective varieties that is bijective off the closed subset
`B` of `Z`, with preimage `B'`.  Then the weight polynomials of `Z` and `B` differ by as much as
those of `Z'` and `B'`.

## Main definitions

* `FurtherNotions.WeightFiltration.IsBijectiveOff f B B'`: the hypothesis on `f`.

## Main results

* `FurtherNotions.WeightFiltration.IsBijectiveOff.weightPolynomial_add`
* `FurtherNotions.WeightFiltration.weightPolynomial_union_add_inter`
-/

open AlgebraicTopology IncreasingFiltration Module Module.Grassmannian Set

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V']
  [Module ℂ V'] [FiniteDimensional ℂ V'] {a b a' b' : ℕ}
  {Z B : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
  {Z' B' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')} {f : C(Z', Z)}

/-- The regular map `f : Z' → Z` is **bijective off** the subset `B` of `Z`, whose preimage is
`B'`. -/
structure IsBijectiveOff (f : C(Z', Z)) (B : Set (Grassmannian ℂ V a × Grassmannian ℂ V b))
    (B' : Set (Grassmannian ℂ V' a' × Grassmannian ℂ V' b')) : Prop where
  isRegular : IsRegularPairMap Z' Z f
  subset : B ⊆ Z
  subset' : B' ⊆ Z'
  mem_iff : ∀ z : Z', (f z).1 ∈ B ↔ z.1 ∈ B'
  bijOn : BijOn f {z | z.1 ∉ B'} {z | z.1 ∉ B}

/-- **Weight polynomials are additive.**  If `f : Z' → Z` is bijective off `B`, with preimage `B'`,
the weight polynomials of `Z` and `B'` have the same sum as those of `Z'` and `B`. -/
theorem IsBijectiveOff.weightPolynomial_add (h : IsBijectiveOff f B B')
    (hZ : IsZariskiClosedPair Z) (hB : IsZariskiClosedPair B) (hZ' : IsZariskiClosedPair Z')
    (hB' : IsZariskiClosedPair B') :
    weightPolynomial (vanishingFiltration Z hZ) + weightPolynomial (vanishingFiltration B' hB') =
      weightPolynomial (vanishingFiltration Z' hZ') +
        weightPolynomial (vanishingFiltration B hB) := by
  have hr : range (inclusion h.subset) = {z : Z | z.1 ∈ B} := range_inclusion h.subset
  have hr' : range (inclusion h.subset') = {z : Z' | z.1 ∈ B'} := range_inclusion h.subset'
  let g : C(B', B) := ⟨fun z => ⟨(f (inclusion h.subset' z)).1, (h.mem_iff _).2 z.2⟩, by fun_prop⟩
  have hsquare : IsBlowUpSquare (regularSpace hZ) (regularSpace hZ') (regularSpace hB)
      (regularSpace hB') f g (ContinuousMap.inclusion h.subset)
        (ContinuousMap.inclusion h.subset') :=
    { isRegular_f := fun hε => ⟨isRegularPairMap_comp h.isRegular hε.1, f.continuous.comp hε.2⟩
      isRegular_g := fun hε => ⟨by
        have h' := isRegularPairMap_comp h.isRegular
          (isRegularPairMap_comp (isRegularPairMap_inclusion h.subset') hε.1)
        rw [isRegularPairMap_iff] at h' ⊢
        exact h', g.continuous.comp hε.2⟩
      isRegular_i := fun hε => ⟨isRegularPairMap_comp (isRegularPairMap_inclusion h.subset) hε.1,
        (continuous_inclusion h.subset).comp hε.2⟩
      isRegular_i' := fun hε => ⟨isRegularPairMap_comp (isRegularPairMap_inclusion h.subset') hε.1,
        (continuous_inclusion h.subset').comp hε.2⟩
      injective_i := inclusion_injective h.subset
      injective_i' := inclusion_injective h.subset'
      comm := fun _ => rfl
      preimage := by
        ext z
        exact (Set.ext_iff.1 hr _).trans ((h.mem_iff z).trans (Set.ext_iff.1 hr' _).symm)
      bijOn := by
        have h1 : (range (inclusion h.subset'))ᶜ = {z : Z' | z.1 ∉ B'} := congrArg compl hr'
        have h2 : (range (inclusion h.subset))ᶜ = {z : Z | z.1 ∉ B} := congrArg compl hr
        exact h1 ▸ h2 ▸ h.bijOn }
  simpa only [weightFiltration_regularSpace] using hsquare.weightPolynomial_add

/-- **The weight polynomial of a union** of projective varieties. -/
theorem weightPolynomial_union_add_inter {A : Set (Grassmannian ℂ V a × Grassmannian ℂ V b)}
    (hA : IsZariskiClosedPair A) (hB : IsZariskiClosedPair B) (hU : IsZariskiClosedPair (A ∪ B))
    (hI : IsZariskiClosedPair (A ∩ B)) :
    weightPolynomial (vanishingFiltration (A ∪ B) hU) +
        weightPolynomial (vanishingFiltration _ hI) =
      weightPolynomial (vanishingFiltration A hA) +
        weightPolynomial (vanishingFiltration B hB) := by
  have h : IsBijectiveOff (ContinuousMap.inclusion subset_union_left) B (A ∩ B) :=
    { isRegular := isRegularPairMap_inclusion subset_union_left
      subset := subset_union_right
      subset' := inter_subset_left
      mem_iff := fun z => ⟨fun hz => ⟨z.2, hz⟩, And.right⟩
      bijOn := ⟨fun z hz hz' => hz ⟨z.2, hz'⟩,
        fun _ _ _ _ hz => inclusion_injective subset_union_left hz,
        fun z hz => ⟨⟨z.1, z.2.resolve_right hz⟩, fun hz' => hz hz'.2, rfl⟩⟩ }
  exact h.weightPolynomial_add hU hB hA hI

end FurtherNotions.WeightFiltration
