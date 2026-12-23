/-
Small perturbations of an almost complex structure.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Count
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation

/-!
# Small perturbations

## Main results

* `SkeinCount.hasBasis_smallPerturbations`: a basis of the filter.
* `SkeinCount.apply_copies_of_eventually`: what holds for all small perturbations holds for the
  almost complex structure itself.
* `SkeinCount.isCount_coe_iff`: counts that do not depend on the perturbation.
* `SkeinCount.IsCount.eventually_of_le`: counts and narrower notions of smallness.
-/

open AlgebraicTopology Filter Manifold Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {σ : SymplecticForm 𝓘(ℝ, E) X}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set X}

/-- The perturbations that are small for one bound form a basis. -/
theorem hasBasis_smallPerturbations :
    (smallPerturbations σ J L).HasBasis (0 < ·) fun ε => {Λ | Λ.IsSmall ε} := by
  refine (hasBasis_iInf_principal fun ε ε' : Ioi (0 : ℝ) => ?_).to_hasBasis
    (fun ε _ => ⟨ε, ε.2, Subset.rfl⟩) fun ε hε => ⟨⟨ε, hε⟩, trivial, Subset.rfl⟩
  have h0 : (0 : ℝ) < min ε ε' := lt_min ε.2 ε'.2
  exact ⟨⟨_, h0⟩, fun Λ (hΛ : Λ.IsSmall _) => hΛ.mono Λ.isTamed h0.le (min_le_left _ _),
    fun Λ (hΛ : Λ.IsSmall _) => hΛ.mono Λ.isTamed h0.le (min_le_right _ _)⟩

/-- What holds for all small perturbations of `J` holds for `J` itself, with any number of
branches. -/
theorem apply_copies_of_eventually {p : Perturbation σ J L → Prop}
    (h : ∀ᶠ Λ in smallPerturbations σ J L, p Λ) (hJ : IsAlmostComplexStructure J)
    (ht : σ.IsTamed J) {N : ℕ} (hN : 0 < N) : p (.copies L hJ ht hN) := by
  obtain ⟨ε, -, h⟩ := hasBasis_smallPerturbations.eventually_iff.1 h
  exact h (Perturbation.isSmall_copies L hJ ht hN ε)

/-- What holds for `J` itself holds for perturbations as small as wished. -/
theorem frequently_of_apply_copies {p : Perturbation σ J L → Prop}
    {hJ : IsAlmostComplexStructure J} {ht : σ.IsTamed J} {N : ℕ} {hN : 0 < N}
    (h : p (.copies L hJ ht hN)) : ∃ᶠ Λ in smallPerturbations σ J L, p Λ := fun h' =>
  apply_copies_of_eventually h' hJ ht hN h

/-- **Counts that do not depend on the perturbation**: an element of the completed skein is the
count if it is the sum of the contributions for all small regular perturbations. -/
theorem isCount_coe_iff [FiniteDimensional ℝ E] {F : Set ℂ} [ConnectedSpace (thickening F)]
    {i : thickening F → X} {p₀ : OrientedFrameBundle (thickeningOrientation F)}
    {𝔰 : SpinStructureB _ p₀} {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J}
    {S : Set (BareMap (range i))} {x : CompletedSkein F} :
    IsCount B σ hJ S x ↔ IsMaslovZero σ J i ∧
      ∃ d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2,
        S ⊆ ofClass d ∧ ∀ n : ℤ,
          (∃ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass d) n) ∧
          ∀ᶠ Λ in smallPerturbations σ J (range i), IsRegular B Λ hJ (ofClass d) n →
            ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (y : Fin m → CountSkein F),
              IsListOf (solutions Λ S n) u ∧ (∀ k, HasTerm B Λ (u k) hJ (y k)) ∧
                x.1 (1 - n) = (∑ k, y k : CountSkein F) := by
  constructor
  · rintro ⟨hM, d, f, hS, hf, h⟩
    refine ⟨hM, d, hS, fun n => ⟨(h n).1, ?_⟩⟩
    filter_upwards [(h n).2, Germ.coe_eq.1 hf] with Λ hΛ hx
    rwa [hx]
  · rintro ⟨hM, d, hS, h⟩
    exact ⟨hM, d, fun _ => x, hS, rfl, h⟩

/-- What a count says of all small regular perturbations holds for every narrower notion `l` of
smallness, such as one that bounds derivatives of the branches too. -/
theorem IsCount.eventually_of_le [FiniteDimensional ℝ E] {F : Set ℂ}
    [ConnectedSpace (thickening F)] {i : thickening F → X}
    {p₀ : OrientedFrameBundle (thickeningOrientation F)} {𝔰 : SpinStructureB _ p₀}
    {B : Brane J i 𝔰} {hJ : IsAlmostComplexStructure J} {S : Set (BareMap (range i))}
    {Z : (smallPerturbations σ J (range i)).Germ (CompletedSkein F)} (h : IsCount B σ hJ S Z)
    {l : Filter (Perturbation σ J (range i))} (hl : l ≤ smallPerturbations σ J (range i)) :
    ∃ (d : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)
      (f : Perturbation σ J (range i) → CompletedSkein F), S ⊆ ofClass d ∧ Z = f ∧
        ∀ n : ℤ, ∀ᶠ Λ in l, IsRegular B Λ hJ (ofClass d) n →
          ∃ (m : ℕ) (u : Fin m → BareMap (range i)) (y : Fin m → CountSkein F),
            IsListOf (solutions Λ S n) u ∧ (∀ k, HasTerm B Λ (u k) hJ (y k)) ∧
              (f Λ).1 (1 - n) = (∑ k, y k : CountSkein F) :=
  let ⟨_, d, f, hS, hZ, h⟩ := h
  ⟨d, f, hS, hZ, fun n => (h n).2.filter_mono hl⟩

end SkeinCount
