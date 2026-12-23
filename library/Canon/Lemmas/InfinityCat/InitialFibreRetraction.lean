import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.MappingSpaces.FibrePassage
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# The fibre of a right fibration over the image of an initial vertex

Let `r : R ⟶ C` be a right fibration and `θ : W ⟶ C` a map out of a simplicial set with a strongly
initial vertex `v`.  The contraction of `W` onto `v` lifts along `r`, so the fibre of `r` over
`θ v`, put over `v`, is a deformation retract of `R ×_C W`.

See more: Lurie, *Higher topos theory*, Proposition 4.1.2.15 and Lemma 5.1.5.3.

## Main results

* `InfinityCat.isWeakEquivalence_fibre_of_isStronglyInitial`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R C W Z K : SSet.{u}}

/-- The fibre of a right fibration over the image of a strongly initial vertex of the base change
is a deformation retract of the base change. -/
theorem isWeakEquivalence_fibre_of_isStronglyInitial {r : R ⟶ C} (hr : IsRightFibration r)
    {θ : W ⟶ C} {v : W _⦋0⦌} (hv : IsStronglyInitial v) {p₁ : Z ⟶ R} {p₂ : Z ⟶ W}
    (h : IsPullback p₁ p₂ r θ) {k : K ⟶ R} {tK : K ⟶ Δ[0]}
    (hK : IsPullback k tK r (SSet.const (θ.app _ v))) (η : K ⟶ Z) (hη₁ : η ≫ p₁ = k)
    (hη₂ : η ≫ p₂ = SSet.const v) : HigherCat.IsWeakEquivalence η := by
  obtain ⟨H, H₀, H₁, Hv⟩ := hv.exists_contraction
  have hηH : η ▷ Δ[1] ≫ p₂ ▷ Δ[1] ≫ H = SSet.const v := by
    rw [← comp_whiskerRight_assoc, hη₂,
      show (SSet.const v : K ⟶ W) ▷ Δ[1] = snd _ _ ≫ lift (SSet.const v) (𝟙 _) from by
        ext : 1 <;> simp [comp_const],
      Category.assoc, Hv, comp_const]
  have : Mono η := ⟨fun a b e => by
    have : a ≫ k = b ≫ k := by rw [← hη₁, reassoc_of% e]
    exact hK.hom_ext this (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
  obtain ⟨L, hL, hLu, hL₁⟩ := exists_homotopy_lift hr η (p₂ ▷ Δ[1] ≫ H ≫ θ) (fst _ _ ≫ k) p₁
    (by rw [Category.assoc, hK.w, comp_const, comp_const, reassoc_of% hηH, const_comp])
    (by rw [h.w, ι₁_comp_assoc, reassoc_of% H₁])
    (by rw [hη₁, ι₁_fst_assoc])
  let N : Z ⊗ Δ[1] ⟶ Z := h.lift L (p₂ ▷ Δ[1] ≫ H) (by rw [hL, Category.assoc])
  let ρ : Z ⟶ K := hK.lift (ι₀ ≫ L) (stdSimplex.isTerminalObj₀.from _) (by
    rw [Category.assoc, hL, ι₀_comp_assoc, reassoc_of% H₀, comp_const, const_comp, comp_const])
  have hρ : η ≫ ρ = 𝟙 K := by
    refine hK.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, hK.lift_fst, Category.id_comp, ← ι₀_comp_assoc, hLu, ι₀_fst_assoc]
  refine HigherCat.isWeakEquivalence_of_homotopyInverse η ρ (by rw [hρ])
    (HigherCat.HomotopyClass.mk_eq_of_homotopy (homotopyOfCylinder N ?_ ?_))
  · refine h.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, h.lift_fst, hη₁, hK.lift_fst]
    · rw [Category.assoc, Category.assoc, h.lift_snd, hη₂, ι₀_comp_assoc, H₀, comp_const,
        comp_const]
  · refine h.hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp, h.lift_fst, hL₁]
    · rw [Category.assoc, Category.id_comp, h.lift_snd, ι₁_comp_assoc, H₁, Category.comp_id]

end InfinityCat
