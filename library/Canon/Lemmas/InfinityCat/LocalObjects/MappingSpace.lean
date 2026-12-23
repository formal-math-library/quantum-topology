import Canon.InfinityFoundations.LocalObject
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.InfinityCat.CompactObjects.SliceOver
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LocalObjects.Calculus
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.SSet.KanHomotopy
import Canon.Lemmas.TangleGeneral.Fibration.Trivial

/-!
# Orthogonality and mapping spaces

A map of diagrams is orthogonal to the fat slice over an object `z` exactly when restriction of
the cocones with vertex `z` along it is a trivial fibration.  In a quasicategory this restriction
is a left fibration between Kan complexes, so a trivial fibration exactly when it is a homotopy
equivalence: an object is local for a set of edges exactly when they are orthogonal to the fat
slice over it (compare Lurie, *Higher topos theory*, Definition 5.5.4.1).

## Main results

* `InfinityCat.isOrth_iff_hasLiftingProperty_restrict`: cocones and orthogonality.
* `InfinityCat.isHomotopyEquivalence_restrict_iff`: homotopy equivalences and trivial fibrations.
* `InfinityCat.isLocalObject_iff_isOrth`: local objects.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  HomotopicalAlgebra

open scoped SSet.modelCategoryQuillen

namespace InfinityCat

variable {C A W : SSet.{u}}

/-- A map of diagrams is orthogonal to the fat slice over `z` exactly when restriction along it
of cocones with vertex `z` lifts against the boundaries of simplices. -/
theorem isOrth_iff_hasLiftingProperty_restrict (z : C _⦋0⦌) (p : W ⟶ C) (i : A ⟶ W) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) p i ↔
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
        (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i (q' := i ≫ p) rfl) := by
  constructor
  · refine fun h n => ⟨fun {u v} sq => ?_⟩
    obtain ⟨Gu, u₀, u₁, hu⟩ := sliceOver.exists_hom_eq u
    obtain ⟨Gv, v₀, v₁, hv⟩ := sliceOver.exists_hom_eq v
    have e := sq.w
    rw [← hu, ← hv, sliceOver.hom_restrict, sliceOver.comp_hom] at e
    have e' := sliceOver.hom_inj e
    let M : (Δ[n] : SSet.{u}).Subcomplex := ∂Δ[n]
    obtain ⟨g₂, hg₂, hg₂p⟩ := exists_lift_of_cocone (z := z) (snd (M : SSet.{u}) W ≫ p)
      ((β_ (M : SSet.{u}) W).hom ▷ Δ[1] ≫ Gu)
      (by rw [ι₀_comp_assoc, u₀, braiding_hom_fst_assoc])
      (by rw [ι₁_comp_assoc, u₁]; simp only [comp_const])
    obtain ⟨g₁, hg₁, hg₁p⟩ := exists_lift_of_cocone (z := z) (snd Δ[n] A ≫ i ≫ p)
      ((β_ (Δ[n] : SSet.{u}) A).hom ▷ Δ[1] ≫ Gv)
      (by rw [ι₀_comp_assoc, v₀, braiding_hom_fst_assoc])
      (by rw [ι₁_comp_assoc, v₁]; simp only [comp_const])
    obtain ⟨g, hgA, hgM, hgp⟩ := h M g₁ g₂ hg₁p hg₂p (altSliceOver.hom_ext_cocone (by
      rw [comp_whiskerRight_assoc, hg₁, comp_whiskerRight_assoc, hg₂, ← comp_whiskerRight_assoc,
        ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
        BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
        comp_whiskerRight_assoc, e']))
    let G : (W ⊗ Δ[n]) ⊗ Δ[1] ⟶ C :=
      (β_ W Δ[n]).hom ▷ Δ[1] ≫ g ▷ Δ[1] ≫ altSliceOver.cocone z
    have G₀ : ι₀ ≫ G = fst W Δ[n] ≫ p := by
      rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, hgp,
        braiding_hom_snd_assoc]
    have G₁ : ι₁ ≫ G = snd W Δ[n] ≫ stdSimplex.isTerminalObj₀.from _ ≫ SSet.const z := by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone]
      simp only [comp_const]
    refine ⟨⟨⟨sliceOver.hom G _ G₀ G₁, ?_, ?_⟩⟩⟩
    · rw [sliceOver.comp_hom, ← hu]
      congr 1
      · simp only [G]
        rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (M.ι ▷ W) g, hgM, hg₂,
          ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [sliceOver.hom_restrict, ← hv]
      congr 1
      · simp only [G]
        rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (Δ[n] ◁ i) g, hgA, hg₁,
          ← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro h N M g₁ g₂ h₁ h₂ hc
    have hF : (MorphismProperty.monomorphisms SSet.{u}).rlp
        (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i (q' := i ≫ p) rfl) := by
      rw [rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact h n
    have := hF M.ι (MorphismProperty.monomorphisms.infer_property _)
    let G₁ : (A ⊗ N) ⊗ Δ[1] ⟶ C :=
      (β_ A N).hom ▷ Δ[1] ≫ g₁ ▷ Δ[1] ≫ altSliceOver.cocone z
    let G₂ : (W ⊗ (M : SSet.{u})) ⊗ Δ[1] ⟶ C :=
      (β_ W (M : SSet.{u})).hom ▷ Δ[1] ≫ g₂ ▷ Δ[1] ≫ altSliceOver.cocone z
    have e₁ : ι₀ ≫ G₁ = fst A N ≫ i ≫ p := by
      rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, h₁,
        braiding_hom_snd_assoc]
    have e₁' : ι₁ ≫ G₁ = snd A N ≫ stdSimplex.isTerminalObj₀.from N ≫ SSet.const z := by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone]
      simp only [comp_const]
    have e₂ : ι₀ ≫ G₂ = fst W (M : SSet.{u}) ≫ p := by
      rw [ι₀_comp_assoc, ι₀_comp_assoc, altSliceOver.ι₀_cocone, h₂,
        braiding_hom_snd_assoc]
    have e₂' : ι₁ ≫ G₂ = snd W (M : SSet.{u}) ≫
        stdSimplex.isTerminalObj₀.from (M : SSet.{u}) ≫ SSet.const z := by
      rw [ι₁_comp_assoc, ι₁_comp_assoc, altSliceOver.ι₁_cocone]
      simp only [comp_const]
    have sq : CommSq (sliceOver.hom G₂ _ e₂ e₂') M.ι
        (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i rfl) (sliceOver.hom G₁ _ e₁ e₁') := ⟨by
      rw [sliceOver.hom_restrict, sliceOver.comp_hom]
      congr 1
      simp only [G₁, G₂]
      rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
        comp_whiskerRight_assoc, ← comp_whiskerRight_assoc ((M : SSet.{u}) ◁ i), ← hc,
        ← comp_whiskerRight_assoc (A ◁ M.ι), BraidedCategory.braiding_naturality_right,
        comp_whiskerRight_assoc, comp_whiskerRight_assoc]⟩
    obtain ⟨G, G₀, G₁', hG⟩ := sliceOver.exists_hom_eq sq.lift
    obtain ⟨g, hg, hgp⟩ := exists_lift_of_cocone (z := z) (snd N W ≫ p)
      ((β_ N W).hom ▷ Δ[1] ≫ G)
      (by rw [ι₀_comp_assoc, G₀, braiding_hom_fst_assoc])
      (by rw [ι₁_comp_assoc, G₁']; simp only [comp_const])
    have fl := sq.fac_left
    have fr := sq.fac_right
    rw [← hG, sliceOver.comp_hom] at fl
    rw [← hG, sliceOver.hom_restrict] at fr
    have fl' := sliceOver.hom_inj fl
    have fr' := sliceOver.hom_inj fr
    refine ⟨g, altSliceOver.hom_ext_cocone ?_, altSliceOver.hom_ext_cocone ?_, hgp⟩
    · rw [comp_whiskerRight_assoc, hg, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc, fr']
      simp only [G₁]
      rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
        Category.id_comp]
    · rw [comp_whiskerRight_assoc, hg, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc, fl']
      simp only [G₂]
      rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry, id_whiskerRight,
        Category.id_comp]

/-- The cocones with a given vertex under a diagram in a quasicategory form a Kan complex. -/
theorem kanComplex_sliceOver_point [Quasicategory C] (z : C _⦋0⦌) (p : W ⟶ C) :
    KanComplex (sliceOver (SSet.const z : Δ[0] ⟶ C) p) := by
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := (sliceOver.leftFibrations_proj (π := (SSet.const z : Δ[0] ⟶ C))
    (q := p)).fibration_of_kanComplex
  exact CobordismProgram.kanComplex_of_fibration (sliceOver.proj (SSet.const z : Δ[0] ⟶ C) p)

/-- Restriction of cocones with a given vertex along a monomorphism is a homotopy equivalence
exactly when it lifts against the boundaries of simplices. -/
theorem isHomotopyEquivalence_restrict_iff [Quasicategory C] (z : C _⦋0⦌) (p : W ⟶ C) (i : A ⟶ W)
    [Mono i] :
    InfinityFoundations.IsHomotopyEquivalence
        (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i (q' := i ≫ p) rfl) ↔
      ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
        (sliceOver.restrict (SSet.const z : Δ[0] ⟶ C) i (q' := i ≫ p) rfl) := by
  refine ⟨fun ⟨g, ⟨H⟩, ⟨H'⟩⟩ n => ?_, fun h => isHomotopyEquivalence_of_hasLiftingProperty_boundary _ h⟩
  have := kanComplex_sliceOver_point z (i ≫ p)
  have := (sliceOver.leftFibrations_restrict (π := (SSet.const z : Δ[0] ⟶ C)) i
    (q := p) (q' := i ≫ p) rfl).fibration_of_kanComplex
  exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
    (HigherCat.isWeakEquivalence_of_homotopyInverse _ g (Quot.sound ⟨H⟩) (Quot.sound ⟨H'⟩))
    _ (MorphismProperty.monomorphisms.infer_property _)

/-- **Local objects.**  An object of a quasicategory is local for a set of edges exactly when all
these edges are orthogonal to the fat slice over it. -/
theorem isLocalObject_iff_isOrth [Quasicategory C] (S : Set (C _⦋1⦌)) (z : C _⦋0⦌) :
    IsLocalObject S z ↔ ∀ s ∈ S, IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C))
      (SSet.yonedaEquiv.symm s) (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) := by
  refine forall₂_congr fun s _ => ?_
  rw [KanHomotopy.const_zero_eq_δ_one, isOrth_iff_hasLiftingProperty_restrict,
    ← isHomotopyEquivalence_restrict_iff]
  refine Eq.to_iff (congrArg InfinityFoundations.IsHomotopyEquivalence ?_)
  apply pullback.hom_ext <;> simp [precompositionMap, sliceOver.restrict]

end InfinityCat
