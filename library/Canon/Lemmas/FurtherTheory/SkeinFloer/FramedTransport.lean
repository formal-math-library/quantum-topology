/-
Framed Lagrangians and homeomorphisms.
-/
import Canon.ClassicalLanglands.Hypercohomology
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedExistence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedSheaf
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Manifold3.Heegaard

/-!
# Framed Lagrangians and homeomorphisms

A homeomorphism carries a Heegaard splitting with its base point and standard generators to
another one.  Framed Lagrangians of the two splittings have the same perverse sheaves.

## Main definitions

* `FurtherTheory.LagrangianFloer.FramedLagrangians.transport`: the framed Lagrangians of the image
  of a splitting.

## Main results

* `FurtherTheory.LagrangianFloer.FramedLagrangians.exists_isPerverseSheafOfPair_transport`: the
  perverse sheaves of the two splittings have the same cohomology.
-/

open Set FarTopology.SkeinFloer
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangians

universe u

section Homeomorph

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y)

/-- A homeomorphism gives an isomorphism of fundamental groups. -/
def groupEquiv (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  MulEquiv.ofBijective (FundamentalGroup.map (e : C(X, Y)) x)
    (FundamentalGroup.map_homeomorph_bijective e x)

/-- Inclusions of subsets commute with a homeomorphism of the ambient spaces. -/
theorem inclusionMap_groupEquiv {A B : Set X} {A' B' : Set Y} (hA : ∀ x, x ∈ A ↔ e x ∈ A')
    (hB : ∀ x, x ∈ B ↔ e x ∈ B') (h : A ⊆ B) (h' : A' ⊆ B') (z : A) (γ : FundamentalGroup A z) :
    inclusionMap h' _ (groupEquiv (e.subtype hA) z γ) =
      groupEquiv (e.subtype hB) _ (inclusionMap h z γ) := by
  induction γ using Quotient.ind
  rfl

end Homeomorph

/-- Tuples which factor through a group factor through every isomorphic one. -/
theorem factoringTuples_congr {g : ℕ} {π π' : Type u} [Group π] [Group π'] (P : π ≃* π')
    {ι : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π}
    {ι' : PresentedGroup ({Surface.surfaceRelator g} : Set (FreeGroup (Fin g ⊕ Fin g))) →* π'}
    (h : ∀ a, ι' a = P (ι a)) : factoringTuples ι' = factoringTuples ι := by
  ext y
  refine and_congr_right fun _ => ⟨fun ⟨ρ, hρ⟩ => ⟨ρ.comp P.toMonoidHom, fun s => ?_⟩,
    fun ⟨ρ, hρ⟩ => ⟨ρ.comp P.symm.toMonoidHom, fun s => ?_⟩⟩
  · simpa [h] using hρ s
  · simpa [h] using hρ s

/-- The perverse sheaves of a pair of Lagrangians on equal subsets have the same cohomology, if the
identifications of the subsets with the intersection invert the same injective map. -/
theorem exists_isPerverseSheafOfPair_of_eq (k : Type) [CommRing k] {n : ℕ} {A : LagrangianPair n}
    {V : Type} [TopologicalSpace V] {m : A.ambient → V} (hm : m.Injective) {S S' : Set V}
    (hS : S = S') {j : S → A.ambient} {j' : S' → A.ambient} (hj : IsIntersection A j)
    (hj' : IsIntersection A j') (h : ∀ x, m (j x) = x) (h' : ∀ x, m (j' x) = x)
    {K : CochainComplex.Plus ((TopCat.of S).Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k (X := TopCat.of S) hj K) :
    ∃ K' : CochainComplex.Plus ((TopCat.of S').Sheaf (ModuleCat.{0} k)),
      IsPerverseSheafOfPair k (X := TopCat.of S') hj' K' ∧
      ∀ i, Nonempty ((ClassicalLanglands.hypercohomology k (TopCat.of S) i).obj K ≃ₗ[k]
        (ClassicalLanglands.hypercohomology k (TopCat.of S') i).obj K') := by
  subst hS
  obtain rfl : j = j' := funext fun x => hm ((h x).trans (h' x).symm)
  exact ⟨K, hK, fun i => ⟨LinearEquiv.refl _ _⟩⟩

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] {g : ℕ}
  {U₀ U₁ : Set X} {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h) (e : X ≃ₜ Y)

/-- Framed Lagrangians of the image of a splitting under a homeomorphism, with the image of the base
point and of the standard generators. -/
def transport : FramedLagrangians (h.image e) :=
  have h₂ : ∀ x, x ∈ U₀ ∩ U₁ ↔ e x ∈ e '' U₀ ∩ e '' U₁ := fun _ =>
    and_congr e.injective.mem_set_image.symm e.injective.mem_set_image.symm
  ofGenerators (h.image e) (e.subtype h₂ ⟨L.basePoint, L.basePoint.2.1⟩)
    (L.generators.trans (groupEquiv (e.subtype h₂) _))

/-- A perverse sheaf of a splitting gives one of its image, with the same cohomology. -/
theorem exists_isPerverseSheafOfPair_transport (k : Type) [CommRing k]
    {K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k L.isIntersection K) :
    ∃ K' : CochainComplex.Plus ((L.transport e).intersection.Sheaf (ModuleCat.{0} k)),
      IsPerverseSheafOfPair k (L.transport e).isIntersection K' ∧
      ∀ i, Nonempty ((ClassicalLanglands.hypercohomology k L.intersection i).obj K ≃ₗ[k]
        (ClassicalLanglands.hypercohomology k (L.transport e).intersection i).obj K') := by
  have h₀ : ∀ x, x ∈ U₀ ↔ e x ∈ e '' U₀ := fun _ => e.injective.mem_set_image.symm
  have h₁ : ∀ x, x ∈ U₁ ↔ e x ∈ e '' U₁ := fun _ => e.injective.mem_set_image.symm
  have h₂ : ∀ x, x ∈ U₀ ∩ U₁ ↔ e x ∈ e '' U₀ ∩ e '' U₁ := fun x => and_congr (h₀ x) (h₁ x)
  have e₀ : factoringTuples ((inclusionMap inter_subset_left _).comp
      (L.transport e).generators.toMonoidHom) = factoringTuples ((inclusionMap inter_subset_left
        _).comp L.generators.toMonoidHom) :=
    factoringTuples_congr (groupEquiv (e.subtype h₀) ⟨L.basePoint, L.basePoint.2.1.1⟩)
      fun _ => inclusionMap_groupEquiv e h₂ h₀ inter_subset_left inter_subset_left _ _
  have e₁ : factoringTuples ((inclusionMap inter_subset_right _).comp
      (L.transport e).generators.toMonoidHom) = factoringTuples ((inclusionMap inter_subset_right
        _).comp L.generators.toMonoidHom) :=
    factoringTuples_congr (groupEquiv (e.subtype h₁) ⟨L.basePoint, L.basePoint.2.1.2⟩)
      fun _ => inclusionMap_groupEquiv e h₂ h₁ inter_subset_right inter_subset_right _ _
  obtain ⟨A, m, hm, hm', hf, hA₀, hA₁⟩ := exists_explicitPair h _ L.generators
  obtain ⟨j, hj, hmj, hL⟩ := L.exists_isPerverseSheafOfPair_explicit_iff hm hm' hf hA₀ hA₁
  obtain ⟨j', hj', hmj', hL'⟩ := (L.transport e).exists_isPerverseSheafOfPair_explicit_iff hm hm' hf
    (hA₀.trans (congrArg (m ⁻¹' ·) e₀.symm)) (hA₁.trans (congrArg (m ⁻¹' ·) e₁.symm))
  obtain ⟨K', hK', hH⟩ := exists_isPerverseSheafOfPair_of_eq k hm.isEmbedding.injective
    (congrArg₂ (· ∩ ·) e₀ e₁).symm hj hj' hmj hmj' ((hL k K).1 hK)
  exact ⟨K', (hL' k K').2 hK', hH⟩

end FurtherTheory.LagrangianFloer.FramedLagrangians

end
