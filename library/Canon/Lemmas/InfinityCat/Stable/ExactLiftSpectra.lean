import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Exact lifts along `Ω^∞`

Let `S` be a quasicategory with pullbacks whose spectrum objects form a stable `∞`-category.  A
map of two variables `e : T ⊗ W ⟶ S` out of stable `∞`-categories that carries, in each variable,
zero objects to terminal objects and pullback squares to pullback squares is `Ω^∞` of a map into
spectrum objects that preserves finite colimits in each variable.

See more: Lurie, *Higher algebra*, Corollary 1.4.2.23.

## Main result

* `InfinityFoundations.exists_exactLift_spectrumObjects`: the lift.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityFoundations

open InfinityCat (Band IsEquivalence)

variable {S T W : SSet.{u}}

/-- A map into spectrum diagrams out of a stable ∞-category that is terminal at zero objects and
keeps pullback squares, vertex by vertex, preserves finite colimits. -/
theorem isRightExact_of_evalAt [Quasicategory S] (hW : IsStableCategory W)
    (hD : IsStableCategory (spectrumDiagrams S : SSet.{u}))
    (k : W ⟶ (spectrumDiagrams S : SSet.{u}))
    (hzero : ∀ j z, IsZeroVertex W z →
      IsHomTerminal S ((k ≫ (spectrumDiagrams S).ι ≫ evalAt S j).app _ z))
    (hpb : ∀ j (w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W),
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPullbackSquare
          ((unitSquareTriangle 0 1).map (w ≫ k ≫ (spectrumDiagrams S).ι ≫ evalAt S j))
          ((unitSquareTriangle 1 0).map (w ≫ k ≫ (spectrumDiagrams S).ι ≫ evalAt S j))) :
    SSet.IsRightExact k := by
  have := hD.quasicategory
  refine InfinityCat.isRightExact_of_map_pullbackSquares hW hD k (fun z hz => ?_) fun w hw =>
    isPullbackSquare_spectrumDiagrams_of_evalAt _ fun j => by
      rw [Category.assoc]
      exact hpb j w hw
  refine InfinityCat.isStronglyInitial_of_isHomInitial (isZeroVertex_of_isHomTerminal hD
    ((InfinityCat.isStronglyFinal_iff_isHomTerminal _).1 ?_)).1
  exact InfinityCat.isStronglyFinal_fullSubcomplex_of_app _ _ fun j =>
    (InfinityCat.isStronglyFinal_iff_isHomTerminal _).2 (by
      rw [← evalAt_app_eq_homOfVertex_app]
      exact hzero j z hz)

variable [Quasicategory S]

/-- **Families of left exact maps lift along `Ω^∞` to families of exact maps.** -/
theorem exists_exactLift_spectrumObjects
    (hS : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ S, ∃ (c : (Λ[2, 2] : SSet.{u}) ⊗ Δ[1] ⟶ S) (y : S _⦋0⦌),
      ι₁ ≫ c = p ∧ ι₀ ≫ c = const y ∧ InfinityCat.IsFinalCone c y)
    (hSp : IsStableCategory (spectra.objects (pointedObjectCategory S : SSet.{u}) : SSet.{u}))
    (hT : IsStableCategory T) (hW : IsStableCategory W) (e : T ⊗ W ⟶ S)
    (hzeroW : ∀ (t : T _⦋0⦌) (z : W _⦋0⦌), IsZeroVertex W z →
      IsHomTerminal S (e.app _ (t, z)))
    (hpbW : ∀ (t : T _⦋0⦌) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ W),
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (SSet.const t) (𝟙 W) ≫ e))
          ((unitSquareTriangle 1 0).map (z ≫ lift (SSet.const t) (𝟙 W) ≫ e)))
    (hzeroT : ∀ (z : T _⦋0⦌) (w : W _⦋0⦌), IsZeroVertex T z →
      IsHomTerminal S (e.app _ (z, w)))
    (hpbT : ∀ (w : W _⦋0⦌) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ T),
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
        IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (𝟙 T) (SSet.const w) ≫ e))
          ((unitSquareTriangle 1 0).map (z ≫ lift (𝟙 T) (SSet.const w) ≫ e))) :
    ∃ m : T ⊗ W ⟶ (spectra.objects (pointedObjectCategory S : SSet.{u}) : SSet.{u}),
      m ≫ spectrumObjectsOmegaInfinity (pointedObjectCategory S : SSet.{u}) ≫
          pointedObjectCategory.forget S = e ∧
        (∀ t, SSet.IsRightExact (lift (SSet.const t) (𝟙 W) ≫ m)) ∧
        ∀ w, SSet.IsRightExact (lift (𝟙 T) (SSet.const w) ≫ m) := by
  obtain ⟨k, F, hk, hF, hkj⟩ := exists_exactLift hW e hzeroW hpbW
  obtain ⟨ψ, hψ, hψlift⟩ := exists_map_spectrumObjects hS
  have := hSp.quasicategory
  have : Quasicategory (spectrumDiagrams S : SSet.{u}) :=
    inferInstanceAs (Quasicategory (InfinityCat.fullSubcomplex _ _ : SSet.{u}))
  have hψe : IsEquivalence ψ := InfinityCat.isEquivalence_of_trivialFibration ψ hψlift
  obtain ⟨-, -, G, h₁, h₂⟩ := id hψe
  have hD : IsStableCategory (spectrumDiagrams S : SSet.{u}) :=
    InfinityCat.isStableCategory_of_isEquivalence (F := G)
      ⟨inferInstance, inferInstance, ψ, h₂.symm, h₁.symm⟩ hSp
  have hψex : ∀ {X : SSet.{u}}, IsStableCategory X → ∀ g : X ⟶ (spectrumDiagrams S : SSet.{u}),
      SSet.IsRightExact g → SSet.IsRightExact (g ≫ ψ) := fun hX g hg =>
    InfinityCat.isRightExact_of_map_pullbackSquares hX hSp _
      (fun z hz => InfinityCat.isStronglyInitial_of_isHomInitial (hψe.isZeroVertex_app
        (InfinityCat.isZeroVertex_app_of_isRightExact hX hD hg hz)).1)
      fun z hz => by
        rw [← Category.assoc]
        exact (hψe.isPullbackSquare_comp_iff _).2
          (InfinityCat.isPullbackSquare_comp_of_isRightExact hX hD hg z hz)
  refine ⟨k ≫ ψ, ?_, fun t => ?_, fun w => ?_⟩
  · refine Eq.trans ?_ hk
    rw [← hψ]
    rfl
  · rw [← Category.assoc]
    refine hψex hW _ (isRightExact_of_evalAt hW hD _ (fun j z hz => ?_) fun j z hz => ?_)
    · rw [Category.assoc, hkj]
      change IsHomTerminal S (e.app _ ((SSet.const (X := W) t).app _ z, (F j).app _ z))
      rw [SSet.const_app_vertex]
      exact hzeroW t _ (InfinityCat.isZeroVertex_app_of_isRightExact hW hW (hF j) hz)
    · have h := hpbW t _ (InfinityCat.isPullbackSquare_comp_of_isRightExact hW hW (hF j) z hz)
      rw [Category.assoc, hkj, lift_whiskerLeft_assoc, Category.id_comp]
      rwa [Category.assoc, comp_lift_assoc, SSet.comp_const, Category.comp_id] at h
  · rw [← Category.assoc]
    refine hψex hT _ (isRightExact_of_evalAt hT hD _ (fun j z hz => ?_) fun j z hz => ?_)
    · rw [Category.assoc, hkj]
      exact hzeroT z _ hz
    · have h := hpbT ((F j).app _ w) z hz
      rw [Category.assoc, hkj, lift_whiskerLeft_assoc]
      rwa [SSet.const_comp]

end InfinityFoundations
