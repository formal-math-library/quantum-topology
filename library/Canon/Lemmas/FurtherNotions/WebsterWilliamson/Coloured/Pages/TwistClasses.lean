import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.DegreeMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LevelClasses

/-!
# The cohomology of the pieces as classes of the closed webs

Let the maps from a shift of the regular sheaf to the pieces of the weight filtration of the sheaf
of a coloured diagram be the maps to twists of the constant sheaves of the closed webs. Then the
cohomology of the pieces is the part of one degree of the cohomology of the closed webs.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isLevelClasses`
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Charts

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section Degree

variable {R : Type*} [CommRing R] (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A]
  [Linear R A] {τ ι : Type*} {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
  {P : A} (e : P ⟶ P) {X : ι → Plus A} (f : τ → ∀ i i', X i ⟶ X i') (Φ : ∀ i, H i → H i)
  (L : τ → ∀ i i', H i → H i') (j : ℤ) (G : ∀ i, Submodule R (H i))

/-- The maps of degree `j` from an object to several complexes are submodules of given modules. This
is compatible with an endomorphism of the object and with maps between the complexes. -/
def HasDegreeClasses : Prop :=
  ∃ φ : ∀ i, ShiftedHom ((singleFunctor A 0).obj P) (Plus.ι.obj (X i)) j →ₗ[R] H i,
    (∀ i, Function.Injective (φ i)) ∧ (∀ i, LinearMap.range (φ i) = G i) ∧
      (∀ i x, φ i ((singleFunctor A 0).map e ≫ x) = Φ i (φ i x)) ∧
        ∀ t i i' x, φ i' (x ≫ (shiftFunctor _ j).map (Plus.ι.map (f t i i'))) = L t i i' (φ i x)

variable {A e f Φ L j G} in
/-- The same for the maps from a shift of the object. -/
theorem HasDegreeClasses.of_shift {s : ℤ} (hj : s + j = 0)
    {φ : ∀ i, (((Plus.singleFunctor A 0).obj P)⟦s⟧ ⟶ X i) →ₗ[R] H i}
    (h₁ : ∀ i, Function.Injective (φ i)) (h₂ : ∀ i, LinearMap.range (φ i) = G i)
    (h₃ : ∀ i x, φ i (((Plus.singleFunctor A 0).map e)⟦s⟧' ≫ x) = Φ i (φ i x))
    (h₄ : ∀ t i i' x, φ i' (x ≫ f t i i') = L t i i' (φ i x)) :
    HasDegreeClasses A e f Φ L j G := by
  refine ⟨fun i ↦ φ i ∘ₗ (degreeEquiv R hj).symm.toLinearMap, fun i ↦
    (h₁ i).comp (LinearEquiv.injective _), fun i ↦ (LinearEquiv.range_comp _ _).trans (h₂ i),
    fun i x ↦ ?_, fun t i i' x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (degreeEquiv R hj).surjective x
    rw [← degreeEquiv_map_comp]
    simp [h₃]
  · obtain ⟨y, rfl⟩ := (degreeEquiv R hj).surjective x
    rw [← degreeEquiv_comp]
    simp [h₄]

end Degree

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k]
  {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ}
  [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {c : ChernClasses.{w} k F ℓ} {hN : ClosedBaseChange (∑ r, μ r) k F ℓ} {b s j : ℤ} {ε : ℕ}
  {hε : ε ≤ 1} (hs : s + ε = 2 * b) (hj : s + j = 0) {T : Levels μ w → ℤ}
  (hT : ∀ I, 2 * T I = -∑ t, (I t : ℤ) * (I t - letterSign w t))
  (ψ : ∀ I : Levels μ w, (regularShift F ℓ _ s ⟶ adicPiece k F ℓ I) ≃ₗ[ℤ_[ℓ]]
    (regularShift F ℓ ((LevelWebs.closed.web I).stack k) s ⟶ constantTwist F ℓ _ (T I)))

include hs hj hT ψ

/-- **The cohomology of the pieces of a coloured diagram is a part of the cohomology of the closed
webs**, if the maps from the regular sheaf are. -/
theorem exists_isLevelClasses (u : Fin w.length → ℕ → ℤ_[ℓ]ˣ)
    (hψ : ∀ I x, ψ I (regularShiftEnd F ℓ _ s ≫ x) = regularShiftEnd F ℓ _ s ≫ ψ I x)
    (hu : ∀ t I J x, sumClass hs (T J) (ψ J (x ≫ adicArrow c hN t I J)) =
      u t (I t) • LevelWebs.closed.letterMap (c.coordinateImage b hε).pivotImage t I J
        (sumClass hs (T I) (ψ I x))) :
    ∃ φ, IsLevelClasses c hN hε (b := b) (j := j) φ u := by
  let φ (I : Levels μ w) : (regularShift F ℓ _ s ⟶ adicPiece k F ℓ I) →ₗ[ℤ_[ℓ]]
      (c.flagTheory b hε).H ((LevelWebs.closed.web I).stack k) :=
    { toFun x := sumClass hs (T I) (ψ I x)
      map_add' x y := by rw [map_add, map_add]; rfl
      map_smul' r x := by rw [map_smul, sumClass_smul]; rfl }
  have key : HasDegreeClasses (R := ℤ_[ℓ]) (Sheaf (etaleTopology ((colouredWeb μ w).stack k) F)
      (ModuleCat.{0} ℤ_[ℓ])) (X := fun I ↦ adicPiece k F ℓ I) (regularEnd F ℓ _)
      (fun t I J ↦ adicArrow c hN t I J) (fun I ↦ (c.frobenius b hε).app _)
      (fun t I J x ↦ u t (I t) • LevelWebs.closed.letterMap
        (c.coordinateImage b hε).pivotImage t I J x) j fun I ↦ (c.grading b hε ε).piece _
          (j - ∑ t, (I t : ℤ) * (I t - letterSign w t)) := by
    refine .of_shift hj (φ := φ) (fun I ↦ (injective_sumClass hs hε).comp (ψ I).injective)
      (fun I ↦ Submodule.ext fun z ↦ ?_) (fun I x ↦ (congrArg (sumClass hs (T I)) (hψ I x)).trans
        (sumClass_regularShiftEnd hs _)) hu
    have h₁ (n : ℕ) : b + n = T I ↔
        2 * (n : ℤ) + ε = j - ∑ t, (I t : ℤ) * (I t - letterSign w t) := by have := hT I; omega
    refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨x, rfl⟩ n hn
      exact sumClass_apply_of_ne hs _ fun h ↦ hn ((h₁ n).1 h)
    · obtain ⟨y, hy⟩ := exists_sumClass_eq hs (b := T I) (z := z) fun n hn ↦
        hz n fun h ↦ hn ((h₁ n).2 h)
      exact ⟨(ψ I).symm y, (congrArg (sumClass hs (T I)) ((ψ I).apply_symm_apply y)).trans hy⟩
  have key' : HasDegreeClasses (R := ℤ_[ℓ]) (WeilSheaf ((colouredWeb μ w).stack k) F ℤ_[ℓ])
      (X := fun I ↦ adicPiece k F ℓ I) (regularEnd F ℓ _)
      (fun t I J ↦ adicArrow c hN t I J) (fun I ↦ (c.frobenius b hε).app _)
      (fun t I J x ↦ u t (I t) • LevelWebs.closed.letterMap
        (c.coordinateImage b hε).pivotImage t I J x) j fun I ↦ (c.grading b hε ε).piece _
          (j - ∑ t, (I t : ℤ) * (I t - letterSign w t)) := key
  obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := key'
  exact ⟨φ, h₁, h₂, h₃, h₄⟩

end FurtherNotions.WebsterWilliamson
