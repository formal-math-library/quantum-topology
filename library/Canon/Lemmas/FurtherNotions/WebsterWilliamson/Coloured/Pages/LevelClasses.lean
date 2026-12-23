import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.WordMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.TheoryMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WeightedImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WordTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RegularCohomology

/-!
# The cohomology of the pieces of a coloured diagram

Let the cohomology of the pieces of the weight filtration of the sheaf of a coloured diagram be
isomorphic to the parts of one degree of the cohomology of the closed webs. If the isomorphisms
respect the maps of the letters up to units, then there are such isomorphisms between the parts of
one weight that respect them.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adicPiece k F ℓ I`: the pieces over the `ℓ`-adic integers.
* `FurtherNotions.WebsterWilliamson.IsLevelClasses`: the isomorphisms.

## Main results

* `FurtherNotions.WebsterWilliamson.IsLevelClasses.exists_weightMap`: the parts of one weight.
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack Charts

universe w

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {μ : Fin n → ℕ} {w : List (Fin (n - 1) × Bool)}

/-- Units for the letters and their levels are quotients of units for the levels. -/
theorem exists_levelUnit {R : Type*} [CommRing R] (u : Fin w.length → ℕ → Rˣ) :
    ∃ r : Levels μ w → Rˣ, ∀ t I J, I.IsStep t J → r J * u t (I t) = r I := by
  refine ⟨fun I ↦ ∏ t, ∏ i ∈ Finset.range (I t), if w[t].2 then u t (i + 1) else (u t i)⁻¹,
    fun t I J h ↦ ?_⟩
  rw [Levels.IsStep] at h
  dsimp only
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t),
    ← Finset.mul_prod_erase (Finset.univ : Finset (Fin w.length)) _ (Finset.mem_univ t),
    mul_right_comm]
  have key : ∀ s ≠ t, (I s : ℕ) = J s := by
    split_ifs at h
    exacts [h.2, fun s hs ↦ (h.2 s hs).symm]
  congr 1
  · split_ifs at h ⊢ with hw
    · rw [h.1, Finset.prod_range_succ]
    · rw [h.1, Finset.prod_range_succ, inv_mul_cancel_right]
  · exact Finset.prod_congr rfl fun s hs ↦ by rw [key s (Finset.ne_of_mem_erase hs)]

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) (hN : ClosedBaseChange (∑ r, μ r) k F ℓ) {b j : ℤ} {ε : ℕ}
  (hε : ε ≤ 1)

variable (k F ℓ) in
/-- The pieces of the weight filtration of the sheaf of a coloured diagram, over the `ℓ`-adic
integers. -/
abbrev adicPiece (I : Levels μ w) : WeilComplex ((colouredWeb μ w).stack k) F ℓ :=
  levelImage k F ℓ (injective_letterCorner μ w) (letterSign w) fun t ↦ I t

/-- The maps of the letters between the pieces. -/
abbrev adicArrow (t : Fin w.length) (I J : Levels μ w) : adicPiece k F ℓ I ⟶ adicPiece k F ℓ J :=
  letterArrow (injective_letterCorner μ w) _ c (letterCorner_edge_col μ w) hN t _ _

/-- Isomorphisms from the cohomology of the pieces of the weight filtration to the parts of one
degree of the cohomology of the closed webs. They commute with the Frobenius automorphism, and up to
units with the maps of the letters. -/
structure IsLevelClasses (φ : ∀ I : Levels μ w,
      ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf _ F ℓ))
        (DerivedCategory.Plus.ι.obj (adicPiece k F ℓ I)) j →ₗ[ℤ_[ℓ]]
          (c.flagTheory b hε).H ((LevelWebs.closed.web I).stack k))
    (u : Fin w.length → ℕ → ℤ_[ℓ]ˣ) : Prop where
  injective I : Function.Injective (φ I)
  range_eq I : LinearMap.range (φ I) = (c.grading b hε ε).piece _
    (j - ∑ t, (I t : ℤ) * (I t - letterSign w t))
  apply_frobenius I (x) : φ I ((DerivedCategory.singleFunctor _ 0).map (regularEnd F ℓ _) ≫ x) =
    (c.frobenius b hε).app _ (φ I x)
  apply_letterArrow t I J (x) :
    φ J (x ≫ (DerivedCategory.Plus.ι.map (adicArrow c hN t I J))⟦j⟧' ) =
      u t (I t) • LevelWebs.closed.letterMap (c.coordinateImage b hε).pivotImage t I J (φ I x)

variable {c hN hε}

/-- There are isomorphisms between the parts of one weight that respect the maps of the letters. -/
theorem IsLevelClasses.exists_weightMap {φ : ∀ I : Levels μ w,
      ShiftedHom ((DerivedCategory.singleFunctor _ 0).obj (regularSheaf _ F ℓ))
        (DerivedCategory.Plus.ι.obj (adicPiece k F ℓ I)) j →ₗ[ℤ_[ℓ]]
          (c.flagTheory b hε).H ((LevelWebs.closed.web I).stack k)}
    {u : Fin w.length → ℕ → ℤ_[ℓ]ˣ} (h : IsLevelClasses c hN hε φ u) (K : Type) [Field K]
    [CharZero K] [Algebra ℤ_[ℓ] K] (v a : ℤ) :
    ∃ ψ : ∀ I : Levels μ w, regularPart K (adicPiece k F ℓ I) j v →ₗ[K]
      (c.weightTheory b hε K v).H ((LevelWebs.closed.web I).stack k),
    (∀ I, Function.Injective (ψ I)) ∧
    (∀ I, LinearMap.range (ψ I) = (c.weightGrading b hε K v a).piece _
      (j + a - ε - ∑ t, (I t : ℤ) * (I t - letterSign w t))) ∧
    ∀ t I J x, ψ J ((regularWeightCohomology _ F ℓ K j v).map (adicArrow c hN t I J) x) =
      LevelWebs.closed.letterMap (c.weightPivotImage b K hε v) t I J (ψ I x) := by
  obtain ⟨r, hr⟩ := exists_levelUnit u
  let e (I : Levels μ w) := φ I ∘ₗ (LinearEquiv.smulOfUnit (r I)).toLinearMap
  have he' (I) (x) : e I x = (r I : ℤ_[ℓ]) • φ I x := map_smul (φ I) (r I : ℤ_[ℓ]) x
  have he (t I J) (x) : e J (x ≫ (DerivedCategory.Plus.ι.map (adicArrow c hN t I J))⟦j⟧' ) =
      LevelWebs.closed.letterMap (c.coordinateImage b hε).pivotImage t I J (e I x) := by
    refine (he' J _).trans (.trans ?_ (congrArg _ (he' I x)).symm)
    refine (congrArg _ (h.apply_letterArrow t I J x)).trans (.trans ?_ (map_smul _ _ _).symm)
    by_cases hs : I.IsStep t J
    · rw [← hr t I J hs, Units.val_mul, mul_smul, Units.smul_def]
    · have h₀ : LevelWebs.closed.letterMap (c.coordinateImage b hε).pivotImage t I J = 0 := by
        rw [Levels.IsStep] at hs
        unfold LevelWebs.letterMap letterMap
        split_ifs at hs ⊢ <;> simp_all
      simp [h₀]
  have key (I : Levels μ w) := FlagTheory.exists_partMap K (fun _ _ _ ↦ c.frobenius_app_mem b hε)
    (G := c.grading b hε a) (φ := c.frobenius b hε) (ψ := e I) (Φ := Linear.leftComp ℤ_[ℓ] _
      ((DerivedCategory.singleFunctor _ 0).map (regularEnd F ℓ _)))
    (p := j + a - ε - ∑ t, (I t : ℤ) * (I t - letterSign w t))
    ((h.injective I).comp (LinearEquiv.injective _)) ?_ (fun x ↦ ?_)
    {α | IsWeilNumber (Nat.card k) v α}
  · choose ψ hψ hi hr using key
    refine ⟨ψ, hi, hr, fun t I J x ↦ Subtype.ext ((hψ J _).trans ?_)⟩
    refine (baseChange_apply_apply (K := K) (he t I J) x.1).trans ?_
    refine (congrArg _ (hψ I x).symm).trans ?_
    refine (FlagTheory.letterMap_baseChange _ K _ t I J _).symm.trans ?_
    exact (FlagTheory.coe_letterMap_part _ (fun _ hp ↦ FlagTheory.PivotImage.baseChange_push_app
      (FlagTheory.CoordinateImage.pivotPush_app (c.push_frobenius hε) hp) K) _ t I J (ψ I x)).symm
  · refine (LinearEquiv.range_comp _ _).trans ((h.range_eq I).trans ?_)
    refine Submodule.ext fun x ↦ forall_congr' fun n ↦ imp_congr_left (not_congr ?_)
    dsimp only
    omega
  · refine (he' I _).trans (.trans ?_ (congrArg _ (he' I x)).symm)
    exact (congrArg _ (h.apply_frobenius I x)).trans (map_smul _ (r I : ℤ_[ℓ]) _).symm

end FurtherNotions.WebsterWilliamson
