/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.FullInduction
import Canon.OblomkovRozansky.Proofs.BraidToSheaf

/-!
# The sheaf of a braid from the crossings by the direct image

The construction of the sheaf of a braid works word for word for the crossings `Ind_{i,i+1}(C_±)`
with `Ind_{i,i+1}(F) = ind(C_∥ ⊠ F ⊠ C_∥)`, where `ind` is the direct image of sheaves, with any
character for which the straight strands go to the straight strands.  These crossings differ from
`strandCrossing` by one character of the first copy of the Borel subgroup and its inverse on the
second copy.

## Main definitions

* `FurtherNotions.OblomkovRozansky.HasBraidSheaves`: what `OblomkovRozansky.braid_to_sheaf` says of its
  crossings.

## Main results

* `FurtherNotions.OblomkovRozansky.braid_to_sheaf_fullInclusion`: the crossings by the direct image of
  the spaces `𝒳_2°`.
* `FurtherNotions.OblomkovRozansky.braid_to_sheaf_directInclusion`: those of the reduced spaces.
* `FurtherNotions.OblomkovRozansky.braid_to_sheaf_of_balancedTwist`: all crossings that differ from
  `strandCrossing` by such a character.
-/

noncomputable section

open CategoryTheory MonoidalCategory MatrixFactorization Braid FurtherTheory
open EquivariantFactorization OblomkovRozansky

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}
  {D : Fin (n - 1) → Bool → MixedFactorization (configurationSpace n 2) (potential n)}

variable (D) in
/-- The crossings `D i s` give the sheaves of braids.  Convolution makes `MF_n` a monoidal category.
The crossings belong to it up to isomorphism, `D i true` and `D i false` are inverse to each other,
and they satisfy the relations of the braid group.  So every braid has a class in `MF_n`, that of
the product of the crossings in any of its words, and a complex on the free flag Hilbert scheme.
These are the words of `OblomkovRozansky.braid_to_sheaf` for `strandCrossing`. -/
def HasBraidSheaves : Prop :=
  let MF := EquivariantHomotopyCategory (configurationSpace n 2) (potential n) (split := false)
  let ι : MF ⥤ LargeHomotopyCategory (configurationSpace n 2) (potential n) (split := false) :=
    ObjectProperty.ι _
  ∃ (_ : MonoidalCategory MF) (C : Fin (n - 1) → Bool → MF),
    Nonempty (tensor MF ⋙ ι ≅ ι.prod ι ⋙ convolution n) ∧
    (∀ i s, Nonempty (ι.obj (C i s) ≅ (Quotient.functor _).obj (D i s))) ∧
    (∀ i, Nonempty (C i true ⊗ C i false ≅ 𝟙_ MF) ∧ Nonempty (C i false ⊗ C i true ≅ 𝟙_ MF)) ∧
    (∀ i j : Fin (n - 1), (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
      Nonempty (C i true ⊗ C j true ≅ C j true ⊗ C i true)) ∧
    (∀ i j : Fin (n - 1), i.val + 1 = j.val →
      Nonempty (C i true ⊗ C j true ⊗ C i true ≅ C j true ⊗ C i true ⊗ C j true)) ∧
    ∃ B : BraidGroup n →* Skeleton MF,
      (∀ w : List (Fin (n - 1) × Bool), B (BraidGroup.mk n (FreeGroup.mk w)) =
        (w.map fun a => toSkeleton (C a.1 a.2)).prod) ∧
      ∃ S : BraidGroup n → DerivedCategory n, ∀ β X, toSkeleton X = B β →
        Nonempty ((closureFunctor n).obj (ι.obj X) ≅ S β)

/-- The crossings `strandCrossing` give the sheaves of braids. -/
theorem hasBraidSheaves_strandCrossing (hn : 1 ≤ n) : HasBraidSheaves (strandCrossing (n := n)) :=
  braid_to_sheaf_proved n hn

/-- So do all crossings `D i s` that are `strandCrossing i s`, twisted by `⟨a, -a⟩` for one
character `a` of `B`. -/
theorem braid_to_sheaf_of_balancedTwist (hn : 1 ≤ n) {a : Fin n → ℤ}
    (hD : ∀ i s, Nonempty ((homotopyClass n).obj (D i s) ≅
      (homotopyClass n).obj ((strandCrossing i s).twist (balancedCharacter _ a 0 1)))) :
    HasBraidSheaves D := by
  unfold HasBraidSheaves
  intro MF ι
  obtain ⟨M, C, ⟨τ⟩, hC, hinv, hfar, hcub, B, hB, S, hS⟩ := hasBraidSheaves_strandCrossing hn
  have : ι.Full := ObjectProperty.full_ι _
  have : ι.Faithful := ObjectProperty.faithful_ι _
  let χ := balancedCharacter (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) a (0 : Fin 2) 1
  -- the twist keeps the rank, the convolution and the unit
  let T : MF ⥤ MF := ObjectProperty.lift _ (ι ⋙ twistHomotopyFunctor χ) fun X => X.2
  let μ (X Y : MF) : T.obj (X ⊗ Y) ≅ T.obj X ⊗ T.obj Y :=
    ι.preimageIso ((twistHomotopyFunctor χ).mapIso (τ.app (X, Y)) ≪≫
      ((homotopyClass n).mapIso (convolutionBalancedTwist (ι.obj X).as (ι.obj Y).as a).iso).symm ≪≫
        (τ.app (T.obj X, T.obj Y)).symm)
  obtain ⟨ε⟩ : Nonempty (T.obj (𝟙_ MF) ≅ 𝟙_ MF) := by
    have hU := isUnitFactorization_unitMatrixFactorization n
    let U : MF := ⟨(homotopyClass n).obj (unitMatrixFactorization n), .of_basis hU.choose⟩
    obtain ⟨r⟩ := hU.nonempty_rightUnitor
    obtain ⟨t⟩ := nonempty_twist_unitMatrixFactorization (balancedCharacter_char (n := n) a 0 1)
    let e : 𝟙_ MF ≅ U :=
      ι.preimageIso ((r.app (ι.obj (𝟙_ MF))).symm ≪≫ (τ.app (𝟙_ MF, U)).symm ≪≫ ι.mapIso (λ_ U))
    exact ⟨T.mapIso e ≪≫ ι.preimageIso (Y := U) t ≪≫ e.symm⟩
  let f : Skeleton MF →* Skeleton MF :=
    { toFun := T.mapSkeleton.obj
      map_one' := (T.mapSkeleton_obj_toSkeleton _).trans (congr_toSkeleton_of_iso ε)
      map_mul' := fun x y => by
        obtain ⟨X, rfl⟩ := Quotient.exists_rep x
        obtain ⟨Y, rfl⟩ := Quotient.exists_rep y
        rw [← Skeleton.toSkeleton_tensorObj, T.mapSkeleton_obj_toSkeleton,
          T.mapSkeleton_obj_toSkeleton, T.mapSkeleton_obj_toSkeleton,
          ← Skeleton.toSkeleton_tensorObj]
        exact congr_toSkeleton_of_iso (μ X Y) }
  refine ⟨M, fun i s => T.obj (C i s), ⟨τ⟩, fun i s => ?_,
    fun i => ⟨(hinv i).1.map fun g => (μ _ _).symm ≪≫ T.mapIso g ≪≫ ε,
      (hinv i).2.map fun g => (μ _ _).symm ≪≫ T.mapIso g ≪≫ ε⟩,
    fun i j h => (hfar i j h).map fun g => (μ _ _).symm ≪≫ T.mapIso g ≪≫ μ _ _,
    fun i j h => (hcub i j h).map fun g => (Iso.refl _ ⊗ᵢ (μ _ _).symm) ≪≫ (μ _ _).symm ≪≫
      T.mapIso g ≪≫ μ _ _ ≪≫ (Iso.refl _ ⊗ᵢ μ _ _), f.comp B, fun w => ?_, S, fun β X h => ?_⟩
  · obtain ⟨e⟩ := hC i s
    exact (hD i s).map fun d => (twistHomotopyFunctor χ).mapIso e ≪≫ d.symm
  · rw [MonoidHom.comp_apply, hB, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => T.mapSkeleton_obj_toSkeleton _)
  · have hY := toSkeleton_fromSkeleton_obj (B β)
    obtain ⟨e⟩ := toSkeleton_eq_toSkeleton_iff.1 (h.trans
      ((congrArg f hY.symm).trans (T.mapSkeleton_obj_toSkeleton _)))
    obtain ⟨s⟩ := hS β _ hY
    obtain ⟨t⟩ := nonempty_closureFunctor_balancedTwist (ι.obj ((fromSkeleton MF).obj (B β))).as a
    exact ⟨(closureFunctor n).mapIso (ι.mapIso e) ≪≫ t ≪≫ s⟩

/-- **The sheaf of a braid from the crossings by the direct image.**  Let `J i` be the inclusion
functor `F ↦ ind(C_∥ ⊠ F ⊠ C_∥)` of the strands `i` and `i + 1` by the direct image of the spaces
`𝒳_2°`, with any character for which the straight strands go to the straight strands.  The crossings
`Ind_{i,i+1}(C_±)` that `J i` gives have all the properties of those of
`OblomkovRozansky.braid_to_sheaf`. -/
theorem braid_to_sheaf_fullInclusion (hn : 1 ≤ n)
    (J : ∀ i : Fin (n - 1), FullInclusion (strands_le i)) :
    HasBraidSheaves fun i => (J i).crossing :=
  braid_to_sheaf_of_balancedTwist hn (exists_fullCrossing_iso J).choose_spec

/-- The same for the direct image of the reduced spaces. -/
theorem braid_to_sheaf_directInclusion (hn : 1 ≤ n) (J : ∀ i : Fin (n - 1), DirectInclusion i) :
    HasBraidSheaves fun i => (J i).crossing :=
  braid_to_sheaf_of_balancedTwist hn (exists_crossing_iso J).choose_spec

end FurtherNotions.OblomkovRozansky

end
