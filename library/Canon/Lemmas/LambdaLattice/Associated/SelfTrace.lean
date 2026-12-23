import Canon.Lemmas.LambdaLattice.Associated.SelfSide

/-!
# Traces and Jones elements for a monoidal category acting on itself

For a monoidal category `C` acting on itself, the identifications `TensorCat.toSelfEnd X Y j` of
the endomorphisms of the alternating products carry the partial traces `altPartialTrace`, the
iterated traces `altTrace` and the elements `R ∘ R†` of `Canon.LambdaLattice.Associated`,
formed with the families `selfCup R̄` and `selfCap R`, to `selfPartialTrace`, `selfTrace` and
`selfCupAt R̄ R j† ≫ selfCupAt R̄ R j`, written with the tensor product of `C` alone.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] {X Y : C}

/-- The partial trace over the factor in position `j + 2`, of an endomorphism `f` of
`F y` for the factor `F` in position `j + 1`, read in `C`: conjugation of
`f ▷ selfFactor X Y (j + 1)` by the morphism that inserts `selfCoev R̄ R j` on the right. -/
theorem sideId_map_partialTrace (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ)
    (y : Side C C (altSide j))
    (f : (altFactor C X (selfConj C Y) j).obj y ⟶ (altFactor C X (selfConj C Y) j).obj y) :
    (sideId C (altSide j)).map ((altCup (selfCup Rbar) (selfCap R) j).app y ≫
        (altFactor C X (selfConj C Y) (j + 1)).map f ≫
          dagger ((altCup (selfCup Rbar) (selfCap R) j).app y)) =
      ((ρ_ _).inv ≫ (sideId C (altSide j)).obj y ◁ selfCoev Rbar R j ≫ (α_ _ _ _).inv) ≫
        (eqToHom (sideId_obj_altFactor X Y j y).symm ≫ (sideId C (altSide (j + 1))).map f ≫
          eqToHom (sideId_obj_altFactor X Y j y)) ▷ selfFactor X Y (j + 1) ≫
        dagger ((ρ_ _).inv ≫ (sideId C (altSide j)).obj y ◁ selfCoev Rbar R j ≫
          (α_ _ _ _).inv) := by
  rw [Functor.map_comp, Functor.map_comp, sideId_map_dagger, sideId_map_altCup]
  have h := sideId_map_altFactor X Y (j + 1) f
  rw [h]
  simp [dagger_comp, dagger_eqToHom, eqToHom_whiskerRight]

/-- The partial trace over the factor in position `j + 2`, read in `C` along equalities of
objects `y = a` and `F y = a ⊗ selfFactor X Y j`. -/
theorem eqToHom_comp_sideId_map_partialTrace (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ)
    (y : Side C C (altSide j)) {a : C} (h : (sideId C (altSide j)).obj y = a)
    (h' : (sideId C (altSide (j + 1))).obj ((altFactor C X (selfConj C Y) j).obj y) =
      a ⊗ selfFactor X Y j)
    (f : (altFactor C X (selfConj C Y) j).obj y ⟶ (altFactor C X (selfConj C Y) j).obj y) :
    eqToHom h.symm ≫ (sideId C (altSide j)).map ((altCup (selfCup Rbar) (selfCap R) j).app y ≫
        (altFactor C X (selfConj C Y) (j + 1)).map f ≫
          dagger ((altCup (selfCup Rbar) (selfCap R) j).app y)) ≫ eqToHom h =
      ((ρ_ a).inv ≫ a ◁ selfCoev Rbar R j ≫ (α_ _ _ _).inv) ≫
        (eqToHom h'.symm ≫ (sideId C (altSide (j + 1))).map f ≫ eqToHom h') ▷
          selfFactor X Y (j + 1) ≫
        dagger ((ρ_ a).inv ≫ a ◁ selfCoev Rbar R j ≫ (α_ _ _ _).inv) := by
  subst h
  rw [sideId_map_partialTrace]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- Under the identifications `toSelfEnd`, the partial trace over the last factor of the
alternating product of `j + 1` factors is `selfPartialTrace R̄ R j`. -/
theorem toSelfEnd_altPartialTrace (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ)
    (f : End (altObj C X (selfConj C Y) (j + 1))) :
    toSelfEnd X Y j (altPartialTrace (selfCup Rbar) (selfCap R) j f) =
      selfPartialTrace Rbar R j (toSelfEnd X Y (j + 1) f) :=
  eqToHom_comp_sideId_map_partialTrace Rbar R j (altObj C X (selfConj C Y) j)
    (sideId_obj_altObj X Y j) (sideId_obj_altObj X Y (j + 1)) f

/-- Under the identifications `toSelfEnd`, the iterated partial trace of the alternating
product of `j` factors is `selfTrace R̄ R j`. -/
theorem altTrace_eq_selfTrace (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ)
    (f : End (altObj C X (selfConj C Y) j)) :
    altTrace (selfCup Rbar) (selfCap R) j f = selfTrace Rbar R j (toSelfEnd X Y j f) := by
  induction j with
  | zero =>
    change f = 𝟙 _ ≫ f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
  | succ j ih =>
    change altTrace (selfCup Rbar) (selfCap R) j (altPartialTrace (selfCup Rbar) (selfCap R) j f) =
      selfTrace Rbar R j (selfPartialTrace Rbar R j (toSelfEnd X Y (j + 1) f))
    rw [ih, toSelfEnd_altPartialTrace]

/-- The element `R† ≫ R` for the factors in positions `j + 1` and `j + 2`, read in `C` along
equalities of objects `y = a` and `F' (F y) = (a ⊗ selfFactor X Y j) ⊗ selfFactor X Y (j + 1)`:
it is made from the morphism that inserts `selfCoev R̄ R j` on the right of `a`. -/
theorem eqToHom_comp_sideId_map_dagger_altCup_comp (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X)
    (j : ℕ) (y : Side C C (altSide j)) {a : C} (h : (sideId C (altSide j)).obj y = a)
    (h' : (sideId C (altSide j)).obj ((altFactor C X (selfConj C Y) j ⋙
      altFactor C X (selfConj C Y) (j + 1)).obj y) =
        (a ⊗ selfFactor X Y j) ⊗ selfFactor X Y (j + 1)) :
    eqToHom h'.symm ≫ (sideId C (altSide j)).map
        (dagger ((altCup (selfCup Rbar) (selfCap R) j).app y) ≫
          (altCup (selfCup Rbar) (selfCap R) j).app y) ≫ eqToHom h' =
      dagger ((ρ_ a).inv ≫ a ◁ selfCoev Rbar R j ≫ (α_ _ _ _).inv) ≫
        (ρ_ a).inv ≫ a ◁ selfCoev Rbar R j ≫ (α_ _ _ _).inv := by
  subst h
  rw [Functor.map_comp, sideId_map_dagger, sideId_map_altCup]
  simp [dagger_comp, dagger_eqToHom]

/-- Under the identifications `toSelfEnd`, the element `R† ≫ R` for the factors in positions
`j + 1` and `j + 2` of the alternating product is `selfCupAt R̄ R j† ≫ selfCupAt R̄ R j`. -/
theorem toSelfEnd_dagger_altCup_comp (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ) :
    toSelfEnd X Y (j + 2)
        (dagger ((altCup (selfCup Rbar) (selfCap R) j).app (altObj C X (selfConj C Y) j)) ≫
          (altCup (selfCup Rbar) (selfCap R) j).app (altObj C X (selfConj C Y) j)) =
      dagger (selfCupAt Rbar R j) ≫ selfCupAt Rbar R j :=
  eqToHom_comp_sideId_map_dagger_altCup_comp Rbar R j (altObj C X (selfConj C Y) j)
    (sideId_obj_altObj X Y j) (sideId_obj_altObj X Y (j + 2))

/-- Under the identifications `toSelfEnd`, a multiple of the element `R† ≫ R` for the factors in
positions `j + 1` and `j + 2` is the same multiple of `selfCupAt R̄ R j† ≫ selfCupAt R̄ R j`. -/
theorem toSelfEnd_smul_dagger_altCup_comp (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X) (j : ℕ)
    (t : ℂ) :
    toSelfEnd X Y (j + 2) (t •
        (dagger ((altCup (selfCup Rbar) (selfCap R) j).app (altObj C X (selfConj C Y) j)) ≫
          (altCup (selfCup Rbar) (selfCap R) j).app (altObj C X (selfConj C Y) j))) =
      t • (dagger (selfCupAt Rbar R j) ≫ selfCupAt Rbar R j) :=
  (map_smul (toSelfEnd X Y (j + 2)) t _).trans
    (congrArg (t • ·) (toSelfEnd_dagger_altCup_comp Rbar R j))

end TensorCat
