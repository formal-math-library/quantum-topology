import Canon.Lemmas.CobordismProgram.LoopLevelStages
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Published2.FunctionSpectrum

/-!
# Function spectra of Ω-spectra

Let `F` be an Ω-spectrum of Kan complexes and `L` a simplicial set.  Then the function spectrum
`F^L` is an Ω-spectrum of Kan complexes: maps from `L` to loops are loops of maps from `L`, and
maps from `L` keep weak equivalences between Kan complexes.

## Main statements

* `Published2.isOmegaSpectrum_functionSpectrum`: the function spectrum is an Ω-spectrum.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial HigherCat
open SSet (loopLift loopEval loopLevel_hom_ext whiskerRight_loopLift_loopEval
  whiskerLeft_boundary_loopEval)
open SSet.SymmetricSpectrum (loopLevel)

namespace Published2

variable (L : SSet.{u})

section

variable {S T : SSet.{u}}

/-- Postcomposition with homotopic maps gives homotopic maps of function complexes. -/
theorem mk_ihom_map_eq {a b : S ⟶ T} (h : HomotopyClass.mk a = HomotopyClass.mk b) :
    HomotopyClass.mk ((ihom L).map a) = HomotopyClass.mk ((ihom L).map b) := by
  have key {i : (ihom L).obj S ⟶ (ihom L).obj S ⊗ Δ[1]} {j : S ⟶ S ⊗ Δ[1]}
      (h : L ◁ i ≫ (α_ _ _ _).inv ≫ ((ihom.ev L).app S ▷ Δ[1]) = (ihom.ev L).app S ≫ j)
      (H : S ⊗ Δ[1] ⟶ T) :
      i ≫ curry ((α_ L _ _).inv ≫ ((ihom.ev L).app S ▷ Δ[1]) ≫ H) = (ihom L).map (j ≫ H) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, reassoc_of% h, uncurry_eq, ihom.ev_naturality]
  exact congrArg (Quot.lift (fun c : S ⟶ T => HomotopyClass.mk ((ihom L).map c)) fun a b ⟨H⟩ =>
    Quot.sound ⟨homotopyOfEnds (curry ((α_ _ _ _).inv ≫ ((ihom.ev L).app S ▷ _) ≫ H.h))
      ((key rfl H.h).trans (congrArg _ H.h₀)) ((key rfl H.h).trans (congrArg _ H.h₁))⟩) h

/-- Maps from `L` keep weak equivalences between Kan complexes. -/
theorem isWeakEquivalence_ihom_map [SSet.KanComplex S] [SSet.KanComplex T] {f : S ⟶ T}
    (hf : IsWeakEquivalence f) : IsWeakEquivalence ((ihom L).map f) := by
  obtain ⟨g, h₁, h₂⟩ := hf.exists_homotopyInverse
  refine isWeakEquivalence_of_homotopyInverse _ ((ihom L).map g) ?_ ?_
  · rw [← Functor.map_comp, mk_ihom_map_eq L h₁, CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp, mk_ihom_map_eq L h₂, CategoryTheory.Functor.map_id]

end

section

variable {Y : SSet.{u}} (y : 𝟙_ SSet.{u} ⟶ Y)

/-- The evaluation of maps from `L`. -/
private noncomputable def ev (X : SSet.{u}) : L ⊗ (ihom L).obj X ⟶ X :=
  (ihom.ev L).app X

private theorem curry_ev {A X : SSet.{u}} (g : L ⊗ A ⟶ X) : L ◁ curry g ≫ ev L X = g :=
  whiskerLeft_curry_ihom_ev_app _ _ _

private theorem map_ev {X X' : SSet.{u}} (f : X ⟶ X') :
    L ◁ (ihom L).map f ≫ ev L X' = ev L X ≫ f :=
  ihom.ev_naturality _ _

private theorem ihom_hom_ext {A X : SSet.{u}} {f g : A ⟶ (ihom L).obj X}
    (h : L ◁ f ≫ ev L X = L ◁ g ≫ ev L X) : f = g :=
  uncurry_injective (by rw [uncurry_eq, uncurry_eq]; exact h)

/-- A map from `L` to loops as a loop of maps from `L`. -/
private noncomputable def toLoop :
    (ihom L).obj (loopLevel Y y) ⟶ loopLevel ((ihom L).obj Y) (curry (toUnit _ ≫ y)) :=
  loopLift (curry ((α_ _ _ _).inv ≫ (ev L _ ▷ Δ[1]) ≫ loopEval)) (ihom_hom_ext L (by
    rw [MonoidalCategory.whiskerLeft_comp_assoc, curry_ev, MonoidalCategory.whiskerLeft_comp_assoc,
      curry_ev, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      whiskerLeft_boundary_loopEval, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ y) (toUnit_unique _ _)))

/-- A loop of maps from `L` as a map from `L` to loops. -/
private noncomputable def ofLoop :
    loopLevel ((ihom L).obj Y) (curry (toUnit _ ≫ y)) ⟶ (ihom L).obj (loopLevel Y y) :=
  curry (loopLift ((α_ _ _ _).hom ≫ (L ◁ loopEval) ≫ ev L Y) (by
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_boundary_loopEval, MonoidalCategory.whiskerLeft_comp_assoc, curry_ev,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ y) (toUnit_unique _ _)))

private theorem toLoop_ofLoop : toLoop L y ≫ ofLoop L y = 𝟙 _ := by
  apply ihom_hom_ext
  apply loopLevel_hom_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ofLoop, curry_ev, comp_whiskerRight_assoc,
    whiskerRight_loopLift_loopEval, toLoop, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerRight_loopLift_loopEval, curry_ev,
    Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeft_id, Category.id_comp]

private theorem ofLoop_toLoop : ofLoop L y ≫ toLoop L y = 𝟙 _ := by
  apply loopLevel_hom_ext
  apply ihom_hom_ext
  rw [comp_whiskerRight_assoc, toLoop, whiskerRight_loopLift_loopEval,
    MonoidalCategory.whiskerLeft_comp_assoc, curry_ev, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ofLoop, curry_ev, whiskerRight_loopLift_loopEval,
    Iso.inv_hom_id_assoc, id_whiskerRight, Category.id_comp]

private theorem isWeakEquivalence_toLoop : IsWeakEquivalence (toLoop L y) :=
  have : IsIso (toLoop L y) := ⟨_, toLoop_ofLoop L y, ofLoop_toLoop L y⟩
  isWeakEquivalence_of_isIso _

end

/-- **The function spectrum of an Ω-spectrum of Kan complexes is an Ω-spectrum of Kan
complexes.** -/
theorem isOmegaSpectrum_functionSpectrum {F : SSet.Spectrum.{u}}
    (hF : SSet.Spectrum.IsOmegaSpectrum F) :
    SSet.Spectrum.IsOmegaSpectrum (functionSpectrum F L) := fun n => by
  have := (hF n).1
  have := (hF (n + 1)).1
  have := CobordismProgram.LoopLevel.kanComplex (F.base (n + 1))
  have ha : (SSet.Spectrum.adjointStructureMap F n ▷ Δ[1]) ≫ loopEval = F.σ n :=
    whiskerRight_loopLift_loopEval _ (F.σ_boundary n)
  have h : (ihom L).map (SSet.Spectrum.adjointStructureMap F n) ≫ toLoop L (F.base (n + 1)) =
      SSet.Spectrum.adjointStructureMap (functionSpectrum F L) n := by
    apply loopLevel_hom_ext
    refine .trans ?_
      (whiskerRight_loopLift_loopEval _ ((functionSpectrum F L).σ_boundary n)).symm
    rw [comp_whiskerRight_assoc, toLoop, whiskerRight_loopLift_loopEval]
    apply ihom_hom_ext
    refine .trans ?_ (curry_ev L _).symm
    rw [MonoidalCategory.whiskerLeft_comp_assoc, curry_ev, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, map_ev, comp_whiskerRight_assoc, ha]
    rfl
  refine ⟨inferInstanceAs (SSet.KanComplex ((ihom L).obj (F.X n))), ?_⟩
  rw [SSet.Ulift.isWeakEquivalence_iff_higherCat, ← h]
  exact (isWeakEquivalence_ihom_map L
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (hF n).2)).comp (isWeakEquivalence_toLoop L _)

end Published2
