/-
The pairs of a visit at a fusion vertex in the labels of its points.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitFamily
import Canon.Lemmas.LatticeConjectures.Modular.VacuumChannel

/-!
# The pairs of a visit at a fusion vertex

Renamed to the labels of the points, the pair that the dual string creates on entering is the cup
of two points and the pair that it annihilates on leaving is the cap of two points, without a
scalar.

## Main results

* `LatticeConjectures.Modular.createPair_comp_doubleDual`,
  `LatticeConjectures.Modular.doubleDual_comp_labelEvaluation`.
* `LatticeConjectures.Modular.enter_fst_comp_doubleDual`,
  `LatticeConjectures.Modular.enter_snd_comp_doubleDual`,
  `LatticeConjectures.Modular.doubleDual_comp_leave_root`.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The pair of the dual string, renamed, is the pair of the string seen from the other end. -/
theorem labelCoevaluation_comp_doubleDual (s : M) :
    labelCoevaluation (T.dual s) ≫ simpleObj T (T.dual s) ◁ adjointHom (doubleDual T s) =
      adjointHom (labelEvaluation s) := by
  rw [doubleDual, adjointHom_comp, adjointHom_comp, adjointHom_comp, adjointHom_comp,
    adjointHom_whiskerLeft, adjointHom_whiskerRight, adjointHom_adjointHom,
    adjointHom_leftUnitor_inv, adjointHom_rightUnitor, isUnitaryIso_associator]
  let U := adjointHom (labelEvaluation (T := T) s)
  let E := labelEvaluation (T := T) (T.dual s)
  calc _ = 𝟙 _ ⊗≫ (labelCoevaluation (T.dual s) ▷ 𝟙_ T.Obj ≫
        (simpleObj T (T.dual s) ⊗ simpleObj T (T.dual (T.dual s))) ◁ U) ⊗≫
          simpleObj T (T.dual s) ◁ E ▷ simpleObj T s ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ U ⊗≫ (labelCoevaluation (T.dual s) ▷ simpleObj T (T.dual s) ≫ (α_ _ _ _).hom ≫
          simpleObj T (T.dual s) ◁ E) ▷ simpleObj T s ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [label_evaluation_coevaluation]; monoidal

/-- The annihilation of the dual string, renamed, is the adjoint of the creation of the string. -/
theorem doubleDual_comp_labelEvaluation (s : M) :
    doubleDual T s ▷ simpleObj T (T.dual s) ≫ labelEvaluation (T.dual s) =
      adjointHom (labelCoevaluation s) := by
  have h : labelCoevaluation s ≫ doubleDual T s ▷ simpleObj T (T.dual s) ≫
      labelEvaluation (T.dual s) = (T.qdim s : ℂ) • 𝟙 (𝟙_ T.Obj) := by
    rw [← T.qdim_dual s, ← adjointHom_labelEvaluation_comp, doubleDual]
    let W := adjointHom (labelEvaluation (T := T) (T.dual s))
    calc _ = 𝟙 _ ⊗≫ (𝟙_ T.Obj ◁ labelCoevaluation s ≫
          W ▷ (simpleObj T s ⊗ simpleObj T (T.dual s))) ⊗≫
            simpleObj T (T.dual (T.dual s)) ◁ labelEvaluation s ▷ simpleObj T (T.dual s) ⊗≫
              labelEvaluation (T.dual s) := by monoidal
      _ = 𝟙 _ ⊗≫ W ⊗≫ simpleObj T (T.dual (T.dual s)) ◁ (simpleObj T (T.dual s) ◁
            labelCoevaluation s ≫ (α_ _ _ _).inv ≫
              labelEvaluation s ▷ simpleObj T (T.dual s)) ⊗≫ labelEvaluation (T.dual s) := by
        rw [whisker_exchange]; monoidal
      _ = _ := by rw [label_coevaluation_evaluation]; monoidal
  calc _ = vacuumProjection (simpleObj T s ⊗ simpleObj T (T.dual s)) ≫
        doubleDual T s ▷ simpleObj T (T.dual s) ≫ labelEvaluation (T.dual s) := by
        rw [vacuumProjection_natural, vacuumProjection_unit, Category.comp_id]
    _ = _ := by
        rw [vacuumProjection_pair, Linear.smul_comp, Category.assoc, h, Linear.comp_smul,
          Category.comp_id, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (T.qdim_pos s).ne'), one_smul]

/-- The pair that the dual string creates, renamed, is the cup of the points. -/
@[reassoc]
theorem createPair_comp_doubleDual (s : M) (A : T.Obj) :
    createPair (T.dual s) A ≫ simpleObj T (T.dual s) ◁ (adjointHom (doubleDual T s) ▷ A) =
      cupInsert (s, false) A := by
  simp only [createPair, cupInsert, cup, Category.assoc]
  erw [← associator_naturality_middle, ← comp_whiskerRight_assoc,
    labelCoevaluation_comp_doubleDual]
  rfl

/-- An entry across the first leg in the labels of the points. -/
theorem enter_fst_comp_doubleDual (s : M) (A X : T.Obj) :
    enter (T.dual s) .fst A X ≫ insMap (simpleObj T (T.dual s))
        (adjointHom (doubleDual T s) ▷ A) (𝟙 (𝟙_ T.Obj ⊗ X)) (gap (.fst, true)) =
      (λ_ _).hom ≫ cupInsert (s, false) A ▷ X ≫ (α_ _ _ _).hom ≫
        simpleObj T (T.dual s) ◁ (_ ◁ ((λ_ X).inv ≫ (ρ_ _).inv)) := by
  rw [show cupInsert (s, false) A = (createPair (T.dual s) A ≫
      simpleObj T (T.dual s) ◁ (adjointHom (doubleDual T s) ▷ A) :
        A ⟶ simpleObj T (T.dual s) ⊗ (simpleObj T s ⊗ A)) from
    (createPair_comp_doubleDual s A).symm]
  simp only [enter, insMap, gap, entryObj, id_whiskerRight, tensorHom_id, Category.assoc,
    comp_whiskerRight]
  congr 2
  erw [← MonoidalCategory.whiskerLeft_comp, whisker_exchange]
  simp only [whiskerLeft_comp, tensor_whiskerLeft, whiskerLeft_rightUnitor_inv, Category.assoc,
    whisker_assoc, Iso.cancel_iso_hom_left]
  erw [Iso.inv_hom_id_assoc]
  rfl

/-- An entry across the second leg in the labels of the points. -/
theorem enter_snd_comp_doubleDual (s : M) (A X : T.Obj) :
    enter (T.dual s) .snd A X ≫ insMap (simpleObj T (T.dual s))
        (𝟙 (𝟙_ T.Obj ⊗ A)) (adjointHom (doubleDual T s) ▷ X) (gap (.snd, true)) =
      (λ_ _).hom ≫ ((λ_ A).inv ⊗ₘ
        (cupInsert (s, false) X ≫ simpleObj T (T.dual s) ◁ (ρ_ _).inv)) := by
  rw [show cupInsert (s, false) X = (createPair (T.dual s) X ≫
      simpleObj T (T.dual s) ◁ (adjointHom (doubleDual T s) ▷ X) :
        X ⟶ simpleObj T (T.dual s) ⊗ (simpleObj T s ⊗ X)) from
    (createPair_comp_doubleDual s X).symm]
  simp only [enter, insMap, gap, entryObj, Category.assoc]
  congr 1
  erw [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    rightUnitor_inv_naturality]

/-- An exit across the root in the labels of the points. -/
theorem doubleDual_comp_leave_root (s : M) (A X : T.Obj) :
    doubleDual T s ▷ insWord (simpleObj T (T.dual s)) [A, X] (gap (.root, true)) ≫
        leave (T.dual s) .root A X =
      (α_ _ _ _).inv ≫ adjointHom (cup (s, true)) ▷ _ ≫ (λ_ _).hom ≫
        ((λ_ A).inv ⊗ₘ ((ρ_ X).hom ≫ (λ_ X).inv)) := by
  have key : ∀ {W Z : T.Obj} (g : 𝟙_ T.Obj ⊗ W ⟶ Z),
      doubleDual T s ▷ (simpleObj T (T.dual s) ⊗ W) ≫ (α_ _ _ _).inv ≫
          labelEvaluation (T.dual s) ▷ W ≫ g =
        (α_ _ _ _).inv ≫ adjointHom (labelCoevaluation s) ▷ W ≫ g := fun g => by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
      doubleDual_comp_labelEvaluation]
  exact key _

end LatticeConjectures.Modular
