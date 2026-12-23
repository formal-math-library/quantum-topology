import Canon.Lemmas.LatticeConjectures.Modular.VacuumChannel
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Parallel strings

Two strings `a`, `b` that turn back together fuse into the strings of their channels: the nested
creation of `a ⊗ b` is the sum over the splittings `i` of `u` into `a b` of the creation of `u`
followed by `i` and its dual splitting `splittingDual i : u' ⟶ b' ⊗ a'`. The dual splittings are
orthonormal and complete, so both orientations and all four nested cups and caps resolve in the
same way.

## Main results

* `LatticeConjectures.nestedCoevaluation_eq_sum`, `LatticeConjectures.nestedEvaluation_eq_sum`
* `LatticeConjectures.splittingDual_comp_adjointHom`
* `LatticeConjectures.splitting_tensor_nestedEvaluation`
-/

open CategoryTheory MonoidalCategory FusionTheory

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The pairing of a label with its dual. -/
@[implicit_reducible]
noncomputable def labelPairing (a : M) :
    ExactPairing (simpleObj T a) (simpleObj T (T.dual a)) where
  coevaluation' := labelCoevaluation a
  evaluation' := labelEvaluation a
  coevaluation_evaluation' := label_coevaluation_evaluation a
  evaluation_coevaluation' := label_evaluation_coevaluation a

/-- The dual label gives a right dual. -/
@[implicit_reducible]
noncomputable def labelRightDual (a : M) : HasRightDual (simpleObj T a) :=
  @HasRightDual.mk _ _ _ (simpleObj T a) (simpleObj T (T.dual a)) (labelPairing a)

/-- The nested pairing gives a right dual of a product of two labels. -/
@[implicit_reducible]
noncomputable def pairRightDual (a b : M) : HasRightDual (simpleObj T a ⊗ simpleObj T b) :=
  @HasRightDual.mk _ _ _ (simpleObj T a ⊗ simpleObj T b)
    (simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a))
    (@ExactPairing.tensor _ _ _ _ _ _ _ (labelPairing a) (labelPairing b))

/-- Two nested creations, `a` outside `b`. -/
noncomputable def nestedCoevaluation (a b : M) :
    𝟙_ T.Obj ⟶ (simpleObj T a ⊗ simpleObj T b) ⊗ simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a) :=
  labelCoevaluation a ≫
    (((ρ_ _).inv ≫ (simpleObj T a ◁ labelCoevaluation b) ≫ (α_ _ _ _).inv) ▷
      simpleObj T (T.dual a)) ≫ (α_ _ _ _).hom

/-- Two nested annihilations, `b` outside `a`. -/
noncomputable def nestedEvaluation (a b : M) :
    (simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a)) ⊗ simpleObj T a ⊗ simpleObj T b ⟶ 𝟙_ T.Obj :=
  (α_ _ _ _).hom ≫ (simpleObj T (T.dual b) ◁ ((α_ _ _ _).inv ≫
    (labelEvaluation a ▷ simpleObj T b) ≫ (λ_ _).hom)) ≫ labelEvaluation b

section

attribute [local instance] labelPairing labelRightDual pairRightDual

/-- The nested creation is the coevaluation of the pairing of the product. -/
theorem nestedCoevaluation_eq (a b : M) :
    nestedCoevaluation (T := T) a b =
      η_ (simpleObj T a ⊗ simpleObj T b) ((simpleObj T a ⊗ simpleObj T b)ᘁ) := by
  change _ = η_ _ _ ⊗≫ (simpleObj T a ◁ η_ _ _) ▷ _ ⊗≫ 𝟙 _
  simp [monoidalComp, nestedCoevaluation]
  rfl

/-- The nested annihilation is the evaluation of the pairing of the product. -/
theorem nestedEvaluation_eq (a b : M) :
    nestedEvaluation (T := T) a b =
      ε_ (simpleObj T a ⊗ simpleObj T b) ((simpleObj T a ⊗ simpleObj T b)ᘁ) := by
  change _ = 𝟙 _ ⊗≫ _ ◁ (ε_ _ _ ▷ _) ⊗≫ ε_ _ _
  simp [monoidalComp, nestedEvaluation]
  rfl

/-- The dual of a splitting, turned round through the pairings. -/
noncomputable def splittingDual {a b u : M} (i : T.V a b u) :
    simpleObj T (T.dual u) ⟶ simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a) :=
  rightAdjointMate (adjointHom (splitting i))

/-- The dual of the adjoint of a splitting. -/
noncomputable def fusionDual {a b u : M} (i : T.V a b u) :
    simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a) ⟶ simpleObj T (T.dual u) :=
  rightAdjointMate (splitting i)

/-- Two creations nested in each other fuse to single creations. -/
theorem nestedCoevaluation_eq_sum (a b : M) :
    nestedCoevaluation (T := T) a b =
      ∑ u, ∑ i : T.V a b u, labelCoevaluation u ≫ (splitting i ⊗ₘ splittingDual i) := by
  rw [nestedCoevaluation_eq]
  conv_lhs => rw [← Category.comp_id (η_ _ _), ← id_whiskerRight,
      ← sum_adjointHom_splitting_comp a b]
  simp only [sum_whiskerRight, Preadditive.comp_sum, comp_whiskerRight]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← Category.assoc, ← coevaluation_comp_rightAdjointMate, Category.assoc,
    ← tensorHom_def']
  rfl

/-- A dual splitting turns round the nested annihilation into that of its label. -/
theorem splittingDual_whiskerRight_nestedEvaluation {a b u : M} (i : T.V a b u) :
    (splittingDual i ▷ _) ≫ nestedEvaluation a b =
      (simpleObj T (T.dual u) ◁ adjointHom (splitting i)) ≫ labelEvaluation u := by
  rw [nestedEvaluation_eq]
  exact rightAdjointMate_comp_evaluation _

/-- The dual splittings are complete. -/
theorem sum_fusionDual_comp_splittingDual (a b : M) :
    ∑ u, ∑ i : T.V a b u, fusionDual i ≫ splittingDual i =
      𝟙 (simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a)) := by
  change ∑ u, ∑ i : T.V a b u, rightAdjointMate (splitting i) ≫
    rightAdjointMate (adjointHom (splitting i)) = 𝟙 ((simpleObj T a ⊗ simpleObj T b)ᘁ)
  simp only [← comp_rightAdjointMate]
  rw [← rightAdjointMate_id, ← sum_adjointHom_splitting_comp a b]
  simp only [rightAdjointMate, sum_whiskerRight, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The trace of an endomorphism of two labels by nested creations is the trace of its closure. -/
theorem nested_trace (a b : M)
    (f : simpleObj T a ⊗ simpleObj T b ⟶ simpleObj T a ⊗ simpleObj T b) :
    nestedCoevaluation a b ≫ (f ▷ (simpleObj T (T.dual b) ⊗ simpleObj T (T.dual a))) ≫
        adjointHom (nestedCoevaluation a b) =
      labelCoevaluation a ≫ (closeLabel b f ▷ simpleObj T (T.dual a)) ≫
        adjointHom (labelCoevaluation a) := by
  simp only [nestedCoevaluation, closeLabel, adjointHom_comp, adjointHom_whiskerRight,
    adjointHom_whiskerLeft, adjointHom_rightUnitor_inv, comp_whiskerRight, Category.assoc]
  rw [show ∀ X Y Z : T.Obj, adjointHom (α_ X Y Z).inv = (α_ X Y Z).hom from
      fun X Y Z => (isUnitaryIso_associator X Y Z).symm,
    show ∀ X Y Z : T.Obj, adjointHom (α_ X Y Z).hom = (α_ X Y Z).inv from
      fun X Y Z => isUnitaryIso_associator X Y Z, ← associator_naturality_left_assoc]
  simp

/-- The dual splittings are orthonormal. -/
theorem splittingDual_comp_adjointHom {a b u : M} (i j : T.V a b u) :
    splittingDual i ≫ adjointHom (splittingDual j) =
      (if i = j then (1 : ℂ) else 0) • 𝟙 (simpleObj T (T.dual u)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℂ, splittingDual i ≫ adjointHom (splittingDual j) =
      k • 𝟙 (simpleObj T (T.dual u)) := ⟨_, eq_scalar_smul_id _⟩
  have hmate : ∀ i : T.V a b u, labelCoevaluation u ≫ (simpleObj T u ◁ splittingDual i) =
      nestedCoevaluation a b ≫ (adjointHom (splitting i) ▷ _) := fun i => by
    rw [nestedCoevaluation_eq]
    exact coevaluation_comp_rightAdjointMate (adjointHom (splitting i))
  have h : k • (labelCoevaluation u ≫ adjointHom (labelCoevaluation u)) =
      nestedCoevaluation a b ≫ ((adjointHom (splitting i) ≫ splitting j) ▷ _) ≫
        adjointHom (nestedCoevaluation a b) := by
    have hj := congrArg adjointHom (hmate j)
    simp only [adjointHom_comp, adjointHom_whiskerLeft, adjointHom_whiskerRight,
      adjointHom_adjointHom] at hj
    calc _ = labelCoevaluation u ≫ (simpleObj T u ◁ (splittingDual i ≫
          adjointHom (splittingDual j))) ≫ adjointHom (labelCoevaluation u) := by
          rw [hk, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
            whiskerLeft_id, Category.id_comp]
      _ = _ := by
          simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
          rw [hj, ← Category.assoc, hmate i, Category.assoc]
  rw [nested_trace, closeLabel_channel_pair, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, labelCoevaluation_comp_adjointHom,
    labelCoevaluation_comp_adjointHom, smul_smul, smul_smul] at h
  have h' := congrFun (congrFun (congrFun h T.one) (gen T T.one)) (gen T T.one)
  have hu : (T.qdim u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos u).ne'
  have ha : (T.qdim a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (T.qdim_pos a).ne'
  rw [hk]
  congr 1
  simp only [Obj.smul_apply, Matrix.smul_apply, smul_eq_mul] at h'
  have h'' := mul_right_cancel₀ (by simp) h'
  simp only [eq_comm (a := i)]
  split_ifs at h'' ⊢ with hij
  · push_cast at h''
    field_simp at h''
    exact h''
  · simpa [hu] using h''

/-- The dual of the adjoint of a splitting is the adjoint of its dual. -/
theorem fusionDual_eq_adjointHom {a b u : M} (j : T.V a b u) :
    fusionDual j = adjointHom (splittingDual j) := by
  symm
  rw [← Category.id_comp (adjointHom (splittingDual j)), ← sum_fusionDual_comp_splittingDual]
  simp only [Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single j]
  · rw [splittingDual_comp_adjointHom, if_pos rfl, one_smul, Category.comp_id]
  · intro i _ hi
    rw [splittingDual_comp_adjointHom, if_neg hi, zero_smul, Limits.comp_zero]
  · simp
  · intro v _ hv
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hom_simpleObj_eq_zero (fun e => hv (by simpa [dual_dual] using congrArg T.dual e))
      (splittingDual i ≫ adjointHom (splittingDual j)), Limits.comp_zero]
  · simp

end

/-- Two annihilations nested in each other fuse to single annihilations. -/
theorem nestedEvaluation_eq_sum (a b : M) :
    nestedEvaluation (T := T) a b = ∑ u, ∑ i : T.V a b u,
      (adjointHom (splittingDual i) ⊗ₘ adjointHom (splitting i)) ≫ labelEvaluation u := by
  conv_lhs => rw [← Category.id_comp (nestedEvaluation a b), ← id_whiskerRight,
    ← sum_fusionDual_comp_splittingDual a b]
  simp only [sum_whiskerRight, Preadditive.sum_comp, comp_whiskerRight, Category.assoc,
    splittingDual_whiskerRight_nestedEvaluation, fusionDual_eq_adjointHom, tensorHom_def]

/-- Two annihilations nested in each other see one channel. -/
theorem splitting_tensor_nestedEvaluation {a b u : M} (i j : T.V a b u) :
    (splittingDual i ⊗ₘ splitting j) ≫ nestedEvaluation a b =
      (if j = i then (1 : ℂ) else 0) • labelEvaluation u := by
  rw [tensorHom_def', Category.assoc, splittingDual_whiskerRight_nestedEvaluation,
    ← whiskerLeft_comp_assoc, FusionTheory.splitting_comp_adjointHom,
    MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Category.id_comp]

/-- The adjoint of a product of morphisms is the product of the adjoints. -/
theorem adjointHom_tensorHom {X₁ Y₁ X₂ Y₂ : T.Obj} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    adjointHom (f ⊗ₘ g) = (adjointHom f ⊗ₘ adjointHom g) :=
  adjointHom_tensorMap f g

/-- Two creations of the other orientation nested in each other fuse to single creations. -/
theorem adjointHom_nestedEvaluation_eq_sum (a b : M) :
    adjointHom (nestedEvaluation (T := T) a b) = ∑ u, ∑ i : T.V a b u,
      adjointHom (labelEvaluation u) ≫ (splittingDual i ⊗ₘ splitting i) := by
  simp only [nestedEvaluation_eq_sum, adjointHom_sum, adjointHom_comp, adjointHom_tensorHom,
    adjointHom_adjointHom]

/-- Two annihilations of the other orientation nested in each other fuse to single ones. -/
theorem adjointHom_nestedCoevaluation_eq_sum (a b : M) :
    adjointHom (nestedCoevaluation (T := T) a b) = ∑ u, ∑ i : T.V a b u,
      (adjointHom (splitting i) ⊗ₘ adjointHom (splittingDual i)) ≫
        adjointHom (labelCoevaluation u) := by
  simp only [nestedCoevaluation_eq_sum, adjointHom_sum, adjointHom_comp, adjointHom_tensorHom]

end LatticeConjectures
