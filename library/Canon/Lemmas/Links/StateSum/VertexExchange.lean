/-
The pairings of triangle state spaces that belong to the exchange of two vertices, as traces.
-/
import Canon.Lemmas.TensorCat.PivotalDim
import Canon.Published.StateSum.VertexExchange

/-!
# The exchange of two vertices of a labelled triangle, as a trace

The pairing of `f : b̂ ⟶ a ⊗ c` with an element `g` of the state space of the same triangle after
the exchange of two vertices is the trace of a composite: one strand of `f` is continued by `g`, and
two other strands are joined.

* `Published.StateSum.exchangePairing_zero_apply`: the strand `c` is continued by `g`, and `a` and
  `â` are joined.
* `Published.StateSum.exchangePairing_two_apply`: the strand `a` is continued by `g`, and `ĉ` and
  `c` are joined.
-/

open CategoryTheory MonoidalCategory PivotalCategoryB

universe w v u

namespace Published.StateSum

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The evaluation `bᘁ ⊗ bᘁᘁ ⟶ 𝟙` of the pivotal structure, read through the pivotal isomorphism of
`b`, is the evaluation of `b`. -/
theorem whiskerLeft_pivotalIso_comp_evaluation (b : C) :
    (bᘁ : C) ◁ (pivotalIso b).hom ≫
        (pivotalIso (bᘁ : C)).hom ▷ ((bᘁ : C)ᘁ : C) ≫
          ε_ ((bᘁ : C)ᘁ : C) (((bᘁ : C)ᘁ : C)ᘁ : C) =
      ε_ b (bᘁ : C) := by
  rw [whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation, ← comp_whiskerRight_assoc,
    pivotalIso_rightDual_hom_comp, id_whiskerRight, Category.id_comp]

/-- The morphism `a ⊗ c ⟶ b̂` dual to `g : b ⟶ ĉ ⊗ â`, followed by the evaluation. -/
theorem dual_whiskerRight_comp_evaluation {a b c : C} (g : b ⟶ (cᘁ : C) ⊗ (aᘁ : C)) :
    (((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫ (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫
        rightAdjointMate g) ▷ b ≫ ε_ b (bᘁ : C) =
      (a ⊗ c) ◁ g ⊗≫
        a ◁ ((pivotalIso c).hom ▷ (cᘁ : C) ≫ ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C)) ▷ (aᘁ : C) ⊗≫
          (pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    rightAdjointMate_comp_evaluation, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
    rightDualTensorIso_inv_whiskerRight_evaluation, tensorHom_def']
  calc
    _ = (a ⊗ c) ◁ g ⊗≫ a ◁ ((pivotalIso c).hom ▷ (cᘁ : C)) ▷ (aᘁ : C) ⊗≫
          ((pivotalIso a).hom ▷ ((((cᘁ : C)ᘁ : C) ⊗ (cᘁ : C)) ⊗ (aᘁ : C)) ≫
            ((aᘁ : C)ᘁ : C) ◁ (ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ▷ (aᘁ : C))) ⊗≫
            ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by monoidal
    _ = (a ⊗ c) ◁ g ⊗≫ a ◁ ((pivotalIso c).hom ▷ (cᘁ : C)) ▷ (aᘁ : C) ⊗≫
          (a ◁ (ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ▷ (aᘁ : C)) ≫ (pivotalIso a).hom ▷ (𝟙_ C ⊗ (aᘁ : C))) ⊗≫
            ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by rw [whisker_exchange]
    _ = _ := by monoidal

/-- If bending the strand `c` of `g' : b̂̂ ⟶ ĉ ⊗ â` to the left is the same as bending the strand
`b` of `g : ĉ̂ ⟶ â ⊗ b̂` to the right, then the morphism `a ⊗ c ⟶ b̂` dual to `g'` continues the
strand `c` by `g` and joins the strands `a` and `â`. -/
theorem dual_pivotalIso_comp_eq {a b c : C} (g : ((cᘁ : C)ᘁ : C) ⟶ (aᘁ : C) ⊗ (bᘁ : C))
    (g' : ((bᘁ : C)ᘁ : C) ⟶ (cᘁ : C) ⊗ (aᘁ : C))
    (h : ((cᘁ : C)ᘁ : C) ◁ g' ≫ (α_ ((cᘁ : C)ᘁ : C) (cᘁ : C) (aᘁ : C)).inv ≫
        ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ▷ (aᘁ : C) ≫ (λ_ (aᘁ : C)).hom =
      g ▷ ((bᘁ : C)ᘁ : C) ≫ (α_ (aᘁ : C) (bᘁ : C) ((bᘁ : C)ᘁ : C)).hom ≫
        (aᘁ : C) ◁ ((pivotalIso (bᘁ : C)).hom ▷ ((bᘁ : C)ᘁ : C) ≫
          ε_ ((bᘁ : C)ᘁ : C) (((bᘁ : C)ᘁ : C)ᘁ : C)) ≫ (ρ_ (aᘁ : C)).hom) :
    ((pivotalIso a).hom ⊗ₘ (pivotalIso c).hom) ≫ (rightDualTensorIso (cᘁ : C) (aᘁ : C)).inv ≫
        rightAdjointMate ((pivotalIso b).hom ≫ g') =
      a ◁ ((pivotalIso c).hom ≫ g) ≫ (α_ a (aᘁ : C) (bᘁ : C)).inv ≫
        ((pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C)) ▷ (bᘁ : C) ≫
          (λ_ (bᘁ : C)).hom := by
  apply Pivotal.RigidDuals.eq_of_whiskerRight_comp_evaluation_eq (B := b)
  rw [dual_whiskerRight_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ a ◁ c ◁ (pivotalIso b).hom ⊗≫
          a ◁ (c ◁ g' ≫ (pivotalIso c).hom ▷ ((cᘁ : C) ⊗ (aᘁ : C))) ⊗≫
          a ◁ ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ▷ (aᘁ : C) ⊗≫
          (pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (c ◁ (pivotalIso b).hom ≫ (pivotalIso c).hom ▷ ((bᘁ : C)ᘁ : C)) ⊗≫
          a ◁ (((cᘁ : C)ᘁ : C) ◁ g' ≫ (α_ ((cᘁ : C)ᘁ : C) (cᘁ : C) (aᘁ : C)).inv ≫
            ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C) ▷ (aᘁ : C) ≫ (λ_ (aᘁ : C)).hom) ⊗≫
          (pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ (pivotalIso c).hom ▷ b ⊗≫
          a ◁ (((cᘁ : C)ᘁ : C) ◁ (pivotalIso b).hom ≫ g ▷ ((bᘁ : C)ᘁ : C)) ⊗≫
          a ◁ (aᘁ : C) ◁ ((pivotalIso (bᘁ : C)).hom ▷ ((bᘁ : C)ᘁ : C) ≫
            ε_ ((bᘁ : C)ᘁ : C) (((bᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫
          (pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by
      rw [h, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((pivotalIso c).hom ≫ g) ▷ b ⊗≫
          a ◁ (aᘁ : C) ◁ ((bᘁ : C) ◁ (pivotalIso b).hom ≫
            (pivotalIso (bᘁ : C)).hom ▷ ((bᘁ : C)ᘁ : C) ≫
              ε_ ((bᘁ : C)ᘁ : C) (((bᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫
          (pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ a ◁ ((pivotalIso c).hom ≫ g) ▷ b ⊗≫
          ((a ⊗ (aᘁ : C)) ◁ ε_ b (bᘁ : C) ≫
            ((pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C)) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whiskerLeft_pivotalIso_comp_evaluation]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

section Linear

variable (k : Type w) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation `g : ĉ ⟶ b ⊗ a` of `f : b̂ ⟶ a ⊗ c`: bending the strand `b` of `g` to the left
gives the same morphism `b̂ ⊗ ĉ ⟶ a` as bending the strand `c` of `f` to the right. -/
theorem whiskerLeft_comp_evaluation_of_triangleTheta_eq {a b c : C} {f : (bᘁ : C) ⟶ a ⊗ c}
    {g : (cᘁ : C) ⟶ b ⊗ a} (h : triangleTheta k 1 a b c f = g) :
    (bᘁ : C) ◁ g ≫ (α_ (bᘁ : C) b a).inv ≫ ε_ b (bᘁ : C) ▷ a ≫ (λ_ a).hom =
      f ▷ (cᘁ : C) ≫ (α_ a c (cᘁ : C)).hom ≫
        a ◁ ((pivotalIso c).hom ▷ (cᘁ : C) ≫ ε_ (cᘁ : C) ((cᘁ : C)ᘁ : C)) ≫ (ρ_ a).hom := by
  have h' : g = tensorLeftHomEquiv (cᘁ : C) b (bᘁ : C) a
      ((@tensorRightHomEquiv C _ _ (bᘁ : C) (cᘁ : C) c a (leftDualPairing c)).symm f) :=
    h.symm.trans (triangleRotateEquiv_apply f).symm
  exact (congrArg (tensorLeftHomEquiv (cᘁ : C) b (bᘁ : C) a).symm h').trans
    ((tensorLeftHomEquiv (cᘁ : C) b (bᘁ : C) a).symm_apply_apply _)

/-- The pairing of the exchange that keeps the first entry, as a trace: the strand `c` of
`f : b̂ ⟶ a ⊗ c` is continued by `g : ĉ̂ ⟶ â ⊗ b̂`, and the strands `a` and `â` are joined. -/
theorem exchangePairing_zero_apply {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (g : ((cᘁ : C)ᘁ : C) ⟶ (aᘁ : C) ⊗ (bᘁ : C)) :
    exchangePairing k 0 a b c f g =
      leftTrace (f ≫ a ◁ ((pivotalIso c).hom ≫ g) ≫ (α_ a (aᘁ : C) (bᘁ : C)).inv ≫
        ((pivotalIso a).hom ▷ (aᘁ : C) ≫ ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C)) ▷ (bᘁ : C) ≫
          (λ_ (bᘁ : C)).hom) := by
  rw [← dual_pivotalIso_comp_eq g _ (whiskerLeft_comp_evaluation_of_triangleTheta_eq k rfl),
    ← leftTrace_comp_comm]
  simp only [Category.assoc]
  rfl

/-- The pairing of the exchange that keeps the last entry, as a trace: the strand `a` of
`f : b̂ ⟶ a ⊗ c` is continued by `g : â̂ ⟶ b̂ ⊗ ĉ`, and the strands `ĉ` and `c` are joined. -/
theorem exchangePairing_two_apply {a b c : C} (f : (bᘁ : C) ⟶ a ⊗ c)
    (g : ((aᘁ : C)ᘁ : C) ⟶ (bᘁ : C) ⊗ (cᘁ : C)) :
    exchangePairing k 2 a b c f g =
      leftTrace (f ≫ ((pivotalIso a).hom ≫ g) ▷ c ≫ (α_ (bᘁ : C) (cᘁ : C) c).hom ≫
        (bᘁ : C) ◁ ε_ c (cᘁ : C) ≫ (ρ_ (bᘁ : C)).hom) := by
  obtain ⟨g', hg'⟩ : ∃ g' : ((cᘁ : C)ᘁ : C) ⟶ (aᘁ : C) ⊗ (bᘁ : C),
      triangleTheta k 1 (bᘁ : C) (aᘁ : C) (cᘁ : C) g = g' := ⟨_, rfl⟩
  have h := whiskerLeft_comp_evaluation_of_triangleTheta_eq k hg'
  have h0 : exchangePairing k 2 a b c f g = exchangePairing k 0 a b c f g' :=
    hg' ▸ rfl
  rw [h0, exchangePairing_zero_apply]
  congr 2
  calc
    _ = 𝟙 _ ⊗≫ a ◁ (pivotalIso c).hom ⊗≫
          (a ◁ g' ≫ (pivotalIso a).hom ▷ ((aᘁ : C) ⊗ (bᘁ : C))) ⊗≫
          ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) ▷ (bᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ (pivotalIso c).hom ≫ (pivotalIso a).hom ▷ ((cᘁ : C)ᘁ : C)) ⊗≫
          (((aᘁ : C)ᘁ : C) ◁ g' ≫ (α_ ((aᘁ : C)ᘁ : C) (aᘁ : C) (bᘁ : C)).inv ≫
            ε_ (aᘁ : C) ((aᘁ : C)ᘁ : C) ▷ (bᘁ : C) ≫ (λ_ (bᘁ : C)).hom) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (pivotalIso a).hom ▷ c ⊗≫
          (((aᘁ : C)ᘁ : C) ◁ (pivotalIso c).hom ≫ g ▷ ((cᘁ : C)ᘁ : C)) ⊗≫
          (bᘁ : C) ◁ ((pivotalIso (cᘁ : C)).hom ▷ ((cᘁ : C)ᘁ : C) ≫
            ε_ ((cᘁ : C)ᘁ : C) (((cᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [h, whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ ((pivotalIso a).hom ≫ g) ▷ c ⊗≫
          (bᘁ : C) ◁ ((cᘁ : C) ◁ (pivotalIso c).hom ≫
            (pivotalIso (cᘁ : C)).hom ▷ ((cᘁ : C)ᘁ : C) ≫
              ε_ ((cᘁ : C)ᘁ : C) (((cᘁ : C)ᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [whiskerLeft_pivotalIso_comp_evaluation]
      monoidal

end Linear

end Published.StateSum
