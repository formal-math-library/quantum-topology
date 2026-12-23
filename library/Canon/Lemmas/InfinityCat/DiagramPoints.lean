import Canon.Lemmas.InfinityCat.LocalityProduct

/-!
# Points of a family of diagrams

Let `ψ : L ⊗ B ⟶ S` be a family of diagrams in `S` and `W` a left fibration over `S`.  The points
of `W` over the diagrams form a left fibration over `B`, which is local along a monomorphism as
soon as `W` is at each vertex of `L`.  For a simplicial subset `i : J ⟶ L`, restriction of points
is a left fibration, and when it is a trivial one `W` is local along `i` in each diagram of the
family.  So a descent condition on `B` reduces locality along a family of cones, such as the
squares of square-zero extensions, to locally trivial points.

## Main definitions and results

* `InfinityCat.diagramPoints`, `InfinityCat.diagramPointsRestrict`.
* `InfinityCat.restricts_diagramPoints`: locality of the points over the diagrams.
* `InfinityCat.leftFibrations_diagramPointsRestrict`.
* `InfinityCat.restricts_of_rlp_diagramPointsRestrict`: locality along the diagrams.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
open Opposite

noncomputable section

namespace InfinityCat

open LeftLocalization

variable {S B J L : SSet.{u}}

/-- The points of `W` over a family of diagrams. -/
abbrev diagramPoints (ψ : L ⊗ B ⟶ S) (W : Over S) : Over B :=
  Over.mk (pullback.snd ((ihom L).map W.hom) (curry ψ))

variable (ψ : L ⊗ B ⟶ S) (W : Over S) (i : J ⟶ L)

/-- Restriction of points to a family of smaller diagrams. -/
abbrev diagramPointsRestrict : diagramPoints ψ W ⟶ diagramPoints ((i ▷ B) ≫ ψ) W :=
  Over.homMk (pullback.map _ _ _ _ ((MonoidalClosed.pre i).app W.left) (𝟙 B)
      ((MonoidalClosed.pre i).app S) (by exact (MonoidalClosed.pre i).naturality W.hom)
      (by rw [Category.id_comp, curry_pre_app]))
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _))

variable {ψ W i}

/-- The points over diagrams form a left fibration. -/
theorem leftFibrations_diagramPoints (hW : SSet.leftFibrations W.hom) :
    SSet.leftFibrations (diagramPoints ψ W).hom :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (IsPullback.of_hasPullback _ _) (SSet.leftFibrations_pullbackObjObjπ hW
      (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to L) W.hom
        initialIsInitial))

/-- Restriction of points is a left fibration. -/
theorem leftFibrations_diagramPointsRestrict (hW : SSet.leftFibrations W.hom) [Mono i] :
    SSet.leftFibrations (diagramPointsRestrict ψ W i).left := by
  let r : (ihom L).obj W.left ⟶ pullback ((ihom J).map W.hom) ((MonoidalClosed.pre i).app S) :=
    pullback.lift ((MonoidalClosed.pre i).app W.left) ((ihom L).map W.hom)
      (((MonoidalClosed.pre i).naturality W.hom).symm)
  have hr : SSet.leftFibrations r := SSet.leftFibrations_pullbackObjObjπ hW
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i W.hom)
  let c : pullback ((ihom J).map W.hom) (curry ((i ▷ B) ≫ ψ)) ⟶
      pullback ((ihom J).map W.hom) ((MonoidalClosed.pre i).app S) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ curry ψ) (by
      rw [Category.assoc, curry_pre_app]
      exact pullback.condition)
  have sq₁ : IsPullback c (pullback.snd _ _) (pullback.snd _ _) (curry ψ) :=
    IsPullback.of_right (h₁₂ := pullback.fst _ _) (h₂₂ := (MonoidalClosed.pre i).app S)
      (by
        rw [pullback.lift_fst, curry_pre_app]
        exact IsPullback.of_hasPullback _ _)
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
  refine MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (f' := pullback.fst _ _)
    (f := c) (g := r) ?_ hr
  refine IsPullback.of_bot (v₂₁ := pullback.snd _ _) (v₂₂ := pullback.snd _ _) (h₃₁ := curry ψ) ?_ ?_
    sq₁
  · have e : (diagramPointsRestrict ψ W i).left ≫ pullback.snd _ _ = pullback.snd _ _ :=
      Over.w (diagramPointsRestrict ψ W i)
    rw [e, pullback.lift_snd]
    exact IsPullback.of_hasPullback _ _
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd, ← Category.assoc]
      refine pullback.condition.trans ?_
      exact (congrArg (· ≫ curry ψ) (Over.w (diagramPointsRestrict ψ W i))).symm

/-- The points over diagrams are local along a monomorphism when `W` is at each vertex. -/
theorem restricts_diagramPoints (hW : SSet.leftFibrations W.hom) {K K' : Over B} (g : K ⟶ K')
    [Mono g.left]
    (h : ∀ l : L _⦋0⦌, Restricts
      (Over.homMk g.left rfl : Over.mk (g.left ≫ lift (SSet.const l) K'.hom ≫ ψ) ⟶
        Over.mk (lift (SSet.const l) K'.hom ≫ ψ)) W) :
    Restricts g (diagramPoints ψ W) := by
  let Φ : K'.left ⊗ L ⟶ S := (β_ _ _).hom ≫ (L ◁ K'.hom) ≫ ψ
  have hΦ : Restricts (Over.homMk (g.left ▷ L) rfl :
      Over.mk ((g.left ▷ L) ≫ Φ) ⟶ Over.mk Φ) W := by
    refine restricts_whiskerRight hW g.left Φ fun l => ?_
    have e : lift (𝟙 K'.left) (SSet.const l) ≫ Φ = lift (SSet.const l) K'.hom ≫ ψ := by
      simp only [Φ, ← Category.assoc]
      exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
    rw [e]
    exact h l
  intro P Q a ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let σ : ∀ (X Z : SSet.{u}), (X ⊗ L) ⊗ Z ⟶ L ⊗ (X ⊗ Z) := fun X Z =>
    lift (fst _ _ ≫ snd _ _) (fst X L ▷ Z)
  let τ : ∀ (X Z : SSet.{u}), L ⊗ (X ⊗ Z) ⟶ (X ⊗ L) ⊗ Z := fun X Z =>
    lift (lift (snd _ _ ≫ fst _ _) (fst _ _)) (snd _ _ ≫ snd _ _)
  have hτσ : ∀ (X Z : SSet.{u}), σ X Z ≫ τ X Z = 𝟙 _ := fun X Z => by
    ext n x <;> rfl
  let u₁ : (K'.left ⊗ L) ⊗ P ⟶ W.left := σ _ _ ≫ uncurry (u ≫ pullback.fst _ _)
  let v₁ : (K.left ⊗ L) ⊗ Q ⟶ W.left := σ _ _ ≫ uncurry (v ≫ pullback.fst _ _)
  have hsnd : ∀ {Z : SSet.{u}} (x : Z ⟶ (diagramPoints ψ W).left),
      uncurry (x ≫ pullback.fst _ _) ≫ W.hom = (L ◁ (x ≫ (diagramPoints ψ W).hom)) ≫ ψ := by
    intro Z x
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
      uncurry_natural_left, uncurry_curry]
    rfl
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (hΦ a ha) u₁ v₁
    (by
      change u₁ ≫ W.hom = fst _ _ ≫ Φ
      rw [Category.assoc, hsnd, hu]
      simp only [Φ, ← Category.assoc]
      exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [σ]) (by simp [σ])))
    (by
      change v₁ ≫ W.hom = fst _ _ ≫ (g.left ▷ L) ≫ Φ
      rw [Category.assoc, hsnd, hv, ← Over.w g]
      simp only [Φ, ← Category.assoc]
      exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp [σ]) (by simp [σ])))
    (by
      change ((g.left ▷ L) ▷ P) ≫ σ _ _ ≫ _ = ((K.left ⊗ L) ◁ a) ≫ σ _ _ ≫ _
      have e₁ : ((g.left ▷ L) ▷ P) ≫ σ K'.left P = σ K.left P ≫ (L ◁ (g.left ▷ P)) := rfl
      have e₂ : ((K.left ⊗ L) ◁ a) ≫ σ K.left Q = σ K.left P ≫ (L ◁ (K.left ◁ a)) := rfl
      rw [reassoc_of% e₁, reassoc_of% e₂, ← uncurry_natural_left, ← uncurry_natural_left,
        reassoc_of% huv])
  have hw₁ : w ≫ W.hom = fst _ _ ≫ Φ := hw
  refine ⟨pullback.lift (curry (τ _ _ ≫ w)) (fst _ _ ≫ K'.hom) ?_, pullback.lift_snd _ _ _, ?_, ?_⟩
  · rw [← curry_natural_right, ← curry_natural_left, Category.assoc, hw₁]
    simp only [Φ, ← Category.assoc]
    exact congrArg (fun z => curry (z ≫ ψ))
      (CartesianMonoidalCategory.hom_ext _ _ (by simp [τ]) (by simp [τ]))
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← curry_natural_left]
      refine (congrArg curry ?_).trans (curry_uncurry _)
      have e : (L ◁ (K'.left ◁ a)) ≫ τ K'.left Q = τ K'.left P ≫ ((K'.left ⊗ L) ◁ a) := rfl
      rw [reassoc_of% e]
      refine (congrArg (τ _ _ ≫ ·) hwu).trans ?_
      have e' : τ K'.left P ≫ σ K'.left P = 𝟙 _ := by ext n x <;> rfl
      rw [← Category.assoc, e', Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, whiskerLeft_fst_assoc]
      exact hu.symm
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, ← curry_natural_left]
      refine (congrArg curry ?_).trans (curry_uncurry _)
      have e : (L ◁ (g.left ▷ Q)) ≫ τ K'.left Q = τ K.left Q ≫ ((g.left ▷ L) ▷ Q) := rfl
      rw [reassoc_of% e]
      refine (congrArg (τ _ _ ≫ ·) hwv).trans ?_
      have e' : τ K.left Q ≫ σ K.left Q = 𝟙 _ := by ext n x <;> rfl
      rw [← Category.assoc, e', Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc, Over.w g]
      exact hv.symm

/-- When restriction of points is a trivial fibration, `W` is local along `i` in each diagram. -/
theorem restricts_of_rlp_diagramPointsRestrict [Mono i]
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (diagramPointsRestrict ψ W i).left)
    (b : B _⦋0⦌) :
    Restricts (Over.homMk i rfl : Over.mk (i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ) ⟶
      Over.mk (lift (𝟙 L) (SSet.const b) ≫ ψ)) W := by
  intro P Q a ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let u₁ : L ⊗ P ⟶ W.left := u
  let v₁ : J ⊗ Q ⟶ W.left := v
  have hu₁ : u₁ ≫ W.hom = fst _ _ ≫ lift (𝟙 L) (SSet.const b) ≫ ψ := hu
  have hv₁ : v₁ ≫ W.hom = fst _ _ ≫ i ≫ lift (𝟙 L) (SSet.const b) ≫ ψ := hv
  have := h a ha
  let top : P ⟶ pullback ((ihom L).map W.hom) (curry ψ) :=
    pullback.lift (curry u₁) (SSet.const b) (by
      rw [← curry_natural_right, ← curry_natural_left, hu₁]
      simp only [← Category.assoc]
      exact congrArg (fun z => curry (z ≫ ψ))
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
  let bot : Q ⟶ pullback ((ihom J).map W.hom) (curry ((i ▷ B) ≫ ψ)) :=
    pullback.lift (curry v₁) (SSet.const b) (by
      rw [← curry_natural_right, ← curry_natural_left, hv₁]
      simp only [← Category.assoc]
      exact congrArg (fun z => curry (z ≫ ψ))
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)))
  have sq : CommSq top a (diagramPointsRestrict ψ W i).left bot := ⟨by
    refine pullback.hom_ext ?_ ?_
    · simp only [Category.assoc, diagramPointsRestrict, Over.homMk_left, pullback.map, top, bot]
      erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc, curry_pre_app,
        ← curry_natural_left]
      exact congrArg curry huv
    · simp only [Category.assoc, diagramPointsRestrict, Over.homMk_left, pullback.map, top, bot]
      erw [pullback.lift_snd, pullback.lift_snd]
      erw [pullback.lift_snd]
      exact (SSet.comp_const _ _).symm⟩
  refine ⟨uncurry (sq.lift ≫ pullback.fst _ _), ?_, ?_, ?_⟩
  · change uncurry (sq.lift ≫ pullback.fst _ _) ≫ W.hom =
      fst L Q ≫ lift (𝟙 L) (SSet.const b) ≫ ψ
    have e : sq.lift ≫ pullback.snd _ _ = SSet.const b := by
      have e₁ := Over.w (diagramPointsRestrict ψ W i)
      refine (congrArg (sq.lift ≫ ·) e₁.symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) sq.fac_right).trans ?_)
      exact pullback.lift_snd _ _ _
    rw [← uncurry_natural_right, Category.assoc, pullback.condition, reassoc_of% e,
      uncurry_natural_left, uncurry_curry]
    simp only [← Category.assoc]
    exact congrArg (· ≫ ψ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp))
  · change (L ◁ a) ≫ uncurry (sq.lift ≫ pullback.fst _ _) = u₁
    rw [← uncurry_natural_left]
    refine (congrArg uncurry ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ pullback.fst _ _) sq.fac_left).trans (pullback.lift_fst _ _ _)))).trans ?_
    exact uncurry_curry _
  · change (i ▷ Q) ≫ uncurry (sq.lift ≫ pullback.fst _ _) = v₁
    rw [← uncurry_pre_app]
    refine (congrArg uncurry ?_).trans (uncurry_curry v₁)
    have e := congrArg (· ≫ pullback.fst _ _) sq.fac_right
    simp only [Category.assoc, diagramPointsRestrict, Over.homMk_left, pullback.map] at e
    erw [pullback.lift_fst, pullback.lift_fst] at e
    exact (Category.assoc _ _ _).trans e

end InfinityCat
