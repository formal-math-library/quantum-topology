/-
Pillows with the unit object at the new vertex.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFourOpposite
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.PillowPair
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.States.Pairs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Loop

/-!
# Pillows with the unit object

Every pillow gives way to one with the unit object at two of the three new faces.  The coupon of its
lower tetrahedron is then a map of the covered face, and can move into the tetrahedron below it.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_threeFactors`: maps as three tetrahedra at an edge.
* `FurtherTheorems.GeneralisedOrbifolds.exists_slideBall`: a map moves between two tetrahedra.
* `FurtherTheorems.GeneralisedOrbifolds.IsPillowValue.exists_picture_unit`: the pillow gives way to one
  with the unit object.
-/

open CategoryTheory MonoidalCategory DefectTQFT DefectTQFT.MoveBall TensorCat

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Factors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Every map of threefold products is one of three tetrahedra around an edge.** -/
theorem exists_threeFactors {a f q e z v : C} (F : a ⊗ f ⊗ q ⟶ e ⊗ z ⊗ v) :
    ∃ (g s t : C) (t₁ : a ⊗ f ⟶ g ⊗ s) (t₂ : s ⊗ q ⟶ t ⊗ v) (t₃ : g ⊗ t ⟶ e ⊗ z),
      (α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫ t₃ ▷ v ≫
        (α_ _ _ _).hom = F := by
  obtain ⟨G, hG⟩ := (tensorRightHomEquiv (a ⊗ f) q (qᘁ : C) (e ⊗ z ⊗ v)).symm.surjective
    ((α_ a f q).hom ≫ F)
  refine ⟨e, (z ⊗ v) ⊗ (qᘁ : C), z, G ≫ (α_ _ _ _).hom,
    (α_ _ _ _).hom ≫ (z ⊗ v) ◁ ε_ q (qᘁ : C) ≫ (ρ_ _).hom, 𝟙 _, ?_⟩
  rw [← cancel_epi (α_ a f q).hom, ← hG]
  simp [tensorRightHomEquiv]

end Factors

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {a b b' e f q v z : C}

omit [MonoidalPreadditive C] [Preadditive C] in
/-- A loop of the unit object. -/
theorem loopLeft_unit_whiskerLeft (hθ : TensorCat.IsTwist θ) {M N : C} (f : M ⟶ N) :
    loopLeft θ (𝟙_ C ◁ f) = f := by
  have key : ∀ (Y : C) [ExactPairing (𝟙_ C) Y],
      η_ (𝟙_ C) Y ≫ (β_ (𝟙_ C) Y).hom ≫ ε_ (𝟙_ C) Y = 𝟙 _ := fun Y _ =>
    Pivotal.coevaluation_comp_swapEvaluation_unit Y
  rw [← Category.id_comp (𝟙_ C ◁ f), loopLeft_comp_whiskerLeft, loopLeft, coevaluationTwisted,
    hθ.app_unit]
  simp only [whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    Category.assoc, key, Category.comp_id, id_whiskerRight, Iso.inv_hom_id]

omit [MonoidalPreadditive C] [Preadditive C] in
/-- A loop of the unit object. -/
theorem unit_whiskerLeft_loopLeft (hθ : TensorCat.IsTwist θ) {M N : C} (f : 𝟙_ C ⊗ M ⟶ 𝟙_ C ⊗ N) :
    𝟙_ C ◁ loopLeft θ f = f := by
  obtain ⟨f, rfl⟩ : ∃ g : M ⟶ N, 𝟙_ C ◁ g = f := ⟨(λ_ M).inv ≫ f ≫ (λ_ N).hom, by simp⟩
  rw [loopLeft_unit_whiskerLeft hθ]

/-- A map can move between the two tetrahedra of `{1, 4}`. -/
theorem exists_hasValue_oneFour {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : a ⊗ b ⟶ e ⊗ v}
    {u₁' : f ⊗ q ⟶ b' ⊗ z} {u₂' : a ⊗ b' ⟶ e ⊗ v}
    (h : a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z = a ◁ u₁' ≫ (α_ _ _ _).inv ≫ u₂' ▷ z) :
    ∃ (g s t : C) (g₀ g₂ g₃ : Arrow C),
      oneFourBall.HasValue hθ (triangleColours a b e f g q s t v z)
        ![g₀, Arrow.mk u₂, g₂, g₃, Arrow.mk u₁] (1 : k) 1 ∧
      oneFourBall.HasValue hθ (triangleColours a b' e f g q s t v z)
        ![g₀, Arrow.mk u₂', g₂, g₃, Arrow.mk u₁'] (1 : k) 1 := by
  obtain ⟨g, s, t, t₁, t₂, t₃, hF⟩ := exists_threeFactors
    (a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom ≫ e ◁ (β_ z v).inv)
  refine ⟨g, s, t, _, _, _, hasValue_oneFour hθ (hF.trans (one_smul k _).symm),
    hasValue_oneFour hθ (hF.trans ((one_smul k _).trans ?_).symm)⟩
  simpa only [Category.assoc] using congrArg (· ≫ (α_ e v z).hom ≫ e ◁ (β_ z v).inv) h.symm

/-- A map can move between the two tetrahedra of `{1, 4}`, in the opposite sign. -/
theorem exists_hasValue_oneFour_opposite {u₁ : e ⊗ v ⟶ a ⊗ b} {u₂ : b ⊗ z ⟶ f ⊗ q}
    {u₁' : e ⊗ v ⟶ a ⊗ b'} {u₂' : b' ⊗ z ⟶ f ⊗ q}
    (h : u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂ = u₁' ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂') :
    ∃ (g s t : C) (g₀ g₂ g₃ : Arrow C),
      oneFourBallMirror.HasValue hθ (triangleColours a b e f g q s t v z)
        ![g₀, Arrow.mk u₁, g₂, g₃, Arrow.mk u₂] (1 : k) 1 ∧
      oneFourBallMirror.HasValue hθ (triangleColours a b' e f g q s t v z)
        ![g₀, Arrow.mk u₁', g₂, g₃, Arrow.mk u₂'] (1 : k) 1 := by
  obtain ⟨g, t, s, t₁, t₂, t₃, hF⟩ := exists_threeFactors
    (e ◁ (β_ z v).hom ≫ (α_ _ _ _).inv ≫ u₁ ▷ z ≫ (α_ _ _ _).hom ≫ a ◁ u₂)
  refine ⟨g, s, t, _, _, _, hasValue_oneFour_opposite hθ (hF.trans (one_smul k _).symm),
    hasValue_oneFour_opposite hθ (hF.trans ((one_smul k _).trans ?_).symm)⟩
  rw [h]

/-- A map can move between the two tetrahedra of `{1, 4}`. -/
theorem exists_slideBall [MonoidalLinear k C] (σ : Bool) : ∃ Q : PatternBall (!σ) {1, 4},
    ∀ {X : Fin 4 → C} {Y : C} {g l g₀ : Arrow C} {r : k},
      IsPillowValue θ σ X Y (X 1) (𝟙_ C) (𝟙_ C) g l (Arrow.mk (𝟙 (𝟙_ C ⊗ X 1))) g₀ r →
      ∃ (g₁ s t : C) (g₂ g₃ g₅ : Arrow C),
        Q.HasValue hθ (triangleColours (𝟙_ C) Y (𝟙_ C) (X 2) g₁ (X 0) s t (X 1) (X 3))
          ![g₂, l, g₃, g₅, g] (1 : k) 1 ∧
        Q.HasValue hθ (triangleColours (𝟙_ C) (X 1) (𝟙_ C) (X 2) g₁ (X 0) s t (X 1) (X 3))
          ![g₂, Arrow.mk (r • 𝟙 (𝟙_ C ⊗ X 1)), g₃, g₅, g₀] (1 : k) 1 := by
  cases σ
  · refine ⟨oneFourBallMirror, fun {X Y g l g₀ r} h => ?_⟩
    obtain ⟨g', p, n, g₀', rfl, rfl, hn, rfl, h⟩ := h
    obtain rfl : n = 𝟙 _ := ((Arrow.mk_inj _ _).1 hn).symm
    rw [Category.id_comp] at h
    refine exists_hasValue_oneFour_opposite hθ ?_
    have e : p ▷ X 3 ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ g' =
        (α_ _ _ _).hom ≫ 𝟙_ C ◁ ((loopLeft θ p ▷ X 3) ≫ g') := by
      conv_lhs => rw [← unit_whiskerLeft_loopLeft hθ.1 p]
      simp
    rw [e, h]
    simp
  · refine ⟨oneFourBall, fun {X Y g l g₀ r} h => ?_⟩
    obtain ⟨g', n, p, g₀', rfl, rfl, hp, rfl, h⟩ := h
    obtain rfl : p = 𝟙 _ := ((Arrow.mk_inj _ _).1 hp).symm
    rw [Category.comp_id] at h
    refine exists_hasValue_oneFour hθ ?_
    have e : 𝟙_ C ◁ g' ≫ (α_ _ _ _).inv ≫ n ▷ X 3 =
        𝟙_ C ◁ (g' ≫ (loopLeft θ n ▷ X 3)) ≫ (α_ _ _ _).inv := by
      conv_lhs => rw [← unit_whiskerLeft_loopLeft hθ.1 n]
      simp
    rw [e, h]
    simp

/-- **Every pillow gives way to one with the unit object.** -/
theorem IsPillowValue.exists_picture_unit {σ : Bool} {X : Fin 4 → C} {Y a b c : C}
    {g l u g₀ : Arrow C} {r : k} (h : IsPillowValue θ σ X Y a b c g l u g₀ r) :
    ∃ l' : Arrow C,
      IsPillowValue θ σ X Y (X 1) (𝟙_ C) (𝟙_ C) g l' (Arrow.mk (𝟙 (𝟙_ C ⊗ X 1))) g₀ r ∧
      ∃ D : ((pillowBall σ).comap fun _ : Bool => true).Picture C,
        (∀ (t : Fin 3) j, (D.data false).obj (t, j) =
          pillowColours ![X 0, Y, X 2, X 3] (X 1) a b c t j) ∧
        (∀ t : Fin 3, Arrow.mk ((D.data false).coupon t) = ![g, l, u] t) ∧
        (∀ (t : Fin 3) j, (D.data true).obj (t, j) =
          pillowColours ![X 0, Y, X 2, X 3] (X 1) (X 1) (𝟙_ C) (𝟙_ C) t j) ∧
        (∀ t : Fin 3, Arrow.mk ((D.data true).coupon t) =
          ![g, l', Arrow.mk (𝟙 (𝟙_ C ⊗ X 1))] t) ∧ D.HasRatio hθ (1 : k) 1 := by
  cases σ
  · obtain ⟨g', p, n, g₀', rfl, rfl, rfl, rfl, h⟩ := h
    refine ⟨Arrow.mk (𝟙_ C ◁ loopLeft θ (n ≫ p)), ⟨g', _, 𝟙 _, g₀', rfl, rfl, rfl, rfl, by
      rwa [Category.id_comp, loopLeft_unit_whiskerLeft hθ.1]⟩, ?_⟩
    obtain ⟨D, hobj, hcoupon, hD⟩ := exists_picture_pillowPair (k := k) hθ false
      (X := ![X 0, Y, X 2, X 3]) (g := Arrow.mk g') ⟨rfl, rfl⟩ (Y := X 1)
      (a := fun i => bif i then X 1 else a) (b := fun i => bif i then 𝟙_ C else b)
      (c := fun i => bif i then 𝟙_ C else c)
      (n := fun | false => n | true => 𝟙 (𝟙_ C ⊗ X 1))
      (p := fun | false => p | true => 𝟙_ C ◁ loopLeft θ (n ≫ p))
      (by
        rw [← loopLeft_eq_leftPartialTrace hθ, ← loopLeft_eq_leftPartialTrace hθ]
        exact (congrArg _ (Category.id_comp _)).trans (loopLeft_unit_whiskerLeft hθ.1 _))
    exact ⟨D, hobj false, hcoupon false, hobj true, hcoupon true, hD⟩
  · obtain ⟨g', n, p, g₀', rfl, rfl, rfl, rfl, h⟩ := h
    refine ⟨Arrow.mk (𝟙_ C ◁ loopLeft θ (n ≫ p)), ⟨g', _, 𝟙 _, g₀', rfl, rfl, rfl, rfl, by
      rwa [Category.comp_id, loopLeft_unit_whiskerLeft hθ.1]⟩, ?_⟩
    obtain ⟨D, hobj, hcoupon, hD⟩ := exists_picture_pillowPair (k := k) hθ true
      (X := ![X 0, Y, X 2, X 3]) (g := Arrow.mk g') ⟨rfl, rfl⟩ (Y := X 1)
      (a := fun i => bif i then X 1 else a) (b := fun i => bif i then 𝟙_ C else b)
      (c := fun i => bif i then 𝟙_ C else c)
      (n := fun | false => n | true => 𝟙_ C ◁ loopLeft θ (n ≫ p))
      (p := fun | false => p | true => 𝟙 (𝟙_ C ⊗ X 1))
      (by
        rw [← loopLeft_eq_leftPartialTrace hθ, ← loopLeft_eq_leftPartialTrace hθ]
        exact (congrArg _ (Category.comp_id _)).trans (loopLeft_unit_whiskerLeft hθ.1 _))
    exact ⟨D, hobj false, hcoupon false, hobj true, hcoupon true, hD⟩

/-- **The pillows with the unit object** on a tetrahedron. -/
theorem exists_picture_unit [MonoidalLinear k C] {σ : Bool} {X : Fin 4 → C} {g : Arrow C}
    (hg : HasEnds σ X g) (r : k) :
    ∃ D : (pillowBall σ).Picture C, D.ball.PillowCoordinates (0 : Fin 1) (Equiv.refl (Fin 3)) ∧
      (∀ (t : Fin 1) j, (D.data false).obj (t, j) = X j) ∧
      (∀ t : Fin 1, Arrow.mk ((D.data false).coupon t) = g) ∧
      (∀ (t : Fin 3) j, (D.data true).obj (t, j) =
        pillowColours X (X 1) (X 1) (𝟙_ C) (𝟙_ C) t j) ∧
      (∀ t : Fin 3, Arrow.mk ((D.data true).coupon t) =
        ![g, Arrow.mk (r • 𝟙 (𝟙_ C ⊗ X 1)), Arrow.mk (𝟙 (𝟙_ C ⊗ X 1))] t) ∧
      D.HasRatio hθ r 1 := by
  have h : r • 𝟙 (𝟙_ C ⊗ X 1) = 𝟙_ C ◁ (r • 𝟙 (X 1)) := by simp
  cases σ
  · exact exists_picture_pillowBall hθ false hg (n := 𝟙 (𝟙_ C ⊗ X 1)) (p := r • 𝟙 (𝟙_ C ⊗ X 1)) (by
      rw [← loopLeft_eq_leftPartialTrace hθ, Category.id_comp, h, loopLeft_unit_whiskerLeft hθ.1])
  · exact exists_picture_pillowBall hθ true hg (n := r • 𝟙 (𝟙_ C ⊗ X 1)) (p := 𝟙 (𝟙_ C ⊗ X 1)) (by
      rw [← loopLeft_eq_leftPartialTrace hθ, Category.comp_id, h, loopLeft_unit_whiskerLeft hθ.1])

end FurtherTheorems.GeneralisedOrbifolds

end
