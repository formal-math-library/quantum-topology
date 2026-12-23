import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.LeftFibrationTransport
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues
import Canon.Lemmas.InfinityCat.ArrowFamily

/-!
# Spaces at the two ends of an arrow with backward lifts

Let `W` be covariant in operations and in the points of a base.  If families of
arrows among the identity of `a` and `f : a ⟶ b` lift backwards, relative to a part where they
are constant, then pushing forward along `f` is an equivalence over the base from the space over
`a` to the space over `b`.

See more: Lurie, *Higher topos theory*, 2.1.2.

## Main definitions and results

* `LanglandsTheory.HasBackwardLifts`: the lifting property.
* `LanglandsTheory.exists_arrowPushforward`: the map between the spaces with its paths.
* `LanglandsTheory.isEquivalenceOver_pushforward`: it is an equivalence over the base.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat
open LanglandsSpectral (operationPoints)

noncomputable section

namespace LanglandsTheory

/-- An arrow of a category as an edge `Δ[1] ⟶ nerve C` of its nerve. -/
abbrev arrowInterval {C : Type w} [Category.{0} C] {x y : C} (h : x ⟶ y) :
    (Δ[1] : SSet.{w}) ⟶ nerve C :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ h)

/-- A family of arrows that is constant at `h` has the edge of `h` as its cylinder. -/
theorem nerveArrowCylinder_constant {C : Type w} [Category.{0} C] {Z : SSet.{w}} {x y : C}
    (h : x ⟶ y) :
    nerveArrowCylinder (SSet.const (X := Z) (nerveEquiv.symm (Arrow.mk h))) =
      snd Z Δ[1] ≫ arrowInterval h := by
  have key : lift (SSet.const (nerveEquiv.symm (Arrow.mk h))) (𝟙 (Δ[1] : SSet.{w})) ≫
      nerveHomotopy Arrow.leftToRight = arrowInterval h :=
    SSet.yonedaEquiv.eq_symm_apply.2 (component_nerveHomotopy Arrow.leftToRight (Arrow.mk h))
  rw [← key, nerveArrowCylinder, ← Category.assoc]
  congr 1

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {W B : SSet.{w}}
  (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B)

/-- The points over an operation lie over it. -/
theorem operationPoints_snd_comp (a : Operation π) :
    pullback.snd (SSet.const (nerveEquiv.symm a) : Δ[0] ⟶ nerve (Operation π)) ω ≫ ω =
      SSet.const (nerveEquiv.symm a) :=
  pullback.condition.symm.trans (SSet.comp_const _ _)

/-- The space over an operation is the base change of the space along it. -/
theorem isPullback_operationPoints (a : Operation π) :
    IsPullback (pullback.snd _ _) (operationPoints.base ω β a) (lift ω β)
      (lift (SSet.const (nerveEquiv.symm a)) (𝟙 B)) := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) s.fst ?_) (fun s => ?_)
    (fun s => ?_) (fun s m hm hm' => ?_)⟩⟩
  · rw [comp_lift, comp_lift, operationPoints_snd_comp, Category.comp_id]
    exact congrArg (lift · _) (SSet.comp_const _ _).symm
  · have h := s.condition =≫ fst _ _
    rw [Category.assoc, lift_fst, Category.assoc, lift_fst] at h
    exact (SSet.comp_const _ _).trans (h.trans (SSet.comp_const _ _)).symm
  · exact pullback.lift_snd _ _ _
  · have h := s.condition =≫ snd _ _
    rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.comp_id] at h
    rw [pullback.lift_snd_assoc, h]
  · exact pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (hm.trans (pullback.lift_snd _ _ _).symm)

variable {ω β} {a b : Operation π} (f : a ⟶ b) (hW : leftFibrations (lift ω β))

include hW in
/-- The space over an operation is a left fibration over the base. -/
theorem leftFibrations_operationPoints (a : Operation π) :
    leftFibrations (operationPoints.base ω β a) :=
  MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_operationPoints ω β a) hW

include hW in
/-- **Pushing forward along an arrow.** -/
theorem exists_arrowPushforward :
    ∃ (T : operationPoints ω a ⟶ operationPoints ω b) (P : operationPoints ω a ⊗ Δ[1] ⟶ W),
      P ≫ ω = snd _ _ ≫ arrowInterval f ∧ P ≫ β = fst _ _ ≫ operationPoints.base ω β a ∧
        ι₀ ≫ P = pullback.snd _ _ ∧ ι₁ ≫ P = T ≫ pullback.snd _ _ := by
  obtain ⟨P, hP, -, hP₀⟩ := hW.exists_homotopy_lift (⊥ : (operationPoints ω a).Subcomplex).ι
    (lift (snd (operationPoints ω a) Δ[1] ≫ arrowInterval f) (fst _ _ ≫ operationPoints.base ω β a))
    (fst _ _ ≫ (⊥ : (operationPoints ω a).Subcomplex).ι ≫ pullback.snd _ _) (pullback.snd _ _)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim) (by
      rw [comp_lift, comp_lift, ι₀_snd_assoc, ι₀_fst_assoc, operationPoints_snd_comp,
        SSet.const_comp]
      refine congrArg (lift · _) (congrArg SSet.const (Eq.trans ?_
        (yonedaEquiv_symm_app_zero (X := nerve (Operation π)) (ComposableArrows.mk₁ f)).symm))
      exact ComposableArrows.ext₀ rfl)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  have hω : P ≫ ω = snd _ _ ≫ arrowInterval f := by simpa using hP =≫ fst _ _
  refine ⟨pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ P) ?_, P, hω,
    by simpa using hP =≫ snd _ _, hP₀, (pullback.lift_snd _ _ _).symm⟩
  rw [Category.assoc, hω, ι₁_snd_assoc]
  refine (SSet.comp_const _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
  refine congrArg SSet.const (Eq.trans ?_
    (yonedaEquiv_symm_app_one (X := nerve (Operation π)) (ComposableArrows.mk₁ f)).symm)
  exact ComposableArrows.ext₀ rfl

/-- The arrows of arrows from the identity of the source to the arrow itself. -/
abbrev toArrow : (Δ[1] : SSet.{w}) ⟶ nerve (Arrow (Operation π)) :=
  arrowInterval (Arrow.homMk (u := 𝟙 a) (v := f) (by simp) : Arrow.mk (𝟙 a) ⟶ Arrow.mk f)

variable (ω β) in
/-- Families of arrows among the identity of the source and `f` lift backwards, relative to a part
where they are constant. -/
def HasBackwardLifts : Prop :=
  ∀ ⦃C : SSet.{w}⦄ (u : C ⟶ Δ[1]) (A : C.Subcomplex) (v : C ⟶ W),
    v ≫ ω = (u ≫ toArrow f) ≫ nerveMap Arrow.rightFunc →
      A.ι ▷ Δ[1] ≫ nerveArrowCylinder (u ≫ toArrow f) = fst _ _ ≫ A.ι ≫ v ≫ ω →
        ∃ l : C ⊗ Δ[1] ⟶ W, ι₁ ≫ l = v ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ v ∧
          l ≫ ω = nerveArrowCylinder (u ≫ toArrow f) ∧ l ≫ β = fst _ _ ≫ v ≫ β

variable {f} in
include hW in
/-- **Pushing forward along an arrow with backward lifts is an equivalence over the base.** -/
theorem isEquivalenceOver_pushforward [Quasicategory B]
    (hlift : HasBackwardLifts ω β f)
    {T : operationPoints ω a ⟶ operationPoints ω b} {P : operationPoints ω a ⊗ Δ[1] ⟶ W}
    (hPω : P ≫ ω = snd _ _ ≫ arrowInterval f) (hPβ : P ≫ β = fst _ _ ≫ operationPoints.base ω β a)
    (hP₀ : ι₀ ≫ P = pullback.snd _ _) (hP₁ : ι₁ ≫ P = T ≫ pullback.snd _ _) :
    IsEquivalenceOver (operationPoints.base ω β a) (operationPoints.base ω β b) T := by
  have := InfinityCat.quasicategory_tensorObj (nerve (Operation π)) B
  have hT : T ≫ operationPoints.base ω β b = operationPoints.base ω β a := by
    rw [← reassoc_of% hP₁, hPβ, ι₁_fst_assoc]
  let Cyl := pushout (ι₁ : operationPoints ω a ⟶ operationPoints ω a ⊗ Δ[1]) T
  let i : operationPoints ω a ⊗ Δ[1] ⟶ Cyl := pushout.inl _ _
  let j : operationPoints ω b ⟶ Cyl := pushout.inr _ _
  have hij : ι₁ ≫ i = T ≫ j := pushout.condition
  -- the family of arrows and the points at its ends
  let u : Cyl ⟶ Δ[1] := pushout.desc (snd _ _)
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (by rw [ι₁_snd, SSet.comp_const])
  have hiu : i ≫ u = snd _ _ := pushout.inl_desc _ _ _
  have hju : j ≫ u = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := pushout.inr_desc _ _ _
  let v : Cyl ⟶ W := pushout.desc P (pullback.snd _ _) hP₁
  have hiv : i ≫ v = P := pushout.inl_desc _ _ _
  have hjv : j ≫ v = pullback.snd _ _ := pushout.inr_desc _ _ _
  have hright : toArrow f ≫ nerveMap Arrow.rightFunc = arrowInterval f := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans (Eq.trans ?_
      (Equiv.apply_symm_apply _ _).symm)
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hleft : toArrow f ≫ nerveMap Arrow.leftFunc = SSet.const (nerveEquiv.symm a) := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    refine (congrArg _ (Equiv.apply_symm_apply _ _)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hf₀ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ toArrow f =
      (SSet.const (nerveEquiv.symm (Arrow.mk (𝟙 a))) : operationPoints ω a ⟶ _) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_zero _).trans (ComposableArrows.ext₀ rfl))
  have hf₁ : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) ≫ toArrow f =
      (SSet.const (nerveEquiv.symm (Arrow.mk f)) : operationPoints ω b ⟶ _) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const ((yonedaEquiv_symm_app_one _).trans (ComposableArrows.ext₀ rfl))
  have hvω : v ≫ ω = (u ≫ toArrow f) ≫ nerveMap Arrow.rightFunc := by
    refine pushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hiv, hPω, Category.assoc u, hright, ← Category.assoc i, hiu]
    · rw [← Category.assoc, hjv, operationPoints_snd_comp, ← Category.assoc j, ← Category.assoc j,
        hju, hf₁]
      exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.const_comp _ _).symm
  let s : operationPoints ω a ⟶ Cyl := ι₀ ≫ i
  let A : Cyl.Subcomplex := Subcomplex.range s
  have hsA : Subcomplex.toRange s ≫ A.ι = s := rfl
  have hcanc : ∀ {Z : SSet.{w}} {g g' : (A : SSet.{w}) ⊗ Δ[1] ⟶ Z},
      Subcomplex.toRange s ▷ Δ[1] ≫ g = Subcomplex.toRange s ▷ Δ[1] ≫ g' → g = g' := by
    intro Z g g' h
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨_, x, rfl⟩, t⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d)
      ((x, t) : (operationPoints ω a ⊗ Δ[1] : SSet.{w}).obj d)
  have hA : A.ι ▷ Δ[1] ≫ nerveArrowCylinder (u ≫ toArrow f) = fst _ _ ≫ A.ι ≫ v ≫ ω := by
    refine hcanc ?_
    rw [whiskerRight_fst_assoc, reassoc_of% hsA, ← comp_whiskerRight_assoc, hsA, nerveArrowCylinder,
      ← comp_whiskerRight_assoc]
    have e : s ≫ u ≫ toArrow f = SSet.const (nerveEquiv.symm (Arrow.mk (𝟙 a))) := by
      rw [show s ≫ u ≫ toArrow f = ι₀ ≫ (i ≫ u) ≫ toArrow f by simp [s], hiu, ι₀_snd_assoc, hf₀]
    rw [e, show s ≫ v ≫ ω = ι₀ ≫ (i ≫ v) ≫ ω by simp [s], hiv, reassoc_of% hP₀,
      operationPoints_snd_comp]
    refine (nerveArrowCylinder_constant.{w} (𝟙 a)).trans ?_
    refine Eq.trans ?_ ((SSet.comp_const (snd _ _) _).trans (SSet.comp_const _ _).symm)
    refine congrArg (snd _ _ ≫ ·) (SSet.yonedaEquiv.injective ?_)
    refine (Equiv.apply_symm_apply _ _).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨l, hl₁, hlA, hlω, hlβ⟩ := hlift u A v hvω hA
  let m : Cyl ⟶ operationPoints ω a :=
    pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₀ ≫ l) (by
    rw [Category.assoc, hlω, ι₀_nerveArrowCylinder, Category.assoc, hleft]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm)
  have hm : m ≫ pullback.snd _ _ = ι₀ ≫ l := pullback.lift_snd _ _ _
  have hmβ : m ≫ operationPoints.base ω β a = v ≫ β := by
    rw [reassoc_of% hm, hlβ, ι₀_fst_assoc]
  let S : operationPoints ω b ⟶ operationPoints ω a := j ≫ m
  have hS : S ≫ operationPoints.base ω β a = operationPoints.base ω β b := by
    rw [Category.assoc, hmβ, reassoc_of% hjv]
  refine ⟨hT, S, hS, ?_, ?_⟩
  · refine areNaturallyEquivalentOver_of_overHomotopy (T := Over.mk (operationPoints.base ω β a))
      (Q := Over.mk (operationPoints.base ω β a)) (leftFibrations_operationPoints hW a) (i ≫ m)
      ?_ ?_ ?_
    · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      have h := congrArg (fun g => Subcomplex.toRange s ▷ Δ[1] ≫ g) hlA
      simp only [← comp_whiskerRight_assoc, hsA] at h
      have h' := congrArg (ι₀ ≫ ·) h
      simp only [ι₀_comp_assoc] at h'
      simp only [Category.assoc, hm]
      exact h'.trans ((Category.assoc _ _ _).trans
        ((congrArg (ι₀ ≫ ·) hiv).trans hP₀))
    · rw [← Category.assoc, hij, Category.assoc]
    · change (i ≫ m) ≫ operationPoints.base ω β a = _
      rw [Category.assoc, hmβ, reassoc_of% hiv, hPβ]
      rfl
  · obtain ⟨γ, hγ₀, hγ₁⟩ := hW.exists_verticalPath_of_start (S ▷ Δ[1] ≫ P) (j ▷ Δ[1] ≫ l) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [hPω, hlω, nerveArrowCylinder, ← comp_whiskerRight_assoc, ← Category.assoc j, hju, hf₁,
          whiskerRight_snd_assoc]
        exact (nerveArrowCylinder_constant.{w} f).symm
      · simp only [Category.assoc, lift_snd]
        rw [hPβ, hlβ, whiskerRight_fst_assoc, whiskerRight_fst_assoc, hS, reassoc_of% hjv])
      (by rw [ι₀_comp_assoc, hP₀, ι₀_comp_assoc, ← hm, Category.assoc])
    refine hW.areNaturallyEquivalentOver_of_verticalPath (isPullback_operationPoints ω β b)
      (by rw [Category.assoc, hT, hS]) (Category.id_comp _) γ ?_ ?_
    · rw [hγ₀, ι₁_comp_assoc, hP₁]
      exact (Category.assoc _ _ _).symm
    · rw [hγ₁, ι₁_comp_assoc, hl₁, hjv, Category.id_comp]

end LanglandsTheory

end
