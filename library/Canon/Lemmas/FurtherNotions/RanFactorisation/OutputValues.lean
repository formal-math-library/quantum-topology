import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.LanglandsTheory.Family.LiftsAlongParts
import Canon.Lemmas.FurtherNotions.RanFactorisation.DiagramOverBase
import Canon.Lemmas.FurtherNotions.RanFactorisation.ValuesOver

/-!
# Families over operations that depend on a value of the output

A functor `G` to the index category of a diagram of simplicial sets gives a family over the nerve of
its source, whose value at an object is that of the diagram at its image under `G`.  For a category
of operations this family lifts with the outputs if `G` does not see the inputs.

## Main definitions and results

* `FurtherNotions.valueFamily`: the family, with `FurtherNotions.valueFamily.leftFibrations_lift`.
* `FurtherNotions.valueFamily.liftsAlongOutputs`: it lifts with the outputs.
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.Monadicity LanglandsSpectral

open Export (relativeNerve)

noncomputable section

namespace FurtherNotions

variable {C I : Type w} [Category.{0} C] [SmallCategory I] (G : C ⥤ I) (F : I ⥤ SSet.{w})
  {B Z : SSet.{w}} (ε : F ⟶ (Functor.const I).obj B)

/-- The family over the objects of a category given by a diagram on their values. -/
abbrev valueFamily : SSet.{w} :=
  pullback (largeNerveMap G) (Export.relativeNerve.proj F)

namespace valueFamily

/-- The object. -/
abbrev index : valueFamily G F ⟶ nerve C :=
  pullback.fst _ _

variable {F} in
/-- The point of the base. -/
abbrev base : valueFamily G F ⟶ B :=
  pullback.snd _ _ ≫ relativeNerveDesc ε

variable {F} in
/-- It is a left fibration if the diagram consists of left fibrations. -/
theorem leftFibrations_lift (hε : ∀ i, leftFibrations (ε.app i)) :
    leftFibrations (lift (index G F) (base G ε)) := by
  have ht : IsPullback (largeNerveMap G ▷ B) (fst (nerve C) B) (fst (nerve I) B)
      (largeNerveMap G) :=
    IsPullback.mk' (whiskerRight_fst _ B)
      (fun _ φ φ' h₁ h₂ => CartesianMonoidalCategory.hom_ext _ _ h₂
        (by simpa using congrArg (· ≫ snd (nerve I) B) h₁))
      fun _ u v huv => ⟨lift v (u ≫ snd (nerve I) B),
        CartesianMonoidalCategory.hom_ext _ _ (by simp [huv]) (by simp), lift_fst _ _⟩
  refine MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (IsPullback.of_bot
    (t := ht) (h₁₁ := pullback.snd (largeNerveMap G) (Export.relativeNerve.proj F)) ?_ ?_)
    (leftFibrations_relativeNerveDesc ε hε)
  · rw [lift_fst, lift_fst]
    exact (IsPullback.of_hasPullback _ _).flip
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc]
      exact pullback.condition.symm
    · rw [Category.assoc, Category.assoc, lift_snd, whiskerRight_snd, lift_snd]

end valueFamily

variable {G} in
/-- Arrows with trivial values have a constant cylinder of values. -/
theorem nerveArrowCylinder_largeNerveMap (θ : Z ⟶ nerve (Arrow C))
    (h : ∀ z : Z _⦋0⦌, ∃ e : G.obj (nerveEquiv (θ.app _ z)).left =
      G.obj (nerveEquiv (θ.app _ z)).right, G.map (nerveEquiv (θ.app _ z)).hom = eqToHom e) :
    nerveArrowCylinder θ ≫ largeNerveMap G =
      fst _ _ ≫ (θ ≫ nerveMap Arrow.rightFunc) ≫ largeNerveMap G := by
  refine cylinder_hom_ext ?_ ?_ fun z => ?_
  · rw [← Category.assoc, ι₀_nerveArrowCylinder, ι₀_fst_assoc]
    refine hom_ext_of_app_one fun x => ?_
    let σ : ComposableArrows (Arrow C) 1 := θ.app _ x
    have h₀ : ∀ i : Fin 2, ∃ e : G.obj (σ.obj i).left = G.obj (σ.obj i).right,
        G.map (σ.obj i).hom = eqToHom e := fun i => by
      have h₁ := h (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op x)
      rw [NatTrans.naturality_apply θ] at h₁
      exact h₁
    obtain ⟨a, ha⟩ := h₀ 0
    obtain ⟨b, hb⟩ := h₀ 1
    refine ComposableArrows.ext₁ a b ?_
    change G.map (σ.map _).left = eqToHom _ ≫ G.map (σ.map _).right ≫ eqToHom _
    have hw := congrArg G.map (Arrow.w (σ.map (homOfLE (Fin.zero_le 1))))
    rw [G.map_comp, G.map_comp] at hw
    rw [← Category.assoc, ← comp_eqToHom_iff b]
    exact (congrArg (_ ≫ ·) hb).symm.trans (hw.trans (congrArg (· ≫ _) ha))
  · rw [← Category.assoc, ι₁_nerveArrowCylinder, ι₁_fst_assoc]
  · obtain ⟨a, ha⟩ := h z
    refine (congrArg (fun σ : ComposableArrows C 1 => (σ ⋙ G : ComposableArrows I 1))
      (arrowCylinder_component θ z)).trans ?_
    refine Eq.trans ?_ (congrArg (fun σ : ComposableArrows (Arrow C) 1 =>
      (σ ⋙ Arrow.rightFunc ⋙ G : ComposableArrows I 1)) (σ_naturality_apply θ 0 z)).symm
    refine ComposableArrows.ext₁ a rfl (ha.trans ((Category.comp_id _).symm.trans
      (congrArg (eqToHom a ≫ ·) (Eq.trans ?_ (Category.comp_id _).symm))))
    exact ((θ.app _ z : ComposableArrows (Arrow C) 0) ⋙ Arrow.rightFunc ⋙ G).map_id 0 |>.symm

variable {F} in
/-- The points of the base of a map to a relative nerve, from those of its components. -/
theorem sectionsEquiv_desc {b : Z ⟶ nerve I} {a : Z ⟶ B}
    (σ : {σ : Z ⟶ relativeNerve F // σ ≫ Export.relativeNerve.proj F = b})
    (h : ∀ i, (InfinityCat.RelativeNerve.sectionsEquiv b F σ).app i ≫ ε.app i =
      overObjForget ≫ a) : σ.1 ≫ relativeNerveDesc ε = a := by
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun x => ?_
  refine (relativeNerveDesc_app ε σ.1 σ.2 k.unop x).trans (Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app (h (lastObj b x)) k) ⟨x, 𝟙 _⟩))
  refine congrArg ((ε.app _).app k) (Eq.symm ?_)
  exact congrArg (fun g => g.app k ((Family.ofHom σ.1 σ.2).val k.unop x)) (F.map_id _)

section Operations

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {G : Operation π ⥤ I} {F}

/-- **A family given by a diagram on values lifts backwards** along arrows with trivial values. -/
theorem valueFamily.liftsBackwardsAlong {P : Arrow (Operation π) → Prop}
    (hP : ∀ a, P a → ∃ e : G.obj a.left = G.obj a.right, G.map a.hom = eqToHom e) :
    LanglandsTheory.LiftsBackwardsAlong (index G F) (base G ε) P := by
  intro C θ hθ A w hw hA
  have hc : nerveArrowCylinder θ ≫ largeNerveMap G =
      (fst C Δ[1] ≫ w ≫ pullback.snd _ _) ≫ Export.relativeNerve.proj F := by
    refine (nerveArrowCylinder_largeNerveMap θ fun c => hP _ (hθ c)).trans ?_
    rw [← hw, Category.assoc, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨pullback.lift _ _ hc, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_,
    pullback.lift_fst _ _ _, ?_⟩
  · rw [Category.assoc, pullback.lift_fst, ι₁_nerveArrowCylinder, hw]
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc]
  · rw [Category.assoc, pullback.lift_fst, hA, Category.assoc, Category.assoc]
  · rw [Category.assoc, pullback.lift_snd, whiskerRight_fst_assoc, Category.assoc, Category.assoc]
  · rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc]

/-- A family given by a diagram on values of the outputs lifts with the outputs. -/
theorem valueFamily.liftsAlongOutputs
    (hG : ∀ {ρ ρ' : Operation π} (f : ρ ⟶ ρ') (h : ρ'.tgt = ρ.tgt), f.post = eqToHom h →
      ∃ e : G.obj ρ = G.obj ρ', G.map f = eqToHom e) :
    LiftsAlongOutputs (index G F) (base G ε) :=
  liftsBackwardsAlong (P := fun a => ∃ h : a.right.tgt = a.left.tgt, a.hom.post = eqToHom h) ε
    fun a ⟨h, h'⟩ => hG a.hom h h'

end Operations

end FurtherNotions

end
