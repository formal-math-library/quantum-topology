/-
The action of the half turn of the torus with one hole.
-/
import Canon.Lemmas.FurtherTheory.SMoveTorus.DualPair
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn.Holes
import Canon.Lemmas.FurtherTheory.SMoveTorus.TorusVector
import Canon.Lemmas.LinearAlgebra.MaslovVanishing

/-!
# The half turn of the torus in a modular functor

On the sphere with three holes the half twist of the glued holes after the full turn of the first
acts by the braiding after the twist.  On the torus this is the half turn, and as the two glued
circles are exchanged it carries the vector of a simple class to that of the dual class.

* `FurtherTheory.SMoveTorus.map_halfTurn`: the action on the vectors of the torus.
-/

universe v u

open AlgebraicTopology
open CategoryTheory MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface

noncomputable section

namespace FurtherTheory.SMoveTorus

/-! ### The half turn of the holes as a morphism -/

/-- The full turn of the first glued hole as a morphism of integer `0`. -/
def turnMorphism : Morphism threeHoled threeHoled where
  perm := _root_.Equiv.refl (Fin 3)
  isotopyClass := Quot.mk _ ⟨holeTurn, isDiscHomeo_holeTurn⟩
  weight := 0

/-- The half twist of the two glued holes as a morphism of integer `0`. -/
def twistMorphism : Morphism threeHoled threeHoled where
  perm := _root_.Equiv.swap (1 : Fin 3) 2
  isotopyClass := Quot.mk _ ⟨holeTwist, isDiscHomeo_holeTwist⟩
  weight := 0

/-- The integer of the composite is zero, as the sphere has no first cohomology. -/
theorem weight_twistMorphism_comp : (twistMorphism.comp turnMorphism).weight = 0 := by
  have : Subsingleton (singularCohomologyB ℝ threeHoled.surface.carrier ℝ 1) :=
    subsingleton_singularCohomology_one_sphere ℝ ℝ le_rfl
  refine (congrArg (0 + 0 - ·) (LinearMap.BilinForm.maslovIndexB_eq_zero_of_forall_mem _
    (fun a _ b _ => ?_) fun x _ y hy _ => ?_)).trans (by norm_num)
  · rw [Subsingleton.elim a 0, map_zero, LinearMap.zero_apply]
  · rwa [Subsingleton.elim x y]

/-- The composite is represented by the two maps in turn. -/
theorem isRepresentedBy_twistMorphism_comp :
    (twistMorphism.comp turnMorphism).IsRepresentedBy (holeTurn.trans holeTwist) :=
  ⟨isDiscHomeo_holeTurn.trans isDiscHomeo_holeTwist, rfl⟩

/-! ### Words of three letters -/

section Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The half twist exchanges the labels of the two glued circles. -/
theorem labels_twistMorphism (X Y : C) : gluing.labels X Y (fun _ => 𝟙_ C) =
    fun k => gluingFlip.labels X Y (fun _ => 𝟙_ C) (twistMorphism.perm k) := by
  rw [labels_gluing, labels_gluingFlip]
  funext k
  change Fin 3 at k
  change ![𝟙_ C, X, Y] k = ![𝟙_ C, Y, X] (_root_.Equiv.swap (1 : Fin 3) 2 k)
  fin_cases k <;> rfl

/-- So the word before it is that of the first order. -/
theorem word_twistMorphism (X Y : C) : (List.ofFn fun k => gluingFlip.labels X Y (fun _ => 𝟙_ C)
    (twistMorphism.perm (threeHoledStandard.order k))) = [𝟙_ C, X, Y] :=
  (congrArg (fun l => List.ofFn fun k => l (threeHoledStandard.order k))
    (labels_twistMorphism X Y)).symm.trans (word_gluing X Y).symm

/-- A product of three morphisms between letters that are given by equalities. -/
theorem tensorWordMap_three {a b : Fin 3 → C} {A₀ A₁ A₂ B₀ B₁ B₂ : C}
    (ha : a = ![A₀, A₁, A₂]) (hb : b = ![B₀, B₁, B₂]) (η : ∀ k, a k ⟶ b k)
    (f₀ : A₀ ⟶ B₀) (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    (h₀ : η 0 = eqToHom (congrFun ha 0) ≫ f₀ ≫ eqToHom (congrFun hb 0).symm)
    (h₁ : η 1 = eqToHom (congrFun ha 1) ≫ f₁ ≫ eqToHom (congrFun hb 1).symm)
    (h₂ : η 2 = eqToHom (congrFun ha 2) ≫ f₂ ≫ eqToHom (congrFun hb 2).symm)
    (hA : List.ofFn a = [A₀, A₁, A₂]) (hB : [B₀, B₁, B₂] = List.ofFn b) :
    tensorWordMap η = eqToHom (congrArg tensorWord hA) ≫ (f₀ ⊗ₘ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (𝟙_ C)))) ≫
      eqToHom (congrArg tensorWord hB) := by
  subst ha hb
  have e₀ : η 0 = f₀ := h₀.trans ((Category.id_comp _).trans (Category.comp_id f₀))
  have e₁ : η 1 = f₁ := h₁.trans ((Category.id_comp _).trans (Category.comp_id f₁))
  have e₂ : η 2 = f₂ := h₂.trans ((Category.id_comp _).trans (Category.comp_id f₂))
  change 𝟙 _ ≫ (η 0 ⊗ₘ (𝟙 _ ≫ (η 1 ⊗ₘ (𝟙 _ ≫ (η 2 ⊗ₘ 𝟙 (𝟙_ C)) ≫ 𝟙 _)) ≫ 𝟙 _)) ≫ 𝟙 _ =
    𝟙 _ ≫ (f₀ ⊗ₘ (f₁ ⊗ₘ (f₂ ⊗ₘ 𝟙 (𝟙_ C)))) ≫ 𝟙 _
  rw [e₀, e₁, e₂]
  simp only [Category.id_comp, Category.comp_id]
  rfl

variable [RightRigidCategory C]

/-- The morphism of labels from the first order of the circles to the second. -/
def flipLabels {X Y : C} (s : (Xᘁ : C) ≅ Y) (t : X ≅ (Yᘁ : C)) :
    gluing.labels X Xᘁ (fun _ => 𝟙_ C) ⟶ gluingFlip.labels Y Yᘁ (fun _ => 𝟙_ C) :=
  let η : ∀ k : Fin 3, ![𝟙_ C, X, Xᘁ] k ⟶ ![𝟙_ C, Yᘁ, Y] k := fun
    | 0 => 𝟙 (𝟙_ C)
    | 1 => t.hom
    | 2 => s.hom
  fun k => eqToHom (congrFun (labels_gluing X Xᘁ) k) ≫ η k ≫
    eqToHom (congrFun (labels_gluingFlip Y Yᘁ) k).symm

/-- It acts on the words by the two isomorphisms. -/
theorem tensorWordMap_flipLabels {X Y : C} (s : (Xᘁ : C) ≅ Y) (t : X ≅ (Yᘁ : C)) :
    (tensorWordMap fun k => flipLabels s t (threeHoledStandard.order k)) =
      eqToHom (congrArg tensorWord (word_gluing _ _).symm) ≫
        (𝟙 (𝟙_ C) ⊗ₘ (t.hom ⊗ₘ (s.hom ⊗ₘ 𝟙 (𝟙_ C)))) ≫
          eqToHom (congrArg tensorWord (word_gluingFlip _ _)) :=
  tensorWordMap_three (labels_gluing _ _) (labels_gluingFlip _ _) (flipLabels s t) _ _ _ rfl rfl rfl
    (word_gluing _ _).symm (word_gluingFlip _ _)

/-- Morphisms of the two dual letters act on the coevaluation before it is made a word. -/
theorem coevWord_comp {X A B : C} (f : X ⟶ A) (g : (Xᘁ : C) ⟶ B) :
    coevWord X ≫ (𝟙 (𝟙_ C) ⊗ₘ (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C)))) =
      (η_ X Xᘁ ≫ (f ⊗ₘ g)) ≫ A ◁ (ρ_ B).inv ≫ (λ_ _).inv := by
  change (η_ X Xᘁ ≫ X ◁ (ρ_ (Xᘁ : C)).inv ≫ (λ_ (X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C))).inv) ≫
    (𝟙 (𝟙_ C) ⊗ₘ (f ⊗ₘ (g ⊗ₘ 𝟙 (𝟙_ C)))) = _
  monoidal

variable [BraidedCategory C]

/-- The twist and the braiding of the two dual letters act on the coevaluation before it is made a
word. -/
theorem coevWord_twistAt_braidAt (θ : 𝟭 C ≅ 𝟭 C) (X : C) :
    coevWord X ≫ twistAt θ [𝟙_ C] X [Xᘁ] ≫ braidAt [𝟙_ C] X Xᘁ [] =
      (η_ X Xᘁ ≫ θ.hom.app X ▷ Xᘁ ≫ (β_ X Xᘁ).hom) ≫ (Xᘁ : C) ◁ (ρ_ X).inv ≫ (λ_ _).inv := by
  generalize ht : θ.hom.app X = t
  change X ⟶ X at t
  change (η_ X Xᘁ ≫ X ◁ (ρ_ (Xᘁ : C)).inv ≫ (λ_ (X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C))).inv) ≫
    𝟙_ C ◁ (θ.hom.app X ▷ ((Xᘁ : C) ⊗ 𝟙_ C)) ≫ 𝟙_ C ◁ ((α_ X Xᘁ (𝟙_ C)).inv ≫
      (β_ X Xᘁ).hom ▷ 𝟙_ C ≫ (α_ Xᘁ X (𝟙_ C)).hom) = _
  rw [ht]
  monoidal

end Words

/-! ### The action -/

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : IsRibbon θ}
  {hC : IsSemisimple C ∧ Finite (SimpleClass C)} (τ : ExtendedModularFunctor C θ hθ hC)

/-- The half twist acts by the braiding. -/
theorem sphereIso_map_twistMorphism {l : threeHoled.index → C} {U V W : C}
    (hs : (List.ofFn fun k => l (twistMorphism.perm (threeHoledStandard.order k))) = [U, V, W])
    (ht : [U, W, V] = List.ofFn fun k => l (threeHoledStandard.order k))
    (x : (τ.space threeHoled).obj fun k => l (twistMorphism.perm k)) :
    τ.sphereIso threeHoledStandard l (τ.map twistMorphism l x) =
      τ.sphereIso threeHoledStandard _ x ≫ eqToHom (congrArg tensorWord hs) ≫
        braidAt [U] V W [] ≫ eqToHom (congrArg tensorWord ht) :=
  τ.ribbonData.braiding threeHoledStandard threeHoledStandard [U] V W [] twistMorphism holeTwist
    ⟨isDiscHomeo_holeTwist, rfl⟩ rfl isHalfTwistAt_holeTwist l hs ht x

/-- The full turn acts by the twist. -/
theorem sphereIso_map_turnMorphism {l : threeHoled.index → C} {U V W : C}
    (hs : (List.ofFn fun k => l (threeHoledStandard.order k)) = [U, V, W])
    (x : (τ.space threeHoled).obj l) :
    τ.sphereIso threeHoledStandard l (τ.map turnMorphism l x) =
      τ.sphereIso threeHoledStandard l x ≫ eqToHom (congrArg tensorWord hs) ≫
        twistAt θ [U] V [W] ≫ eqToHom (congrArg tensorWord hs.symm) :=
  τ.ribbonData.twist threeHoledStandard [U] V [W] turnMorphism holeTurn
    ⟨isDiscHomeo_holeTurn, rfl⟩ rfl isTurnAt_holeTurn l hs hs.symm x

/-- The two in turn act by both. -/
theorem sphereIso_map_twistMorphism_comp {l : threeHoled.index → C} {U V W : C}
    (hs : (List.ofFn fun k => l (twistMorphism.perm (threeHoledStandard.order k))) = [U, V, W])
    (ht : [U, W, V] = List.ofFn fun k => l (threeHoledStandard.order k))
    (x : (τ.space threeHoled).obj fun k => l (twistMorphism.perm k)) :
    τ.sphereIso threeHoledStandard l (τ.map (twistMorphism.comp turnMorphism) l x) =
      τ.sphereIso threeHoledStandard (fun k => l (twistMorphism.perm k)) x ≫
        eqToHom (congrArg tensorWord hs) ≫ (twistAt θ [U] V [W] ≫ braidAt [U] V W []) ≫
          eqToHom (congrArg tensorWord ht) := by
  rw [τ.map_comp twistMorphism turnMorphism l x, sphereIso_map_twistMorphism τ hs ht]
  have h := sphereIso_map_turnMorphism τ (l := fun k => l (twistMorphism.perm k)) hs x
  refine (congrArg (· ≫ _) h).trans ?_
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Labels are changed along an equality. -/
theorem sphereIso_map_eqToHom {S : ParametrizedSurface} {n : ℕ} (P : StandardSphere S n)
    {l l' : S.index → C} (h : l = l')
    (h' : (List.ofFn fun k => l (P.order k)) = List.ofFn fun k => l' (P.order k))
    (x : (τ.space S).obj l) :
    τ.sphereIso P l' ((τ.space S).map (eqToHom h) x) =
      τ.sphereIso P l x ≫ eqToHom (congrArg tensorWord h') := by
  subst h
  simp

variable [IsFusion ℂ C]

/-- A partner pair carries the coevaluation to the twisted and braided one. -/
theorem coevWord_partner (hθ : IsRibbon θ) {i j : SimpleClass C} (s : (i.out)ᘁ ≅ j.out)
    (t : i.out ≅ (j.out)ᘁ) (h : (s.hom ⊗ₘ t.hom) ≫ rightEval θ j.out = ε_ i.out (i.out)ᘁ) :
    coevWord i.out ≫ (𝟙 (𝟙_ C) ⊗ₘ (t.hom ⊗ₘ (s.hom ⊗ₘ 𝟙 (𝟙_ C)))) =
      coevWord j.out ≫ twistAt θ [𝟙_ C] j.out [(j.out)ᘁ] ≫ braidAt [𝟙_ C] j.out (j.out)ᘁ [] := by
  rw [coevWord_twistAt_braidAt, ← coevaluation_partner hθ s t h]
  exact coevWord_comp _ _

/-- The components for the two orders of the circles. -/
theorem exists_glueIso_gluingFlip (x : (τ.space oneHoled).obj fun _ => 𝟙_ C) (i : SimpleClass C) :
    ∃ (s : (((SimpleClass.dual ℂ i).out)ᘁ : C) ≅ i.out)
      (t : (SimpleClass.dual ℂ i).out ≅ ((i.out)ᘁ : C)),
      (s.hom ⊗ₘ t.hom) ≫ rightEval θ i.out = ε_ _ _ ∧ τ.glueIso gluingFlip _ x i =
        (τ.space threeHoled).map (flipLabels s t) (τ.glueIso gluing _ x (SimpleClass.dual ℂ i)) := by
  obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ (SimpleClass.dual ℂ i)
  rw [SimpleClass.dual_dual] at p
  obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual ℂ i
  let s : (((SimpleClass.dual ℂ i).out)ᘁ : C) ≅ i.out := rightDualIso inferInstance p
  obtain ⟨t, hst⟩ := exists_partner θ s (rightDualIso q inferInstance)
  refine ⟨s, t, hst, τ.glueIso_swap gluing gluingFlip (fun _ _ => rfl) rfl _ _ _ s t hst _
    (congrFun (labels_gluing _ _) 1) (congrFun (labels_gluingFlip _ _) 1).symm
    (congrFun (labels_gluing _ _) 2) (congrFun (labels_gluingFlip _ _) 2).symm
    (fun _ => (congrFun (labels_gluing _ _) 0).trans
      (congrFun (labels_gluingFlip i.out ((i.out)ᘁ : C)) 0).symm)
    rfl rfl (fun _ => ?_) x⟩
  exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

/-- Read for the other order of the circles, the vector of the dual class is the twisted and braided
coevaluation. -/
theorem glueIso_gluingFlip_torusVec (i : SimpleClass C) :
    τ.glueIso gluingFlip _ (torusVec τ (SimpleClass.dual ℂ i)) i =
      (τ.sphereIso threeHoledStandard _).symm
        ((coevWord i.out ≫ twistAt θ [𝟙_ C] i.out [(i.out)ᘁ] ≫
          braidAt [𝟙_ C] i.out (i.out)ᘁ []) ≫
            eqToHom (congrArg tensorWord (word_gluingFlip _ _))) := by
  obtain ⟨s, t, hst, h⟩ := exists_glueIso_gluingFlip τ (torusVec τ (SimpleClass.dual ℂ i)) i
  rw [h, glueIso_torusVec_self, LinearEquiv.eq_symm_apply, τ.sphereIso_natural,
    LinearEquiv.apply_symm_apply, tensorWordMap_flipLabels]
  have key := congrArg
    (· ≫ eqToHom (congrArg tensorWord (word_gluingFlip i.out ((i.out)ᘁ : C))))
    (coevWord_partner hθ s t hst)
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at key ⊢
  exact (Category.assoc _ _ _).symm.trans key

/-- **The half turn of the torus sends the vector of a class to that of the dual class.** -/
theorem map_halfTurn {g : Morphism oneHoled oneHoled} (hg : g.IsRepresentedBy halfTurn)
    (hw : g.weight = 0) (i : SimpleClass C) :
    τ.map g (fun _ => 𝟙_ C) (torusVec τ i) = torusVec τ (SimpleClass.dual ℂ i) := by
  have h := fun j => τ.glueIso_map gluing gluingFlip (twistMorphism.comp turnMorphism) g
    (holeTurn.trans holeTwist) halfTurn isRepresentedBy_twistMorphism_comp hg
    (fun x hx => halfTurn_toFun hx) rfl rfl (fun _ => rfl)
    (hw.trans weight_twistMorphism_comp.symm)
    (fun _ => 𝟙_ C) j (labels_twistMorphism _ _) (torusVec τ i)
  refine (τ.glueIso gluingFlip _).injective (DFinsupp.ext fun j => (h j).trans ?_)
  by_cases hj : i = j
  · subst hj
    rw [glueIso_gluingFlip_torusVec, LinearEquiv.eq_symm_apply]
    refine (sphereIso_map_twistMorphism_comp τ (word_twistMorphism _ _)
      (word_gluingFlip _ _) _).trans ?_
    refine (congrArg (· ≫ _) ((sphereIso_map_eqToHom τ threeHoledStandard (labels_twistMorphism _ _)
      ((word_gluing _ _).symm.trans (word_twistMorphism _ _).symm) _).trans
        (congrArg (· ≫ _) ((congrArg _ (glueIso_torusVec_self τ i)).trans
          (LinearEquiv.apply_symm_apply _ _))))).trans ?_
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  · obtain ⟨s, t, -, h'⟩ := exists_glueIso_gluingFlip τ (torusVec τ (SimpleClass.dual ℂ i)) j
    rw [h', glueIso_torusVec_of_ne τ ((SimpleClass.dual_involutive ℂ).injective.ne hj), map_zero]
    refine (congrArg _ ((congrArg _ (glueIso_torusVec_of_ne τ hj)).trans (map_zero _))).trans ?_
    exact map_zero _

end FurtherTheory.SMoveTorus

end
