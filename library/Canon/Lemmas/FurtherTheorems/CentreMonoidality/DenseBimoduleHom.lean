/-
Bimodule structures on a right exact functor from its values on generators.
-/
import Canon.Lemmas.FurtherTheorems.CentreMonoidality.DenseRightLinear
import Canon.Lemmas.TensorCat.ExternalProductTransport

/-!
# Bimodule structures on right exact functors, determined on generators

* `FurtherTheorems.CentreMonoidality.middle_of_epi`: the compatibility of the left and the right
  lineators of a functor with the middle associators passes to quotients of the objects.
* `FurtherTheorems.CentreMonoidality.middle_of_isRexDense`: it holds when it holds on generators.
* `FurtherTheorems.CentreMonoidality.exists_bimodule_structure`: a right exact functor that commutes
  with both actions on generators, compatibly, is a bimodule functor.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

namespace FurtherTheorems.CentreMonoidality

section Quotient

variable {A B P Q : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} P] [MonoidalLeftAction A P] [MonoidalRightAction B P]
  [BimoduleCategory A B P] [Category.{v} Q] [MonoidalLeftAction A Q] [MonoidalRightAction B Q]
  [BimoduleCategory A B Q] (Φ : P ⥤ Q) [Φ.LeftLinear A] [Φ.RightLinear B]

/-- The compatibility of the lineators of a functor with the middle associators passes to quotients
of the three objects. -/
theorem middle_of_epi {a a' : A} {p p' : P} {b b' : B} (f : a ⟶ a') (g : p ⟶ p') (h : b ⟶ b')
    [Epi (Φ.map ((f ⊙ₗₘ g) ⊙ᵣₘ h))]
    (H : Φ.map (BimoduleCategory.middleAssocIso a p b).hom ≫ δₗ Φ a (p ⊙ᵣ b) ≫ a ⊴ₗ δᵣ Φ p b =
      δᵣ Φ (a ⊙ₗ p) b ≫ δₗ Φ a p ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a (Φ.obj p) b).hom) :
    Φ.map (BimoduleCategory.middleAssocIso a' p' b').hom ≫ δₗ Φ a' (p' ⊙ᵣ b') ≫
        a' ⊴ₗ δᵣ Φ p' b' =
      δᵣ Φ (a' ⊙ₗ p') b' ≫ δₗ Φ a' p' ⊵ᵣ b' ≫
        (BimoduleCategory.middleAssocIso a' (Φ.obj p') b').hom := by
  rw [← cancel_epi (Φ.map ((f ⊙ₗₘ g) ⊙ᵣₘ h)), ← Φ.map_comp_assoc,
    BimoduleCategory.middleAssocIso_hom_naturality, Φ.map_comp_assoc, δₗ_naturality_assoc,
    δᵣ_naturality_assoc]
  have h₁ : (f ⊙ₗₘ Φ.map (g ⊙ᵣₘ h)) ≫ a' ⊴ₗ δᵣ Φ p' b' =
      a ⊴ₗ δᵣ Φ p b ≫ (f ⊙ₗₘ (Φ.map g ⊙ᵣₘ h)) := by
    rw [← MonoidalLeftAction.id_actionHom, ← MonoidalLeftAction.id_actionHom,
      ← MonoidalLeftAction.actionHom_comp, ← MonoidalLeftAction.actionHom_comp, Category.id_comp,
      Category.comp_id, δᵣ_naturality]
  have h₂ : (Φ.map (f ⊙ₗₘ g) ⊙ᵣₘ h) ≫ δₗ Φ a' p' ⊵ᵣ b' =
      δₗ Φ a p ⊵ᵣ b ≫ ((f ⊙ₗₘ Φ.map g) ⊙ᵣₘ h) := by
    rw [← MonoidalRightAction.actionHom_id, ← MonoidalRightAction.actionHom_id,
      ← MonoidalRightAction.actionHom_comp, ← MonoidalRightAction.actionHom_comp, Category.id_comp,
      Category.comp_id, δₗ_naturality]
  rw [h₁, reassoc_of% h₂, BimoduleCategory.middleAssocIso_hom_naturality, reassoc_of% H]

end Quotient

section Generators

variable {k : Type w} [Field k] {A B P Q X Z Y : Type u}
  [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P] [MonoidalRightAction B P]
  [BimoduleCategory A B P]
  [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction A Q] [MonoidalRightAction B Q]
  [BimoduleCategory A B Q]
  [Category.{v} X] [MonoidalCategory X] [Category.{v} Z] [MonoidalCategory Z]
  [Category.{v} Y] [MonoidalLeftAction X Y] [MonoidalRightAction Z Y] [BimoduleCategory X Z Y]
  {U : X ⥤ A} [U.Monoidal] {W : Z ⥤ B} [W.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q} [Φ.LeftLinear A]
  [Φ.RightLinear B]

/-- The lineators of a right exact functor are compatible with the middle associators when this
holds on generators. -/
theorem middle_of_isRexDense (hU : IsRexDense k U) (hW : IsRexDense k W) (hV : IsRexDense k V)
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P))
    (hP' : IsRightExactBilinear k (MonoidalRightAction.curriedAction B P))
    (hΦ : IsRightExactLinear k Φ) {l : LeftLinearOver U V} {r : RightLinearOver W V}
    (hlr : IsBilinearOver l r) {l' : LeftLinearOver U (V ⋙ Φ)} {r' : RightLinearOver W (V ⋙ Φ)}
    (hlr' : IsBilinearOver l' r')
    (hL : ∀ x y, Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y) = (l'.iso x y).hom)
    (hR : ∀ y z, Φ.map (r.iso y z).hom ≫ δᵣ Φ (V.obj y) (W.obj z) = (r'.iso y z).hom)
    (a : A) (p : P) (b : B) :
    Φ.map (BimoduleCategory.middleAssocIso a p b).hom ≫ δₗ Φ a (p ⊙ᵣ b) ≫ a ⊴ₗ δᵣ Φ p b =
      δᵣ Φ (a ⊙ₗ p) b ≫ δₗ Φ a p ⊵ᵣ b ≫ (BimoduleCategory.middleAssocIso a (Φ.obj p) b).hom := by
  obtain ⟨x, f, hf⟩ := hU.1 a
  obtain ⟨y, g, hg⟩ := hV.1 p
  obtain ⟨z, h, hh⟩ := hW.1 b
  have : Epi (Φ.map ((f ⊙ₗₘ g) ⊙ᵣₘ h)) := by
    have := (hP.1 a).preservesEpimorphisms
    have := (hP.2 (V.obj y)).preservesEpimorphisms
    have := (hP'.1 b).preservesEpimorphisms
    have := (hP'.2 (U.obj x ⊙ₗ V.obj y)).preservesEpimorphisms
    have := hΦ.preservesEpimorphisms
    have h₁ : Epi (f ⊵ₗ V.obj y) :=
      ((MonoidalLeftAction.curriedAction A P).flip.obj (V.obj y)).map_epi f
    have h₂ : Epi (a ⊴ₗ g) := ((MonoidalLeftAction.curriedAction A P).obj a).map_epi g
    have h₃ : Epi ((U.obj x ⊙ₗ V.obj y) ⊴ᵣ h) :=
      ((MonoidalRightAction.curriedAction B P).flip.obj _).map_epi h
    have h₄ : Epi ((f ⊙ₗₘ g) ⊵ᵣ b) := by
      rw [MonoidalLeftAction.actionHom_def]
      exact ((MonoidalRightAction.curriedAction B P).obj b).map_epi _
    rw [MonoidalRightAction.actionHom_def']
    infer_instance
  refine middle_of_epi Φ f g h ?_
  have e : Epi (Φ.map ((r.iso (x ⊙ₗ y) z).hom ≫ (l.iso x y).hom ⊵ᵣ W.obj z)) := inferInstance
  rw [← cancel_epi (Φ.map ((r.iso (x ⊙ₗ y) z).hom ≫ (l.iso x y).hom ⊵ᵣ W.obj z))]
  have h₁ := hlr x y z
  have h₂ := hlr' x y z
  rw [← hL, ← hL, ← hR, ← hR] at h₂
  simp only [Functor.comp_map, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft] at h₂
  rw [← Φ.map_comp_assoc, Category.assoc, ← h₁]
  simp only [Functor.map_comp, Category.assoc, δₗ_naturality_right_assoc,
    δᵣ_naturality_left_assoc]
  exact h₂

end Generators

section Existence

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k} {P Q : FinBimodCat k A B}
  {X Z Y : Type u} [Category.{v} X] [MonoidalCategory X] [Category.{v} Z] [MonoidalCategory Z]
  [Category.{v} Y] [MonoidalLeftAction X Y] [MonoidalRightAction Z Y] [BimoduleCategory X Z Y]
  {U : X ⥤ A.carrier} [U.Monoidal] {W : Z ⥤ B.carrier} [W.Monoidal] {V : Y ⥤ P.carrier}
  {Φ : P.carrier ⥤ Q.carrier}

/-- Let `U : X ⥤ A` and `W : Z ⥤ B` be monoidal functors and `V : Y ⥤ P` a functor that commutes
with the left and the right actions through them, compatibly, all three dense for right exact
functors. Let `Φ : P ⥤ Q` be a right exact linear functor such that `V ⋙ Φ` also commutes with both
actions, compatibly. Then `Φ` is a bimodule functor, by lineators that compose with those of `V` to
those of `V ⋙ Φ`. -/
theorem exists_bimodule_structure (hU : IsRexDense k U) (hW : IsRexDense k W)
    (hV : IsRexDense k V) (hΦ : IsRightExactLinear k Φ) {l : LeftLinearOver U V}
    {r : RightLinearOver W V} (hlr : IsBilinearOver l r) {l' : LeftLinearOver U (V ⋙ Φ)}
    {r' : RightLinearOver W (V ⋙ Φ)} (hlr' : IsBilinearOver l' r') :
    ∃ (_ : Φ.LeftLinear A.carrier) (_ : Φ.RightLinear B.carrier),
      (∀ (a : A.carrier) (p : P.carrier) (b : B.carrier),
        Φ.map (BimoduleCategory.middleAssocIso a p b).hom ≫ δₗ Φ a (p ⊙ᵣ b) ≫ a ⊴ₗ δᵣ Φ p b =
          δᵣ Φ (a ⊙ₗ p) b ≫ δₗ Φ a p ⊵ᵣ b ≫
            (BimoduleCategory.middleAssocIso a (Φ.obj p) b).hom) ∧
      (∀ (x : X) (y : Y),
        Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y) = (l'.iso x y).hom) ∧
      ∀ (y : Y) (z : Z),
        Φ.map (r.iso y z).hom ≫ δᵣ Φ (V.obj y) (W.obj z) = (r'.iso y z).hom := by
  obtain ⟨instL, hL⟩ := hU.exists_leftLinear hV Q.isFiniteAbelian.abelian P.leftAction_bilinear
    Q.leftAction_bilinear hΦ l l'
  obtain ⟨instR, hR⟩ := exists_rightLinear hW hV Q.isFiniteAbelian.abelian P.rightAction_bilinear
    Q.rightAction_bilinear hΦ r r'
  exact ⟨instL, instR, middle_of_isRexDense hU hW hV P.leftAction_bilinear P.rightAction_bilinear hΦ
    hlr hlr' hL hR, hL, hR⟩

end Existence

end FurtherTheorems.CentreMonoidality
