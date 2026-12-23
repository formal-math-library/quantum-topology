/-
Finite semisimple categories of 1-morphisms from actions with a linear section.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.Action
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.SemisimpleAlong

/-!
# Semisimplicity from an action along a strict 2-functor

* `FurtherProofs.MultifusionClassification.isFiniteSemisimple_of_action`: the criterion.
-/

universe w v u

open CategoryTheory Limits Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {B C : LinearTwoCat.{w, u} k} {o : B → C} (F : LinearTwoFun B C o)
  {x y : B} {z : C} {Q : y ⟶ y} {N : o y ⟶ z}

/-- Let an algebra of endomorphisms of `F y` act on `N`, with a linear section, and let the algebra
come from an endomorphism `Q` of `y` such that the 2-morphisms `F f ≫ N ⟶ F g ≫ N` come from the
2-morphisms `f ⟶ g ≫ Q`.  If every 1-morphism is a retract of some `F f ≫ N`, then the 1-morphisms
form a finite semisimple category. -/
theorem isFiniteSemisimple_of_action (h : Linear.IsFiniteSemisimple k (x ⟶ y))
    {P : o y ⟶ o y} (u : (F.map y y).obj Q ≅ P) {q : Q ≫ Q ⟶ Q} {q' : P ≫ P ⟶ P}
    {e : P ≫ N ⟶ N} {s : N ⟶ P ≫ N}
    (hu : (F.map y y).map q ≫ u.hom =
      eqToHom (F.map_comp Q Q) ≫ u.hom ▷ (F.map y y).obj Q ≫ P ◁ u.hom ≫ q')
    (he : q' ▷ N ≫ e = (α_ P P N).hom ≫ P ◁ e ≫ e)
    (hs : e ≫ s = P ◁ s ≫ (α_ P P N).inv ≫ q' ▷ N) (hse : s ≫ e = 𝟙 N)
    (hθ : ∀ {f g : x ⟶ y} (θ : (F.map x y).obj f ≫ N ⟶ (F.map x y).obj g ≫ N),
      ∃ η : f ⟶ g ≫ Q, (F.map x y).map η ▷ N ≫ eqToHom (map_comp_comp F Q N g) ≫
        (F.map x y).obj g ◁ (u.hom ▷ N ≫ e) = θ)
    (hr : ∀ h : o x ⟶ z, ∃ f : x ⟶ y, Nonempty (Retract h ((F.map x y).obj f ≫ N)))
    [HasFiniteBiproducts (o x ⟶ z)] [IsIdempotentComplete (o x ⟶ z)] :
    Linear.IsFiniteSemisimple k (o x ⟶ z) := by
  have hu' : (eqToHom (F.map_comp Q Q).symm ≫ (F.map y y).map q) ≫ u.hom =
      u.hom ▷ (F.map y y).obj Q ≫ P ◁ u.hom ≫ q' := by
    rw [Category.assoc, hu, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h₁ := action_of_iso u hu' he
  have h₂ := section_of_iso u hu' hs
  have a₁ := (F.linear x y).1
  have a₂ := (F.linear x y).2
  have a₃ : (postcomp (o x) N).Additive :=
    ⟨fun {_ _ _ _} => LocallyLinear.add_whiskerRight (k := k) _ _ N⟩
  have a₄ : (postcomp (o x) N).Linear k := ⟨fun θ r => LocallyLinear.smul_whiskerRight r θ N⟩
  refine isFiniteSemisimple_of_section (H := F.map x y ⋙ postcomp (o x) N) (P := postcomp x Q) h
    (fun f => (α_ f Q Q).hom ≫ f ◁ q) (actionEv F Q N (u.hom ▷ N ≫ e) x)
    (actionSection F Q N (s ≫ u.inv ▷ N) x) ?_ (fun f => actionEv_mul F ?_ f)
    (fun f => actionEv_section F ?_ f) hθ hr
  · refine NatTrans.ext (funext fun f => ?_)
    change ((F.map x y).obj f ◁ (s ≫ u.inv ▷ N) ≫ eqToHom (map_comp_comp F Q N f).symm) ≫
      eqToHom (map_comp_comp F Q N f) ≫ (F.map x y).obj f ◁ (u.hom ▷ N ≫ e) = 𝟙 _
    have h : (s ≫ u.inv ▷ N) ≫ u.hom ▷ N ≫ e = 𝟙 N := by simp [hse]
    rw [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Bicategory.whiskerLeft_comp, h, Bicategory.whiskerLeft_id]
  · simp only [comp_whiskerRight, Category.assoc, Bicategory.eqToHom_whiskerRight,
      Strict.associator_eqToIso, eqToIso.hom] at h₁
    rw [eqToHom_comp_iff] at h₁
    rw [h₁]
    simp
  · rw [h₂]
    simp [Strict.associator_eqToIso]

end FurtherProofs.MultifusionClassification
