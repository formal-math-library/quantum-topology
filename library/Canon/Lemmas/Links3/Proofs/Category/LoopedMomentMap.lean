import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.CoendDictionary
import Canon.CategoryTheory.Monoidal.Module.MomentMap
import Canon.Lemmas.Links3.Proofs.Category.LoopedActions
import Canon.Lemmas.TensorCat.RibbonSpherical
import Canon.Other.Proofs.Lemmas.Category.LoopedAction.MomentMap

/-!
# The moment map of a looped action: two versions that agree

For an action with loops and an object `O`, a proof in the library (`Canon.LoopedAction.momentHom`)
maps the coend algebra to the internal endomorphisms of `O` by the loop of `V` round `O` and `V*`,
contracted.  It is the official moment map (`MonoidalRightAction.IsMomentMap`) of every automorphism
of the action that is conjugate to the loops along duality.  With a twist whose values at dual
objects are mates, that automorphism is the braided module structure of the loops read backwards.
-/

universe v u uE

open CategoryTheory MonoidalCategory MonoidalRightAction FactorizationHomology.Bridge
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace Published3.Links.LoopedActions

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  {E : Type uE} [Category.{v} E]

attribute [local instance] endofunctorMonoidalCategory

variable {act : A ⥤ E ⥤ E} [act.Monoidal] (L : Canon.LoopedAction act)

/-- The official moment map of an automorphism of the action that is conjugate to the loops is the
proof's moment map, and no other map. -/
theorem isMomentMap_iff (O : E) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    ∀ [(actionLeft A O).IsLeftAdjoint] (F : Canon.CoendAlgebra A)
      (G : ∀ (m : E) (a : A), m ⊙ᵣ a ≅ m ⊙ᵣ a)
      (_ : ∀ {m m' : E} {a a' : A} (f : m ⟶ m') (g : a ⟶ a'),
        (f ⊙ᵣₘ g) ≫ (G m' a').hom = (G m a).hom ≫ (f ⊙ᵣₘ g))
      (_ : IsConjugateAt O (fun m a => (L.loop a).app m) G) (ρ : F.pt ⟶ (internalEnd O).X),
      IsMomentMap (coendOfOther F) O G ρ ↔
        ρ = L.momentHom (Adjunction.ofIsLeftAdjoint (actionLeft A O)) F := by
  intro _ F G hG hc ρ
  let := actionOfMonoidalFunctorToEndofunctor act
  let adj := Adjunction.ofIsLeftAdjoint (actionLeft A O)
  have hV : ∀ (V : A) [HasRightDual V], (αᵣ O (Vᘁ : A) V).hom ≫ (G O (Vᘁ : A)).hom ⊵ᵣ V ≫
      (αᵣ O (Vᘁ : A) V).inv ≫ O ⊴ᵣ ε_ V (Vᘁ : A) ≫ (ρᵣ O).hom = L.contraction O V := fun V _ =>
    congrArg ((αᵣ O (Vᘁ : A) V).hom ≫ ·) (hc V)
  have hm : ∀ (V : A) [HasRightDual V],
      O ⊴ᵣ (F.ι V ≫ L.momentHom adj F) ≫ internalHomEv O O = L.contraction O V := fun V _ =>
    L.momentMap_ι_ev adj F V
  constructor
  · intro h
    refine F.isUniversal.hom_ext fun V _ => Canon.RightActionEnd.hom_ext adj ?_
    exact ((h.2 V).trans (hV V)).trans (hm V).symm
  · rintro rfl
    exact ⟨hG, fun V _ => (hm V).trans (hV V).symm⟩

omit [BraidedCategory A] in
/-- A map of a pair that an evaluation sees on one side is seen by it on the other. -/
theorem pair_evaluation {a V : A} {D : a ⊗ V ⟶ a ⊗ V} {e : a ⊗ V ⟶ 𝟙_ A} {p p' : a ⟶ a}
    {q q' : V ⟶ V} (hp : p' ≫ p = 𝟙 a) (hq : q' ≫ q = 𝟙 V) (h : p ▷ V ≫ D ≫ e = a ◁ q' ≫ e)
    (he : p ▷ V ≫ e = a ◁ q ≫ e) : D ≫ e = (p' ≫ p') ▷ V ≫ e := by
  have h₁ : p' ▷ V ≫ p ▷ V = 𝟙 _ := by rw [← comp_whiskerRight, hp, id_whiskerRight]
  have h₂ : a ◁ q' ≫ a ◁ q = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, hq, MonoidalCategory.whiskerLeft_id]
  have h₃ : a ◁ q' ≫ e = p' ▷ V ≫ e :=
    calc _ = a ◁ q' ≫ p' ▷ V ≫ p ▷ V ≫ e := by rw [reassoc_of% h₁]
      _ = p' ▷ V ≫ a ◁ q' ≫ a ◁ q ≫ e := by rw [he, whisker_exchange_assoc]
      _ = _ := by rw [reassoc_of% h₂]
  rw [comp_whiskerRight, Category.assoc, ← h₃, ← h, reassoc_of% h₁]

/-- For a twist whose values at dual objects are mates, the double braiding of a dual pair is seen
by the evaluation as the inverse square of the twist. -/
theorem double_evaluation {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ) (V : A) [HasRightDual V]
    (hV : θ.hom.app (Vᘁ : A) ▷ V ≫ ε_ V (Vᘁ : A) = (Vᘁ : A) ◁ θ.hom.app V ≫ ε_ V (Vᘁ : A)) :
    (double (Vᘁ : A) V).hom ≫ ε_ V (Vᘁ : A) =
      (θ.inv.app (Vᘁ : A) ≫ θ.inv.app (Vᘁ : A)) ▷ V ≫ ε_ V (Vᘁ : A) :=
  pair_evaluation (θ.inv_hom_id_app _) (θ.inv_hom_id_app _)
    (hθ.whiskerRight_app_comp_monodromy_comp_evaluation V (Vᘁ : A)) hV

/-- The loop of a dual pair is seen by the evaluation as the double braiding. -/
theorem loop_evaluation (P : E) (V : A) [HasRightDual V] :
    (L.loop V).hom.app ((act.obj (Vᘁ : A)).obj P) ≫
        (act.obj V).map ((L.loop (Vᘁ : A)).hom.app P) ≫ (μ act (Vᘁ : A) V).app P ≫
          (act.map (ε_ V (Vᘁ : A))).app P =
      (μ act (Vᘁ : A) V).app P ≫ (act.map ((double (Vᘁ : A) V).hom ≫ ε_ V (Vᘁ : A))).app P := by
  have h := NatTrans.congr_app (L.naturality (ε_ V (Vᘁ : A))) P
  rw [NatTrans.comp_app, NatTrans.comp_app, L.loop_unit, Category.comp_id, L.loop_tensor] at h
  simp only [Category.assoc] at h
  rw [Functor.map_comp, NatTrans.comp_app, congrArg ((act.map _).app P ≫ ·) h,
    map_cancel (t := (β_ V (Vᘁ : A)).inv ≫ (β_ (Vᘁ : A) V).inv) (double (Vᘁ : A) V).hom_inv_id,
    μ_δ_app_assoc]

/-- If the evaluation sees the double braiding of a dual pair as the endomorphism `t` of the dual,
then it sees the loop of an object as the inverse loop of the dual, followed by `t`. -/
theorem inv_loop_evaluation (O : E) (V : A) [HasRightDual V] {t : (Vᘁ : A) ⟶ (Vᘁ : A)}
    (ht : (double (Vᘁ : A) V).hom ≫ ε_ V (Vᘁ : A) = t ▷ V ≫ ε_ V (Vᘁ : A)) :
    (act.obj V).map ((L.loop (Vᘁ : A)).inv.app O ≫ (act.map t).app O) ≫
        (μ act (Vᘁ : A) V).app O ≫ (act.map (ε_ V (Vᘁ : A))).app O ≫ (η act).app O =
      (L.loop V).hom.app ((act.obj (Vᘁ : A)).obj O) ≫ (μ act (Vᘁ : A) V).app O ≫
        (act.map (ε_ V (Vᘁ : A))).app O ≫ (η act).app O := by
  let a : A := (Vᘁ : A)
  have hn := (L.loop V).hom.naturality ((L.loop a).inv.app O)
  have hl := loop_evaluation L O V
  have h₁ : (act.map (t ▷ V)).app O ≫ (act.map (ε_ V a)).app O =
      (act.map ((double a V).hom ≫ ε_ V a)).app O := by
    rw [ht, Functor.map_comp, NatTrans.comp_app]
  have h₂ : (act.obj V).map ((L.loop a).inv.app O) ≫ (act.obj V).map ((L.loop a).hom.app O) =
      𝟙 _ := by
    rw [← Functor.map_comp]
    simp
  rw [Functor.map_comp, Category.assoc, μ_naturalityₗ_assoc, reassoc_of% h₁, ← reassoc_of% hl,
    reassoc_of% hn, reassoc_of% h₂]

/-- Under a twist whose values at dual objects are mates, the braided module structure of the loops
is, read backwards, their conjugate along duality. -/
theorem isConjugateAt_symm {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ)
    (hr : ∀ (V : A) [HasRightDual V], θ.hom.app (Vᘁ : A) ▷ V ≫ ε_ V (Vᘁ : A) =
      (Vᘁ : A) ◁ θ.hom.app V ≫ ε_ V (Vᘁ : A)) (O : E) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    IsConjugateAt O (fun m a => (L.loop a).app m)
      fun m a => ((toBraidedModule hθ L).aut m a).symm := fun V _ =>
  inv_loop_evaluation L O V (double_evaluation hθ V (hr V))

/-- Under a twist whose values at dual objects are mates, the proof's moment map is the official one
of the braided module structure of the loops, read backwards. -/
theorem isMomentMap_symm_iff {θ : 𝟭 A ≅ 𝟭 A} (hθ : TensorCat.IsTwist θ)
    (hr : ∀ (V : A) [HasRightDual V], θ.hom.app (Vᘁ : A) ▷ V ≫ ε_ V (Vᘁ : A) =
      (Vᘁ : A) ◁ θ.hom.app V ≫ ε_ V (Vᘁ : A)) (O : E) :
    letI := actionOfMonoidalFunctorToEndofunctor act
    ∀ [(actionLeft A O).IsLeftAdjoint] (F : Canon.CoendAlgebra A) (ρ : F.pt ⟶ (internalEnd O).X),
      IsMomentMap (coendOfOther F) O (fun m a => ((toBraidedModule hθ L).aut m a).symm) ρ ↔
        ρ = L.momentHom (Adjunction.ofIsLeftAdjoint (actionLeft A O)) F := by
  intro _ F ρ
  let := actionOfMonoidalFunctorToEndofunctor act
  refine isMomentMap_iff L O F _ (fun {m m' a a'} f g => ?_) (isConjugateAt_symm L hθ hr O) ρ
  have h := (toBraidedModule hθ L).aut_naturality f g
  rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

end Published3.Links.LoopedActions
