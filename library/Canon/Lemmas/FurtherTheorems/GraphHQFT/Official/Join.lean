/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Cobordism.Joins
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.PartPortion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Composition

/-!
# Coupons that join the arcs of two parts, in the language of upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.joinIso`: the isomorphism of the colour of an arc at a coupon with another
  object, along systems of tracks.

## Main results

* `FurtherTheorems.GraphHQFT.IsThrough.hom_eq`: the morphism of a coupon that carries an isomorphism
  through an object.
* `FurtherTheorems.GraphHQFT.IsSeen.compIso_joinIso`: the isomorphisms at the coupon and those of a
  part.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- A quotient of isomorphisms, followed by another one. -/
theorem compIso_leftDivIso_trans {Y U V Z Z' : C} {a b c c' d e l g : G} (q : c = c')
    {f : Y ≅ (T.F a).obj ((T.F c').obj U)} {p : Y ≅ (T.F l).obj U} {E : Y ≅ (T.F g).obj Z'}
    {m : Z ≅ Z'} {y : Z ≅ (T.F d).obj V} {κ : U ≅ (T.F e).obj V} (hb : a * b = g)
    (hl : a * c' = l) (hp : T.compIso hl f (Iso.refl _) = p) (h₁ : l * e = g * d)
    {E' : Y ≅ (T.F g).obj Z} (hE : E = E' ≪≫ (T.F g).mapIso m)
    (H : T.compIso h₁ p κ = T.compIso rfl E' y) (h : b * d = c * e)
    (hq : (T.F c).obj U = (T.F c').obj U) :
    T.compIso h (eqToIso hq ≪≫ T.leftDivIso hb f E) (m.symm ≪≫ y) =
      T.compIso rfl (Iso.refl _) κ := by
  subst q hp hE
  refine T.compIso_right_inj (c := g * d) (by rw [← h, ← mul_assoc, hb]) f ?_
  rw [← T.compIso_assoc f (Iso.refl _) κ hl h₁ rfl, H, ← T.compIso_assoc f _ _ hb rfl h]
  refine Eq.trans (congrArg (T.compIso rfl · _) (Eq.trans (congrArg (T.compIso hb f)
    (Iso.refl_trans _)) (T.compIso_leftDivIso hb f _))) ?_
  ext
  simp [compIso, transIso]

end TensorCat.GroupAction

namespace FurtherTheorems.GraphHQFT

open UprightGraph (ofRibbonGraph ribbonMap startClass systemBaseIso elem throughIso)

variable {X : Type v'} [TopologicalSpace X] {x : X} {Q : MappedGraph X x} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {b : Colouring S φ Q.toGGraph}
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m') (h' : ∀ c, IsUprightAt Q.graph c) {q : Q.Point}
  {c : Fin Q.graph.coupons} {γ' : Q.Track q (.inr c)} {Z : C} {g : G}
  (E : ∀ top i, b.colour (GGraph.leg γ' top i) ≅ (S.action.F g).obj Z)

/-- The isomorphism of the colour of an arc at a coupon with the object `Z`, along systems of
tracks. -/
def joinIso (top : Bool) (i : Fin (Q.graph.legs c false).length) :
    (S.action.F (elem (Γ := ofRibbonGraph h') (g := ribbonMap h') (top := top) (a := ⟨c, i⟩) φ
        (σ' c) ((τ' _).trans (startClass h' _)))).obj (U' ((ofRibbonGraph h').leg top ⟨c, i⟩)) ≅
      (S.action.F ((quot φ (MappedGraph.image γ') (σ' c))⁻¹ * g)).obj Z :=
  eqToIso (congrArg (fun a => (S.action.F a).obj _)
      (UprightGraph.elem_startClass h' (σ' c) top i)) ≪≫
    S.action.leftDivIso (mul_inv_cancel_left _ _)
      (f'.leg (σ' c) γ' _ rfl top (i.cast ((h' c).length_eq top))) (E top _)

/-- **The morphism of a coupon that carries an isomorphism through an object.** -/
theorem IsThrough.hom_eq (H : IsThrough γ' E)
    (hU' : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ' r)) (U' r)) :
    (UprightGraph.Colouring.ofSystem h' hU' m').hom c = (throughIso (Γ := ofRibbonGraph h')
      (g := ribbonMap h') (ρ := fun r => (τ' r).trans (startClass h' r)) fun i =>
        joinIso f' h' E false i ≪≫ (joinIso f' h' E true i).symm).hom := by
  obtain ⟨hl, hε, hu⟩ := H
  let E₀ (top i) := S.action.leftDivIso (mul_inv_cancel_left _ _)
    (f'.leg (σ' c) γ' _ rfl top i) (E top i)
  let K : systemObj φ S τ' U' (σ' c) false ≅ systemObj φ S τ' U' (σ' c) true :=
    tensorIso (𝟭 C) hl fun i => signedIso (𝟭 C) (E₀ false i ≪≫ (E₀ true (i.cast hl)).symm) (hε i)
  have hK : f'.baseIso (σ' c) γ' _ rfl false ≪≫ (S.action.F _).mapIso K =
      (tensorIso (𝟭 C) hl fun i =>
        signedIso (𝟭 C) (E false i ≪≫ (E true (i.cast hl)).symm) (hε i)) ≪≫
          f'.baseIso (σ' c) γ' _ rfl true := by
    refine (tensorIso_map _ rfl hl _ _).trans (Eq.trans (congrArg (tensorIso _ _)
      (funext fun i => ?_)) (tensorIso_trans _ hl rfl _ _).symm)
    refine (signedIso_map _ _ _ rfl (hε i)).trans (Eq.trans (congrArg (signedIso _ · _) ?_)
      (signedIso_trans _ _ _ (hε i) rfl).symm)
    have h := S.action.compIso_trans_symm_trans (mul_inv_cancel_left _ _)
      (f'.leg (σ' c) γ' _ rfl false i) (f'.leg (σ' c) γ' _ rfl true (i.cast hl)) (E₀ false i)
        (E₀ true (i.cast hl))
    rw [S.action.compIso_leftDivIso, S.action.compIso_leftDivIso] at h
    exact h.symm
  have hm : m' c = K.hom := by
    refine (S.action.F _).map_injective ((cancel_epi (f'.baseIso (σ' c) γ' _ rfl false).hom).1 ?_)
    exact (f'.hom_eq γ' _ rfl).symm.trans ((congrArg (· ≫ (f'.baseIso (σ' c) γ' _ rfl true).hom)
      hu).trans (congrArg Iso.hom hK).symm)
  have hs : ∀ {A₀ A₀' A₁ A₁' Y : C} (v₀ : A₀ = A₀') (v₁ : A₁ = A₁') (y₀ : A₀' ≅ Y) (y₁ : A₁' ≅ Y)
      {s s'} (hs : s = s') (_ : s' = true) (u₀ : A₀ = signed s A₀') (u₁ : A₁ = signed s' A₁'),
      ((eqToIso v₀ ≪≫ y₀) ≪≫ (eqToIso v₁ ≪≫ y₁).symm) ≪≫ eqToIso u₁ =
        eqToIso u₀ ≪≫ signedIso (𝟭 C) (y₀ ≪≫ y₁.symm) hs := by
    rintro A _ B _ _ rfl rfl y₀ y₁ _ _ rfl rfl _ _
    change ((eqToIso rfl ≪≫ y₀) ≪≫ (eqToIso rfl ≪≫ y₁).symm) ≪≫ eqToIso (rfl : B = B) =
      eqToIso (rfl : A = A) ≪≫ y₀ ≪≫ y₁.symm
    ext
    simp
  have ht : throughIso (Γ := ofRibbonGraph h') (g := ribbonMap h')
      (ρ := fun r => (τ' r).trans (startClass h' r)) (fun i =>
        joinIso f' h' E false i ≪≫ (joinIso f' h' E true i).symm) ≪≫
          systemBaseIso S φ h' τ' U' (σ' c) true =
      systemBaseIso S φ h' τ' U' (σ' c) false ≪≫ K := by
    refine (tensorIso_trans _ rfl ((h' c).length_eq true) _ _).trans (Eq.trans
      (congrArg (tensorIso _ _) (funext fun i => ?_))
        (tensorIso_trans _ ((h' c).length_eq false) hl _ _).symm)
    exact hs _ _ _ _ _ (by rw [(h' c).2.2 true]; rfl) _ _
  refine (congrArg (fun m => (systemBaseIso S φ h' τ' U' (σ' c) false).hom ≫ m ≫
    (systemBaseIso S φ h' τ' U' (σ' c) true).inv) hm).trans ?_
  rw [← Category.assoc, Iso.comp_inv_eq]
  exact (congrArg Iso.hom ht).symm

variable {E} {P : MappedGraph X x} {j : C(P.space.W, Q.space.W)}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {F : GGraph.IsPart P.rep Q.rep j arc coupon} {a : Colouring S φ P.toGGraph}
  {w : F.ColouringIso a b} {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U : Fin P.graph.arcs → C} {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {n : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ n)
  (hc : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j) (hj : Function.Injective j)
  (ho : P.space.orientation.IsPreserving Q.space.orientation j)
  (h : ∀ c, IsUprightAt P.graph c)

/-- **The isomorphisms at a coupon and those of a part.** -/
theorem IsSeen.compIso_joinIso {p : P.Point} {r : Fin P.graph.arcs} {γ : P.Track p (.inl r)}
    {m : a.colour γ ≅ Z} {e : Bool} (H : IsSeen w γ' E m e) {d : G}
    (hd : quot φ (MappedGraph.image γ) (τ r) = d) (i : Fin (Q.graph.legs c false).length) :
    ∃ (hr : (GraphPart.toPortion F hc hj ho h h').arc r = (ofRibbonGraph h').leg e ⟨c, i⟩) (hh : _),
      S.action.compIso hh (joinIso f' h' E e i) (m.symm ≪≫ f.iso γ d hd) =
        S.action.compIso rfl (Iso.refl _) ((GraphPart.toPortion F hc hj ho h h').arcIso
          (GraphPart.agree_toPortion F hc hj ho h h')
          (ρ' := fun r' => (τ' r').trans (startClass h' r'))
          (ρ := fun r => (τ r).trans (startClass h r)) (fun r =>
            GraphPart.arcIso w f.toFrame f'.toFrame rfl (GraphPart.quot_eq_arcElem_toPortion F hc hj
              ho h h' φ rfl (τ' (arc r)) (τ r))) hr) := by
  obtain ⟨hr, hg, hE⟩ := H e rfl (i.cast ((h' c).length_eq e))
  have h₁ := GraphPart.quot_mul_arc F φ hr hg
    (GraphPart.quot_eq_arcElem_toPortion F hc hj ho h h' φ hr.symm (τ' _) (τ r))
  have h₂ := MappedGraph.quot_leg φ τ' γ' (σ' c) e (i.cast ((h' c).length_eq e))
  have h₃ := UprightGraph.elem_startClass h' (φ := φ) (τ := τ') (σ' c) e i
  rw [hd] at h₁
  refine ⟨hr.symm, ?_, Eq.trans ?_ (congrArg (S.action.compIso rfl (Iso.refl _))
    (GraphPart.arcIso_toPortion hc hj ho h h' w f f' hr.symm).symm)⟩
  · refine mul_left_cancel (a := quot φ (MappedGraph.image γ') (σ' c)) (Eq.trans ?_ (h₁.symm.trans
      ((congrArg (· * _) h₂.symm).trans ((mul_assoc _ _ _).trans
        (congrArg (_ * ·) (congrArg (· * _) h₃.symm))))))
    rw [mul_assoc, mul_inv_cancel_left]
  · exact S.action.compIso_leftDivIso_trans h₃ (mul_inv_cancel_left _ _) h₂
      (f'.compIso_leg_refl (σ' c) γ' _ rfl e _ h₂) h₁ hE
      (GraphPart.compIso_arcIso w f.toFrame f'.toFrame _ hr γ g hg rfl hd _ h₁) _ _

end FurtherTheorems.GraphHQFT

end
