/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Iso

/-!
# The coupons of a `G`-graph and of a refinement along systems of tracks

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.baseIso`: the isomorphism of the objects of a base
  of a coupon of both graphs.

## Main results

* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.hom_comp_baseIso`: it carries the morphism of the
  coupon in one graph to that in the other.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.uprightBaseIso`: in the language of upright
  graphs.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]

theorem eqToIso_tensorIso (F : C ⥤ C) [F.Monoidal] {m n : ℕ} {X X' : Fin m → C} {Y : Fin n → C}
    (hX : ∀ i, X i = X' i) (h : m = n) (f : ∀ i, X' i ≅ F.obj (Y (i.cast h))) :
    eqToIso (congrArg tensorObj (funext hX)) ≪≫ tensorIso F h f =
      tensorIso F h fun i => eqToIso (hX i) ≪≫ f i := by
  obtain rfl : X = X' := funext hX
  ext
  simp

variable (T : GroupAction G C) [RightRigidCategory C]

/-- Other names of the objects of a moved isomorphism. -/
theorem moveIso_signedIso {a a₁ b c d d₁ : G} (ha : a = a₁) (hd : d = d₁) (h : c * d = a * b)
    (h₁ : c * d₁ = a₁ * b) {X Y : C} (κ : X ≅ (T.F b).obj Y) {s s' : Bool} (hs : s = s')
    (hs' : s' = true) (e : (T.F a).obj X = signed s ((T.F a₁).obj X))
    (e' : (T.F d).obj Y = signed s' ((T.F d₁).obj Y)) :
    T.moveIso h κ ≪≫ (T.F c).mapIso (eqToIso e') =
      eqToIso e ≪≫ signedIso (T.F c) (T.moveIso h₁ κ) hs := by
  subst ha hd hs' hs
  exact Iso.ext ((congrArg ((T.moveIso h κ).hom ≫ ·) ((T.F c).map_id _)).trans
    ((Category.comp_id _).trans (Category.id_comp _).symm))

end FurtherTheory.GraphHQFT

namespace FurtherTheorems.GraphHQFT.Refinement

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  (F : FurtherTheorems.GraphHQFT.Refinement P.toGGraph Q.toGGraph) {G : Type w'} [Group G]

section Elements

variable (φ : FundamentalGroup.Concat X x ≃* G) (h : ∀ c, IsUprightAt P.graph c)
  (h' : ∀ c, IsUprightAt Q.graph c)

/-- Tracks of a coupon in both graphs differ by an element. -/
theorem exists_differsBy {q : Q.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (F.coupon c))) {p : P.Point} (γ : P.Track p (.inr c)) :
    ∃ a : G, GGraph.DiffersBy φ F.h F.g γ' γ a :=
  ⟨_, (F.map_eq _ _ (F.coupon_eq c
    ⟨RibbonGraph.centre.2.1, RibbonGraph.centre.2.2, by norm_num⟩)).symm, rfl⟩

theorem arc_get (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    F.arc ((Q.graph.legs (F.coupon c) top).get i).1 =
      ((P.graph.legs c top).get (i.cast (F.length_legs c top))).1 :=
  (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top)
    (i.cast (F.length_legs c top)))).symm

variable (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))
  (τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r))))

/-- The elements at a place of a coupon in both graphs. -/
theorem couponElem_mul {c : Fin P.graph.coupons}
    (s' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (F.coupon c)))))
    (s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    (F.toUpright h h').couponElem (F.agree h h') φ (c := c) (follow (F.pull h') s') s *
        quot φ (MappedGraph.imageLeg s top (i.cast (F.length_legs c top))) (τ _) =
      quot φ (MappedGraph.imageLeg s' top i) (τ' _) *
        (F.toUpright h h').arcElem (F.agree h h') φ (F.arc_get c top i)
          (follow (F.pull h') ((τ' _).trans (UprightGraph.startClass h' _)))
            ((τ _).trans (UprightGraph.startClass h _)) := by
  obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (F.coupon c))
  obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
  obtain ⟨g, hg⟩ := F.exists_differsBy φ γ' γ
  refine mul_left_cancel (a := quot φ (MappedGraph.image γ') s') ?_
  rw [← mul_assoc, F.quot_mul_couponElem h h' hg, mul_assoc, MappedGraph.quot_leg, ← mul_assoc,
    MappedGraph.quot_leg, F.quot_mul_arcElem h h' _ (F.follows_leg hg top i)]

end Elements

variable {F} {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {a : Colouring S φ P.toGGraph} {b : Colouring S φ Q.toGGraph}
  (E : F.ColouringIso a b)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m') (h : ∀ c, IsUprightAt P.graph c) (h' : ∀ c, IsUprightAt Q.graph c)
  {c : Fin P.graph.coupons} (top : Bool)

/-- The isomorphism of the colours at a place of a coupon of both graphs. -/
def ColouringIso.slotIso (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    (S.action.F (quot φ (MappedGraph.imageLeg (σ' (F.coupon c)) top i) (τ' _))).obj
        (U' ((Q.graph.legs (F.coupon c) top).get i).1) ≅
      (S.action.F ((F.toUpright h h').couponElem (F.agree h h') φ (c := c)
        (follow (F.pull h') (σ' (F.coupon c))) (σ c))).obj ((S.action.F (quot φ
          (MappedGraph.imageLeg (σ c) top (i.cast (F.length_legs c top))) (τ _))).obj
            (U ((P.graph.legs c top).get (i.cast (F.length_legs c top))).1)) :=
  S.action.moveIso (F.couponElem_mul φ h h' τ τ' (σ' (F.coupon c)) (σ c) top i)
    ((F.toUpright h h').arcIso (F.agree h h')
      (ρ' := fun r' => follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
      (ρ := fun r => (τ r).trans (UprightGraph.startClass h r))
      (E.arcIso f.toFrame f'.toFrame h h') (F.arc_get c top i))

theorem ColouringIso.compIso_slotIso {q : Q.Point} (γ' : Q.Track q (.inr (F.coupon c)))
    {p : P.Point} (γ : P.Track p (.inr c)) {g : G} (hg : GGraph.DiffersBy φ F.h F.g γ' γ g)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    S.action.compIso (F.quot_mul_couponElem h h' hg (σ' (F.coupon c)) (σ c))
        (f'.leg (σ' (F.coupon c)) γ' _ rfl top i) (E.slotIso f f' h h' top i) =
      S.action.compIso rfl (E.iso _ _ g (F.follows_leg hg top i))
        (f.leg (σ c) γ _ rfl top (i.cast (F.length_legs c top))) :=
  S.action.compIso_moveIso_eq _
    (f.compIso_leg_refl (σ c) γ _ rfl top _ (MappedGraph.quot_leg _ _ _ _ _ _)) _
    (f'.compIso_leg_refl (σ' (F.coupon c)) γ' _ rfl top i (MappedGraph.quot_leg _ _ _ _ _ _)) _
    (E.compIso_arcIso f.toFrame f'.toFrame h h' _ (F.arc_get c top i) _ g
      (F.follows_leg hg top i) rfl rfl (F.quot_mul_arcElem h h' _ (F.follows_leg hg top i) _ _))
        _ _ _

omit [Group G] in
theorem bne_get (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    (((Q.graph.legs (F.coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast (F.length_legs c top))).2 != top) := by
  rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) (i.cast _)]
  rfl

/-- The isomorphism of the objects of a base of a coupon of both graphs. -/
def ColouringIso.baseIso (c : Fin P.graph.coupons) (top : Bool) :
    systemObj φ S τ' U' (σ' (F.coupon c)) top ≅
      (S.action.F ((F.toUpright h h').couponElem (F.agree h h') φ (c := c)
        (follow (F.pull h') (σ' (F.coupon c))) (σ c))).obj (systemObj φ S τ U (σ c) top) :=
  tensorIso _ (F.length_legs c top) fun i =>
    signedIso _ (E.slotIso f f' h h' top i) (bne_get c top i)

theorem ColouringIso.compIso_baseIso {q : Q.Point} (γ' : Q.Track q (.inr (F.coupon c)))
    {p : P.Point} (γ : P.Track p (.inr c)) {g : G} (hg : GGraph.DiffersBy φ F.h F.g γ' γ g) :
    S.action.compIso (F.quot_mul_couponElem h h' hg (σ' (F.coupon c)) (σ c))
        (f'.baseIso (σ' (F.coupon c)) γ' _ rfl top) (E.baseIso f f' h h' c top) =
      S.action.compIso rfl (tensorIso _ (F.length_legs c top) fun i =>
        signedIso _ (E.iso _ _ g (F.follows_leg hg top i)) (bne_get c top i))
        (f.baseIso (σ c) γ _ rfl top) := by
  refine (tensorIso_transIso _ rfl (F.length_legs c top) (F.length_legs c top) _ _).symm.trans
    (Eq.trans (congrArg (tensorIso _ (F.length_legs c top)) (funext fun i => ?_))
      (tensorIso_transIso _ (F.length_legs c top) rfl (F.length_legs c top) _ _))
  exact (signedIso_transIso _ _ _ rfl (bne_get c top i) (bne_get c top i)).symm.trans
    ((congrArg (signedIso _ · (bne_get c top i)) (E.compIso_slotIso f f' h h' top γ' γ hg i)).trans
      (signedIso_transIso _ _ _ (bne_get c top i) rfl (bne_get c top i)))

/-- The morphisms of a coupon of both graphs correspond to each other. -/
theorem ColouringIso.hom_comp_baseIso (c : Fin P.graph.coupons) :
    m' (F.coupon c) ≫ (E.baseIso f f' h h' c true).hom =
      (E.baseIso f f' h h' c false).hom ≫ (S.action.F _).map (m c) := by
  obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (F.coupon c))
  obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
  obtain ⟨g, hg⟩ := F.exists_differsBy φ γ' γ
  refine S.action.hom_comp_eq (F.quot_mul_couponElem h h' hg (σ' (F.coupon c)) (σ c))
    (f'.hom_eq γ' _ rfl) ?_
  rw [E.compIso_baseIso f f' h h' true γ' γ hg, E.compIso_baseIso f f' h h' false γ' γ hg]
  exact comp_transIso_hom _ (E.hom_comp γ' γ g hg) (f.hom_eq γ _ rfl)

variable (F S U' σ') in
/-- The objects of a base of a coupon in both languages. -/
theorem followBaseIso (c : Fin Q.graph.coupons) :
    eqToIso (UprightGraph.base_follow (F.pull h')
        (fun r' => (τ' r').trans (UprightGraph.startClass h' r')) U' (σ' c) top) ≪≫
          UprightGraph.systemBaseIso S φ h' τ' U' (σ' c) top =
      tensorIso (𝟭 C) ((h' c).length_eq top) fun i => eqToIso <| (congrArg
        (fun a => (S.action.F a).obj _) ((UprightGraph.elem_follow φ (F.pull h') (top := top)
          (a := ⟨c, i⟩) (σ' c) ((τ' _).trans (UprightGraph.startClass h' _))).trans
            (UprightGraph.elem_startClass h' (σ' c) top i))).trans
              (UprightGraph.signed_eq ((h' c).2.2 top _) _).symm :=
  (eqToIso_tensorIso _ (fun i => congrArg (fun a => (S.action.F a).obj
    (U' ((UprightGraph.ofRibbonGraph h').leg top ⟨c, i⟩)))
      (UprightGraph.elem_follow φ (F.pull h') (top := top) (a := ⟨c, i⟩) _ _)) _ _).trans
        (congrArg (tensorIso _ _) (funext fun _ => eqToIso_trans _ _))

/-- The isomorphisms of the objects of a base of a coupon of both graphs in both languages. -/
theorem ColouringIso.uprightBaseIso (c : Fin P.graph.coupons) :
    (F.toUpright h h').baseIso (F.agree h h')
        (ρ' := fun r' => follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
        (ρ := fun r => (τ r).trans (UprightGraph.startClass h r))
        (E.arcIso f.toFrame f'.toFrame h h') (τ' := fun c => follow (F.pull h') (σ' c)) (τ := σ)
        c top ≪≫ (S.action.F _).mapIso (UprightGraph.systemBaseIso S φ h τ U (σ c) top) =
      (eqToIso (UprightGraph.base_follow (F.pull h')
        (fun r' => (τ' r').trans (UprightGraph.startClass h' r')) U' (σ' (F.coupon c)) top) ≪≫
        UprightGraph.systemBaseIso S φ h' τ' U' (σ' (F.coupon c)) top) ≪≫
          E.baseIso f f' h h' c top := by
  rw [followBaseIso F S U' σ' h' top (F.coupon c)]
  refine (tensorIso_map _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _) (funext fun i => ?_))
    (tensorIso_trans _ ((h' (F.coupon c)).length_eq top) (F.length_legs c top) _ _).symm)
  exact moveIso_signedIso S.action ((UprightGraph.elem_follow φ (F.pull h') (top := top)
      (a := ⟨F.coupon c, i⟩) (σ' (F.coupon c)) _).trans (UprightGraph.elem_startClass h' _ top i))
    (UprightGraph.elem_startClass h _ top _) _ _ _ _ (by
      rw [(h c).2.2 top]
      cases top <;> rfl) _ _

end FurtherTheorems.GraphHQFT.Refinement

end
