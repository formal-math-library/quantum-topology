/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Coupon

/-!
# The colouring of a refinement in the language of upright graphs

## Main definitions

* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.insertedIso`: the morphism of an inserted coupon
  along a system of tracks.
* `FurtherTheorems.GraphHQFT.Refinement.ColouringIso.toUpright`: the colouring of a refinement is that
  of the graph, in the language of upright graphs.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace TensorCat.GroupAction

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : GroupAction G C)

/-- The quotient of two comparisons with one object, seen through comparisons with moved objects. -/
theorem trans_mapIso_eq {X₀ X₁ Y U₀ U₁ V : C} {a b₀ b₁ d₀ d₁ e₀ e₁ g l : G}
    {f₀ : X₀ ≅ (T.F a).obj ((T.F d₀).obj U₀)} {f₁ : X₁ ≅ (T.F a).obj ((T.F d₁).obj U₁)}
    {κ₀ : U₀ ≅ (T.F e₀).obj V} {κ₁ : U₁ ≅ (T.F e₁).obj V} {E₀ : X₀ ≅ (T.F g).obj Y}
    {E₁ : X₁ ≅ (T.F g).obj Y} {p : Y ≅ (T.F l).obj V} {p₀ : X₀ ≅ (T.F b₀).obj U₀}
    {p₁ : X₁ ≅ (T.F b₁).obj U₁} (h₀ : a * d₀ = b₀) (H₀ : T.compIso h₀ f₀ (Iso.refl _) = p₀)
    (h₁ : a * d₁ = b₁) (H₁ : T.compIso h₁ f₁ (Iso.refl _) = p₁) (k₀ : b₀ * e₀ = g * l)
    (K₀ : T.compIso k₀ p₀ κ₀ = T.compIso rfl E₀ p) (k₁ : b₁ * e₁ = g * l)
    (K₁ : T.compIso k₁ p₁ κ₁ = T.compIso rfl E₁ p) (e : d₁ * e₁ = d₀ * e₀) :
    f₀ ≪≫ (T.F a).mapIso (T.compIso rfl (Iso.refl _) κ₀ ≪≫ (T.compIso e (Iso.refl _) κ₁).symm) =
      (E₀ ≪≫ E₁.symm) ≪≫ f₁ := by
  subst H₀ H₁ h₀ h₁
  have h : a * (d₀ * e₀) = g * l := by rw [← mul_assoc, k₀]
  rw [← T.compIso_trans_symm_trans h, ← T.compIso_assoc f₀ _ κ₀ rfl k₀ rfl h, K₀,
    ← T.compIso_assoc f₁ _ κ₁ rfl k₁ e h, K₁, T.compIso_trans_symm]

end TensorCat.GroupAction

namespace FurtherTheory.GraphHQFT

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- Other names of the objects at an inserted coupon. -/
theorem compIso_signedIso {G : Type w'} [Group G] (T : GroupAction G C) {U₀ U₁ V : C}
    {d₀ d₀' d₁ d₁' e₀ e₁ : G} (h₀ : d₀ = d₀') (h₁ : d₁ = d₁') (κ₀ : U₀ ≅ (T.F e₀).obj V)
    (κ₁ : U₁ ≅ (T.F e₁).obj V) (e : d₁ * e₁ = d₀ * e₀) (e' : d₁' * e₁ = d₀' * e₀) {s s' : Bool}
    (hs : s = s') (hs' : s' = true) (u₀ : (T.F d₀).obj U₀ = signed s ((T.F d₀').obj U₀))
    (u₁ : (T.F d₁).obj U₁ = signed s' ((T.F d₁').obj U₁)) :
    (T.compIso rfl (Iso.refl _) κ₀ ≪≫ (T.compIso e (Iso.refl _) κ₁).symm) ≪≫ eqToIso u₁ =
      eqToIso u₀ ≪≫ signedIso (𝟭 C) (T.compIso rfl (Iso.refl _) κ₀ ≪≫
        (T.compIso e' (Iso.refl _) κ₁).symm) hs := by
  subst h₀ h₁ hs' hs
  exact Iso.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

end FurtherTheory.GraphHQFT

section Names

variable {C : Type u} [Category.{v} C] {A₀ A₁ A₀' A₁' B₀ B₁ : C} {q₀ : A₀ = A₀'} {q₁ : A₁ = A₁'}
  {s₀ : A₀' ≅ B₀} {s₁ : A₁' ≅ B₁} {m' : B₀ ⟶ B₁}

/-- Morphisms that correspond to each other, between other names of the objects. -/
theorem CategoryTheory.Functor.comp_hom_of_names (F : C ⥤ C) {D₀ D₁ Y₀ Y₁ : C}
    {K₀ : B₀ ≅ F.obj Y₀} {K₁ : B₁ ≅ F.obj Y₁} {m : Y₀ ⟶ Y₁} {t₀ : D₀ ≅ Y₀} {t₁ : D₁ ≅ Y₁}
    {κ₀ : A₀ ≅ F.obj D₀} {κ₁ : A₁ ≅ F.obj D₁}
    (h₀ : κ₀ ≪≫ F.mapIso t₀ = (eqToIso q₀ ≪≫ s₀) ≪≫ K₀)
    (h₁ : κ₁ ≪≫ F.mapIso t₁ = (eqToIso q₁ ≪≫ s₁) ≪≫ K₁) (H : m' ≫ K₁.hom = K₀.hom ≫ F.map m) :
    (eqToHom q₀ ≫ (s₀.hom ≫ m' ≫ s₁.inv) ≫ eqToHom q₁.symm) ≫ κ₁.hom =
      κ₀.hom ≫ F.map (t₀.hom ≫ m ≫ t₁.inv) := by
  subst q₀ q₁
  have h₀ := congrArg Iso.hom h₀
  have h₁ := congrArg Iso.hom h₁
  rw [← cancel_mono (F.map t₁.hom)]
  simp at h₀ h₁ ⊢
  rw [h₁, reassoc_of% h₀, Iso.inv_hom_id_assoc, H]

/-- A morphism that is an isomorphism, between other names of the objects. -/
theorem CategoryTheory.hom_eq_of_names {K : B₀ ≅ B₁} {κ : A₀ ≅ A₁}
    (h : κ ≪≫ eqToIso q₁ ≪≫ s₁ = (eqToIso q₀ ≪≫ s₀) ≪≫ K) (H : m' = K.hom) :
    eqToHom q₀ ≫ (s₀.hom ≫ m' ≫ s₁.inv) ≫ eqToHom q₁.symm = κ.hom := by
  subst q₀ q₁ H
  have h := congrArg Iso.hom h
  rw [← cancel_mono s₁.hom]
  simp at h ⊢
  rw [h]

end Names

namespace FurtherTheorems.GraphHQFT.Refinement

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  (F : FurtherTheorems.GraphHQFT.Refinement P.toGGraph Q.toGGraph) {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) (h : ∀ c, IsUprightAt P.graph c)
  (h' : ∀ c, IsUprightAt Q.graph c) {c : Fin Q.graph.coupons} (hc : c ∉ range F.coupon)

include h h' hc in
/-- Tracks of an inserted coupon follow those of the arc on which it lies. -/
theorem exists_follows_inserted (i : Fin (Q.graph.legs c false).length) {q : Q.Point}
    (γ' : Q.Track q (.inr c)) {p : P.Point} {r : Fin P.graph.arcs}
    (hr : F.arc ((Q.graph.legs c false).get i).1 = r) (γ : P.Track p (.inl r)) :
    ∃ a : G, F.Follows φ γ' γ a := by
  subst hr
  obtain ⟨t, ht, he⟩ := (F.toUpright h h').coupon_inserted c hc i (1 / 2) (by norm_num) (1 / 2)
    (by norm_num) 1 (by norm_num)
  rw [show FieldTheoryResults.SurgeryHQFT.portPlace 1 0 (1 / 2) = 1 / 2 by
    norm_num [FieldTheoryResults.SurgeryHQFT.portPlace]] at he
  let e : unitSquare := ⟨(1 / 2, t), by norm_num, ht⟩
  refine ⟨_, e, γ.trans (.mk (P.graph.copyPath (.inl (F.arc _)) RibbonGraph.centre e)), he, ?_,
    (F.map_eq _ _ he).symm, rfl⟩
  rw [Path.Homotopic.Quotient.trans_assoc, RibbonGraph.copyPath_trans,
    ← RibbonGraph.mk_map_copyPoint _ _ (.refl RibbonGraph.centre)]
  exact Path.Homotopic.Quotient.trans_refl γ

include hc in
theorem length_legs_inserted : (Q.graph.legs c false).length = (Q.graph.legs c true).length := by
  obtain ⟨_, _, _, h₀, h₁, -⟩ := F.inserted c hc
  rw [h₀, h₁]
  rfl

include hc in
theorem bne_get_inserted (i : Fin (Q.graph.legs c false).length) :
    (((Q.graph.legs c false).get i).2 != false) =
      (((Q.graph.legs c true).get (i.cast (F.length_legs_inserted hc))).2 != true) := by
  obtain ⟨_, _, _, h₀, h₁, -⟩ := F.inserted c hc
  simp [h₀, h₁]

include h h' in
theorem arc_get_inserted (i : Fin (Q.graph.legs c false).length) :
    F.arc ((Q.graph.legs c true).get (i.cast (F.length_legs_inserted hc))).1 =
      F.arc ((Q.graph.legs c false).get i).1 :=
  (F.toUpright h h').arc_inserted c hc i i

section

variable (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))
  (τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r))))
  (s : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c))))

include hc in
/-- The elements at an inserted coupon. -/
theorem quot_imageLeg_inserted (i : Fin (Q.graph.legs c false).length) :
    quot φ (MappedGraph.imageLeg s true (i.cast (F.length_legs_inserted hc))) (τ' _) *
        (F.toUpright h h').arcElem (F.agree h h') φ (F.arc_get_inserted h h' hc i)
          (follow (F.pull h') ((τ' _).trans (UprightGraph.startClass h' _)))
            ((τ _).trans (UprightGraph.startClass h _)) =
      quot φ (MappedGraph.imageLeg s false i) (τ' _) *
        (F.toUpright h h').arcElem (F.agree h h') φ (r' := ((Q.graph.legs c false).get i).1)
          (r := F.arc ((Q.graph.legs c false).get i).1) rfl
          (follow (F.pull h') ((τ' _).trans (UprightGraph.startClass h' _)))
            ((τ _).trans (UprightGraph.startClass h _)) := by
  obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr c)
  obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inl (F.arc ((Q.graph.legs c false).get i).1))
  obtain ⟨g, hg⟩ := F.exists_follows_inserted φ h h' hc i γ' rfl γ
  refine mul_left_cancel (a := quot φ (MappedGraph.image γ') s) ?_
  rw [← mul_assoc, MappedGraph.quot_leg, F.quot_mul_arcElem h h' _
    (F.follows_leg_of_notMem hc hg true _), ← mul_assoc, MappedGraph.quot_leg]
  exact (F.quot_mul_arcElem h h' rfl (F.follows_leg_of_notMem hc hg false i) _ _).symm

end

variable {F φ} {k : Type w} [Field k] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {a : Colouring S φ P.toGGraph} {b : Colouring S φ Q.toGGraph}
  (E : F.ColouringIso a b)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m')

/-- The isomorphism of the colours of the arcs at an inserted coupon. -/
def ColouringIso.insertedSlotIso (i : Fin (Q.graph.legs c false).length) :
    (S.action.F (quot φ (MappedGraph.imageLeg (σ' c) false i) (τ' _))).obj
        (U' ((Q.graph.legs c false).get i).1) ≅
      (S.action.F (quot φ (MappedGraph.imageLeg (σ' c) true (i.cast (F.length_legs_inserted hc)))
        (τ' _))).obj (U' ((Q.graph.legs c true).get (i.cast (F.length_legs_inserted hc))).1) :=
  S.action.compIso rfl (Iso.refl _) (E.arcIso f.toFrame f'.toFrame h h' _) ≪≫
    (S.action.compIso (F.quot_imageLeg_inserted φ h h' hc τ τ' (σ' c) i) (Iso.refl _)
      ((F.toUpright h h').arcIso (F.agree h h')
        (ρ' := fun r' => follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
        (ρ := fun r => (τ r).trans (UprightGraph.startClass h r))
        (E.arcIso f.toFrame f'.toFrame h h') (F.arc_get_inserted h h' hc i))).symm

/-- The isomorphism of the objects of the bases of an inserted coupon. -/
def ColouringIso.insertedIso :
    systemObj φ S τ' U' (σ' c) false ≅ systemObj φ S τ' U' (σ' c) true :=
  tensorIso (𝟭 C) (F.length_legs_inserted hc) fun i =>
    signedIso (𝟭 C) (E.insertedSlotIso h h' hc f f' i) (F.bne_get_inserted hc i)

theorem ColouringIso.leg_insertedSlotIso {q : Q.Point} (γ' : Q.Track q (.inr c)) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) {g : G} (hg : F.Follows φ γ' γ g)
    (i : Fin (Q.graph.legs c false).length) (hr : F.arc ((Q.graph.legs c false).get i).1 = r) :
    f'.leg (σ' c) γ' _ rfl false i ≪≫
        (S.action.F _).mapIso (E.insertedSlotIso h h' hc f f' i) =
      (E.iso _ γ g (F.follows_leg_of_notMem hc hg false i) ≪≫ (E.iso _ γ g
        (F.follows_leg_of_notMem hc hg true (i.cast (F.length_legs_inserted hc)))).symm) ≪≫
          f'.leg (σ' c) γ' _ rfl true (i.cast (F.length_legs_inserted hc)) := by
  subst hr
  exact S.action.trans_mapIso_eq _
    (f'.compIso_leg_refl (σ' c) γ' _ rfl false i (MappedGraph.quot_leg _ _ _ _ _ _)) _
    (f'.compIso_leg_refl (σ' c) γ' _ rfl true _ (MappedGraph.quot_leg _ _ _ _ _ _)) _
    (E.compIso_arcIso f.toFrame f'.toFrame h h' _ rfl γ g
      (F.follows_leg_of_notMem hc hg false i) rfl rfl (F.quot_mul_arcElem h h' rfl
        (F.follows_leg_of_notMem hc hg false i) _ _)) _
    (E.compIso_arcIso f.toFrame f'.toFrame h h' _ (F.arc_get_inserted h h' hc i) γ g
      (F.follows_leg_of_notMem hc hg true _) rfl rfl (F.quot_mul_arcElem h h' _
        (F.follows_leg_of_notMem hc hg true _) _ _)) _

theorem ColouringIso.hom_eq_insertedIso : m' c = (E.insertedIso h h' hc f f').hom := by
  obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr c)
  obtain ⟨r₀, r₁, e, h₀, h₁, hr, -⟩ := F.inserted c hc
  have hr₀ (i : Fin (Q.graph.legs c false).length) :
      F.arc ((Q.graph.legs c false).get i).1 = F.arc r₀ := by simp [h₀]
  obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inl (F.arc r₀))
  obtain ⟨g, hg⟩ := F.exists_follows_inserted φ h h' hc ⟨0, (h' c).2.1⟩ γ' (hr₀ _) γ
  have key : f'.baseIso (σ' c) γ' _ rfl false ≪≫
      (S.action.F _).mapIso (E.insertedIso h h' hc f f') =
        (tensorIso (𝟭 C) (F.length_legs_inserted hc) fun i => signedIso (𝟭 C)
          (E.iso _ γ g (F.follows_leg_of_notMem hc hg false i) ≪≫
            (E.iso _ γ g (F.follows_leg_of_notMem hc hg true _)).symm)
          (F.bne_get_inserted hc i)) ≪≫ f'.baseIso (σ' c) γ' _ rfl true := by
    refine (tensorIso_map _ rfl (F.length_legs_inserted hc) _ _).trans (Eq.trans
      (congrArg (tensorIso _ _) (funext fun i => ?_))
        (tensorIso_trans _ (F.length_legs_inserted hc) rfl _ _).symm)
    refine (signedIso_map _ _ _ rfl (F.bne_get_inserted hc i)).trans (Eq.trans (congrArg
      (signedIso _ · _) (E.leg_insertedSlotIso h h' hc f f' γ' γ hg i (hr₀ i)))
        (signedIso_trans _ _ _ (F.bne_get_inserted hc i) rfl).symm)
  refine (S.action.F _).map_injective ((cancel_epi (f'.baseIso (σ' c) γ' _ rfl false).hom).1 ?_)
  have hE := E.hom_inserted hc γ' γ g hg
  exact (f'.hom_eq γ' _ rfl).symm.trans ((congrArg (· ≫ (f'.baseIso (σ' c) γ' _ rfl true).hom)
    hE).trans (congrArg Iso.hom key).symm)

/-- The isomorphisms of the objects of the bases of an inserted coupon in both languages. -/
theorem ColouringIso.uprightInsertedIso :
    (F.toUpright h h').insertedIso (F.agree h h')
        (ρ' := fun r' => follow (F.pull h') ((τ' r').trans (UprightGraph.startClass h' r')))
        (ρ := fun r => (τ r).trans (UprightGraph.startClass h r))
        (E.arcIso f.toFrame f'.toFrame h h') (τ' := fun c => follow (F.pull h') (σ' c)) hc ≪≫
        (eqToIso (UprightGraph.base_follow (F.pull h')
          (fun r' => (τ' r').trans (UprightGraph.startClass h' r')) U' (σ' c) true) ≪≫
            UprightGraph.systemBaseIso S φ h' τ' U' (σ' c) true) =
      (eqToIso (UprightGraph.base_follow (F.pull h')
        (fun r' => (τ' r').trans (UprightGraph.startClass h' r')) U' (σ' c) false) ≪≫
          UprightGraph.systemBaseIso S φ h' τ' U' (σ' c) false) ≪≫ E.insertedIso h h' hc f f' := by
  rw [followBaseIso F S U' σ' h' true c, followBaseIso F S U' σ' h' false c]
  refine (tensorIso_trans _ rfl ((h' c).length_eq true) _ _).trans (Eq.trans
    (congrArg (tensorIso _ _) (funext fun i => ?_))
      (tensorIso_trans _ ((h' c).length_eq false) (F.length_legs_inserted hc) _ _).symm)
  exact compIso_signedIso S.action
    ((UprightGraph.elem_follow φ (F.pull h') (top := false) (a := ⟨c, i⟩) (σ' c) _).trans
      (UprightGraph.elem_startClass h' _ false i))
    ((UprightGraph.elem_follow φ (F.pull h') (top := true) (a := ⟨c, i⟩) (σ' c) _).trans
      (UprightGraph.elem_startClass h' _ true i)) _ _ _ _ _ (by rw [(h' c).2.2 true]; rfl) _ _

/-- **The colouring of a refinement is that of the graph**, in the language of upright graphs. -/
def ColouringIso.toUpright
    (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))
    (hU' : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ' r)) (U' r)) :
    (F.toUpright h h').ColouringIso (F.agree h h')
      ((UprightGraph.Colouring.ofSystem h' hU' m').moved (F.pull h'))
      (UprightGraph.Colouring.ofSystem h hU m) where
  iso := E.arcIso f.toFrame f'.toFrame h h'
  hom_comp c := (S.action.F _).comp_hom_of_names (E.uprightBaseIso f f' h h' false c)
    (E.uprightBaseIso f f' h h' true c) (E.hom_comp_baseIso f f' h h' c)
  hom_inserted _ hc := CategoryTheory.hom_eq_of_names (E.uprightInsertedIso h h' hc f f')
    (E.hom_eq_insertedIso h h' hc f f')

end FurtherTheorems.GraphHQFT.Refinement

end
