/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Inserted
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Part

/-!
# Parts of `G`-graphs in the language of upright graphs

A coloured `G`-graph is carried into a larger one, whose arcs may be shorter.  If the coupons of
both are upright, the isomorphisms of the colours of the arcs carry the morphism of a coupon to that
of its image for the colourings of both upright graphs.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphPart.arcClass`: the class of paths from the start of the image of an
  arc to that of the arc, through their common middle.

## Main results

* `FurtherTheorems.GraphHQFT.GraphPart.between_arcClass`: the element by which the tracks of an arc and
  of its image differ.
* `FurtherTheorems.GraphHQFT.GraphPart.hom_comp_upright`: the morphisms of the coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphPart

open UprightGraph (ofRibbonGraph ribbonMap startClass systemBaseIso elem base)

/-- Morphisms that correspond to each other, moved along isomorphisms of their objects. -/
theorem conj_comp_hom {C : Type u} [Category.{v} C] (F : C ⥤ C) {A₀ A₁ B₀ B₁ D₀ D₁ Y₀ Y₁ : C}
    {s₀ : A₀ ≅ B₀} {s₁ : A₁ ≅ B₁} {K₀ : B₀ ≅ F.obj Y₀} {K₁ : B₁ ≅ F.obj Y₁} {t₀ : D₀ ≅ Y₀}
    {t₁ : D₁ ≅ Y₁} {κ₀ : A₀ ≅ F.obj D₀} {κ₁ : A₁ ≅ F.obj D₁} {m' : B₀ ⟶ B₁} {m : Y₀ ⟶ Y₁}
    (h₀ : κ₀ ≪≫ F.mapIso t₀ = s₀ ≪≫ K₀)
    (h₁ : κ₁ ≪≫ F.mapIso t₁ = s₁ ≪≫ K₁) (H : m' ≫ K₁.hom = K₀.hom ≫ F.map m) :
    (s₀.hom ≫ m' ≫ s₁.inv) ≫ κ₁.hom = κ₀.hom ≫ F.map (t₀.hom ≫ m ≫ t₁.inv) := by
  have h₀ := congrArg Iso.hom h₀
  have h₁ := congrArg Iso.hom h₁
  rw [← cancel_mono (F.map t₁.hom)]
  simp at h₀ h₁ ⊢
  rw [h₁, reassoc_of% h₀, Iso.inv_hom_id_assoc, H]

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (h : ∀ c, IsUprightAt P.graph c) (h' : ∀ c, IsUprightAt Q.graph c)

section Elements

variable (F : GGraph.IsPart P.rep Q.rep j arc coupon)

/-- The class of paths from the start of the image of an arc to that of the arc, along the parallel
copies of both to their common middle and from there. -/
def arcClass {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = arc r) :
    Path.Homotopic.Quotient (ribbonMap h' ((ofRibbonGraph h').front r' 1))
      (ribbonMap h ((ofRibbonGraph h).front r 1)) :=
  (along ((ribbonMap h').comp ((ofRibbonGraph h').front r')) (s := 1) (t := unitHalf) rfl
    (map_arc F hr)).trans (startClass h r)

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- The element of an arc, for tracks that end in the middles. -/
theorem between_arcClass {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = arc r)
    (τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r'))))
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    between φ (τ'.trans (startClass h' r')) (arcClass h h' F hr) (τ.trans (startClass h r)) =
      quot φ τ' (τ.cast rfl (map_arc F hr)) := by
  have key : ∀ {y y' z z' : X} (e : y' = y) (τ' : Path.Homotopic.Quotient x y')
      (τ : Path.Homotopic.Quotient x y) (β' : Path.Homotopic.Quotient y' z')
      (α : Path.Homotopic.Quotient z' y) (β : Path.Homotopic.Quotient y z),
      β'.trans α = (Path.Homotopic.Quotient.refl y').cast rfl e.symm →
      between φ (τ'.trans β') (α.trans β) (τ.trans β) = quot φ τ' (τ.cast rfl e) := by
    rintro y _ z z' rfl τ' τ β' α β hα
    rw [Path.Homotopic.Quotient.cast_rfl_rfl] at hα ⊢
    rw [between, ← quot_trans φ τ' τ β, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_assoc τ', hα, Path.Homotopic.Quotient.trans_refl]
  have key' : ∀ {y : X} (e : Q.map (Q.graph.copy (.inl r')) = y), along ((ribbonMap h').comp
      ((ofRibbonGraph h').front r')) (s := unitHalf) (t := unitHalf) rfl e =
        (Path.Homotopic.Quotient.refl _).cast rfl e.symm := by
    rintro _ rfl
    exact (along_self _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _).symm
  exact key (map_arc F hr) τ' τ _ _ _ ((along_trans _ _ _).trans (key' _))

include F in
/-- The arc at a place of the image of a coupon. -/
theorem leg_eq (top : Bool) (c : Fin P.graph.coupons)
    (i : Fin ((ofRibbonGraph h').size (coupon c))) :
    (ofRibbonGraph h').leg top ⟨coupon c, i⟩ =
      arc ((ofRibbonGraph h).leg top ⟨c, i.cast (length_eq F c false)⟩) :=
  get_fst F c top (i.cast ((h' (coupon c)).length_eq top))

end Elements

variable {F : GGraph.IsPart P.rep Q.rep j arc coupon} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {a : Colouring S φ P.toGGraph}
  {b : Colouring S φ Q.toGGraph} (E : F.ColouringIso a b)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U : Fin P.graph.arcs → C} {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m') {c : Fin P.graph.coupons} {e : G}
  (he : quot φ (σ' (coupon c)) ((σ c).cast rfl (map_coupon F c)) = e)
  {ε : Bool → Fin ((ofRibbonGraph h').size (coupon c)) → G}
  (hε : ∀ top i, quot φ (τ' _) ((τ _).cast rfl (map_arc F (leg_eq h h' F top c i))) = ε top i)
  (hm : ∀ top i, e * elem (Γ := ofRibbonGraph h) (g := ribbonMap h) (top := top)
      (a := ⟨c, i.cast (length_eq F c false)⟩) φ (σ c) ((τ _).trans (startClass h _)) =
    elem (Γ := ofRibbonGraph h') (g := ribbonMap h') (top := top) (a := ⟨coupon c, i⟩) φ
      (σ' (coupon c)) ((τ' _).trans (startClass h' _)) * ε top i)

/-- The isomorphism of the objects of a base of a coupon and of its image, for both upright graphs,
where the tracks of the arcs differ by the elements `ε`. -/
def uprightBaseIso (top : Bool) :
    base (Γ := ofRibbonGraph h') (g := ribbonMap h') (c := coupon c) φ S
        (fun r => (τ' r).trans (startClass h' r)) U' (σ' (coupon c)) top ≅
      (S.action.F e).obj (base (Γ := ofRibbonGraph h) (g := ribbonMap h) (c := c) φ S
        (fun r => (τ r).trans (startClass h r)) U (σ c) top) :=
  tensorIso (S.action.F e) (length_eq F c false) fun i => S.action.moveIso (hm top i)
    (arcIso E f.toFrame f'.toFrame (leg_eq h h' F top c i) (hε top i))

/-- The isomorphisms of the objects of a base in both languages. -/
theorem uprightBaseIso_trans (top : Bool) : uprightBaseIso h h' E f f' hε hm top ≪≫
      (S.action.F e).mapIso (systemBaseIso S φ h τ U (σ c) top) =
    systemBaseIso S φ h' τ' U' (σ' (coupon c)) top ≪≫ baseIso E f f' c he top := by
  obtain rfl : (fun top i => quot φ (τ' _)
    ((τ _).cast rfl (map_arc F (leg_eq h h' F top c i)))) = ε := funext₂ hε
  refine (tensorIso_map _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _) (funext fun i => ?_))
    (tensorIso_trans _ ((h' (coupon c)).length_eq top) (length_eq F c top) _ _).symm)
  exact moveIso_signedIso S.action (UprightGraph.elem_startClass h' _ top i)
    (UprightGraph.elem_startClass h _ top _) _ _ _ _ (by
      rw [(h c).2.2 top]
      cases top <;> rfl) _ _

include he in
/-- **The morphisms of a coupon and of its image** correspond to each other for the colourings of
both upright graphs. -/
theorem hom_comp_upright
    (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))
    (hU' : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ' r)) (U' r)) :
    (UprightGraph.Colouring.ofSystem h' hU' m').hom (coupon c) ≫
        (uprightBaseIso h h' E f f' hε hm true).hom =
      (uprightBaseIso h h' E f f' hε hm false).hom ≫
        (S.action.F e).map ((UprightGraph.Colouring.ofSystem h hU m).hom c) :=
  conj_comp_hom (S.action.F e) (uprightBaseIso_trans h h' E f f' he hε hm false)
    (uprightBaseIso_trans h h' E f f' he hε hm true) (hom_comp_baseIso E f f' he)

end FurtherTheorems.GraphHQFT.GraphPart

end
