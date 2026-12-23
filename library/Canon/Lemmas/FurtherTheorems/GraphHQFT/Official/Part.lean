/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PartColours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Official.Coupon

/-!
# The colours of a part of a `G`-graph along systems of tracks

A coloured `G`-graph is carried into a larger one, and both have the colours of systems of tracks.
Then the isomorphisms between the colours along all tracks are given by one isomorphism for every
arc, and these carry the morphism of a coupon to that of its image.

The tracks end at the middles of the arcs and coupons, which are kept.  So the tracks of an arc and
of its image differ by an element of the group.  It is a variable here, as it has several names.

## Main definitions

* `FurtherTheorems.GraphHQFT.GraphPart.arcIso`: the isomorphism for an arc.
* `FurtherTheorems.GraphHQFT.GraphPart.baseIso`: the isomorphism of the objects of a base of a coupon.

## Main results

* `FurtherTheorems.GraphHQFT.GraphPart.compIso_arcIso`: comparison with the colours along all tracks.
* `FurtherTheorems.GraphHQFT.GraphPart.hom_comp_baseIso`: the morphisms of the coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.GraphPart

variable {X : Type v'} [TopologicalSpace X] {x : X} {P Q : MappedGraph X x}
  {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}

section Elements

variable (F : GGraph.IsPart P.rep Q.rep j arc coupon)

include F

/-- The middles of an arc and of its image have the same image in the target. -/
theorem map_arc {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = arc r) :
    Q.map (Q.graph.copy (.inl r')) = P.map (P.graph.copy (.inl r)) := by
  subst hr
  exact F.2.2.2 _ _ (F.arc_eq_mid r (by norm_num))

/-- The middles of a coupon and of its image have the same image in the target. -/
theorem map_coupon (c : Fin P.graph.coupons) :
    Q.map (Q.graph.copy (.inr (coupon c))) = P.map (P.graph.copy (.inr c)) :=
  F.2.2.2 _ _ (F.2.1 c GGraph.centre_mem_box)

/-- The image of a coupon has as many arcs on a base. -/
theorem length_eq (c : Fin P.graph.coupons) (top : Bool) :
    (Q.graph.legs (coupon c) top).length = (P.graph.legs c top).length :=
  RibbonGraph.length_of_eq_map (F.legs_eq c top)

/-- The arc at a place of the image of a coupon. -/
theorem get_fst (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (coupon c) top).length) : ((Q.graph.legs (coupon c) top).get i).1 =
      arc ((P.graph.legs c top).get (i.cast (length_eq F c top))).1 :=
  congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top) i)

/-- The sign of the arc at a place of the image of a coupon. -/
theorem bne_get (c : Fin P.graph.coupons) (top : Bool)
    (i : Fin (Q.graph.legs (coupon c) top).length) :
    (((Q.graph.legs (coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast (length_eq F c top))).2 != top) := by
  rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]
  rfl

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Tracks of an arc and of its image differ by an element. -/
theorem exists_differsBy_arc {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r'))
    {p : P.Point} {r : Fin P.graph.arcs} (hr : r' = arc r) (γ : P.Track p (.inl r)) :
    ∃ g : G, MappedGraph.DiffersBy φ γ' γ g :=
  ⟨_, (map_arc F hr).symm, rfl⟩

/-- Tracks of a coupon and of its image differ by an element. -/
theorem exists_differsBy_coupon {q : Q.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (coupon c))) {p : P.Point} (γ : P.Track p (.inr c)) :
    ∃ g : G, MappedGraph.DiffersBy φ γ' γ g :=
  ⟨_, (map_coupon F c).symm, rfl⟩

/-- The elements at an arc, for tracks from base points. -/
theorem quot_mul_arc {q : Q.Point} {r' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl r')}
    {p : P.Point} {r : Fin P.graph.arcs} (hr : r' = arc r) {γ : P.Track p (.inl r)} {g e : G}
    (hg : MappedGraph.DiffersBy φ γ' γ g)
    {τ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r')))}
    {τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
    (he : quot φ τ' (τ.cast rfl (map_arc F hr)) = e) :
    quot φ (MappedGraph.image γ') τ' * e = g * quot φ (MappedGraph.image γ) τ := by
  rw [← he, quot_mul, hg.mul_quot]

/-- The elements at a coupon, for tracks from base points. -/
theorem quot_mul_coupon {q : Q.Point} {c : Fin P.graph.coupons} {γ' : Q.Track q (.inr (coupon c))}
    {p : P.Point} {γ : P.Track p (.inr c)} {g e : G} (hg : MappedGraph.DiffersBy φ γ' γ g)
    {s' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (coupon c))))}
    {s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
    (he : quot φ s' (s.cast rfl (map_coupon F c)) = e) :
    quot φ (MappedGraph.image γ') s' * e = g * quot φ (MappedGraph.image γ) s := by
  rw [← he, quot_mul, hg.mul_quot]

/-- The elements at a place of a coupon. -/
theorem mul_quot_imageLeg (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))
    (τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))) {c : Fin P.graph.coupons}
    {s' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (coupon c))))}
    {s : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))} {e : G}
    (he : quot φ s' (s.cast rfl (map_coupon F c)) = e) (top : Bool)
    (i : Fin (Q.graph.legs (coupon c) top).length) :
    e * quot φ (MappedGraph.imageLeg s top (i.cast (length_eq F c top))) (τ _) =
      quot φ (MappedGraph.imageLeg s' top i) (τ' _) *
        quot φ (τ' _) ((τ _).cast rfl (map_arc F (get_fst F c top i))) := by
  obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (coupon c))
  obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
  obtain ⟨g, hg⟩ := exists_differsBy_coupon F φ γ' γ
  refine mul_left_cancel (a := quot φ (MappedGraph.image γ') s') ?_
  rw [← mul_assoc, quot_mul_coupon F φ hg he, mul_assoc, MappedGraph.quot_leg, ← mul_assoc,
    MappedGraph.quot_leg, quot_mul_arc F φ (get_fst F c top i) (F.differsBy_leg hg top i) rfl]

end Elements

variable {F : GGraph.IsPart P.rep Q.rep j arc coupon} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {a : Colouring S φ P.toGGraph}
  {b : Colouring S φ Q.toGGraph} (E : F.ColouringIso a b)

section Arc

variable {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U : Fin P.graph.arcs → C} (f : a.toPrecolouring.Frame τ U)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  (f' : b.toPrecolouring.Frame τ' U')

/-- The colours of an arc and of its image along their tracks. -/
theorem exists_arcIso (r : Fin P.graph.arcs) :
    ∃ κ : U' (arc r) ≅
        (S.action.F (quot φ (τ' (arc r)) ((τ r).cast rfl (map_arc F rfl)))).obj (U r),
      ∀ {q : Q.Point} (γ' : Q.Track q (.inl (arc r))) {p : P.Point} (γ : P.Track p (.inl r))
        (g : G) (hg : MappedGraph.DiffersBy φ γ' γ g),
        S.action.compIso (quot_mul_arc F φ rfl hg rfl) (f'.iso γ' _ rfl) κ =
          S.action.compIso rfl (E.iso γ' γ rfl g hg) (f.iso γ _ rfl) := by
  obtain ⟨q₀, ⟨γ₀'⟩⟩ := Q.exists_track (.inl (arc r))
  obtain ⟨p₀, ⟨γ₀⟩⟩ := P.exists_track (.inl r)
  obtain ⟨g₀, hg₀⟩ := exists_differsBy_arc F φ γ₀' rfl γ₀
  refine ⟨S.action.leftDivIso (quot_mul_arc F φ rfl hg₀ rfl)
    (f'.iso γ₀' _ rfl) (S.action.compIso rfl (E.iso γ₀' γ₀ rfl g₀ hg₀) (f.iso γ₀ _ rfl)), ?_⟩
  intro q γ' p γ g hg
  let β : Q.Detour q q₀ := γ'.trans γ₀'.symm
  let δ : P.Detour p₀ p := γ₀.trans γ.symm
  have hβ : β.trans γ₀' = γ' := MappedGraph.trans_symm_trans _ _
  have hδ : δ.trans γ = γ₀ := MappedGraph.trans_symm_trans _ _
  have e₁ := quot_mul_arc F φ rfl hg₀ (τ' := τ' (arc r)) (τ := τ r) rfl
  have e₂ := MappedGraph.elem_mul_quot φ β γ₀' (τ' (arc r))
  have e₃ := MappedGraph.elem_mul_quot φ δ γ (τ r)
  rw [hβ] at e₂
  rw [hδ] at e₃
  have e₄ : quot φ (MappedGraph.image γ') (τ' (arc r)) *
      quot φ (τ' (arc r)) ((τ r).cast rfl (map_arc F rfl)) =
      GGraph.elem φ β * g₀ * quot φ (MappedGraph.image γ₀) (τ r) :=
    (congrArg (· * _) e₂.symm).trans ((mul_assoc _ _ _).trans
      ((congrArg (GGraph.elem φ β * ·) e₁).trans (mul_assoc _ _ _).symm))
  have h₁ : MappedGraph.DiffersBy φ γ' γ₀ (GGraph.elem φ β * g₀) := by
    obtain ⟨g₁, hg₁⟩ := exists_differsBy_arc F φ γ' rfl γ₀
    rwa [mul_right_cancel (e₄.symm.trans (quot_mul_arc F φ rfl hg₁ rfl))]
  obtain rfl : g = GGraph.elem φ β * g₀ * GGraph.elem φ δ := by
    refine mul_right_cancel (b := quot φ (MappedGraph.image γ) (τ r)) ?_
    refine (quot_mul_arc F φ rfl hg rfl).symm.trans (e₄.trans ?_)
    rw [mul_assoc _ (GGraph.elem φ δ), e₃]
  have h₂ := E.iso_detour β γ₀' γ' hβ γ₀ rfl g₀ _ rfl hg₀ h₁
  have h₃ := E.iso_detour' γ' δ γ γ₀ hδ rfl _ _ rfl h₁ hg
  rw [← S.action.compIso_rfl] at h₂ h₃
  rw [h₃, h₂, ← f'.compIso_iso β γ₀' γ' hβ _ _ _ rfl rfl rfl e₂]
  exact S.action.compIso_square e₁ e₂ _ e₃ (S.action.compIso_leftDivIso _ _ _)
    (f.compIso_iso δ γ γ₀ hδ _ _ _ rfl rfl rfl e₃).symm _

/-- The isomorphism of the colours of an arc and of its image, whose tracks differ by `e`. -/
def arcIso {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = arc r) {e : G}
    (he : quot φ (τ' r') ((τ r).cast rfl (map_arc F hr)) = e) :
    U' r' ≅ (S.action.F e).obj (U r) := by
  subst hr he
  exact (exists_arcIso E f f' r).choose

/-- The isomorphism for an arc gives those of the colours along all tracks. -/
theorem compIso_arcIso {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r'))
    {p : P.Point} {r : Fin P.graph.arcs} (hr : r' = arc r) (γ : P.Track p (.inl r)) (g : G)
    (hg : MappedGraph.DiffersBy φ γ' γ g) {d' d e : G}
    (hd' : quot φ (MappedGraph.image γ') (τ' r') = d') (hd : quot φ (MappedGraph.image γ) (τ r) = d)
    (he : quot φ (τ' r') ((τ r).cast rfl (map_arc F hr)) = e) (h : d' * e = g * d) :
    S.action.compIso h (f'.iso γ' d' hd') (arcIso E f f' hr he) =
      S.action.compIso rfl (E.iso γ' γ hr g hg) (f.iso γ d hd) := by
  subst hr hd' hd he
  exact (exists_arcIso E f f' r).choose_spec γ' γ g hg

end Arc

section Coupon

variable {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
  {U : Fin P.graph.arcs → C} {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true} (f : a.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : b.Frame τ' U' σ' m') {c : Fin P.graph.coupons} {e : G}
  (he : quot φ (σ' (coupon c)) ((σ c).cast rfl (map_coupon F c)) = e) (top : Bool)

/-- The isomorphism of the colours at a place of a coupon. -/
def slotIso (i : Fin (Q.graph.legs (coupon c) top).length) :
    (S.action.F (quot φ (MappedGraph.imageLeg (σ' (coupon c)) top i) (τ' _))).obj
        (U' ((Q.graph.legs (coupon c) top).get i).1) ≅
      (S.action.F e).obj ((S.action.F (quot φ (MappedGraph.imageLeg (σ c) top
        (i.cast (length_eq F c top))) (τ _))).obj
          (U ((P.graph.legs c top).get (i.cast (length_eq F c top))).1)) :=
  S.action.moveIso (mul_quot_imageLeg F φ τ τ' he top i)
    (arcIso E f.toFrame f'.toFrame (get_fst F c top i) rfl)

/-- It gives the isomorphisms of the colours along all tracks of the coupon. -/
theorem compIso_slotIso {q : Q.Point} (γ' : Q.Track q (.inr (coupon c)))
    {p : P.Point} (γ : P.Track p (.inr c)) {g : G} (hg : MappedGraph.DiffersBy φ γ' γ g)
    (i : Fin (Q.graph.legs (coupon c) top).length) :
    S.action.compIso (quot_mul_coupon F φ hg he) (f'.leg (σ' (coupon c)) γ' _ rfl top i)
        (slotIso E f f' he top i) =
      S.action.compIso rfl (E.iso _ _ (get_fst F c top i) g (F.differsBy_leg hg top i))
        (f.leg (σ c) γ _ rfl top (i.cast (length_eq F c top))) :=
  S.action.compIso_moveIso_eq _
    (f.compIso_leg_refl (σ c) γ _ rfl top _ (MappedGraph.quot_leg _ _ _ _ _ _)) _
    (f'.compIso_leg_refl (σ' (coupon c)) γ' _ rfl top i (MappedGraph.quot_leg _ _ _ _ _ _)) _
    (compIso_arcIso E f.toFrame f'.toFrame _ (get_fst F c top i) _ g
      (F.differsBy_leg hg top i) rfl rfl rfl
        (quot_mul_arc F φ (get_fst F c top i) (F.differsBy_leg hg top i) rfl)) _ _ _

variable (c) in
/-- The isomorphism of the objects of a base of a coupon and of its image, whose tracks differ by
`e`. -/
def baseIso : systemObj φ S τ' U' (σ' (coupon c)) top ≅
    (S.action.F e).obj (systemObj φ S τ U (σ c) top) :=
  tensorIso _ (length_eq F c top) fun i =>
    signedIso _ (slotIso E f f' he top i) (bne_get F c top i)

/-- It gives the isomorphisms of the objects along all tracks of the coupon. -/
theorem compIso_baseIso {q : Q.Point} (γ' : Q.Track q (.inr (coupon c)))
    {p : P.Point} (γ : P.Track p (.inr c)) {g : G} (hg : MappedGraph.DiffersBy φ γ' γ g) :
    S.action.compIso (quot_mul_coupon F φ hg he) (f'.baseIso (σ' (coupon c)) γ' _ rfl top)
        (baseIso E f f' c he top) =
      S.action.compIso rfl (tensorIso _ (length_eq F c top) fun i => signedIso _
          (E.iso _ _ (get_fst F c top i) g (F.differsBy_leg hg top i)) (bne_get F c top i))
        (f.baseIso (σ c) γ _ rfl top) := by
  have hn := length_eq F c top
  refine (tensorIso_transIso _ rfl hn hn _ _).symm.trans
    (Eq.trans (congrArg (tensorIso _ hn) (funext fun i => ?_))
      (tensorIso_transIso _ hn rfl hn _ _))
  have hs := bne_get F c top i
  exact (signedIso_transIso _ _ _ rfl hs hs).symm.trans
    ((congrArg (signedIso _ · hs) (compIso_slotIso E f f' he top γ' γ hg i)).trans
      (signedIso_transIso _ _ _ hs rfl hs))

/-- **The morphisms of a coupon and of its image** correspond to each other. -/
theorem hom_comp_baseIso : m' (coupon c) ≫ (baseIso E f f' c he true).hom =
    (baseIso E f f' c he false).hom ≫ (S.action.F e).map (m c) := by
  obtain ⟨q, ⟨γ'⟩⟩ := Q.exists_track (.inr (coupon c))
  obtain ⟨p, ⟨γ⟩⟩ := P.exists_track (.inr c)
  obtain ⟨g, hg⟩ := exists_differsBy_coupon F φ γ' γ
  refine S.action.hom_comp_eq (quot_mul_coupon F φ hg he) (f'.hom_eq γ' _ rfl) ?_
  rw [compIso_baseIso E f f' he true γ' γ hg, compIso_baseIso E f f' he false γ' γ hg]
  exact comp_transIso_hom _ (E.hom_comp γ' γ g hg) (f.hom_eq γ _ rfl)

end Coupon

end FurtherTheorems.GraphHQFT.GraphPart

end
