/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.MapHomotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Bordism

/-!
# Upright graphs with a moved map

The map off an upright graph is moved along a homotopy.  The tracks of the arcs and coupons are
followed by the paths of their points, and then all elements by which tracks differ stay the same.
So colourings, and the isomorphisms between colourings of a graph and of a refinement, go along with
the homotopy.

## Main definitions

* `FurtherTheorems.GraphHQFT.follow`: a track followed by the path of its end.
* `FurtherTheorems.GraphHQFT.UprightGraph.Colouring.moved`: the moved colouring.
* `FurtherTheorems.GraphHQFT.UprightGraph.Refinement.ColouringIso.moved`: refinements.
* `FurtherTheorems.GraphHQFT.UprightBordism.moved`, `UprightBordism.Refinement.moved`: coloured graphs
  between coloured surfaces.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

section Tracks

variable {X : Type v'} [TopologicalSpace X] {x : X} {Z K : Type*} [TopologicalSpace Z]
  [TopologicalSpace K] [SimplyConnectedSpace K] {g g₁ : C(Z, X)}

/-- Paths in the image of a simply connected space are moved by a homotopy. -/
theorem along_trans_mk (H : g.Homotopy g₁) {θ : C(K, Z)} {s t : K} {y z y₁ z₁ : X}
    (hy : g (θ s) = y) (hz : g (θ t) = z) (hy₁ : g₁ (θ s) = y₁) (hz₁ : g₁ (θ t) = z₁)
    {p : Path y y₁} {q : Path z z₁} (hp : ∀ u, p u = H (u, θ s)) (hq : ∀ u, q u = H (u, θ t)) :
    (along (g.comp θ) hy hz).trans (.mk q) =
      (Path.Homotopic.Quotient.mk p).trans (along (g₁.comp θ) hy₁ hz₁) := by
  subst hy hz hy₁ hz₁
  obtain ⟨c⟩ := (inferInstance : PathConnectedSpace K).joined s t
  rw [← mk_eq_along rfl rfl (c.map (g.comp θ).continuous) c fun _ => rfl,
    ← mk_eq_along rfl rfl (c.map (g₁.comp θ).continuous) c fun _ => rfl]
  exact Path.Homotopic.Quotient.eq.2 (homotopic_trans_of_square
    ⟨fun a => H (a.1, θ (c a.2)), by fun_prop⟩ (fun _ => H.apply_zero _) (fun _ => H.apply_one _)
    (fun u => by simp [hp]) fun u => by simp [hq])

/-- The track `τ` of the point `w`, followed by the path of this point in a homotopy. -/
def follow (H : g.Homotopy g₁) {w : Z} (τ : Path.Homotopic.Quotient x (g w)) :
    Path.Homotopic.Quotient x (g₁ w) :=
  τ.trans (.mk (H.evalAt w))

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- Tracks that are both moved differ by the same element. -/
theorem between_trans {y z y₁ z₁ : X} (α : Path.Homotopic.Quotient x y)
    {δ : Path.Homotopic.Quotient y z} (β : Path.Homotopic.Quotient x z)
    {η : Path.Homotopic.Quotient y y₁} {θ : Path.Homotopic.Quotient z z₁}
    {δ₁ : Path.Homotopic.Quotient y₁ z₁} (h : δ.trans θ = η.trans δ₁) :
    between φ (α.trans η) δ₁ (β.trans θ) = between φ α δ β := by
  rw [between, Path.Homotopic.Quotient.trans_assoc, ← h, ← Path.Homotopic.Quotient.trans_assoc,
    quot_trans, between]

end Tracks

section Rows

variable {G : Type w'} [Group G] {B : Type u} [Category.{v} B] [MonoidalCategory B]
  (T : GroupAction G B)

/-- Other names of the elements at a coupon of two graphs. -/
theorem hom_comp_congr {m n : ℕ} (h : m = n) {a' a₁' b b₁ : Bool → Fin m → G}
    {a a₁ : Bool → Fin n → G} {c c₁ : G} (ha' : a₁' = a') (hb : b₁ = b) (ha : a₁ = a) (hc : c₁ = c)
    {Y' : Bool → Fin m → B} {Y : Bool → Fin n → B}
    {κ : ∀ top i, Y' top i ≅ (T.F (b top i)).obj (Y top (i.cast h))}
    {κ₁ : ∀ top i, Y' top i ≅ (T.F (b₁ top i)).obj (Y top (i.cast h))}
    (hκ : ∀ top i, κ₁ top i = κ top i ≪≫ eqToIso (by rw [hb]))
    {e : ∀ top i, c * a top (i.cast h) = a' top i * b top i}
    {e₁ : ∀ top i, c₁ * a₁ top (i.cast h) = a₁' top i * b₁ top i}
    {f' : (tensorObj fun i => (T.F (a' false i)).obj (Y' false i)) ⟶
      tensorObj fun i => (T.F (a' true i)).obj (Y' true i)}
    {f : (tensorObj fun i => (T.F (a false i)).obj (Y false i)) ⟶
      tensorObj fun i => (T.F (a true i)).obj (Y true i)}
    (H : f' ≫ (tensorIso (T.F c) (Y := fun i => (T.F (a true i)).obj (Y true i)) h fun i =>
      T.compIso rfl (Iso.refl _) (κ true i) ≪≫ T.splitIso (e true i) _).hom =
        (tensorIso (T.F c) (Y := fun i => (T.F (a false i)).obj (Y false i)) h fun i =>
          T.compIso rfl (Iso.refl _) (κ false i) ≪≫ T.splitIso (e false i) _).hom ≫ (T.F c).map f) :
    (eqToHom (by rw [ha']) ≫ f' ≫ eqToHom (by rw [ha'])) ≫
      (tensorIso (T.F c₁) (Y := fun i => (T.F (a₁ true i)).obj (Y true i)) h fun i =>
        T.compIso (a := a₁' true i) rfl (Iso.refl _) (κ₁ true i) ≪≫ T.splitIso (e₁ true i) _).hom =
        (tensorIso (T.F c₁) (Y := fun i => (T.F (a₁ false i)).obj (Y false i)) h fun i =>
          T.compIso (a := a₁' false i) rfl (Iso.refl _) (κ₁ false i) ≪≫
            T.splitIso (e₁ false i) _).hom ≫
              (T.F c₁).map (eqToHom (by rw [ha]) ≫ f ≫ eqToHom (by rw [ha])) := by
  subst ha' hb ha hc
  obtain rfl : κ₁ = κ := by
    ext
    simp [hκ]
  simpa using H

/-- Other names of the elements at a new coupon. -/
theorem hom_inserted_congr {n : ℕ} {a a₁ b b₁ : Bool → Fin n → G} (ha : a₁ = a) (hb : b₁ = b)
    {Y' : Bool → Fin n → B} {Y : Fin n → B} {κ : ∀ top i, Y' top i ≅ (T.F (b top i)).obj (Y i)}
    {κ₁ : ∀ top i, Y' top i ≅ (T.F (b₁ top i)).obj (Y i)}
    (hκ : ∀ top i, κ₁ top i = κ top i ≪≫ eqToIso (by rw [hb]))
    {e : ∀ i, a true i * b true i = a false i * b false i}
    {e₁ : ∀ i, a₁ true i * b₁ true i = a₁ false i * b₁ false i}
    {f : (tensorObj fun i => (T.F (a false i)).obj (Y' false i)) ⟶
      tensorObj fun i => (T.F (a true i)).obj (Y' true i)}
    (H : f = (tensorIso (𝟭 B) (Y := fun i => (T.F (a true i)).obj (Y' true i)) rfl fun i =>
      T.compIso (a := a false i) rfl (Iso.refl _) (κ false i) ≪≫
        (T.compIso (e i) (Iso.refl _) (κ true i)).symm).hom) :
    eqToHom (by rw [ha]) ≫ f ≫
      eqToHom (Y := tensorObj fun i => (T.F (a₁ true i)).obj (Y' true i)) (by rw [ha]) =
      (tensorIso (𝟭 B) (Y := fun i => (T.F (a₁ true i)).obj (Y' true i)) rfl fun i =>
        T.compIso (a := a₁ false i) rfl (Iso.refl _) (κ₁ false i) ≪≫
          (T.compIso (e₁ i) (Iso.refl _) (κ₁ true i)).symm).hom := by
  subst ha hb
  obtain rfl : κ₁ = κ := by
    ext
    simp [hκ]
  simpa using H

/-- Other names of the elements in a composite. -/
theorem compIso_congr {a a₁ b b₁ c c₁ : G} (ha : a₁ = a) (hb : b₁ = b) (hc : c₁ = c) {Y Y' Y'' : B}
    {f : Y ≅ (T.F a).obj Y'} {f₁ : Y ≅ (T.F a₁).obj Y'} {g : Y' ≅ (T.F b).obj Y''}
    {g₁ : Y' ≅ (T.F b₁).obj Y''} (hf : f₁ = f ≪≫ eqToIso (by rw [ha]))
    (hg : g₁ = g ≪≫ eqToIso (by rw [hb])) {h : a * b = c} {h₁ : a₁ * b₁ = c₁}
    {f' : Y ≅ (T.F c).obj Y''} (H : T.compIso h f g = f') :
    T.compIso h₁ f₁ g₁ = f' ≪≫ eqToIso (by rw [hc]) := by
  subst ha hb hc hf hg H
  ext
  simp

end Rows

namespace UprightGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : UprightGraph W} {X : Type v'} [TopologicalSpace X] {x : X}
  {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) {g g₁ : C(↥Γ.supportᶜ, X)}
  (H : g.Homotopy g₁)

/-- The element at an arc of a coupon stays the same. -/
theorem elem_follow {top : Bool} {a : Γ.Slot}
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront a.1 (unitHalf, unitHalf))))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front (Γ.leg top a) 1))) :
    elem φ (follow H τ) (follow H ρ) = elem φ τ ρ := by
  refine between_trans φ τ ρ ?_
  have h₁ := along_trans_mk H (θ := Γ.couponFront a.1) (s := (unitHalf, unitHalf))
    (t := (Γ.port a, unitLevel top)) rfl (congrArg g (Γ.couponFront_port top a)) rfl
    (congrArg g₁ (Γ.couponFront_port top a)) (p := H.evalAt _)
    (q := H.evalAt (Γ.front (Γ.leg top a) (unitLevel !top))) (fun _ => rfl) fun u =>
      congrArg (fun w => H (u, w)) (Γ.couponFront_port top a).symm
  have h₂ := along_trans_mk H (θ := Γ.front (Γ.leg top a)) (s := unitLevel !top) (t := 1) rfl rfl
    rfl rfl (p := H.evalAt _) (q := H.evalAt _) (fun _ => rfl) fun _ => rfl
  rw [legClass, Path.Homotopic.Quotient.trans_assoc, h₂, ← Path.Homotopic.Quotient.trans_assoc, h₁,
    Path.Homotopic.Quotient.trans_assoc, legClass]

/-- The degree of an arc stays the same. -/
theorem degree_follow {r : Γ.Arc} (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    degree φ (follow H ρ) = degree φ ρ := by
  refine between_trans φ ρ ρ ?_
  have h (s t) := along_trans_mk H (θ := Γ.front r) (s := s) (t := t) rfl rfl
    rfl rfl (p := H.evalAt _) (q := H.evalAt _) (fun _ => rfl) fun _ => rfl
  have h' : ((Path.Homotopic.Quotient.mk (Γ.meridian r)).map g).trans (.mk (H.evalAt _)) =
      (Path.Homotopic.Quotient.mk (H.evalAt _)).trans
        ((Path.Homotopic.Quotient.mk (Γ.meridian r)).map g₁) :=
    Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt H (Γ.meridian r))
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [h, ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.map _ _), h',
    Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (along _ _ _), h,
    Path.Homotopic.Quotient.trans_assoc]

variable {k : Type w} [Field k] {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B]
  [MonoidalCategory B] {S : BraidedGCrossed k G B} {φ}

/-- The object of a base stays the same. -/
theorem base_follow (ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))) (U : Γ.Arc → B)
    {c : Γ.Coupon} (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf))))
    (top : Bool) : base φ S (fun r => follow H (ρ r)) U (follow H τ) top = base φ S ρ U τ top :=
  congrArg tensorObj (funext fun i => congrArg (fun a => (S.action.F a).obj _)
    (elem_follow φ H (a := ⟨c, i⟩) τ _))

/-- The colouring moved along a homotopy of the map off the graph: the tracks are followed by the
paths of the homotopy, the colours and morphisms are the same. -/
def Colouring.moved (u : Γ.Colouring φ g S) : Γ.Colouring φ g₁ S where
  track r := follow H (u.track r)
  couponTrack c := follow H (u.couponTrack c)
  colour := u.colour
  colour_mem r := (degree_follow φ H (u.track r)).symm ▸ u.colour_mem r
  hom c := eqToHom (base_follow H u.track _ _ false) ≫ u.hom c ≫
    eqToHom (base_follow H u.track _ _ true).symm

namespace Refinement

variable {V : HQFT.Cobordism.{0} 2} {Γ' : UprightGraph V} {j : W.W → V.W} (F : Γ'.Refinement Γ j)
  {g' g₁' : C(↥Γ'.supportᶜ, X)} (hg : Agree j g' g) (hg₁ : Agree j g₁' g₁)
  {H' : g'.Homotopy g₁'}
  (hH : ∀ t (w' : ↥Γ'.supportᶜ) (w : ↥Γ.supportᶜ), (w' : V.W) = j w → H' (t, w') = H (t, w))

include hH in
/-- The element at an arc of a refinement stays the same. -/
theorem arcElem_follow {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r)
    (ρ' : Path.Homotopic.Quotient x (g' (Γ'.front r' 1)))
    (ρ : Path.Homotopic.Quotient x (g (Γ.front r 1))) :
    F.arcElem hg₁ φ hr (follow H' ρ') (follow H ρ) = F.arcElem hg φ hr ρ' ρ := by
  subst hr
  exact between_trans φ ρ' ρ (along_trans_mk H (θ := Γ.front (F.arc r')) _ _ _ _
    (fun u => hH u _ _ (F.front_eq r' 1)) fun _ => rfl)

include hH in
/-- The element at a coupon of both graphs stays the same. -/
theorem couponElem_follow {c : Γ.Coupon}
    (τ' : Path.Homotopic.Quotient x (g' (Γ'.couponFront (F.coupon c) (unitHalf, unitHalf))))
    (τ : Path.Homotopic.Quotient x (g (Γ.couponFront c (unitHalf, unitHalf)))) :
    F.couponElem hg₁ φ (follow H' τ') (follow H τ) = F.couponElem hg φ τ' τ :=
  between_trans φ τ' τ (along_trans_mk H (θ := Γ.couponFront c) _ _ _ _
    (fun u => hH u _ _ (F.couponFront_eq c _)) fun _ => rfl)

section Iso

variable {ρ' : ∀ r, Path.Homotopic.Quotient x (g' (Γ'.front r 1))}
  {ρ : ∀ r, Path.Homotopic.Quotient x (g (Γ.front r 1))} {U' : Γ'.Arc → B} {U : Γ.Arc → B}
  (κ : ∀ r, U' r ≅ (S.action.F (F.arcElem hg φ rfl (ρ' r) (ρ (F.arc r)))).obj (U (F.arc r)))

/-- The isomorphisms of the colours along the moved tracks. -/
def followIso (r : Γ'.Arc) : U' r ≅ (S.action.F (F.arcElem hg₁ φ rfl (follow H' (ρ' r))
    (follow H (ρ (F.arc r))))).obj (U (F.arc r)) :=
  κ r ≪≫ eqToIso (congrArg (fun a => (S.action.F a).obj (U (F.arc r)))
    (F.arcElem_follow H hg hg₁ hH rfl _ _).symm)

/-- They do not depend on the name of the arc on which an arc runs. -/
theorem arcIso_followIso {r' : Γ'.Arc} {r : Γ.Arc} (hr : F.arc r' = r) :
    F.arcIso hg₁ (ρ' := fun r => follow H' (ρ' r)) (ρ := fun r => follow H (ρ r))
      (F.followIso H hg hg₁ hH κ) hr = F.arcIso hg κ hr ≪≫
      eqToIso (congrArg (fun a => (S.action.F a).obj (U r))
        (F.arcElem_follow H hg hg₁ hH hr _ _).symm) := by
  subst hr
  rfl

end Iso

variable {F}

/-- Refinements go along with homotopies of the maps. -/
def ColouringIso.moved {hg : Agree j g' g} {u' : Γ'.Colouring φ g' S} {u : Γ.Colouring φ g S}
    (κ : F.ColouringIso hg u' u) (H' : g'.Homotopy g₁') (H : g.Homotopy g₁)
    (hH : ∀ t (w' : ↥Γ'.supportᶜ) (w : ↥Γ.supportᶜ), (w' : V.W) = j w → H' (t, w') = H (t, w))
    (hg₁ : Agree j g₁' g₁) : F.ColouringIso hg₁ (u'.moved H') (u.moved H) where
  iso := F.followIso H hg hg₁ hH κ.iso
  hom_comp c := by
    have key := hom_comp_congr S.action (F.size_eq c)
      (a' := fun top i => elem φ (top := top) (a := ⟨F.coupon c, i⟩) (u'.couponTrack (F.coupon c))
        (u'.track _))
      (b := fun top i => F.arcElem hg φ (F.arc_leg top c i) (u'.track _) (u.track _))
      (a := fun top i => elem φ (top := top) (a := ⟨c, i⟩) (u.couponTrack c) (u.track _))
      (Y' := fun top i => u'.colour (Γ'.leg top ⟨F.coupon c, i⟩))
      (Y := fun top i => u.colour (Γ.leg top ⟨c, i⟩))
      (κ := fun top i => F.arcIso hg κ.iso (F.arc_leg top c i))
      (κ₁ := fun top i => F.arcIso hg₁ (ρ' := (u'.moved H').track) (ρ := (u.moved H).track)
        (F.followIso H hg hg₁ hH κ.iso) (F.arc_leg top c i))
      (funext fun top => funext fun i => elem_follow φ H' _ _)
      (funext fun top => funext fun i => F.arcElem_follow H hg hg₁ hH _ _ _)
      (funext fun top => funext fun i => elem_follow φ H _ _)
      (F.couponElem_follow H hg hg₁ hH (u'.couponTrack (F.coupon c)) (u.couponTrack c))
      (fun top i => F.arcIso_followIso H hg hg₁ hH κ.iso (F.arc_leg top c i))
      (e := fun top i => (F.elem_mul_arcElem hg φ top c i _ _ _ _).symm)
      (e₁ := fun top i => (F.elem_mul_arcElem hg₁ φ top c i _ _ _ _).symm)
        (κ.hom_comp c)
    exact key
  hom_inserted c hc := by
    have h (top i) : F.arc (Γ'.leg top ⟨c, i⟩) = F.arc (Γ'.leg false ⟨c, i⟩) := by
      cases top
      exacts [rfl, F.arc_inserted c hc i i]
    exact hom_inserted_congr S.action
      (a := fun top i => elem φ (top := top) (a := ⟨c, i⟩) (u'.couponTrack c) (u'.track _))
      (b := fun top i => F.arcElem hg φ (h top i) (u'.track _) (u.track _))
      (Y' := fun top i => u'.colour (Γ'.leg top ⟨c, i⟩))
      (Y := fun i => u.colour (F.arc (Γ'.leg false ⟨c, i⟩)))
      (κ := fun top i => F.arcIso hg κ.iso (h top i))
      (κ₁ := fun top i => F.arcIso hg₁ (ρ' := (u'.moved H').track) (ρ := (u.moved H).track)
        (F.followIso H hg hg₁ hH κ.iso) (h top i))
      (funext fun top => funext fun i => elem_follow φ H' _ _)
      (funext fun top => funext fun i => F.arcElem_follow H hg hg₁ hH _ _ _)
      (fun top i => F.arcIso_followIso H hg hg₁ hH κ.iso (h top i))
      (e := fun i => F.elem_mul_arcElem_inserted hg φ hc i i (h true i) (h false i) _ _ _ _)
      (e₁ := fun i => F.elem_mul_arcElem_inserted hg₁ φ hc i i (h true i) (h false i) _ _ _ _)
      (κ.hom_inserted c hc)

end Refinement

end UprightGraph

section Bordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}

namespace UprightCobordism

/-- The points of the surfaces off the marked points are off the graph. -/
theorem place_notMem (P : UprightCobordism M N) {m : M.M ⊕ N.M}
    (h : ∀ i : Marks M N, markTile i (1 / 2, 0) ≠ m) : P.place m ∈ P.graph.supportᶜ := by
  have hb : P.place m ∈ (𝓡∂ (2 + 1)).boundary P.space.W := P.range_place ▸ mem_range_self m
  rintro (h' | h') <;> simp only [mem_iUnion, mem_image] at h'
  · obtain ⟨c, ⟨s, t, z⟩, ⟨hs, ht, rfl : z = 0⟩, e⟩ := h'
    obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon c
    obtain ⟨_, h, -⟩ := (H (s, t, 0) ⟨hU ⟨hs, ht, by norm_num⟩, fun h => h.elim,
      fun h => h.elim⟩).2.1.1 (e ▸ hb)
    exact h
  · obtain ⟨r, ⟨s, t, z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, e⟩ := h'
    obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_arc r
    obtain ⟨b, hb', rfl⟩ := (H (1 / 2, t, 0) ⟨hU ⟨by norm_num, ht, by norm_num⟩, fun _ => ht.1,
      fun _ => ht.2⟩).2.1.1 (e ▸ hb)
    obtain ⟨i, rfl, rfl⟩ := P.exists_arcAt r b hb'
    exact h i (P.injective_place ((P.tile_eq i (1 / 2, 0) ⟨by norm_num, by norm_num⟩).trans e))

variable (P : UprightCobordism M N) {g : C(↥P.graph.supportᶜ, X)}

/-- The graph with another map that extends those of the surfaces. -/
def withMap (hM : ∀ (m : M.Off) h, g ⟨P.place (.inl m.1), h⟩ = M.charMap.1 m)
    (hN : ∀ (m : N.Off) h, g ⟨P.place (.inr m.1), h⟩ = N.charMap.1 m) : UprightCobordism M N :=
  { P with
    map := g
    map_inl := hM
    map_inr := hN }

variable {P} {H : P.map.Homotopy g} (hH : FixesPoints P.place H)
  (hM : ∀ (m : M.Off) h, g ⟨P.place (.inl m.1), h⟩ = M.charMap.1 m)
  (hN : ∀ (m : N.Off) h, g ⟨P.place (.inr m.1), h⟩ = N.charMap.1 m)

include hH hM hN in
/-- The pushed marked points run through null-homotopic loops. -/
theorem mk_eq_refl (i : Marks M N) {l : Path (markPoint i) (markPoint i)}
    (hl : ∀ t, l t = H (t, P.graph.front (P.arcAt i) (unitLevel (markEnd i)))) :
    Path.Homotopic.Quotient.mk l = .refl _ := by
  have h := P.tile_eq i (1 / 2, 1) ⟨by norm_num, by norm_num⟩
  rcases i with a | a
  · have hm (m : M.Off) : P.place (.inl m.1) ∈ P.graph.supportᶜ := P.place_notMem fun i => by
      rcases i with b | b
      exacts [fun e => m.2 b (Sum.inl_injective e), Sum.inr_ne_inl]
    obtain ⟨c, -⟩ := Path.Homotopic.Quotient.mk_surjective (M.track a).2
    exact TiledSurface.mk_eq_refl (f := ⟨fun m : M.Off => ⟨P.place (.inl m.1), hm m⟩,
      by fun_prop⟩) H (fun m => P.map_inl m _) (fun m => hM m _) (fun p t => hH.1 _ p.2 _ t) c
        fun t => (hl t).trans (congrArg (fun w => H (t, w)) (Subtype.ext h.symm))
  · have hm (m : N.Off) : P.place (.inr m.1) ∈ P.graph.supportᶜ := P.place_notMem fun i => by
      rcases i with b | b
      exacts [Sum.inl_ne_inr, fun e => m.2 b (Sum.inr_injective e)]
    obtain ⟨c, -⟩ := Path.Homotopic.Quotient.mk_surjective (N.track a).2
    exact TiledSurface.mk_eq_refl (f := ⟨fun m : N.Off => ⟨P.place (.inr m.1), hm m⟩,
      by fun_prop⟩) H (fun m => P.map_inr m _) (fun m => hN m _) (fun p t => hH.2 _ p.2 _ t) c
        fun t => (hl t).trans (congrArg (fun w => H (t, w)) (Subtype.ext h.symm))

include hH in
/-- The element at a marked point stays the same. -/
theorem between_follow (i : Marks M N)
    (ρ : Path.Homotopic.Quotient x (P.map (P.graph.front (P.arcAt i) 1))) :
    between φ (markTrack i) ((P.withMap hM hN).tileClass i) (follow H ρ) =
      between φ (markTrack i) (P.tileClass i) ρ := by
  have h := mk_eq_refl hH hM hN i (l := (H.evalAt _).cast (P.map_front i).symm
    ((P.withMap hM hN).map_front i).symm) fun _ => rfl
  have h' := (congrArg (markTrack i).trans h).trans (Path.Homotopic.Quotient.trans_refl _)
  refine (congrArg (fun τ => between φ τ _ _) h'.symm).trans ?_
  exact between_trans φ (markTrack i) ρ (along_trans_mk H (θ := P.graph.front (P.arcAt i)) _ _ _ _
    (fun _ => rfl) fun _ => rfl)

end UprightCobordism

namespace UprightBordism

/-- The graph with its map moved along a homotopy that fixes the base points of the surfaces. -/
def moved (P : UprightBordism M N) {g : C(↥P.graph.supportᶜ, X)} (H : P.map.Homotopy g)
    (hH : FixesPoints P.place H)
    (hM : ∀ (m : M.Off) h, g ⟨P.place (.inl m.1), h⟩ = M.charMap.1 m)
    (hN : ∀ (m : N.Off) h, g ⟨P.place (.inr m.1), h⟩ = N.charMap.1 m) : UprightBordism M N where
  toUprightCobordism := P.withMap hM hN
  colouring := P.colouring.moved H
  colourIso i := P.colourIso i ≪≫ eqToIso (congrArg
    (fun a => (S.action.F a).obj (P.colouring.colour (P.arcAt i)))
      (UprightCobordism.between_follow hH hM hN i (P.colouring.track (P.arcAt i))).symm)

/-- Refinements go along with homotopies of the maps. -/
def Refinement.moved {P' P : UprightBordism M N} (R : P'.Refinement P)
    {g' : C(↥P'.graph.supportᶜ, X)} {g : C(↥P.graph.supportᶜ, X)} (H' : P'.map.Homotopy g')
    (H : P.map.Homotopy g) (hH' hM' hN' hH hM hN)
    (h : ∀ t (w' : ↥P'.graph.supportᶜ) (w : ↥P.graph.supportᶜ), (w' : P'.space.W) =
      R.toDiffeomorph w → H' (t, w') = H (t, w)) :
    (P'.moved H' hH' hM' hN').Refinement (P.moved H hH hM hN) where
  toDiffeomorph := R.toDiffeomorph
  isPreserving := R.isPreserving
  place_eq := R.place_eq
  refines := R.refines
  agree w' w e := (H'.apply_one w').symm.trans ((h 1 w' w e).trans (H.apply_one w))
  colouringIso := R.colouringIso.moved H' H h _
  compIso_colourIso i :=
    compIso_congr S.action (UprightCobordism.between_follow hH' hM' hN' i _)
      (R.refines.arcElem_follow H R.agree _ h (UprightCobordism.arc_arcAt R.refines R.place_eq i)
        _ _) (UprightCobordism.between_follow hH hM hN i _) rfl
      (R.refines.arcIso_followIso H R.agree _ h R.colouringIso.iso
        (UprightCobordism.arc_arcAt R.refines R.place_eq i)) (R.compIso_colourIso i)

end UprightBordism

end Bordism

end FurtherTheorems.GraphHQFT

end
