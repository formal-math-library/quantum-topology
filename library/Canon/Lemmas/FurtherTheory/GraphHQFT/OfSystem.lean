/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Embedding
import Canon.Lemmas.FurtherTheory.GraphHQFT.ActionIso

/-!
# Colourings given by systems of tracks

A colouring of a `G`-graph gives colours and morphisms along all tracks of the strata.  It is
determined by those along one track of each stratum, and these can be given at will.  Only the
images of the tracks in the target matter, so a system of tracks consists here of homotopy classes
of paths in the target.

## Main definitions

* `FurtherTheory.GraphHQFT.quot`: the element by which two classes of paths differ.
* `FurtherTheory.GraphHQFT.Colouring.ofSystem`: the colouring with given colours and morphisms
  along a system of tracks.
* `FurtherTheory.GraphHQFT.Precolouring.Frame`: the colours of a precolouring are those of a
  system of tracks.

## Main results

* `FurtherTheory.GraphHQFT.Precolouring.Frame.compIso_baseIso`: then so are the objects of the
  bases of the coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

section Classes

variable {y z : X} (γ τ σ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)

/-- The element of the group by which the class `γ` differs from the class `τ`. -/
def quot : G :=
  φ (.op (FundamentalGroup.fromPath (γ.trans τ.symm)))

theorem quot_mul : quot φ γ τ * quot φ τ σ = quot φ γ σ := by
  rw [quot, quot, ← map_mul]
  refine congrArg φ (congrArg MulOpposite.op ?_)
  change (γ.trans τ.symm).trans (τ.trans σ.symm) = _
  rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc τ.symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem quot_self : quot φ γ γ = 1 := by
  simpa using quot_mul φ γ γ γ

theorem quot_inv : (quot φ γ τ)⁻¹ = quot φ τ γ := by
  rw [inv_eq_iff_mul_eq_one, quot_mul, quot_self]

theorem quot_trans : quot φ (γ.trans δ) (τ.trans δ) = quot φ γ τ := by
  have h : (τ.trans δ).symm = δ.symm.trans τ.symm := by
    obtain ⟨τ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective τ
    obtain ⟨δ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
    exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm τ δ)
  refine congrArg (fun p => φ (.op (FundamentalGroup.fromPath p))) ?_
  rw [h, Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc δ,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

end Classes

namespace MappedGraph

open GGraph (elem degree leg)

variable {P : MappedGraph X x}

section

variable {p q : P.Point} {w : ↥P.graph.supportᶜ}

theorem elem_mul_quot (β : P.Detour p q) (γ : Path.Homotopic.Quotient q.1 w)
    (τ : Path.Homotopic.Quotient x (P.map w)) :
    elem φ β * quot φ (image γ) τ = quot φ (image (p := p) (β.trans γ)) τ := by
  have aux : ∀ {y z : X} (h : y = x) (α : Path.Homotopic.Quotient x y)
      (δ : Path.Homotopic.Quotient y z),
      (α.cast rfl h.symm).trans (δ.cast h.symm rfl) = α.trans δ := by
    rintro _ _ rfl α δ
    simp
  rw [elem_eq, quot, quot, ← map_mul, image_trans]
  refine congrArg φ (congrArg MulOpposite.op ?_)
  change ((image β).cast _ _).trans ((image γ).trans τ.symm) = _
  rw [← Path.Homotopic.Quotient.trans_assoc]
  exact congrArg (fun p => Path.Homotopic.Quotient.trans p τ.symm)
    (aux (P.map_basepoint q.1 q.2) (image β) (γ.map P.map))

theorem trans_symm_trans (γ : Path.Homotopic.Quotient p.1 w) (δ : Path.Homotopic.Quotient q.1 w) :
    (γ.trans δ.symm).trans δ = γ := by
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

theorem elem_trans_symm (γ : Path.Homotopic.Quotient p.1 w) (δ : Path.Homotopic.Quotient q.1 w) :
    elem φ (p := p) (q := q) (γ.trans δ.symm) = quot φ (image γ) (image δ) := by
  have h := elem_mul_quot φ (p := p) (q := q) (γ.trans δ.symm) δ (image δ)
  rwa [quot_self, mul_one, trans_symm_trans] at h

end

/-- The degree of an arc along a track in the target. -/
def imageDegree {r : Fin P.graph.arcs}
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) : G :=
  quot φ (τ.trans ((Path.Homotopic.Quotient.mk (P.graph.meridian r)).map P.map)) τ

theorem degree_eq {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r))
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    degree φ γ = quot φ (image γ) τ * imageDegree φ τ * (quot φ (image γ) τ)⁻¹ := by
  have h := elem_mul_quot φ (p := p) (q := p)
    ((γ.trans (.mk (P.graph.meridian r))).trans γ.symm) γ (image γ)
  rw [quot_self, mul_one, trans_symm_trans (γ.trans _), image_trans] at h
  rw [degree, h, imageDegree, quot_inv,
    ← quot_trans φ (image γ) τ ((Path.Homotopic.Quotient.mk (P.graph.meridian r)).map P.map),
    quot_mul, quot_mul]

/-- The track in the target of the `i`-th arc on a base of a coupon given by one of the coupon. -/
def imageLeg {c : Fin P.graph.coupons}
    (σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl ((P.graph.legs c top).get i).1))) :=
  σ.trans ((Path.Homotopic.Quotient.mk (P.graph.legPath c top i)).map P.map)

variable (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))

theorem quot_leg {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c))
    (σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    quot φ (image γ) σ * quot φ (imageLeg σ top i) (τ _) = quot φ (image (leg γ top i)) (τ _) := by
  rw [leg, image_trans, ← quot_trans φ (image γ) σ
    ((Path.Homotopic.Quotient.mk (P.graph.legPath c top i)).map P.map)]
  exact quot_mul φ _ _ _

end MappedGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C) {P : MappedGraph X x}
  (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))
  (U : Fin P.graph.arcs → C)

variable {φ S} in
/-- The colours of the precolouring `u` are those of the system of tracks `τ` in the target with
the colours `U`: that along `γ` is the value of the action at the colour along `τ`, for the element
by which `γ` differs from `τ`. -/
structure Precolouring.Frame (u : Precolouring S φ P.toGGraph) where
  /-- The comparison of the colour along a track. -/
  iso {p : P.Point} {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (a : G)
    (ha : quot φ (MappedGraph.image γ) (τ r) = a) : u.colour γ ≅ (S.action.F a).obj (U r)
  compIso_iso {p q : P.Point} {r : Fin P.graph.arcs} (β : P.Detour p q) (γ : P.Track q (.inl r))
    (γ' : P.Track p (.inl r)) (hγ : β.trans γ = γ') (a b c : G) (ha : GGraph.elem φ β = a)
    (hb : quot φ (MappedGraph.image γ) (τ r) = b) (hc : quot φ (MappedGraph.image γ') (τ r) = c)
    (h : a * b = c) : S.action.compIso h (u.iso β γ γ' hγ a ha) (iso γ b hb) = iso γ' c hc

section

variable (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))

/-- The precolouring with given colours along a system of tracks. -/
def Precolouring.ofSystem : Precolouring S φ P.toGGraph where
  colour {_ r} γ := (S.action.F (quot φ (MappedGraph.image γ) (τ r))).obj (U r)
  colour_mem {_ r} γ := by
    rw [MappedGraph.degree_eq φ γ (τ r)]
    exact S.map_component _ _ _ (hU r)
  iso {_ _ r} β γ γ' hγ a ha :=
    S.action.splitIso (by rw [← ha, MappedGraph.elem_mul_quot, hγ]) (U r)
  iso_refl {p r} γ hγ ha := by
    refine S.action.compIso_left_inj (one_mul _)
      (Iso.refl ((S.action.F (quot φ (MappedGraph.image γ) (τ r))).obj (U r))) ?_
    rw [S.action.unitIso_compIso, S.action.compIso_splitIso]
  iso_trans {_ _ _ _} _ _ _ _ _ _ _ _ _ _ _ _ _ :=
    (S.action.splitIso_mul _ _ _ _).trans (S.action.compIso_rfl _ _)

/-- The precolouring given by a system of tracks has the colours of this system. -/
def Precolouring.frameOfSystem : (Precolouring.ofSystem φ S τ U hU).Frame τ U where
  iso {_ r} _ _ ha := (S.action.congrIso ha).app (U r)
  compIso_iso {_ _ r} _ _ _ _ _ _ _ _ hb hc h := by
    subst hb hc
    exact S.action.compIso_splitIso h (U r)

end

variable {φ S} in
/-- Every precolouring has the colours of the system of tracks given by a track of every arc. -/
def Precolouring.frameOfTracks (u : Precolouring S φ P.toGGraph) {p : Fin P.graph.arcs → P.Point}
    (t : ∀ r, P.Track (p r) (.inl r)) :
    u.Frame (fun r => MappedGraph.image (t r)) (fun r => u.colour (t r)) where
  iso {_ r} γ a ha := u.iso (γ.trans (t r).symm) (t r) γ (MappedGraph.trans_symm_trans _ _) a
    ((MappedGraph.elem_trans_symm φ _ _).trans ha)
  compIso_iso {_ q r} β γ γ' hγ a b c ha hb hc h := by
    subst h
    have hβ : β.trans (γ.trans (t r).symm) = γ'.trans (t r).symm := by
      rw [← Path.Homotopic.Quotient.trans_assoc, hγ]
    have key := u.iso_trans β (γ.trans (t r).symm) (t r) γ γ' a b hγ
      (MappedGraph.trans_symm_trans _ _)
      (by rw [hβ, MappedGraph.trans_symm_trans]) ha ((MappedGraph.elem_trans_symm φ _ _).trans hb)
      (by rw [hβ, MappedGraph.elem_trans_symm, hc])
    rw [S.action.compIso_rfl, ← key]
    congr 1

namespace Precolouring.Frame

variable {φ S τ U} {u : Precolouring S φ P.toGGraph} (f : u.Frame τ U) {c : Fin P.graph.coupons}
  (σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) {p q : P.Point}

/-- The comparison of the colour of an arc on a base of a coupon. -/
def leg (γ : P.Track p (.inr c)) (a : G) (ha : quot φ (MappedGraph.image γ) σ = a) (top : Bool)
    (i : Fin (P.graph.legs c top).length) :
    u.colour (GGraph.leg γ top i) ≅ (S.action.F a).obj
      ((S.action.F (quot φ (MappedGraph.imageLeg σ top i) (τ _))).obj
        (U ((P.graph.legs c top).get i).1)) :=
  f.iso (GGraph.leg γ top i) _ rfl ≪≫ S.action.splitIso (by rw [← ha, MappedGraph.quot_leg]) _

theorem compIso_leg_refl (γ : P.Track p (.inr c)) (a : G) (ha : quot φ (MappedGraph.image γ) σ = a)
    (top : Bool) (i : Fin (P.graph.legs c top).length) (h) :
    S.action.compIso h (f.leg σ γ a ha top i) (Iso.refl _) = f.iso (GGraph.leg γ top i) _ rfl := by
  ext
  simp [leg, GroupAction.compIso, transIso, GroupAction.splitIso]

variable (β : P.Detour p q) (γ : P.Track q (.inr c)) (γ' : P.Track p (.inr c))
  (hγ : β.trans γ = γ') {a b d : G} (ha : GGraph.elem φ β = a)
  (hb : quot φ (MappedGraph.image γ) σ = b) (hd : quot φ (MappedGraph.image γ') σ = d)
  (h : a * b = d)
  (top : Bool)

theorem compIso_leg (i : Fin (P.graph.legs c top).length) :
    S.action.compIso h (u.iso β (GGraph.leg γ top i) (GGraph.leg γ' top i)
      (by rw [← hγ, GGraph.trans_leg]) a ha) (f.leg σ γ b hb top i) = f.leg σ γ' d hd top i := by
  refine S.action.compIso_left_inj (b := quot φ (MappedGraph.imageLeg σ top i) (τ _))
    (c := quot φ (MappedGraph.image (GGraph.leg γ' top i)) (τ _))
    (by rw [← hd, MappedGraph.quot_leg]) (Iso.refl _) ?_
  rw [S.action.compIso_assoc _ _ _ h _ (by rw [← hb, MappedGraph.quot_leg])
      (by rw [← ha, MappedGraph.elem_mul_quot, GGraph.trans_leg, hγ]),
    f.compIso_leg_refl, f.compIso_leg_refl]
  exact f.compIso_iso _ _ _ _ _ _ _ _ _ _ _

end Precolouring.Frame

variable [RightRigidCategory C]

/-- The object of a base of a coupon along a track in the target. -/
def systemObj {c : Fin P.graph.coupons}
    (σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool) : C :=
  tensorObj fun i => signed (((P.graph.legs c top).get i).2 != top)
    ((S.action.F (quot φ (MappedGraph.imageLeg σ top i) (τ _))).obj
    (U ((P.graph.legs c top).get i).1))

namespace Precolouring.Frame

variable {φ S τ U} {u : Precolouring S φ P.toGGraph} (f : u.Frame τ U) {c : Fin P.graph.coupons}
  (σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) {p q : P.Point}

/-- The comparison of the object of a base of a coupon. -/
def baseIso (γ : P.Track p (.inr c)) (a : G) (ha : quot φ (MappedGraph.image γ) σ = a)
    (top : Bool) :
    u.base γ top ≅ (S.action.F a).obj (systemObj φ S τ U σ top) :=
  tensorIso _ rfl fun i => signedIso _ (f.leg σ γ a ha top i) rfl

theorem compIso_baseIso (β : P.Detour p q) (γ : P.Track q (.inr c)) (γ' : P.Track p (.inr c))
    (hγ : β.trans γ = γ') {a b d : G} (ha : GGraph.elem φ β = a)
    (hb : quot φ (MappedGraph.image γ) σ = b) (hd : quot φ (MappedGraph.image γ') σ = d)
    (h : a * b = d)
    (top : Bool) : S.action.compIso h (u.baseIso β γ γ' hγ a ha top) (f.baseIso σ γ b hb top) =
      f.baseIso σ γ' d hd top := by
  refine (tensorIso_transIso (S.action.mulIso h) rfl rfl rfl _ _).symm.trans ?_
  refine congrArg (tensorIso _ rfl) (funext fun i => ?_)
  rw [← f.compIso_leg σ β γ γ' hγ ha hb hd h top i]
  exact (signedIso_transIso (S.action.mulIso h) _ _ rfl rfl rfl).symm

end Precolouring.Frame

variable (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r))
  (σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c))))
  (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true)

/-- **The colouring with given colours and morphisms along a system of tracks.** -/
def Colouring.ofSystem : Colouring S φ P.toGGraph where
  toPrecolouring := Precolouring.ofSystem φ S τ U hU
  hom {_ c} γ := ((Precolouring.frameOfSystem φ S τ U hU).baseIso (σ c) γ _ rfl false).hom ≫
    (S.action.F _).map (m c) ≫
      ((Precolouring.frameOfSystem φ S τ U hU).baseIso (σ c) γ _ rfl true).inv
  hom_natural {_ _ c} β γ γ' hγ a ha := by
    have h : a * quot φ (MappedGraph.image γ) (σ c) = quot φ (MappedGraph.image γ') (σ c) := by
      rw [← ha, MappedGraph.elem_mul_quot, hγ]
    have hb := (Precolouring.frameOfSystem φ S τ U hU).compIso_baseIso (σ c) β γ γ' hγ ha rfl rfl h
    refine S.action.comp_hom_eq h
      (g := (Precolouring.frameOfSystem φ S τ U hU).baseIso (σ c) γ _ rfl false)
      (g' := (Precolouring.frameOfSystem φ S τ U hU).baseIso (σ c) γ _ rfl true) (m := m c)
      (by simp) ?_
    rw [hb, hb]
    simp

end FurtherTheory.GraphHQFT
