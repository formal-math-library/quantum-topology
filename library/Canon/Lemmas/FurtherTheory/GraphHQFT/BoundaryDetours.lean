/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Conjugation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ImageTrack
import Canon.Lemmas.FurtherTheory.GraphHQFT.PushOff
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation

/-!
# The elements of the detours between two points

Isomorphisms and stabilisations of `G`-graphs keep the set of elements of `G` of the detours between
two points of the manifold.  Conjugation by `κ` conjugates it, if the points lie in the part of the
manifold that is conjugated.

## Main definitions

* `FurtherTheory.GraphHQFT.GGraph.elems`: the set of these elements.
-/

open Set CategoryTheory TensorCat TopologicalSpace HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P Q : GGraph X x}

namespace GGraph

/-- A map of the points off the graphs that is compatible with the maps to `X` keeps the elements of
detours. -/
theorem elem_map {j : C(↥P.graph.supportᶜ, ↥Q.graph.supportᶜ)} {g : P.mapClass.Rep}
    {h : Q.mapClass.Rep} (hj : ∀ w, h.1.1 (j w) = g.1.1 w) {p p' : P.Point} (hp hp')
    (β : P.Detour p p') :
    elem φ (P := Q) (p := ⟨j p.1, hp⟩) (q := ⟨j p'.1, hp'⟩) (β.map j) = elem φ β := by
  rw [elem_eq g.2, elem_eq h.2]
  obtain ⟨b, rfl⟩ := Path.Homotopic.Quotient.mk_surjective β
  exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath (.mk γ))))
    (Path.ext (funext fun t => hj (b t)))

variable (φ P) in
/-- The elements of `G` of the detours between the points `w` and `w'` of the manifold. -/
def elems (w w' : P.space.W) : Set G :=
  {a | ∃ (p p' : P.Point) (β : P.Detour p p'), (p.1 : P.space.W) = w ∧ (p'.1 : P.space.W) = w' ∧
    elem φ β = a}

theorem Iso.elems_eq (f : P.Iso Q) (w w' : P.space.W) :
    elems φ Q (f.toDiffeomorph w) (f.toDiffeomorph w') = elems φ P w w' := by
  obtain ⟨g, h, hf⟩ := f.mapClass_eq
  have hi : Function.Injective f.toDiffeomorph := f.toDiffeomorph.injective
  have hb : ∀ v, f.toDiffeomorph v ∈ boundaryPoints Q.space ∪ Q.points ↔
      v ∈ boundaryPoints P.space ∪ P.points := fun v => by
    rw [← f.image_boundaryPoints, ← f.image_points, ← image_union, hi.mem_set_image]
  have hs := f.toDiffeomorph.apply_symm_apply
  let j : C(↥Q.graph.supportᶜ, ↥P.graph.supportᶜ) :=
    ⟨fun v => ⟨f.toDiffeomorph.symm v, fun hv => v.2 (hs (v : Q.space.W) ▸ f.mem_support_iff.2 hv)⟩,
      (f.toDiffeomorph.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hj : ∀ q : Q.Point, (j q.1 : P.space.W) ∈ boundaryPoints P.space ∪ P.points := fun q =>
    (hb _).1 ((hs (q.1 : Q.space.W)).symm ▸ q.2)
  ext a
  constructor
  · rintro ⟨q, q', β, hq, hq', rfl⟩
    exact ⟨⟨j q.1, hj q⟩, ⟨j q'.1, hj q'⟩, β.map j,
      (congrArg f.toDiffeomorph.symm hq).trans (f.toDiffeomorph.symm_apply_apply w),
      (congrArg f.toDiffeomorph.symm hq').trans (f.toDiffeomorph.symm_apply_apply w'),
      elem_map (g := h) (h := g) (fun v => (hf (j v) v (hs (v : Q.space.W)).symm).symm) _ _ β⟩
  · rintro ⟨p, p', β, rfl, rfl, rfl⟩
    exact ⟨⟨f.mapCompl p.1, (hb _).2 p.2⟩, ⟨f.mapCompl p'.1, (hb _).2 p'.2⟩, β.map f.mapCompl,
      rfl, rfl, elem_map (fun v => hf v (f.mapCompl v) rfl) _ _ β⟩

theorem elems_stabilise {Γ : RibbonGraph P.space} (J : P.graph.Insertion Γ)
    (h : Disjoint P.points Γ.support) (w w' : P.space.W) :
    elems φ (P.stabilise J h) w w' = elems φ P w w' := by
  have hb : ∀ p : P.Point, (p.1 : P.space.W) ∉ Γ.support := fun p =>
    p.2.elim Γ.boundaryPoint_notMem fun hp => h.notMem_of_mem_left hp
  ext a
  constructor
  · rintro ⟨q, q', β, rfl, rfl, rfl⟩
    exact ⟨oldPoint J h q, oldPoint J h q', β.map J.incl, rfl, rfl, elem_stabilise φ J h β⟩
  · rintro ⟨p, p', β, rfl, rfl, rfl⟩
    let q : (P.stabilise J h).Point := ⟨⟨p.1.1, hb p⟩, p.2⟩
    let q' : (P.stabilise J h).Point := ⟨⟨p'.1.1, hb p'⟩, p'.2⟩
    obtain ⟨β', rfl⟩ := (J.bijective_map q.1 q'.1).2 β
    exact ⟨q, q', β', rfl, rfl, (elem_stabilise φ J h (p := q) (q := q') β').symm⟩

theorem elems_piecewise (D : Clopens P.space.W) {m : Bool → BasedMap.HomotopyClass X x
    ↥P.graph.supportᶜ (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points))} {w w' : P.space.W}
    {b : Bool} (hb : b = true ↔ w ∈ D) :
    elems φ (P.piecewise D m) w w' = elems φ { P with mapClass := m b } w w' := by
  classical
  ext a
  refine exists_congr fun p => exists_congr fun p' => exists_congr fun β =>
    and_congr_right fun hp => and_congr_right fun _ => ?_
  obtain rfl : side D p = b :=
    Bool.eq_iff_iff.2 (decide_eq_true_iff.trans ((iff_of_eq (congrArg (· ∈ D) hp)).trans hb.symm))
  rw [elem_piecewise D β]

theorem elems_conjugate {c : G} (h : InnerMap φ c) (w w' : P.space.W) :
    elems φ (P.conjugate h) w w' = (fun a => c * a * c⁻¹) '' elems φ P w w' := by
  ext a
  constructor
  · rintro ⟨p, p', β, hp, hp', rfl⟩
    exact ⟨elem φ (P := P) β, ⟨p, p', β, hp, hp', rfl⟩, (elem_conjugate (P := P) h β).symm⟩
  · rintro ⟨_, ⟨p, p', β, hp, hp', rfl⟩, rfl⟩
    exact ⟨p, p', β, hp, hp', elem_conjugate (P := P) h β⟩

end GGraph

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

open Classical in
/-- Conjugation of a part `D` of a coloured graph conjugates the elements of the detours in `D`. -/
theorem ColouredXGraph.elems_conjugateOn (P : ColouredXGraph S φ) (κ : G) (D : Clopens P.space.W)
    (w w' : P.space.W) : (P.conjugateOn κ D).elems φ w w' = if w ∈ D then
      (fun a => (conjugationMap φ κ).1 * a * (conjugationMap φ κ).1⁻¹) '' P.elems φ w w'
        else P.elems φ w w' := by
  refine (GGraph.elems_piecewise D (m := fun b => bif b then (P.conjugate κ).mapClass
    else P.mapClass) (b := decide (w ∈ D)) decide_eq_true_iff).trans ?_
  by_cases hw : w ∈ D
  · rw [decide_eq_true hw, if_pos hw]
    exact GGraph.elems_conjugate _ w w'
  · rw [decide_eq_false hw, if_neg hw]
    rfl

end FurtherTheory.GraphHQFT
