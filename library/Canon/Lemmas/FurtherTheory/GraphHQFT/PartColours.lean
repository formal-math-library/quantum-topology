/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon

/-!
# The elements and colours of a part

A coloured `G`-graph that is part of another one has the same elements and, up to isomorphism, the
same colours there, along all paths that are carried over.

## Main results

* `FurtherTheory.GraphHQFT.GGraph.IsPart.elem_eq`: the elements of detours.
* `FurtherTheory.GraphHQFT.GGraph.IsPart.nonempty_iso`: the colours of the arcs.
* `FurtherTheory.GraphHQFT.GGraph.IsPart.nonempty_arrow_iso`: those of the coupons.
-/

open Set Topology CategoryTheory TensorCat RibbonGraphB HQFT

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type*} [TopologicalSpace X] {x : X} {G : Type*} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type*} [Field k] {C : Type*} [Category C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep}

namespace GGraph

/-- Paths with the same image give tracks that differ by the unit. -/
theorem differsBy_one {q : Q.Point} {w' : ↥Q.graph.supportᶜ} {δ' : Path q.1 w'} {p : P.Point}
    {w : ↥P.graph.supportᶜ} {δ : Path p.1 w} (hδ : ∀ s, h.1.1 (δ' s) = g.1.1 (δ s)) :
    DiffersBy φ h g (.mk δ') (.mk δ) 1 := by
  have aux : ∀ {y y' : X} (e : y = y') (α' : Path x y') (α : Path x y) (_ : ∀ s, α' s = α s),
      (Path.Homotopic.Quotient.mk α').trans ((Path.Homotopic.Quotient.mk α).symm.cast e.symm rfl) =
        .refl x := by
    rintro y _ rfl α' α h
    obtain rfl : α' = α := Path.ext (funext h)
    exact Path.Homotopic.Quotient.trans_symm _
  have e : g.1.1 w = h.1.1 w' := by simpa using (hδ 1).symm
  exact ⟨e, (congrArg (fun t => φ (.op (FundamentalGroup.fromPath t)))
    (aux e _ _ fun s => hδ s)).trans (map_one φ)⟩

theorem centre_mem_box : ((1 / 2, 1 / 2, 1) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, by norm_num, by norm_num⟩

variable {j : P.space.W → Q.space.W} {arc : Fin P.graph.arcs → Fin Q.graph.arcs}
  {coupon : Fin P.graph.coupons → Fin Q.graph.coupons} (F : IsPart g h j arc coupon)

include F

namespace IsPart

/-- The arc through the image of the middle of an arc is its image. -/
theorem eq_arc {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs}
    (hr : (Q.graph.copy (.inl r') : Q.space.W) = j (P.graph.copy (.inl r))) : r' = arc r := by
  by_contra hn
  exact (Q.graph.arc_disjoint _ _ hn).ne_of_mem (mem_image_of_mem _ centre_mem_box)
    (mem_image_of_mem _ centre_mem_box) (hr.trans (F.arc_eq_mid r (by norm_num)).symm)

/-- The coupon through the image of the middle of a coupon is its image. -/
theorem eq_coupon {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons}
    (hc : (Q.graph.copy (.inr c') : Q.space.W) = j (P.graph.copy (.inr c))) : c' = coupon c := by
  by_contra hn
  exact (Q.graph.coupon_disjoint _ _ hn).ne_of_mem (mem_image_of_mem _ centre_mem_box)
    (mem_image_of_mem _ centre_mem_box) (hc.trans (F.2.1 c centre_mem_box).symm)

/-- **The elements of a part**: a path that is carried over keeps its element. -/
theorem elem_eq {p q : P.Point} {p' q' : Q.Point} {δ : Path p.1 q.1} {ε : Path p'.1 q'.1}
    (hε : ∀ s, (ε s : Q.space.W) = j (δ s)) :
    elem φ (p := p') (q := q') (.mk ε) = elem φ (p := p) (q := q) (.mk δ) := by
  refine (congrArg (Quotient.lift _ _) h.2).symm.trans (Eq.trans ?_
    (congrArg (Quotient.lift _ _) g.2))
  exact congrArg (fun γ => φ (.op (FundamentalGroup.fromPath (.mk γ))))
    (Path.ext (funext fun s => F.2.2.2 _ _ (hε s)))

variable {u : Colouring S φ P} {v : Colouring S φ Q}

/-- **The arcs of a part** keep their colours, up to isomorphism. -/
theorem nonempty_iso (w : F.ColouringIso u v) {p : P.Point} {q : Q.Point}
    {r : Fin P.graph.arcs} {r' : Fin Q.graph.arcs} {δ : Path p.1 (P.graph.copy (.inl r))}
    {ε : Path q.1 (Q.graph.copy (.inl r'))} (hε : ∀ s, (ε s : Q.space.W) = j (δ s)) :
    Nonempty (v.colour (.mk ε) ≅ u.colour (.mk δ)) := by
  have hr := F.eq_arc ((congrArg Subtype.val ε.target).symm.trans
    ((hε 1).trans (congrArg j (congrArg Subtype.val δ.target))))
  exact ⟨w.iso (.mk ε) (.mk δ) hr 1 (differsBy_one fun s => F.2.2.2 _ _ (hε s)) ≪≫
    S.action.unitIso.app _⟩

/-- **The coupons of a part** keep their morphisms, up to isomorphism. -/
theorem nonempty_arrow_iso (w : F.ColouringIso u v) {p : P.Point}
    {q : Q.Point} {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons}
    {δ : Path p.1 (P.graph.copy (.inr c))} {ε : Path q.1 (Q.graph.copy (.inr c'))}
    (hε : ∀ s, (ε s : Q.space.W) = j (δ s)) :
    Nonempty (Arrow.mk (v.hom (.mk ε)) ≅ Arrow.mk (u.hom (.mk δ))) := by
  obtain rfl := F.eq_coupon ((congrArg Subtype.val ε.target).symm.trans
    ((hε 1).trans (congrArg j (congrArg Subtype.val δ.target))))
  have hd : DiffersBy φ h g (.mk ε) (.mk δ) 1 := differsBy_one fun s => F.2.2.2 _ _ (hε s)
  have h := w.hom_comp (.mk ε) (.mk δ) 1 hd
  extract_lets E at h
  exact ⟨Arrow.isoMk (E false ≪≫ S.action.unitIso.app _) (E true ≪≫ S.action.unitIso.app _)
    (by simp [reassoc_of% h])⟩

end IsPart

end GGraph

end FurtherTheory.GraphHQFT
