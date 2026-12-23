/-
The marked points of the ends of a coloured G-graph.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Coordinates

/-!
# Marked points and free ends of arcs

The marked points of the two ends of a coloured `G`-cobordism are the ends of arcs that are on no
coupon.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_equiv_tip`
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- The end of the middle line of a thickened arc. -/
theorem RibbonGraph.end_mem_box (e : Bool) : ((1 / 2, level e, 0) : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by norm_num, RibbonGraph.level_mem _, by norm_num⟩

/-- The ends of arcs are different points. -/
theorem RibbonGraph.end_injective {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) :
    Function.Injective fun a : Fin Γ.arcs × Bool => Γ.arc a.1 (1 / 2, level a.2, 0) := by
  rintro ⟨r, e⟩ ⟨r', e'⟩ h
  obtain rfl : r = r' := by_contra fun hr => (Γ.arc_disjoint r r' hr).ne_of_mem
    (mem_image_of_mem _ (end_mem_box e)) (mem_image_of_mem _ (end_mem_box e')) h
  have := Γ.injOn_thick (.inl r) (end_mem_box e) (end_mem_box e') h
  have h' : level e = level e' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) this
  refine Prod.ext rfl ?_
  cases e <;> cases e' <;> simp [level] at h' ⊢

/-- The end of an arc is on the graph. -/
theorem RibbonGraph.end_mem_support {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W)
    (a : Fin Γ.arcs × Bool) : Γ.arc a.1 (1 / 2, level a.2, 0) ∈ Γ.support :=
  .inr (mem_iUnion.2 ⟨a.1, mem_image_of_mem _ ⟨rfl, level_mem _, rfl⟩⟩)

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} (r : M.EndIso P o)

/-- The ends of arcs at the marked points are determined by the map. -/
theorem tip_eq {r s : M.EndIso P o} (h : r.toDiffeomorph = s.toDiffeomorph) : r.tip = s.tip := by
  funext a
  refine P.graph.end_injective ((r.toFun_mark a).symm.trans (Eq.trans ?_ (s.toFun_mark a)))
  unfold toFun
  rw [h]

/-- Different marked points are ends of different arcs or different ends of one. -/
theorem injective_tip : Function.Injective r.tip := fun a b h => Subtype.ext (r.injective
  ((r.toFun_mark a).trans (Eq.trans (by rw [h]) (r.toFun_mark b).symm)))

/-- An end of an arc on the surface is at a marked point. -/
theorem exists_tip_eq {m : M.M} {a : Fin P.graph.arcs × Bool}
    (h : r.toFun m = P.graph.arc a.1 (1 / 2, level a.2, 0)) : ∃ b, r.tip b = a := by
  have hm : r.toFun m ∈ P.graph.support := h ▸ P.graph.end_mem_support a
  exact ⟨⟨m, (r.mem_marks m).1 hm⟩, P.graph.end_injective ((r.toFun_mark _).symm.trans h)⟩

theorem range_toFun : range r.toFun = range (endIncl P.space o) :=
  r.toDiffeomorph.surjective.range_comp _

end ColouredSurface.EndIso

namespace ColouredCobordism

variable {M N : ColouredSurface S φ} (P : ColouredCobordism M N)

/-- The two ends are disjoint. -/
theorem disjoint_range : Disjoint (range P.source.toFun) (range P.target.toFun) := by
  rw [P.source.range_toFun, P.target.range_toFun]
  exact P.space.disjoint_range

/-- The two ends are the boundary. -/
theorem range_union :
    range P.source.toFun ∪ range P.target.toFun = (𝓡∂ (2 + 1)).boundary P.space.W := by
  rw [P.source.range_toFun, P.target.range_toFun]
  exact P.space.range_union

/-- The marked points of the ends are the ends of arcs that are on no coupon. -/
theorem exists_equiv_tip :
    ∃ E : M.marks ⊕ N.marks ≃ {a : Fin P.graph.arcs × Bool // ∀ c top, a ∉ P.graph.legs c top},
      ∀ a, (E a : Fin P.graph.arcs × Bool) = Sum.elim P.source.tip P.target.tip a := by
  let f : M.marks ⊕ N.marks → {a : Fin P.graph.arcs × Bool // ∀ c top, a ∉ P.graph.legs c top} :=
    Sum.elim (fun a => ⟨_, P.source.tip_notMem a⟩) fun a => ⟨_, P.target.tip_notMem a⟩
  have hd : ∀ a b, P.source.tip a ≠ P.target.tip b := fun a b h =>
    P.disjoint_range.ne_of_mem ⟨_, P.source.toFun_mark a⟩ ⟨_, P.target.toFun_mark b⟩ (by rw [h])
  refine ⟨.ofBijective f ⟨?_, ?_⟩, ?_⟩
  · rintro (a | a) (b | b) h
    · exact congrArg _ (P.source.injective_tip (congrArg Subtype.val h))
    · exact (hd _ _ (congrArg Subtype.val h)).elim
    · exact (hd _ _ (congrArg Subtype.val h).symm).elim
    · exact congrArg _ (P.target.injective_tip (congrArg Subtype.val h))
  · rintro ⟨a, ha⟩
    have hb := RibbonGraph.end_mem_box a.2
    rcases P.range_union.symm.subset (P.graph.end_mem_boundary ha hb.1 hb.2.2) with
      ⟨m, h⟩ | ⟨m, h⟩
    · obtain ⟨b, rfl⟩ := P.source.exists_tip_eq h
      exact ⟨.inl b, rfl⟩
    · obtain ⟨b, rfl⟩ := P.target.exists_tip_eq h
      exact ⟨.inr b, rfl⟩
  · rintro (a | a) <;> rfl

/-- Without coupons, the arcs begin and end in the marked points. -/
theorem card_tip (h : P.graph.coupons = 0) (e : Bool) :
    Nat.card {a // M.sign a = !e} + Nat.card {b // N.sign b = e} = P.graph.arcs := by
  obtain ⟨E, hE⟩ := P.exists_equiv_tip
  have : IsEmpty (Fin P.graph.coupons) := h ▸ Fin.isEmpty
  let f : {z : M.marks ⊕ N.marks // (Sum.elim P.source.tip P.target.tip z).2 = e} ≃
      Fin P.graph.arcs :=
    { toFun := fun z => (E z.1).1.1
      invFun := fun r => ⟨E.symm ⟨(r, e), isEmptyElim⟩, by rw [← hE, E.apply_symm_apply]⟩
      left_inv := fun z => Subtype.ext (E.symm_apply_eq.2 (Subtype.ext (Prod.ext rfl (by
        rw [hE, z.2]))))
      right_inv := fun r => by simp }
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  rw [← Nat.card_sum, ← Nat.card_fin P.graph.arcs, ← Nat.card_congr f,
    Nat.card_congr Equiv.subtypeSum]
  refine Nat.card_congr ((Equiv.subtypeEquivRight fun a => ?_).sumCongr
    (Equiv.subtypeEquivRight fun b => ?_))
  · rw [P.source.sign_eq]
    cases h : (P.source.tip a).2 <;> cases e <;> simp [h]
  · rw [P.target.sign_eq]
    cases h : (P.target.tip b).2 <;> cases e <;> simp [h]

end ColouredCobordism

end FurtherTheory.GraphHQFT
