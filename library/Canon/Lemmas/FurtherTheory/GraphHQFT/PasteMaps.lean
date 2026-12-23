/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MapChange
import Canon.Lemmas.HQFT.Cover.Gluing

/-!
# Pasting homotopies

Homotopies on two closed pieces that cover a space paste to one on the space.  So the maps of two
`G`-graphs that are embedded in a third one can be moved if the homotopies agree where the pieces
meet.

## Main results

* `FurtherTheory.GraphHQFT.exists_paste`: the homotopy on the whole space.
* `FurtherTheory.GraphHQFT.exists_pasted`: the embeddings for the moved maps.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT
open scoped unitInterval Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

/-- **Homotopies on two closed pieces** that cover a space paste to one of a map on a subset. -/
theorem exists_paste {A B Y X : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace X] {i : A → Y} {j : B → Y} (hi : IsClosedEmbedding i)
    (hj : IsClosedEmbedding j) (hij : range i ∪ range j = univ) {T : Set Y} {A' : Set A}
    {B' : Set B} (hA : ∀ a, i a ∈ T → a ∈ A') (hB : ∀ b, j b ∈ T → b ∈ B') (F : C(I × A', X))
    (F' : C(I × B', X)) (h : ∀ t (a : A') (b : B'), i a = j b → F (t, a) = F' (t, b)) {f : C(T, X)}
    (h₀ : ∀ (a : A') (z : T), (z : Y) = i a → F (0, a) = f z)
    (h₀' : ∀ (b : B') (z : T), (z : Y) = j b → F' (0, b) = f z) :
    ∃ (f' : C(T, X)) (L : f.Homotopy f'), (∀ t (a : A') (z : T), (z : Y) = i a →
      L (t, z) = F (t, a)) ∧ ∀ t (b : B') (z : T), (z : Y) = j b → L (t, z) = F' (t, b) := by
  have hcov : range (Prod.map id (T.restrictPreimage i) : I × _ → I × _) ∪
      range (Prod.map id (T.restrictPreimage j)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (hij.symm ▸ mem_univ z.2.1 : z.2.1 ∈ range i ∪ range j) with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact Or.inl ⟨(z.1, ⟨a, (congrArg (· ∈ _) ha).mpr z.2.2⟩), Prod.ext rfl (Subtype.ext ha)⟩
    · exact Or.inr ⟨(z.1, ⟨b, (congrArg (· ∈ _) hb).mpr z.2.2⟩), Prod.ext rfl (Subtype.ext hb)⟩
  obtain ⟨K, hK, hK'⟩ := HQFT.Model.exists_continuousMap_sumElim
    ((IsClosedEmbedding.id (X := I)).prodMap (hi.restrictPreimage T))
    ((IsClosedEmbedding.id (X := I)).prodMap (hj.restrictPreimage T)) hcov
    (F.comp ((ContinuousMap.id I).prodMap
      ⟨fun a : i ⁻¹' T => (⟨a, hA a a.2⟩ : A'), by fun_prop⟩))
    (F'.comp ((ContinuousMap.id I).prodMap
      ⟨fun b : j ⁻¹' T => (⟨b, hB b b.2⟩ : B'), by fun_prop⟩)) (by
      rintro ⟨t, a⟩ ⟨t', b⟩ e
      obtain rfl : t = t' := (Prod.ext_iff.1 e).1
      exact h t _ _ (congrArg Subtype.val (Prod.ext_iff.1 e).2))
  have hl : ∀ t (a : A') (z : T), (z : Y) = i a → K (t, z) = F (t, a) := by
    rintro t ⟨a, ha⟩ ⟨_, hz⟩ rfl
    exact hK (t, ⟨a, hz⟩)
  have hr : ∀ t (b : B') (z : T), (z : Y) = j b → K (t, z) = F' (t, b) := by
    rintro t ⟨b, hb⟩ ⟨_, hz⟩ rfl
    exact hK' (t, ⟨b, hz⟩)
  refine ⟨K.comp ⟨fun z => (1, z), by fun_prop⟩,
    { toFun := K
      continuous_toFun := K.continuous
      map_zero_left := fun ⟨z, hz⟩ => ?_
      map_one_left := fun _ => rfl }, hl, hr⟩
  rcases (hij.symm ▸ mem_univ z : z ∈ range i ∪ range j) with ⟨a, rfl⟩ | ⟨b, rfl⟩
  exacts [(hl 0 ⟨a, hA a hz⟩ _ rfl).trans (h₀ _ _ rfl),
    (hr 0 ⟨b, hB b hz⟩ _ rfl).trans (h₀' _ _ rfl)]

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- An embedding of graphs carries the points of the graph to such points. -/
theorem MappedGraph.Embedding.mapsTo_support {P Q : MappedGraph X x} {j : P.space.W → Q.space.W}
    (F : P.Embedding Q j) : MapsTo j P.graph.support Q.graph.support := by
  rintro _ (h | h) <;> simp only [mem_iUnion] at h <;> obtain ⟨b, ⟨s, t, z⟩, ⟨hs, ht, hz⟩, rfl⟩ := h
  · refine .inl (mem_iUnion.2 ⟨F.coupon b, _, ⟨hs, ht, hz⟩, F.coupon_eq b _ ⟨hs, ht, ?_⟩⟩)
    norm_num [show z = 0 from hz]
  · refine .inr (mem_iUnion.2 ⟨F.arc b, _, ⟨hs, ht, hz⟩, F.arc_eq b _ ⟨?_, ht, ?_⟩⟩)
    exacts [by norm_num [show s = 1 / 2 from hs], by norm_num [show z = 0 from hz]]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The maps of two embedded graphs** that cover a third one can be moved if the homotopies agree
where the pieces meet. -/
theorem exists_pasted {P R Q : ColouredXGraph S φ} {g₀ g₀' : P.mapClass.Rep}
    {g₁ g₁' : R.mapClass.Rep} {g : Q.mapClass.Rep} {i : P.space.W → Q.space.W}
    {j : R.space.W → Q.space.W} (F₀ : (P.withMap g₀).Embedding (Q.withMap g) i)
    (F₁ : (R.withMap g₁).Embedding (Q.withMap g) j) (hij : range i ∪ range j = univ)
    (hb : boundaryPoints Q.space ∪ Q.points ⊆
      i '' (boundaryPoints P.space ∪ P.points) ∪ j '' (boundaryPoints R.space ∪ R.points))
    (K₀ : g₀.1.1.HomotopyRel g₀'.1.1 (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
    (K₁ : g₁.1.1.HomotopyRel g₁'.1.1 (Subtype.val ⁻¹' (boundaryPoints R.space ∪ R.points)))
    (hK : ∀ t (w : ↥P.graph.supportᶜ) (v : ↥R.graph.supportᶜ), i w = j v →
      K₀ (t, w) = K₁ (t, v)) :
    ∃ (g' : Q.mapClass.Rep) (F₀' : (P.withMap g₀').Embedding (Q.withMap g') i)
      (F₁' : (R.withMap g₁').Embedding (Q.withMap g') j), F₀'.arc = F₀.arc ∧
        F₀'.coupon = F₀.coupon ∧ F₁'.arc = F₁.arc ∧ F₁'.coupon = F₁.coupon := by
  have hA : ∀ a, i a ∈ Q.graph.supportᶜ → a ∈ P.graph.supportᶜ := fun a ha h =>
    ha (F₀.toGraphEmbedding.mapsTo_support h)
  have hB : ∀ b, j b ∈ Q.graph.supportᶜ → b ∈ R.graph.supportᶜ := fun b hb h =>
    hb (F₁.toGraphEmbedding.mapsTo_support h)
  obtain ⟨f', L, h₀, h₁⟩ := exists_paste F₀.isClosedEmbedding F₁.isClosedEmbedding hij hA hB
    K₀.toHomotopy.toContinuousMap K₁.toHomotopy.toContinuousMap hK (f := g.1.1)
    (fun a z e => (K₀.apply_zero a).trans (F₀.map_eq a z e).symm)
    (fun b z e => (K₁.apply_zero b).trans (F₁.map_eq b z e).symm)
  let L' : g.1.1.HomotopyRel f' (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) :=
    ⟨L, fun t z hz => by
      rcases hb hz with ⟨a, ha, e⟩ | ⟨b, hb, e⟩
      · have ha' := hA a (e.symm ▸ z.2)
        exact (h₀ t ⟨a, ha'⟩ z e.symm).trans
          ((K₀.eq_fst t ha).trans (F₀.map_eq ⟨a, ha'⟩ z e.symm).symm)
      · have hb' := hB b (e.symm ▸ z.2)
        exact (h₁ t ⟨b, hb'⟩ z e.symm).trans
          ((K₁.eq_fst t hb).trans (F₁.map_eq ⟨b, hb'⟩ z e.symm).symm)⟩
  exact ⟨GGraph.movedRep g L' subset_rfl, F₀.moved K₀ L' fun t w w' e => h₀ t w w' e,
    F₁.moved K₁ L' fun t w w' e => h₁ t w w' e, rfl, rfl, rfl, rfl⟩

end FurtherTheory.GraphHQFT
