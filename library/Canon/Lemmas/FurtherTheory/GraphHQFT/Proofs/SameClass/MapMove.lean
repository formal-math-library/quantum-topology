/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.Moved
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.GluingData.Images
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.UnionSupport
import Canon.Lemmas.FurtherTheory.GraphHQFT.PasteMaps

/-!
# Fillings with the map moved relative to the boundary

The map of a filling can be moved by a homotopy that is constant on the boundary.  Such homotopies
are carried to glued fillings, to disjoint unions and to their parts.

## Main definitions

* `FurtherTheory.GraphHQFT.MapMove`: a homotopy of the map relative to the boundary.
* `FurtherTheory.GraphHQFT.MapMove.filling`: the filling with the moved map.

## Main results

* `FurtherTheory.GraphHQFT.MapMove.exists_glue`, `MapMove.exists_union`, `MapMove.exists_part`
-/

open Set Topology CategoryTheory TensorCat HQFT DefectTQFT
open FieldTheoryResults.SurgeryHQFT ShortProofs.SurgeryHQFT
open scoped unitInterval Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A homotopy from the map of a filling to another one that is constant on the boundary. -/
structure MapMove (P : Filling S φ) where
  /-- The other map. -/
  map : C(↥P.graph.supportᶜ, X)
  /-- The homotopy. -/
  homotopy : P.map.HomotopyRel map (range fun m => ⟨P.bare.incl₁ m, P.incl₁_mem m⟩)

namespace MapMove

variable [PathConnectedSpace X] {P Q : Filling S φ} (K : MapMove P) (L : MapMove Q)

/-- The filling with the moved map. -/
@[reducible] def filling : Filling S φ :=
  movedFilling P (fun p hp h => (K.homotopy.eq_snd 0 ⟨p, rfl⟩).symm.trans
    ((K.homotopy.eq_fst 0 ⟨p, rfl⟩).trans (P.map_basepoint p hp h))) K.homotopy.toHomotopy

variable {K L} in
/-- A map that carries a graph into another one, and the homotopy to the other one, carries the
moved graph into the moved one. -/
def graphImage {j : P.bare.W → Q.bare.W} (F : P.GraphImage Q j)
    (h : ∀ t (w : ↥P.graph.supportᶜ) (z : ↥Q.graph.supportᶜ), (z : Q.bare.W) = j w →
      L.homotopy (t, z) = K.homotopy (t, w)) :
    K.filling.GraphImage L.filling j where
  index := F.index
  index_injective := F.index_injective
  size_eq := F.size_eq
  perm_eq := F.perm_eq
  coupon_eq := F.coupon_eq
  arc_eq := F.arc_eq
  map_eq w hw hw' := by simpa using h 1 ⟨w, hw⟩ ⟨j w, hw'⟩ rfl
  arcTrack_eq a s := by
    refine (Path.trans_apply _ _ _).trans (Eq.trans ?_ (Path.trans_apply _ _ _).symm)
    split_ifs
    exacts [F.arcTrack_eq a _, h _ (P.graph.arcBase a) _ (F.arc_eq a _
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩)]
  couponTrack_eq c s := by
    refine (Path.trans_apply _ _ _).trans (Eq.trans ?_ (Path.trans_apply _ _ _).symm)
    split_ifs
    exacts [F.couponTrack_eq c _, h _ (P.graph.couponBase c) _ (F.coupon_eq c _
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩)]
  colour_eq := F.colour_eq
  hom_eq := F.hom_eq

omit [PathConnectedSpace X] in
/-- Homotopies on two closed pieces of a filling paste to one on the filling. -/
theorem exists_paste {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {i : A → Q.bare.W}
    {j : B → Q.bare.W} (hi : IsClosedEmbedding i) (hj : IsClosedEmbedding j)
    (hij : range i ∪ range j = univ) {A' : Set A} {B' : Set B}
    (hA : ∀ a, i a ∈ Q.graph.supportᶜ → a ∈ A') (hB : ∀ b, j b ∈ Q.graph.supportᶜ → b ∈ B')
    (F : C(I × A', X)) (F' : C(I × B', X))
    (h : ∀ t (a : A') (b : B'), i a = j b → F (t, a) = F' (t, b))
    (h₀ : ∀ (a : A') (z : ↥Q.graph.supportᶜ), (z : Q.bare.W) = i a → F (0, a) = Q.map z)
    (h₀' : ∀ (b : B') (z : ↥Q.graph.supportᶜ), (z : Q.bare.W) = j b → F' (0, b) = Q.map z)
    (hb : ∀ (a : A') m, Q.bare.incl₁ m = i a → ∀ t, F (t, a) = F (0, a))
    (hb' : ∀ (b : B') m, Q.bare.incl₁ m = j b → ∀ t, F' (t, b) = F' (0, b)) :
    ∃ L : MapMove Q, (∀ t (a : A') (z : ↥Q.graph.supportᶜ), (z : Q.bare.W) = i a →
        L.homotopy (t, z) = F (t, a)) ∧ ∀ t (b : B') (z : ↥Q.graph.supportᶜ),
        (z : Q.bare.W) = j b → L.homotopy (t, z) = F' (t, b) := by
  obtain ⟨f, L, hL, hL'⟩ := FurtherTheory.GraphHQFT.exists_paste hi hj hij hA hB F F' h h₀ h₀'
  refine ⟨⟨f, L, ?_⟩, hL, hL'⟩
  rintro t _ ⟨m, rfl⟩
  rcases (hij.symm ▸ mem_univ _ : Q.bare.incl₁ m ∈ range i ∪ range j) with ⟨a, ha⟩ | ⟨b, hb₀⟩
  · have hm : a ∈ A' := hA a (ha ▸ Q.incl₁_mem m)
    exact (hL t ⟨a, hm⟩ _ ha.symm).trans ((hb ⟨a, hm⟩ m ha.symm t).trans (h₀ _ _ ha.symm))
  · have hm : b ∈ B' := hB b (hb₀ ▸ Q.incl₁_mem m)
    exact (hL' t ⟨b, hm⟩ _ hb₀.symm).trans ((hb' ⟨b, hm⟩ m hb₀.symm t).trans (h₀' _ _ hb₀.symm))

/-- **A moved filling glues to a moved filling**: the homotopy is constant on the cobordism. -/
theorem exists_glue {W : XCobordism.{0} X x 2} {f : P.surface.XHomeomorph W.xBase₀}
    (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
      (P.attachIso W f)) (F : P.GraphImage Q g.j₀)
    (hmap : ∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) :
    ∃ (L : MapMove Q) (F' : K.filling.GraphImage L.filling g.j₀), F'.index = F.index ∧
      ∀ w h, L.map ⟨g.j₁ w, h⟩ = W.charMap w := by
  have hseam : ∀ p w, g.j₀ p = g.j₁ w → ∃ m, P.bare.incl₁ m = p ∧
      W.incl₀ (f.toDiffeomorph m) = w := fun p w e => by
    obtain ⟨m, hm⟩ := g.range_inter.subset ⟨⟨p, rfl⟩, ⟨w, e.symm⟩⟩
    obtain rfl : P.bare.incl₁ m = p := g.isClosedEmbedding₀.injective hm
    exact ⟨m, rfl, g.isClosedEmbedding₁.injective ((g.glue m).symm.trans e)⟩
  obtain ⟨L, h₀, h₁⟩ := exists_paste (Q := Q) (B := W.W) (B' := univ) g.isClosedEmbedding₀
    g.isClosedEmbedding₁ g.range_union (fun _ => notMem_support_of_graphImage F)
    (fun _ _ => mem_univ _) K.homotopy.toContinuousMap
    (W.charMap.comp ⟨fun z => z.2.1, continuous_subtype_val.comp continuous_snd⟩) (fun t a b e => by
      obtain ⟨m, hm, hm'⟩ := hseam a b.1 e
      obtain rfl : ⟨P.bare.incl₁ m, P.incl₁_mem m⟩ = a := Subtype.ext hm
      refine (K.homotopy.eq_fst t ⟨m, rfl⟩).trans ?_
      exact (f.charMap_comp m).symm.trans (congrArg W.charMap hm'))
    (fun a z e => by
      obtain ⟨_, hz⟩ := z
      obtain rfl := e
      exact (K.homotopy.apply_zero a).trans (F.map_eq a a.2 hz).symm)
    (fun b z e => by
      obtain ⟨_, hz⟩ := z
      obtain rfl := e
      exact (hmap b.1 hz).symm)
    (fun a m e t => by
      obtain ⟨m, rfl⟩ := g.base₁.toDiffeomorph.surjective m
      obtain ⟨m', hm', -⟩ := hseam a _ (e.symm.trans (g.incl₁_comp m).symm)
      obtain rfl : ⟨P.bare.incl₁ m', P.incl₁_mem m'⟩ = a := Subtype.ext hm'
      exact (K.homotopy.eq_fst t ⟨m', rfl⟩).trans (K.homotopy.eq_fst 0 ⟨m', rfl⟩).symm)
    (fun _ _ _ _ => rfl)
  refine ⟨L, graphImage F fun t w z e => h₀ t w z e, rfl, fun w h => ?_⟩
  exact (L.homotopy.apply_one _).symm.trans (h₁ 1 ⟨w, mem_univ w⟩ ⟨g.j₁ w, h⟩ rfl)

/-- A map that carries a graph into another one, and the complement into the complement, carries
homotopies back. -/
theorem exists_pullback {j : P.bare.W → Q.bare.W} (hj : Continuous j) (F : P.GraphImage Q j)
    (hs : ∀ w ∈ P.graph.supportᶜ, j w ∈ Q.graph.supportᶜ)
    (hb : ∀ m, ∃ m', j (P.bare.incl₁ m) = Q.bare.incl₁ m') :
    ∃ (K : MapMove P) (F' : K.filling.GraphImage L.filling j), F'.index = F.index := by
  let a : C(↥P.graph.supportᶜ, ↥Q.graph.supportᶜ) :=
    ⟨fun w => ⟨j w, hs w w.2⟩, by fun_prop⟩
  have h₀ : ∀ w, Q.map (a w) = P.map w := fun w => F.map_eq w w.2 _
  refine ⟨⟨L.map.comp a, {
    toFun := fun z => L.homotopy (z.1, a z.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun w => (L.homotopy.apply_zero _).trans (h₀ w)
    map_one_left := fun w => L.homotopy.apply_one _
    prop' := ?_ }⟩, graphImage F fun t w z e => ?_, rfl⟩
  · rintro t _ ⟨m, rfl⟩
    obtain ⟨m', hm⟩ := hb m
    exact (L.homotopy.eq_fst t ⟨m', Subtype.ext hm.symm⟩).trans (h₀ _)
  · exact congrArg (fun z => L.homotopy (t, z)) (Subtype.ext e)

variable {P' : Filling S φ} (K' : MapMove P')
  (D : XCobordism.DisjointUnion P.bare P'.bare Q.bare) (F : P.GraphImage Q D.i)
  (F' : P'.GraphImage Q D.j)

/-- **Moved fillings have a moved disjoint union.** -/
theorem exists_union : ∃ (L : MapMove Q) (F₁ : K.filling.GraphImage L.filling D.i)
    (F₁' : K'.filling.GraphImage L.filling D.j), F₁.index = F.index ∧ F₁'.index = F'.index := by
  have hd := fun p p' (e : D.i p = D.j p') =>
    disjoint_left.1 D.isCompl_range.disjoint ⟨p, rfl⟩ ⟨p', e.symm⟩
  have hb : ∀ m, (∃ m', Q.bare.incl₁ m = D.i (P.bare.incl₁ m')) ∨
      ∃ m', Q.bare.incl₁ m = D.j (P'.bare.incl₁ m') := fun m => by
    rcases D.base₁.isCompl_range.sup_eq_top.ge (mem_univ m) with ⟨m', rfl⟩ | ⟨m', rfl⟩
    exacts [Or.inl ⟨m', (D.incl₁_i m').symm⟩, Or.inr ⟨m', (D.incl₁_j m').symm⟩]
  obtain ⟨L, h₀, h₁⟩ := exists_paste (Q := Q)
    (D.isLocalDiffeomorph_i.contMDiff.continuous.isClosedEmbedding D.injective_i)
    (D.isLocalDiffeomorph_j.contMDiff.continuous.isClosedEmbedding D.injective_j)
    D.isCompl_range.sup_eq_top (fun _ => notMem_support_of_graphImage F)
    (fun _ => notMem_support_of_graphImage F') K.homotopy.toContinuousMap
    K'.homotopy.toContinuousMap (fun t a b e => (hd a b e).elim)
    (fun a z e => by
      obtain ⟨_, hz⟩ := z
      obtain rfl := e
      exact (K.homotopy.apply_zero a).trans (F.map_eq a a.2 hz).symm)
    (fun a z e => by
      obtain ⟨_, hz⟩ := z
      obtain rfl := e
      exact (K'.homotopy.apply_zero a).trans (F'.map_eq a a.2 hz).symm)
    (fun a m e t => by
      rcases hb m with ⟨m', hm⟩ | ⟨m', hm⟩
      · have : a ∈ range fun m => (⟨P.bare.incl₁ m, P.incl₁_mem m⟩ : ↥P.graph.supportᶜ) :=
          ⟨m', Subtype.ext (D.injective_i (hm.symm.trans e))⟩
        exact (K.homotopy.eq_fst t this).trans (K.homotopy.eq_fst 0 this).symm
      · exact (hd _ _ (e.symm.trans hm)).elim)
    (fun a m e t => by
      rcases hb m with ⟨m', hm⟩ | ⟨m', hm⟩
      · exact (hd _ _ (hm.symm.trans e)).elim
      · have : a ∈ range fun m => (⟨P'.bare.incl₁ m, P'.incl₁_mem m⟩ : ↥P'.graph.supportᶜ) :=
          ⟨m', Subtype.ext (D.injective_j (hm.symm.trans e))⟩
        exact (K'.homotopy.eq_fst t this).trans (K'.homotopy.eq_fst 0 this).symm)
  exact ⟨L, graphImage F h₀, graphImage F' h₁, rfl, rfl⟩

/-- **A moved disjoint union has moved parts.** -/
theorem exists_part (hF : IsCompl (range F.index) (range F'.index)) :
    ∃ (K : MapMove P) (K' : MapMove P') (F₁ : K.filling.GraphImage L.filling D.i)
      (F₁' : K'.filling.GraphImage L.filling D.j), F₁.index = F.index ∧ F₁'.index = F'.index := by
  obtain ⟨K, F₁, h⟩ := L.exists_pullback D.isLocalDiffeomorph_i.contMDiff.continuous F
    (fun w hw h => by
      rcases support_subset_union F F' hF h with ⟨p, hp, e⟩ | ⟨q, -, e⟩
      exacts [hw (D.injective_i e ▸ hp),
        disjoint_left.1 D.isCompl_range.disjoint ⟨w, rfl⟩ ⟨q, e⟩])
    fun m => ⟨_, D.incl₁_i m⟩
  obtain ⟨K', F₁', h'⟩ := L.exists_pullback D.isLocalDiffeomorph_j.contMDiff.continuous F'
    (fun w hw h => by
      rcases support_subset_union F F' hF h with ⟨p, -, e⟩ | ⟨q, hq, e⟩
      exacts [disjoint_left.1 D.isCompl_range.disjoint ⟨p, e⟩ ⟨w, rfl⟩,
        hw (D.injective_j e ▸ hq)])
    fun m => ⟨_, D.incl₁_j m⟩
  exact ⟨K, K', F₁, F₁', h, h'⟩

end MapMove

end FurtherTheory.GraphHQFT

end
