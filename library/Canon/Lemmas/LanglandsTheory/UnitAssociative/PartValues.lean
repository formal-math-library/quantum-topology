import Canon.Lemmas.LanglandsTheory.UnitAssociative.InertEdges
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SectionValues

/-!
# Tuples of a section at the points over parts

A section of the family on correspondences with values in modules has at a point over a part one
position for each leaf of the part, and along an edge the positions move by the map of leaves.
Where the leaves keep their order no signs appear, and where the level stays and the algebra is
constant the maps at single leaves are quasi-isomorphisms.

## Main definitions and results

* `LanglandsTheory.leafPosition`, `LanglandsTheory.indexHom_eq_leavesMap`;
* `LanglandsTheory.crossing_eq_zero_of_leaves`;
* `LanglandsTheory.isQuasiIsoAt_of_levelEdge`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

/-- Equal arrows of pointed finite sets are equal on elements. -/
theorem apply_eq_of_mk₁_eq {n m n' m' : ℕ} {f : FinPtd.of.{u} n ⟶ FinPtd.of m}
    {f' : FinPtd.of.{u} n' ⟶ FinPtd.of m'}
    (h : (ComposableArrows.mk₁ f : ComposableArrows FinPtd.{u} 1) = ComposableArrows.mk₁ f') :
    ∃ (hn : n' = n) (hm : m' = m),
      ∀ c : Fin n', f (Fin.cast hn c) = (f' c : Option (Fin m')).map (Fin.cast hm) := by
  obtain rfl : n = n' := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 0).card) h
  obtain rfl : m = m' := congrArg (fun F : ComposableArrows FinPtd.{u} 1 => (F.obj 1).card) h
  obtain rfl : f = f' := by
    refine (Functor.congr_hom h (homOfLE (Fin.zero_le (1 : Fin 2)))).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact ⟨rfl, rfl, fun c => by cases h : (f c : Option (Fin m)) <;> simp [h]⟩

section Leaves

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
  {σ : ComposableArrows O n} {x y : SubOperation π σ} (g : x ⟶ y)

/-- The image of a leaf is the image of its position, where that is a leaf. -/
theorem leavesMap_eq_some_iff {c : Fin x.leaves.card} {d : Fin y.leaves.card} :
    SubOperation.leavesMap g c = some d ↔
      positionMap π (σ.map (homOfLE g.level_le)) (x.leaves.orderEmbOfFin rfl c) =
        some (y.leaves.orderEmbOfFin rfl d) := by
  rw [SubOperation.leavesMap]
  rcases positionMap π (σ.map (homOfLE g.level_le)) (x.leaves.orderEmbOfFin rfl c) with _ | b
  · simp
  · by_cases hb : b ∈ y.leaves
    · rw [Option.bind_some, dif_pos hb, Option.some.injEq, Option.some.injEq,
        OrderIso.symm_apply_eq, Subtype.ext_iff]
      rfl
    · rw [Option.bind_some, dif_neg hb]
      simp only [reduceCtorEq, Option.some.injEq, false_iff]
      exact fun h => hb (h ▸ y.leaves.orderEmbOfFin_mem rfl d)

/-- Leaves keep their order where positions do. -/
theorem leavesMap_monotone
    (hg : ∀ a a' b b', a ≤ a' → positionMap π (σ.map (homOfLE g.level_le)) a = some b →
      positionMap π (σ.map (homOfLE g.level_le)) a' = some b' → b ≤ b')
    (c c' : Fin x.leaves.card) (d d' : Fin y.leaves.card) (h : c < c')
    (hd : SubOperation.leavesMap g c = some d) (hd' : SubOperation.leavesMap g c' = some d') :
    d ≤ d' :=
  (y.leaves.orderEmbOfFin rfl).le_iff_le.1 (hg _ _ _ _ ((x.leaves.orderEmbOfFin rfl).monotone h.le)
    ((leavesMap_eq_some_iff g).1 hd) ((leavesMap_eq_some_iff g).1 hd'))

variable {i i' l j j' : Fin (n + 1)} {hil : i ≤ l} {hlj : l ≤ j} {r : Fin (π.obj (σ.obj j)).card}
  {hil' : i' ≤ l} {hlj' : l ≤ j'} {r' : Fin (π.obj (σ.obj j')).card}
  (h : (⟨i, l, j, hil, hlj, r⟩ : SubOperation π σ) ⟶ ⟨i', l, j', hil', hlj', r'⟩)

/-- Where the level stays the positions stay. -/
theorem positionMap_levelEq (a : Fin (π.obj (σ.obj l)).card) :
    positionMap π (σ.map (homOfLE h.level_le)) a = some a := by
  rw [show σ.map (homOfLE h.level_le) = 𝟙 _ from σ.map_id _, positionMap_id]

/-- Where the level stays a leaf of the smaller part has one leaf over it. -/
theorem exists_leaves_single (d : Fin (⟨i', l, j', hil', hlj', r'⟩ : SubOperation π σ).leaves.card) :
    ∃ c, ({c | SubOperation.leavesMap h c = some d} : Finset _) = {c} := by
  have hm := SubOperation.mem_leaves_of_map h (positionMap_levelEq h _)
    (Finset.orderEmbOfFin_mem _ rfl d)
  obtain ⟨c, hc⟩ : ∃ c, (⟨i, l, j, hil, hlj, r⟩ : SubOperation π σ).leaves.orderEmbOfFin rfl c =
      (⟨i', l, j', hil', hlj', r'⟩ : SubOperation π σ).leaves.orderEmbOfFin rfl d :=
    ⟨_, congrArg Subtype.val ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨_, hm⟩)⟩
  refine ⟨c, Finset.ext fun c' => ?_⟩
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), leavesMap_eq_some_iff,
    positionMap_levelEq h, Finset.mem_singleton, Option.some.injEq, ← hc]
  exact (Finset.orderEmbOfFin _ rfl).injective.eq_iff

/-- Where the level stays the leaves keep their order. -/
theorem leavesMap_monotone_levelEq (c c' : Fin _) (d d' : Fin _) (hc : c < c')
    (hd : SubOperation.leavesMap h c = some d) (hd' : SubOperation.leavesMap h c' = some d') :
    d ≤ d' :=
  leavesMap_monotone h (fun a a' b b' hle hb hb' => by
    rw [positionMap_levelEq h] at hb hb'
    exact (Option.some.inj hb).symm.le.trans (hle.trans (Option.some.inj hb').le)) c c' d d' hc hd hd'

end Leaves

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows O n} {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s) {x y : SubOperation π σ}

include hs in
/-- The positions at a point over a part are its leaves. -/
theorem card_section_point (P : PartPoint ω σ x) :
    x.leaves.card = (vertexTuple (s.app _ P.point)).index.card := by
  have h := congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) P.point)
  have h' := congrArg (fun F : ComposableArrows FinPtd.{u + 1} 0 => (F.obj 0).card)
    (h.trans (congrArg ((nerveMap (SubOperation.toFinPtd σ)).app (op ⦋0⦌)) P.fst_point))
  exact h'.symm

/-- The position of a leaf. -/
def leafPosition (P : PartPoint ω σ x) :
    Fin x.leaves.card ≃ Fin (vertexTuple (s.app _ P.point)).index.card :=
  finCongr (card_section_point hs P)

variable {P : PartPoint ω σ x} {Q : PartPoint ω σ y} {e : SSet.Edge P.point Q.point} {f : x ⟶ y}

/-- Along an edge the positions move by the map of leaves. -/
theorem indexHom_eq_leavesMap
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      ComposableArrows.mk₁ f) (c : Fin x.leaves.card) :
    (levelEdgeMap (e.map s)).indexHom (leafPosition hs P c) =
      (SubOperation.leavesMap f c).map (leafPosition hs Q) := by
  have h := congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) e.edge)
  have h₁ : (moduleFamilyToNFin k).app _ (e.map s).edge = ComposableArrows.mk₁
      (show FinPtd.of.{u + 1} x.leaves.card ⟶ FinPtd.of y.leaves.card from
        SubOperation.leavesMap f) :=
    h.trans ((congrArg ((nerveMap (SubOperation.toFinPtd σ)).app (op ⦋1⦌)) he).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have h₂ := (moduleFamilyToNFin_eq (e.map s).edge (congrArg tupleOf (e.map s).src_eq)
    (congrArg tupleOf (e.map s).tgt_eq) (α := (levelEdgeMap (e.map s)).indexHom)
    (indexHom_conj_heq _ _ (moduleEdgeMap (e.map s).edge)).symm).symm.trans h₁
  obtain ⟨hn, hm, hc⟩ := apply_eq_of_mk₁_eq h₂
  exact hc c

/-- The inputs of a position are the leaves over it. -/
theorem fibre_eq_leaves
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      ComposableArrows.mk₁ f) (d : Fin y.leaves.card) :
    fibre (levelEdgeMap (e.map s)).indexHom (leafPosition hs Q d) =
      ({c | SubOperation.leavesMap f c = some d} : Finset (Fin x.leaves.card)).map
        (leafPosition hs P).toEmbedding := by
  ext a
  obtain ⟨c, rfl⟩ := (leafPosition hs P).surjective a
  rw [mem_fibre, indexHom_eq_leavesMap hs he, Finset.mem_map_equiv, Equiv.symm_apply_apply,
    Finset.mem_filter, and_iff_right (Finset.mem_univ _), Option.map_eq_some_iff]
  exact ⟨fun ⟨d', hd, h⟩ => (leafPosition hs Q).injective h ▸ hd, fun h => ⟨d, h, rfl⟩⟩

include hs in
/-- If the leaves keep their order there is no sign. -/
theorem crossing_eq_zero_of_leaves
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      ComposableArrows.mk₁ f)
    (hf : ∀ c c' d d', c < c' → SubOperation.leavesMap f c = some d →
      SubOperation.leavesMap f c' = some d' → d ≤ d')
    (S : Finset (Fin (vertexTuple (s.app _ P.point)).index.card))
    (v : Fin (vertexTuple (s.app _ P.point)).index.card → ℤ) :
    crossing (levelEdgeMap (e.map s)).indexHom S v = 0 := by
  refine crossing_eq_zero v fun a _ b _ => ?_
  obtain ⟨c, rfl⟩ := (leafPosition hs P).surjective a
  obtain ⟨c', rfl⟩ := (leafPosition hs P).surjective b
  rintro ⟨hlt, d, d', hd, hd', h⟩
  rw [indexHom_eq_leavesMap hs he, Option.map_eq_some_iff] at hd hd'
  obtain ⟨i, hi, rfl⟩ := hd
  obtain ⟨i', hi', rfl⟩ := hd'
  exact (hf c c' i i' hlt hi hi').not_gt h

include hs in
/-- **Where the level stays and the algebra is constant a single leaf moves by a
quasi-isomorphism.** -/
theorem isQuasiIsoAt_of_levelEdge [Algebra ℚ k]
    (he : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      ComposableArrows.mk₁ f) (hl : x.level = y.level)
    (hβ : β.app _ ((pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge) =
      (DGAlgebra k).σ 0 (β.app _ P.val))
    {a : Fin (vertexTuple (s.app _ P.point)).index.card}
    {j : Fin (vertexTuple (s.app _ Q.point)).index.card}
    (ha : fibre (levelEdgeMap (e.map s)).indexHom j = {a}) :
    ((levelEdgeMap (e.map s)).maps j).IsQuasiIsoAt a := by
  refine isQuasiIsoAt_of_coCartesian (e.map s) (hs.2 _ ?_) ?_ ha
  · exact (congrArg SubOperation.IsLevelEdge he).mpr hl
  · have h₁ := congrArg Prod.fst
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋1⦌)) e.edge)
    have h₀ := congrArg Prod.fst
      (ConcreteCategory.congr_hom (NatTrans.congr_app hs.1 (op ⦋0⦌)) P.point)
    exact h₁.trans (hβ.trans (congrArg ((DGAlgebra k).σ 0) h₀.symm))

end LanglandsTheory

end
