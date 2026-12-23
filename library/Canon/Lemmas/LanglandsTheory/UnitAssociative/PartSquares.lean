import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftSection
import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SlotInjective

/-!
# Injectivity of moves of the level, from restricted parts

Where the spaces are covariant a point over a part restricts, over a constant algebra, to every
smaller part.  A move of the level at the restricted point that kills no tuple of non-zero classes
gives one at the point, at the leaf that restricts to it.

## Main results

* `LanglandsTheory.exists_restriction`: restrictions of points;
* `LanglandsTheory.isSlotInjective_move`: slot injectivity of moves.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows O n}

/-- A point over a part restricts along a map of parts over a constant algebra. -/
theorem exists_restriction (hW : SSet.leftFibrations (lift ω β)) {x y : SubOperation π σ}
    (g : x ⟶ y) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x)) :
    ∃ (b : W _⦋0⦌) (r : SSet.Edge a b),
      ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj y) ∧
      ω.app _ r.edge = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g) ∧
      β.app _ r.edge = (DGAlgebra k).σ 0 (β.app _ a) := by
  obtain ⟨r, hra, hr⟩ := exists_edge_from hW a
    (ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g),
      (DGAlgebra k).σ 0 (β.app _ a)) (by
    refine Prod.ext ?_ ?_
    · exact (ComposableArrows.ext₀ rfl : (nerve (Operation π)).δ 1
          (ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g)) =
        ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj x)).trans ha.symm
    · exact SSet.δ_comp_σ_succ_apply (S := DGAlgebra k) (i := (0 : Fin 1)) _)
  have hr₁ : ω.app _ r = ComposableArrows.mk₁ ((SubOperation.toOperation σ).map g) :=
    congrArg Prod.fst hr
  refine ⟨W.δ 0 r, SSet.Edge.mk r hra rfl, ?_, hr₁, congrArg Prod.snd hr⟩
  rw [SSet.δ_naturality_apply, hr₁]
  exact ComposableArrows.ext₀ rfl

/-- An edge over the parts is determined by its map of parts and its edge of the space. -/
theorem edge_eq_of_fst_snd {P Q : (partPoints ω σ) _⦋0⦌} {e e' : SSet.Edge P Q}
    (h₁ : (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ e'.edge)
    (h₂ : (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e.edge =
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ e'.edge) : e = e' :=
  SSet.Edge.ext (app_ext_of_isPullback (IsPullback.of_hasPullback _ _) h₁ h₂)

variable {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)
  {i l l' j : Fin (n + 1)} (hil : i ≤ l) (hll : l ≤ l') (hlj : l' ≤ j)
  {r : Fin (π.obj (σ.obj j)).card} {i' j' : Fin (n + 1)} (hil' : i' ≤ l) (hlj' : l' ≤ j')
  {r' : Fin (π.obj (σ.obj j')).card}
  (g : partAtLevel π σ hil (hll.trans hlj) r ⟶ partAtLevel π σ hil' (hll.trans hlj') r')
  (g' : partAtLevel π σ (hil.trans hll) hlj r ⟶ partAtLevel π σ (hil'.trans hll) hlj' r')
  (a : W _⦋0⦌) (ha : ω.app _ a = ComposableArrows.mk₀
    ((SubOperation.toOperation σ).obj (partAtLevel π σ hil (hll.trans hlj) r)))

include hs in
/-- **Slot injectivity of a move of the level comes from the restricted part**: at the restricted
point the move is slot injective at a leaf over which lies a single leaf of the large part. -/
theorem isSlotInjective_move [Algebra ℚ k] (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation σ).obj (partAtLevel π σ hil' (hll.trans hlj') r')))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map g))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (hf : ∀ c c' d d', c < c' → SubOperation.leavesMap (moveHom σ hil hll hlj r) c = some d →
      SubOperation.leavesMap (moveHom σ hil hll hlj r) c' = some d' → d ≤ d')
    {d : Fin (partAtLevel π σ (hil.trans hll) hlj r).leaves.card}
    {d' : Fin (partAtLevel π σ (hil'.trans hll) hlj' r').leaves.card}
    (hd : SubOperation.leavesMap g' d = some d')
    (e : Fin (vertexTuple (s.app _ (pointOf _ a ha).point)).index.card → ℤ)
    (H : ∀ eg : SSet.Edge (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha).point
        (pointOf (partAtLevel π σ hil' (hll.trans hlj') r') b hb).point,
      (pullback.fst (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge =
        ComposableArrows.mk₁ g →
      (pullback.snd (nerveMap (SubOperation.toOperation σ)) ω).app _ eg.edge = ρ.edge →
      IsSlotInjective (levelEdgeMap ((moveEdge hil' hll hlj' r' b hb).map s))
        (leafPosition hs (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb) d')
        fun c => ∑ p ∈ fibre (levelEdgeMap (eg.map s)).indexHom c, e p) :
    IsSlotInjective (levelEdgeMap ((moveEdge hil hll hlj r a ha).map s))
      (leafPosition hs (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) d) e := by
  obtain ⟨ef, eg', eg, ef', eh, hef, hefr, heg, hegr, heg', hegr', hef', hefr', ⟨T⟩, ⟨T'⟩⟩ :=
    exists_levelSquare (moveHom σ hil hll hlj r) g g' (moveHom σ hil' hll hlj' r') ρ.edge
      rfl (toOperation_moveHom σ hil hll hlj r) rfl (toOperation_moveHom σ hil' hll hlj' r') hρ
      (pointOf _ a ha) (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) (pointOf _ b hb)
      (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb)
      (ρ.src_eq.trans (val_pointOf _ a ha).symm)
      (ρ.src_eq.trans (val_pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha).symm)
      (ρ.tgt_eq.trans (val_pointOf _ b hb).symm)
      (ρ.tgt_eq.trans (val_pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb).symm)
  obtain rfl : ef = moveEdge hil hll hlj r a ha := edge_eq_of_fst_snd
    (hef.trans (fst_moveEdge ..).symm) ((hefr.trans (congrArg (W.σ 0) (val_pointOf _ a ha))).trans
      (snd_moveEdge ..).symm)
  obtain rfl : ef' = moveEdge hil' hll hlj' r' b hb := edge_eq_of_fst_snd
    (hef'.trans (fst_moveEdge ..).symm) ((hefr'.trans (congrArg (W.σ 0) (val_pointOf _ b hb))).trans
      (snd_moveEdge ..).symm)
  have hi : fibre (levelEdgeMap (eg'.map s)).indexHom
      (leafPosition hs (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb) d') =
      {leafPosition hs (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) d} := by
    obtain ⟨d₀, hd₀⟩ := exists_leaves_single g' d'
    obtain rfl : d = d₀ :=
      Finset.eq_of_mem_singleton (hd₀.subset (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩))
    rw [fibre_eq_leaves hs heg', hd₀, Finset.map_singleton]
    rfl
  refine isSlotInjective_of_square (T.map s) (T'.map s) hi
    (crossing_eq_zero_of_leaves hs hef hf _ _) (crossing_eq_zero_of_leaves hs heg (leavesMap_monotone_levelEq g) _ _)
    (fun q _ => ?_) (H eg heg hegr)
  obtain ⟨c', rfl⟩ := (leafPosition hs (pointOf (partAtLevel π σ hil' (hll.trans hlj') r') b hb)).surjective q
  obtain ⟨c, hc⟩ := exists_leaves_single g c'

  have hfib : fibre (levelEdgeMap (eg.map s)).indexHom (leafPosition hs _ c') =
      {leafPosition hs (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha) c} := by
    rw [fibre_eq_leaves hs heg, hc, Finset.map_singleton]
    rfl
  refine ⟨_, hfib, isQuasiIsoAt_of_levelEdge hs heg rfl ?_ hfib⟩
  rw [hegr, hρβ, val_pointOf]

end LanglandsTheory

end
