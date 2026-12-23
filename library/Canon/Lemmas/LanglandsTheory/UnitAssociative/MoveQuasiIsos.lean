import Canon.Lemmas.LanglandsTheory.UnitAssociative.OneStepMove
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpectatorMoves

/-!
# Moves by quasi-isomorphisms from the restrictions to single outputs

In a square of edges whose restrictions are quasi-isomorphisms at single inputs, the large move is
one as soon as the small one is.  So where every position of the middle level over the output of a
chain of two operators has one input, the first move at a point is by quasi-isomorphisms at single
inputs as soon as the moves of the first operator at the restrictions to these positions are.

## Main results

* `LanglandsTheory.isQuasiIsoAt_of_comp`, `LanglandsTheory.isQuasiIsoAt_of_square_small`;
* `LanglandsTheory.isQuasiIsoAt_move_restrict`: moves on restricted chains;
* `LanglandsTheory.firstMoveQuasiIso_of_restrictions`: first moves.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

section Modules

variable {k : Type u} [CommRing k] [Algebra ℚ k] {a b c a' a₁ b₁ : (moduleFamily k) _⦋0⦌}
  {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}

omit [Algebra ℚ k] in
/-- The single inputs of the composite of two maps of positions. -/
theorem fibre_eq_singleton_of_comp {A B C : ModuleTuple.{u} k} {F : A ⟶ B} {G : B ⟶ C}
    {H : A ⟶ C} (e : (F ≫ G).indexHom = H.indexHom) {i : Fin A.index.card} {j : Fin B.index.card}
    {l : Fin C.index.card} (hF : fibre F.indexHom j = {i}) (hG : fibre G.indexHom l = {j}) :
    fibre H.indexHom l = {i} := by
  refine Finset.ext fun q => ⟨fun hq => ?_, fun hq => ?_⟩
  · obtain ⟨j', hj', hqj⟩ := (isPreimage_fibre F.indexHom G.indexHom l q).1
      ((congrArg (fibre · l) e).symm.subset hq)
    obtain rfl := Finset.mem_singleton.1 (hG.subset hj')
    exact hF.subset (mem_fibre.2 hqj)
  · obtain rfl := Finset.mem_singleton.1 hq
    exact (congrArg (fibre · l) e).subset ((isPreimage_fibre F.indexHom G.indexHom l q).2
      ⟨j, hG.symm.subset (Finset.mem_singleton_self _),
        mem_fibre.1 (hF.symm.subset (Finset.mem_singleton_self q))⟩)

/-- If two edges are quasi-isomorphisms at single inputs, so is their composite. -/
theorem isQuasiIsoAt_of_comp (T : SSet.Edge.CompStruct f g h)
    {i : Fin (vertexTuple a).index.card} {j : Fin (vertexTuple b).index.card}
    {l : Fin (vertexTuple c).index.card} (hf : fibre (levelEdgeMap f).indexHom j = {i})
    (hg : fibre (levelEdgeMap g).indexHom l = {j}) (hh : fibre (levelEdgeMap h).indexHom l = {i})
    (hfq : ((levelEdgeMap f).maps j).IsQuasiIsoAt i)
    (hgq : ((levelEdgeMap g).maps l).IsQuasiIsoAt j) :
    ((levelEdgeMap h).maps l).IsQuasiIsoAt i := by
  have single : ∀ {A B : ModuleTuple.{u} k} (G : A ⟶ B) {p : Fin A.index.card}
      {q : Fin B.index.card} (hG : fibre G.indexHom q = {p}) {n : ℤ} (z : (A.obj p).carrier)
      (hz : z ∈ (A.obj p).deg n), (G.maps q).single p n z hz = positionHom G hG z :=
    fun G _ _ hG _ z hz => (ModuleTuple.unaryPart_homog G rfl hG z hz).symm
  intro n
  refine ⟨fun y hy => ?_, fun x hx hb => ?_⟩
  · obtain ⟨z, hz, hzy⟩ := (hgq n).1 y hy
    obtain ⟨x, hx, hxz⟩ := (hfq n).1 z hz
    rw [single _ hg] at hzy
    rw [single _ hf] at hxz
    refine ⟨x, hx, ?_⟩
    rw [single _ hh]
    have k₂ := positionHom_mem_boundaries (levelEdgeMap g) hg hxz
    rw [map_sub] at k₂
    simpa using add_mem (sub_mem k₂ (unaryPart_sub_mem_boundaries T hf hg hh hx)) hzy
  · rw [single _ hh] at hb
    refine (hfq n).2 x hx ?_
    rw [single _ hf]
    refine (hgq n).2 _ (positionHom_mem_cycles (levelEdgeMap f) hf hx) ?_
    rw [single _ hg]
    simpa using add_mem (unaryPart_sub_mem_boundaries T hf hg hh hx) hb

/-- **In a square whose restrictions are quasi-isomorphisms at single inputs, the large move is
one if the small one is.** -/
theorem isQuasiIsoAt_of_square_small {g' : SSet.Edge b c} {g : SSet.Edge a a'}
    {f' : SSet.Edge a' c} (T : SSet.Edge.CompStruct f g' h) (T' : SSet.Edge.CompStruct g f' h)
    {p p' : Fin (vertexTuple a).index.card} {i : Fin (vertexTuple b).index.card}
    {d : Fin (vertexTuple a').index.card} {j : Fin (vertexTuple c).index.card}
    (hf : fibre (levelEdgeMap f).indexHom i = {p})
    (hg' : fibre (levelEdgeMap g').indexHom j = {i})
    (hg : fibre (levelEdgeMap g).indexHom d = {p'})
    (hf' : fibre (levelEdgeMap f').indexHom j = {d})
    (hg'q : ((levelEdgeMap g').maps j).IsQuasiIsoAt i)
    (hgq : ((levelEdgeMap g).maps d).IsQuasiIsoAt p')
    (hf'q : ((levelEdgeMap f').maps j).IsQuasiIsoAt d) :
    ((levelEdgeMap f).maps i).IsQuasiIsoAt p := by
  have hh := fibre_eq_singleton_of_comp (levelEdgeMap_comp_indexHom T) hf hg'
  obtain rfl : p' = p := Finset.singleton_injective
    ((fibre_eq_singleton_of_comp (levelEdgeMap_comp_indexHom T') hg hf').symm.trans hh)
  exact isQuasiIsoAt_of_comp_right T hf hg' hh hg'q (isQuasiIsoAt_of_comp T' hg hf' hh hgq hf'q)

omit [Algebra ℚ k] in
/-- Being a quasi-isomorphism at every single input depends on the edge alone. -/
theorem forall_isQuasiIsoAt_of_edge_eq (ea : a₁ = a) (eb : b₁ = b) {f₁ : SSet.Edge a₁ b₁}
    (he : f₁.edge = f.edge)
    (H : ∀ p j, fibre (levelEdgeMap f).indexHom j = {p} →
      ((levelEdgeMap f).maps j).IsQuasiIsoAt p) :
    ∀ p j, fibre (levelEdgeMap f₁).indexHom j = {p} →
      ((levelEdgeMap f₁).maps j).IsQuasiIsoAt p := by
  subst ea eb
  obtain rfl : f₁ = f := SSet.Edge.ext he
  exact H

end Modules

section Family

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k}
  (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- A move on a chain is by quasi-isomorphisms at single inputs if that on a restricted chain
is. -/
theorem isQuasiIsoAt_move_restrict {n : ℕ} {σ : ComposableArrows O n} {τ : ComposableArrows O 1}
    {θ : Fin 2 →o Fin (n + 1)} (h : σ.whiskerLeft θ.monotone.functor = τ)
    {i j : Fin (n + 1)} (hi : θ 0 = i) (hj : θ 1 = j) (hij : i ≤ j)
    {r : Fin (π.obj (σ.obj j)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (le_refl i) hij r)))
    (H : ∀ ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
        (partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀)),
      ∀ p d, fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₀ a ha₀).map
          (sectionAt F hF τ))).indexHom d = {p} →
        ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₀ a ha₀).map
          (sectionAt F hF τ))).maps d).IsQuasiIsoAt p) :
    ∀ p d, fibre (levelEdgeMap ((moveEdge (le_refl i) hij (le_refl j) r a ha).map
        (sectionAt F hF σ))).indexHom d = {p} →
      ((levelEdgeMap ((moveEdge (le_refl i) hij (le_refl j) r a ha).map
        (sectionAt F hF σ))).maps d).IsQuasiIsoAt p := by
  have ha₀ := ha.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq h
    (x := partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀) hi.symm hi.symm hj.symm hr))
  refine forall_isQuasiIsoAt_of_edge_eq
    (sectionAt_point_eq F hF h hi.symm hi.symm hj.symm hr
      (pointOf (partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀) a ha₀)
      (pointOf (partAtLevel π σ (le_refl i) hij r) a ha)
      ((val_pointOf ..).trans (val_pointOf ..).symm))
    (sectionAt_point_eq F hF h hi.symm hj.symm hj.symm hr
      (pointOf (partAtLevel π τ (Fin.zero_le 1) le_rfl r₀) a ha₀)
      (pointOf (partAtLevel π σ hij le_rfl r) a ha) ((val_pointOf ..).trans (val_pointOf ..).symm))
    ?_ (H ha₀)
  exact sectionAt_edge_eq F hF h hi.symm hi.symm hj.symm hr hi.symm hj.symm hj.symm hr
    (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ha₀).edge
    (moveEdge (le_refl i) hij (le_refl j) r a ha).edge (fst_moveEdge ..) (fst_moveEdge ..)
    ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)

variable [Algebra ℚ k] {σ : ComposableArrows O 2} {r : Fin (π.obj (σ.obj 2)).card}

/-- **The first move from the moves at the restrictions.**  If each position of the middle level
over the output has one input and the moves of the first operator at the restrictions to these
positions are quasi-isomorphisms at single inputs, so is the first move. -/
theorem firstMoveQuasiIso_of_restrictions (hW : SSet.leftFibrations (lift ω β))
    (hone : ∀ r₁, positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r →
      ∃! x, positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) x = some r₁)
    (H : ∀ r₁, positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r →
      ∀ (b : W _⦋0⦌) (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
        (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₁))),
      ∀ p d, fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b hb).map
          (sectionAt F hF σ))).indexHom d = {p} →
        ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b hb).map
          (sectionAt F hF σ))).maps d).IsQuasiIsoAt p)
    (a : W _⦋0⦌) (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r))) :
    FirstMoveQuasiIso F hF r a ha := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  intro p
  obtain ⟨c, rfl⟩ := (leafPosition hs _).surjective p
  let r₁ := (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _)
    r).leaves.orderEmbOfFin rfl c
  have hkeep : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r :=
    SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl c)
  obtain ⟨b, ρ, hb, hρ, hρβ⟩ :=
    exists_restriction hW (dropLast hkeep (Fin.zero_le (1 : Fin 3))) a ha
  obtain ⟨ef, eg', eg, ef', eh, hef, hefr, heg, hegr, heg', hegr', hef', hefr', ⟨T⟩, ⟨T'⟩⟩ :=
    exists_levelSquare (moveHom σ (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r)
      (dropLast hkeep (Fin.zero_le (1 : Fin 3))) (dropLast hkeep (le_refl (1 : Fin 3)))
      (moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁) ρ.edge
      rfl (toOperation_moveHom σ (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r) rfl
      (toOperation_moveHom σ (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁) hρ
      (pointOf _ a ha)
      (pointOf (partAtLevel π σ (Fin.zero_le 1) (Fin.le_last 1) r) a ha) (pointOf _ b hb)
      (pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r₁) b hb)
      (ρ.src_eq.trans (val_pointOf _ a ha).symm)
      (ρ.src_eq.trans
        (val_pointOf (partAtLevel π σ (Fin.zero_le 1) (Fin.le_last 1) r) a ha).symm)
      (ρ.tgt_eq.trans (val_pointOf _ b hb).symm)
      (ρ.tgt_eq.trans (val_pointOf (partAtLevel π σ (Fin.zero_le 1) (le_refl 1) r₁) b hb).symm)
  obtain rfl : ef = moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r a ha :=
    edge_eq_of_fst_snd (hef.trans (fst_moveEdge ..).symm)
      ((hefr.trans (congrArg (W.σ 0) (val_pointOf _ a ha))).trans (snd_moveEdge ..).symm)
  obtain rfl : ef' = moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b hb :=
    edge_eq_of_fst_snd (hef'.trans (fst_moveEdge ..).symm)
      ((hefr'.trans (congrArg (W.σ 0) (val_pointOf _ b hb))).trans (snd_moveEdge ..).symm)
  have hm₁ : r₁ ∈ (partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
      r₁).leaves := by
    rw [SubOperation.mem_leaves, show σ.map (homOfLE (le_refl (1 : Fin 3))) = 𝟙 _ from σ.map_id _,
      positionMap_id]
  let d := ((partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
    r₁).leaves.orderIsoOfFin rfl).symm ⟨r₁, hm₁⟩
  have hd : (partAtLevel π σ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl
      r₁).leaves.orderEmbOfFin rfl d = r₁ :=
    congrArg Subtype.val ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨r₁, hm₁⟩)
  obtain ⟨c', hc'⟩ := exists_leaves_single (dropLast hkeep (le_refl (1 : Fin 3))) d
  obtain rfl : c = c' := by
    have hcd : SubOperation.leavesMap (dropLast hkeep (le_refl (1 : Fin 3))) c = some d :=
      (leavesMap_eq_some_iff _).2
        ((positionMap_levelEq (dropLast hkeep (le_refl (1 : Fin 3))) _).trans
          (congrArg some hd.symm))
    simpa [hcd] using Finset.ext_iff.1 hc' c
  have hg' : fibre (levelEdgeMap (eg'.map (sectionAt F hF σ))).indexHom (leafPosition hs _ d) =
      {leafPosition hs _ c} :=
    (fibre_eq_leaves hs heg' d).trans
      ((congrArg (Finset.map _) hc').trans (Finset.map_singleton _ _))
  obtain ⟨x, hx, hux⟩ := hone r₁ hkeep
  have hsub : ∀ z, positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) z = some r₁ → z = x :=
    hux
  have hmb : x ∈ (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₁).leaves :=
    SubOperation.mem_leaves.2 hx
  have hma : x ∈ (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r).leaves := by
    refine SubOperation.mem_leaves.2 ?_
    rw [← SubOperation.map_map (σ := σ) (Fin.zero_le (1 : Fin 3)) (Fin.le_last 1), positionMap_comp,
      Option.bind_eq_some_iff]
    exact ⟨r₁, hx, hkeep⟩
  let e := ((partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _)
    r₁).leaves.orderIsoOfFin rfl).symm ⟨x, hmb⟩
  let v := ((partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _)
    r).leaves.orderIsoOfFin rfl).symm ⟨x, hma⟩
  have hf' : fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b hb).map
      (sectionAt F hF σ))).indexHom (leafPosition hs _ d) = {leafPosition hs _ e} := by
    refine (fibre_eq_leaves hs (fst_moveEdge ..) d).trans
      ((congrArg (Finset.map _) ?_).trans (Finset.map_singleton _ _))
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (leavesMap_eq_some_iff _).2 ?_⟩, fun e' he' =>
        (Finset.orderEmbOfFin _ rfl).injective ((hsub _ ?_).trans (congrArg Subtype.val
          ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨x, hmb⟩)).symm)⟩
    · exact ((congrArg _ (congrArg Subtype.val
        ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨x, hmb⟩))).trans hx).trans
          (congrArg some hd.symm)
    · exact ((leavesMap_eq_some_iff _).1 (Finset.mem_filter.1 he').2).trans (congrArg some hd)
  have hf : fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r a
      ha).map (sectionAt F hF σ))).indexHom (leafPosition hs _ c) = {leafPosition hs _ v} := by
    refine (fibre_eq_leaves hs (fst_moveEdge ..) c).trans
      ((congrArg (Finset.map _) ?_).trans (Finset.map_singleton _ _))
    refine Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (leavesMap_eq_some_iff _).2 ?_⟩, fun v' hv' =>
        (Finset.orderEmbOfFin _ rfl).injective ((hsub _ ?_).trans (congrArg Subtype.val
          ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨x, hma⟩)).symm)⟩
    · exact (congrArg _ (congrArg Subtype.val
        ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨x, hma⟩))).trans hx
    · exact (leavesMap_eq_some_iff _).1 (Finset.mem_filter.1 hv').2
  obtain ⟨w, hw⟩ := exists_leaves_single (dropLast hkeep (Fin.zero_le (1 : Fin 3))) e
  have hg : fibre (levelEdgeMap (eg.map (sectionAt F hF σ))).indexHom (leafPosition hs _ e) =
      {leafPosition hs _ w} :=
    (fibre_eq_leaves hs heg e).trans
      ((congrArg (Finset.map _) hw).trans (Finset.map_singleton _ _))
  refine ⟨_, hf, isQuasiIsoAt_of_square_small (T.map _) (T'.map _) hf hg' hg hf'
    (isQuasiIsoAt_of_levelEdge hs heg' rfl ?_ hg') (isQuasiIsoAt_of_levelEdge hs heg rfl ?_ hg)
    (H r₁ hkeep b hb _ _ hf')⟩
  · rw [hegr', hρβ]
    exact congrArg _ (congrArg _ (val_pointOf ..).symm)
  · rw [hegr, hρβ]
    exact congrArg _ (congrArg _ (val_pointOf ..).symm)

end Family

end LanglandsTheory

end
