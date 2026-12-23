import Canon.Lemmas.LanglandsTheory.UnitAssociative.Bracketings
import Canon.Lemmas.LanglandsTheory.UnitAssociative.StepOperations

/-!
# Moves with spectators

If some outputs of the first operator of a chain are forgotten by the second, the composite is
also a selection of inputs followed by the operator at the remaining output.  Where the selection
moves by quasi-isomorphisms, slot injectivity of the operator at a restriction of a point gives
that of the move of the first operator at the point.  So a convolution of some steps of many is
slot injective at an output as soon as that of these steps alone is.

## Main definitions and results

* `LanglandsTheory.forall_isSlotInjective_move_of_selection`: the general statement;
* `LanglandsTheory.UnitAssociative.selectSteps`: the selection of steps;
* `LanglandsTheory.UnitAssociative.forall_isSlotInjective_move_spectator`: steps with spectators.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry DerivedGeometry.Koszul

namespace LanglandsTheory

section Modules

variable {k : Type u} [CommRing k] {A B : ModuleTuple.{u} k}

/-- Slot injectivity only reads the degrees at the inputs of the position. -/
theorem isSlotInjective_of_eqOn {G : A ⟶ B} {j : Fin B.index.card}
    {e e' : Fin A.index.card → ℤ} (h : ∀ c ∈ fibre G.indexHom j, e c = e' c)
    (H : IsSlotInjective G j e') : IsSlotInjective G j e := by
  intro x hx
  let x' : ∀ c, (A.obj c).cycles (e' c) := fun c =>
    if hc : e c = e' c then hc ▸ x c else 0
  have key : ∀ c ∈ fibre G.indexHom j, cycleTuple x' c = cycleTuple x c := fun c hc => by
    refine DGModule.Homog.ext (h c hc).symm ?_
    simp only [x', dif_pos (h c hc)]
    generalize h c hc = hh
    generalize e' c = t at hh
    subst hh
    rfl
  have hx' : (G.maps j).toFun (cycleTuple x') ∈
      (B.obj j).boundaries (∑ c ∈ fibre G.indexHom j, e' c) := by
    rw [(G.maps j).congr' key, ← Finset.sum_congr rfl h]
    exact hx
  obtain ⟨c, hc, hcb⟩ := H x' hx'
  refine ⟨c, hc, ?_⟩
  have hv : (x' c).1 = (x c).1 := congrArg DGModule.Homog.val (key c hc)
  exact (congrArg₂ (fun n v => v ∈ (A.obj c).boundaries n) (h c hc).symm hv).mp hcb

/-- Tuples of cycles lift through quasi-isomorphisms at single inputs up to boundaries. -/
theorem exists_lift_cycles {G : A ⟶ B} {S : Finset (Fin B.index.card)}
    (hS : ∀ d ∈ S, ∃ p, fibre G.indexHom d = {p} ∧ (G.maps d).IsQuasiIsoAt p) {q : ℤ}
    (x' : ∀ d, (B.obj d).cycles (∑ _p ∈ fibre G.indexHom d, q)) :
    ∃ x : ∀ p, (A.obj p).cycles q, ∀ d ∈ S,
      (G.maps d).toFun (cycleTuple x) - (x' d).1 ∈
        (B.obj d).boundaries (∑ _p ∈ fibre G.indexHom d, q) := by
  classical
  have lift : ∀ p, ∃ y : (A.obj p).cycles q, ∀ d ∈ S, ∀ hp : fibre G.indexHom d = {p},
      positionHom G hp y.1 - (x' d).1 ∈ (B.obj d).boundaries (∑ _p ∈ fibre G.indexHom d, q) := by
    intro p
    by_cases hp : ∃ d ∈ S, fibre G.indexHom d = {p}
    · obtain ⟨d, hd, hdp⟩ := hp
      obtain ⟨p', hp', hq⟩ := hS d hd
      obtain rfl : p = p' := Finset.singleton_injective (hdp.symm.trans hp')
      have hn : ∑ _p ∈ fibre G.indexHom d, q = q := by rw [hdp, Finset.sum_singleton]
      obtain ⟨y, hy, hyx⟩ := (hq q).1 (x' d).1
        ((congrArg (fun n => (x' d).1 ∈ (B.obj d).cycles n) hn).mp (x' d).2)
      refine ⟨⟨y, hy⟩, fun d' _ hd'p => ?_⟩
      obtain rfl : d' = d := Option.some_injective _
        ((mem_fibre.1 (hd'p.symm.subset (Finset.mem_singleton_self p))).symm.trans
          (mem_fibre.1 (hdp.symm.subset (Finset.mem_singleton_self p))))
      have hv : (G.maps d').single p q y hy.1 = positionHom G hd'p y :=
        (positionHom_spec _ hd'p _).trans (by simp [DGModule.slot])
      exact (congrArg₂ (fun n v => v - (x' d').1 ∈ (B.obj d').boundaries n) hn.symm hv).mp hyx
    · exact ⟨0, fun d hd hdp => (hp ⟨d, hd, hdp⟩).elim⟩
  choose x hx using lift
  refine ⟨x, fun d hd => ?_⟩
  obtain ⟨p, hp, -⟩ := hS d hd
  exact (congrArg (· - _ ∈ _) (positionHom_spec _ hp _)).mpr (hx p d hd hp)

variable [Algebra ℚ k] {a b c a' a₁ b₁ c₁ : (moduleFamily k) _⦋0⦌}

omit [Algebra ℚ k] in
/-- Slot injectivity at all positions depends on the edge alone. -/
theorem forall_isSlotInjective_of_edge_eq (ea : a₁ = a) (eb : b₁ = b) {f : SSet.Edge a b}
    {f₁ : SSet.Edge a₁ b₁} (he : f₁.edge = f.edge) {q : ℤ}
    (H : ∀ i, IsSlotInjective (levelEdgeMap f) i fun _ => q) :
    ∀ i, IsSlotInjective (levelEdgeMap f₁) i fun _ => q := by
  subst ea eb
  obtain rfl : f₁ = f := SSet.Edge.ext he
  exact H

/-- **Slot injectivity passes from a large part to a small one.**  In a square of edges whose
restrictions are quasi-isomorphisms at single inputs, if the large move is slot injective so is
the small one. -/
theorem isSlotInjective_of_square_large {f : SSet.Edge a b} {g' : SSet.Edge b c}
    {g : SSet.Edge a a'} {f' : SSet.Edge a' c} {h : SSet.Edge a c}
    (T : SSet.Edge.CompStruct f g' h) (T' : SSet.Edge.CompStruct g f' h) {q : ℤ}
    {i : Fin (vertexTuple b).index.card} {j : Fin (vertexTuple c).index.card}
    (hi : fibre (levelEdgeMap g').indexHom j = {i})
    (hi' : ((levelEdgeMap g').maps j).IsQuasiIsoAt i)
    (hf₀ : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
    (hg₀ : ∀ S v, crossing (levelEdgeMap g).indexHom S v = 0)
    (hg : ∀ d ∈ fibre (levelEdgeMap f').indexHom j, ∃ p,
      fibre (levelEdgeMap g).indexHom d = {p} ∧ ((levelEdgeMap g).maps d).IsQuasiIsoAt p)
    (H : IsSlotInjective (levelEdgeMap f) i fun _ => q) :
    IsSlotInjective (levelEdgeMap f') j fun _ => q := by
  have hT := levelEdgeMap_comp_indexHom T
  have hT' := levelEdgeMap_comp_indexHom T'
  have he : ∀ d ∈ fibre (levelEdgeMap f').indexHom j,
      q = ∑ _p ∈ fibre (levelEdgeMap g).indexHom d, q := fun d hd => by
    obtain ⟨p, hp, -⟩ := hg d hd
    rw [hp, Finset.sum_singleton]
  refine isSlotInjective_of_eqOn he ?_
  intro x' hx'
  obtain ⟨x, hx⟩ := exists_lift_cycles hg x'
  have hgx : ((levelEdgeMap f').maps j).toFun (cycleTuple (valueCycles (levelEdgeMap g) x)) ∈
      ((vertexTuple c).obj j).boundaries (∑ d ∈ fibre (levelEdgeMap f').indexHom j,
        ∑ _p ∈ fibre (levelEdgeMap g).indexHom d, q) :=
    (congrArg (· ∈ _) (sub_add_cancel _ _)).mp
      (add_mem (toFun_sub_mem_boundaries (levelEdgeMap f') j x' (valueCycles (levelEdgeMap g) x) hx)
        hx')
  have key := values_sub_mem_boundaries T T' j (e := fun _ => q) (hf₀ _ _) (hg₀ _ _) x
  rw [← sum_values hT' (fun _ => q) j] at key
  have hbig : ((levelEdgeMap g').maps j).toFun (cycleTuple (valueCycles (levelEdgeMap f) x)) ∈
      ((vertexTuple c).obj j).boundaries
        (∑ d ∈ fibre (levelEdgeMap g').indexHom j,
          ∑ _p ∈ fibre (levelEdgeMap f).indexHom d, q) := by
    rw [sum_values hT (fun _ => q) j, ← sum_values hT' (fun _ => q) j]
    exact (congrArg (· ∈ _) (sub_add_cancel _ _)).mp (add_mem key hgx)
  have hfx := mem_boundaries_of_value (e := fun d => ∑ _p ∈ fibre (levelEdgeMap f).indexHom d, q)
    hi hi' (valueCycles (levelEdgeMap f) x) hbig
  obtain ⟨p, hp, hpb⟩ := H x hfx
  have hpj := mem_fibre_of_values hT (hi.symm.subset (Finset.mem_singleton_self i)) hp
  obtain ⟨d, hd, hdp⟩ := (isPreimage_fibre _ _ j p).1 (hT'.symm ▸ hpj)
  obtain ⟨p', hp', -⟩ := hg d hd
  obtain rfl : p = p' := Finset.eq_of_mem_singleton (hp'.subset (mem_fibre.2 hdp))
  refine ⟨d, hd, ?_⟩
  have himg : ((levelEdgeMap g).maps d).toFun (cycleTuple x) ∈ ((vertexTuple a').obj d).boundaries
      (∑ _p ∈ fibre (levelEdgeMap g).indexHom d, q) := by
    rw [positionHom_spec _ hp', ← he d hd]
    exact positionHom_mem_boundaries _ hp' hpb
  exact (congrArg (· ∈ _) (sub_sub_cancel _ _)).mp (sub_mem himg (hx d hd))

/-- Slot injectivity from a second factorisation with the same long edge. -/
theorem isSlotInjective_of_composites {f : SSet.Edge a b} {g : SSet.Edge b c} {h : SSet.Edge a c}
    {f₁ : SSet.Edge a₁ b₁} {g₁ : SSet.Edge b₁ c₁} {h₁ : SSet.Edge a₁ c₁}
    (T : SSet.Edge.CompStruct f g h) (T₁ : SSet.Edge.CompStruct f₁ g₁ h₁) (ea : a₁ = a)
    (ec : c₁ = c) (hh : h₁.edge = h.edge) {i : Fin (vertexTuple b).index.card}
    {j : Fin (vertexTuple c).index.card} {j₁ : Fin (vertexTuple c₁).index.card}
    (hj : (j₁ : ℕ) = j) (hi : fibre (levelEdgeMap g).indexHom j = {i})
    (hf₀ : ∀ S v, crossing (levelEdgeMap f).indexHom S v = 0)
    (hf₁ : ∀ S v, crossing (levelEdgeMap f₁).indexHom S v = 0) {q : ℤ}
    (hq : ∀ d ∈ fibre (levelEdgeMap g₁).indexHom j₁, ∃ p,
      fibre (levelEdgeMap f₁).indexHom d = {p} ∧ ((levelEdgeMap f₁).maps d).IsQuasiIsoAt p)
    (H : IsSlotInjective (levelEdgeMap g₁) j₁ fun _ => q) :
    IsSlotInjective (levelEdgeMap f) i fun _ => q := by
  subst ea ec
  obtain rfl : h₁ = h := SSet.Edge.ext hh
  obtain rfl : j₁ = j := Fin.ext hj
  refine isSlotInjective_of_square T T₁ hi (hf₀ _ _) (hf₁ _ _) hq
    (isSlotInjective_of_eqOn (fun d hd => ?_) H)
  obtain ⟨p, hp, -⟩ := hq d hd
  simp [hp]

end Modules

section Family

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] {β : W ⟶ DGAlgebra k} {n : ℕ}
  {σ : ComposableArrows O n}

/-- A move to the level of the output takes every leaf there. -/
theorem exists_leavesMap_move {i l j : Fin (n + 1)} (hil : i ≤ l) (hlj : l ≤ j)
    {r : Fin (π.obj (σ.obj j)).card} (c : Fin (partAtLevel π σ hil hlj r).leaves.card) :
    ∃ d, SubOperation.leavesMap (moveHom σ hil hlj (le_refl j) r) c = some d := by
  have hm : r ∈ (partAtLevel π σ (hil.trans hlj) le_rfl r).leaves := by
    rw [SubOperation.mem_leaves, show σ.map (homOfLE (le_refl j)) = 𝟙 _ from σ.map_id _,
      positionMap_id]
  refine ⟨((partAtLevel π σ (hil.trans hlj) le_rfl r).leaves.orderIsoOfFin rfl).symm ⟨r, hm⟩,
    (leavesMap_eq_some_iff _).2 ?_⟩
  exact (SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl c)).trans
    (congrArg some (congrArg Subtype.val
      ((Finset.orderIsoOfFin _ rfl).apply_symm_apply ⟨r, hm⟩)).symm)

variable (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

/-- The first move of a chain of two operators at a point is by quasi-isomorphisms at single
inputs. -/
abbrev FirstMoveQuasiIso {σ : ComposableArrows O 2} (r : Fin (π.obj (σ.obj 2)).card) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r))) : Prop :=
  ∀ d, ∃ p, fibre (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r a
      ha).map (sectionAt F hF σ))).indexHom d = {p} ∧
    ((levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r a
      ha).map (sectionAt F hF σ))).maps d).IsQuasiIsoAt p

/-- A move on a restricted chain is slot injective if that on the chain is. -/
theorem forall_isSlotInjective_move_restrict {τ : ComposableArrows O 1}
    {θ : Fin 2 →o Fin (n + 1)} (h : σ.whiskerLeft θ.monotone.functor = τ)
    {i j : Fin (n + 1)} (hi : θ 0 = i) (hj : θ 1 = j) (hij : i ≤ j)
    {r : Fin (π.obj (σ.obj j)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀) (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (le_refl i) hij r)))
    (ha₀ : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj
      (partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀))) (q : ℤ) :
    (∀ p, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl i) hij (le_refl j) r a ha).map
      (sectionAt F hF σ))) p fun _ => q) ↔
    ∀ p, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₀ a
      ha₀).map (sectionAt F hF τ))) p fun _ => q := by
  have e₀ := sectionAt_point_eq F hF h hi.symm hi.symm hj.symm hr
    (pointOf (partAtLevel π τ (le_refl 0) (Fin.zero_le 1) r₀) a ha₀)
    (pointOf (partAtLevel π σ (le_refl i) hij r) a ha)
    ((val_pointOf ..).trans (val_pointOf ..).symm)
  have e₁ := sectionAt_point_eq F hF h hi.symm hj.symm hj.symm hr
    (pointOf (partAtLevel π τ (Fin.zero_le 1) le_rfl r₀) a ha₀)
    (pointOf (partAtLevel π σ hij le_rfl r) a ha) ((val_pointOf ..).trans (val_pointOf ..).symm)
  have he := sectionAt_edge_eq F hF h hi.symm hi.symm hj.symm hr hi.symm hj.symm hj.symm hr
    (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ha₀).edge
    (moveEdge (le_refl i) hij (le_refl j) r a ha).edge (fst_moveEdge ..) (fst_moveEdge ..)
    ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)
  constructor <;> intro H
  · refine forall_isSlotInjective_of_edge_eq e₀.symm e₁.symm ?_ H
    exact he.symm
  · refine forall_isSlotInjective_of_edge_eq e₀ e₁ ?_ H
    exact he

variable [Algebra ℚ k] {s : partPoints ω σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection ω β (moduleFamilyProj k) σ s)
  {i l l' j : Fin (n + 1)} (hil : i ≤ l) (hll : l ≤ l') (hlj : l' ≤ j)
  {r : Fin (π.obj (σ.obj j)).card} {i' j' : Fin (n + 1)} (hil' : i' ≤ l) (hlj' : l' ≤ j')
  {r' : Fin (π.obj (σ.obj j')).card}
  (g : partAtLevel π σ hil (hll.trans hlj) r ⟶ partAtLevel π σ hil' (hll.trans hlj') r')
  (g' : partAtLevel π σ (hil.trans hll) hlj r ⟶ partAtLevel π σ (hil'.trans hll) hlj' r')

include hs g' in
/-- **Slot injectivity of a move of the level at a point passes to a restriction of it.** -/
theorem forall_isSlotInjective_move_small (a b : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation σ).obj (partAtLevel π σ hil (hll.trans hlj) r)))
    (hb : ω.app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation σ).obj (partAtLevel π σ hil' (hll.trans hlj') r')))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map g))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a))
    (hf : ∀ c c' d d', c < c' → SubOperation.leavesMap (moveHom σ hil hll hlj r) c = some d →
      SubOperation.leavesMap (moveHom σ hil hll hlj r) c' = some d' → d ≤ d') (q : ℤ)
    (H : ∀ p, IsSlotInjective (levelEdgeMap ((moveEdge hil hll hlj r a ha).map s)) p fun _ => q)
    (p : Fin (vertexTuple (s.app _ (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b
      hb).point)).index.card) :
    IsSlotInjective (levelEdgeMap ((moveEdge hil' hll hlj' r' b hb).map s)) p fun _ => q := by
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
  obtain ⟨d', rfl⟩ := (leafPosition hs _).surjective p
  obtain ⟨d, hd⟩ := exists_leaves_single g' d'
  have hi : fibre (levelEdgeMap (eg'.map s)).indexHom
      (leafPosition hs (pointOf (partAtLevel π σ (hil'.trans hll) hlj' r') b hb) d') =
      {leafPosition hs (pointOf (partAtLevel π σ (hil.trans hll) hlj r) a ha) d} := by
    rw [fibre_eq_leaves hs heg', hd, Finset.map_singleton]
    rfl
  refine isSlotInjective_of_square_large (T.map s) (T'.map s) hi
    (isQuasiIsoAt_of_levelEdge hs heg' rfl ?_ hi) (crossing_eq_zero_of_leaves hs hef hf)
    (crossing_eq_zero_of_leaves hs heg (leavesMap_monotone_levelEq g)) (fun d _ => ?_) (H _)
  · rw [hegr', hρβ]
    exact congrArg _ (congrArg _ (val_pointOf ..).symm)
  obtain ⟨u, rfl⟩ := (leafPosition hs _).surjective d
  obtain ⟨v, hv⟩ := exists_leaves_single g u
  have hfib : fibre (levelEdgeMap (eg.map s)).indexHom (leafPosition hs _ u) =
      {leafPosition hs (pointOf (partAtLevel π σ hil (hll.trans hlj) r) a ha) v} := by
    rw [fibre_eq_leaves hs heg, hv, Finset.map_singleton]
    rfl
  refine ⟨_, hfib, isQuasiIsoAt_of_levelEdge hs heg rfl ?_ hfib⟩
  rw [hegr, hρβ]
  exact congrArg _ (congrArg _ (val_pointOf ..).symm)

end Family

section Composite

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {k : Type u} [CommRing k] [Algebra ℚ k] {β : W ⟶ DGAlgebra k}
  (F : nerve O ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)
  {σ σ' : ComposableArrows O 2} {τ : ComposableArrows O 1} {θ : Fin 2 →o Fin 3} (hθ₀ : θ 0 = 0)
  (hθ₁ : θ 1 = 2) (h : σ.whiskerLeft θ.monotone.functor = τ)
  (h' : σ'.whiskerLeft θ.monotone.functor = τ) {r : Fin (π.obj (σ.obj 2)).card}
  {r' : Fin (π.obj (σ'.obj 2)).card} {r₀ : Fin (π.obj (τ.obj 1)).card} (hr : r ≍ r₀)
  (hr' : r' ≍ r₀)
  (hone : (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r).leaves.card
    = 1)
  (hm : ∀ a a' c c', a ≤ a' → positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a = some c →
    positionMap π (σ.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a' = some c' → c ≤ c')
  (hm' : ∀ a a' c c', a ≤ a' →
    positionMap π (σ'.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a = some c →
    positionMap π (σ'.map (homOfLE (Fin.zero_le (1 : Fin 3)))) a' = some c' → c ≤ c')

include hθ₀ hθ₁ h h' hr hr' hone hm hm' in
/-- **Slot injectivity of a first operator from a second chain with the same composite**, whose
first move is a quasi-isomorphism at single inputs and whose second is slot injective. -/
theorem forall_isSlotInjective_move_of_composite (a : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (ha' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r'))) (q : ℤ)
    (hq : FirstMoveQuasiIso F hF r' a ha')
    (H : ∀ p, IsSlotInjective (levelEdgeMap ((moveEdge (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2)
      r' a ha').map (sectionAt F hF σ'))) p fun _ => q)
    (p : Fin (vertexTuple ((sectionAt F hF σ).app _ (pointOf
      (partAtLevel π σ (i := 0) (l := 1) (j := 2) (Fin.zero_le _) (Fin.le_last _) r) a
        ha).point)).index.card) :
    IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) r a
      ha).map (sectionAt F hF σ))) p fun _ => q := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  have hs' := isCorrespondenceSection_sectionAt F hF σ'
  obtain ⟨T⟩ := nonempty_compStruct_moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 1) r a
    (Fin.le_last 1) (le_refl (2 : Fin 3)) ha
  obtain ⟨T'⟩ := nonempty_compStruct_moveEdge (le_refl (0 : Fin 3)) (Fin.zero_le 1) r' a
    (Fin.le_last 1) (le_refl (2 : Fin 3)) ha'
  let xa := partAtLevel π τ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₀
  let xc := partAtLevel π τ (i := 0) (l := 1) (j := 1) (Fin.zero_le _) le_rfl r₀
  have ga : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation τ).obj xa) :=
    ha.trans (congrArg _ (toOperation_obj_eq h hθ₀.symm hθ₀.symm hθ₁.symm hr))
  obtain ⟨c, rfl⟩ := (leafPosition hs _).surjective p
  obtain ⟨d, hd⟩ := exists_leavesMap_move (Fin.zero_le (1 : Fin 3)) (Fin.le_last 1) (r := r) c
  have hi : fibre (levelEdgeMap ((moveEdge (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) r a ha).map
      (sectionAt F hF σ))).indexHom (leafPosition hs _ d) = {leafPosition hs _ c} := by
    refine (fibre_eq_leaves hs (fst_moveEdge ..) d).trans
      ((congrArg (Finset.map _) ?_).trans (Finset.map_singleton _ _))
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩,
      fun c' _ => (Fin.subsingleton_iff_le_one.2 hone.le).elim c' c⟩
  have hcard : (partAtLevel π σ' (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r').leaves.card =
      (partAtLevel π σ (i := 0) (l := 2) (j := 2) (Fin.zero_le _) le_rfl r).leaves.card :=
    (card_leaves_last _).trans (card_leaves_last _).symm
  refine isSlotInjective_of_composites (T.map _) (T'.map _) ?_ ?_ ?_
    (j := leafPosition hs _ d) (j₁ := leafPosition hs' _ (Fin.cast hcard.symm d)) rfl hi
    (crossing_eq_zero_of_leaves hs (fst_moveEdge ..) (leavesMap_monotone _ hm))
    (crossing_eq_zero_of_leaves hs' (fst_moveEdge ..) (leavesMap_monotone _ hm'))
    (fun d' _ => hq d') (H _)
  · exact (sectionAt_point_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' (pointOf xa a ga) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr (pointOf xa a ga) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_point_eq F hF h' hθ₀.symm hθ₁.symm hθ₁.symm hr' (pointOf xc a ga) _
      ((val_pointOf ..).trans (val_pointOf ..).symm)).trans
      (sectionAt_point_eq F hF h hθ₀.symm hθ₁.symm hθ₁.symm hr (pointOf xc a ga) _
        ((val_pointOf ..).trans (val_pointOf ..).symm)).symm
  · exact (sectionAt_edge_eq F hF h' hθ₀.symm hθ₀.symm hθ₁.symm hr' hθ₀.symm hθ₁.symm hθ₁.symm hr'
      (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ga).edge _ (fst_moveEdge ..)
      (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)).trans
      (sectionAt_edge_eq F hF h hθ₀.symm hθ₀.symm hθ₁.symm hr hθ₀.symm hθ₁.symm hθ₁.symm hr
      (moveEdge (le_refl (0 : Fin 2)) (Fin.zero_le 1) (le_refl 1) r₀ a ga).edge _ (fst_moveEdge ..)
      (fst_moveEdge ..) ((snd_moveEdge ..).trans (snd_moveEdge ..).symm)).symm

/-- Restricting a part over the output of a chain of two operators to a position of the middle
level over the output. -/
def dropLast {r₁ : Fin (π.obj (σ.obj 1)).card}
    (hkeep : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r) {l : Fin 3}
    (hl : l ≤ 1) :
    partAtLevel π σ (i := 0) (l := l) (j := 2) (Fin.zero_le _) (Fin.le_last _) r ⟶
      partAtLevel π σ (i := 0) (l := l) (j := 1) (Fin.zero_le _) hl r₁ :=
  ⟨le_rfl, le_rfl, Fin.le_last _, hkeep⟩

include hθ₀ hθ₁ h h' hr hr' hone hm hm' in
/-- **Moves with spectators.**  If a chain of two operators has the same composite as a selection
followed by an operator, the move of its first operator at an output kept by the second is slot
injective, given that the selection moves by quasi-isomorphisms and that the operator is slot
injective at the restriction to it. -/
theorem forall_isSlotInjective_move_of_selection (hW : SSet.leftFibrations (lift ω β))
    {r₁ : Fin (π.obj (σ.obj 1)).card}
    (hkeep : positionMap π (σ.map (homOfLE (Fin.le_last (1 : Fin 3)))) r₁ = some r)
    (hm₂ : ∀ a a' c c', a ≤ a' →
      positionMap π (σ'.map (homOfLE (Fin.le_last (1 : Fin 3)))) a = some c →
      positionMap π (σ'.map (homOfLE (Fin.le_last (1 : Fin 3)))) a' = some c' → c ≤ c')
    (a b : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r)))
    (ha' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
      (partAtLevel π σ' (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) r')))
    (hb : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation σ).obj
      (partAtLevel π σ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) r₁)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation σ).map (dropLast hkeep (Fin.zero_le 1))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a)) (q : ℤ)
    (hq : FirstMoveQuasiIso F hF r' a ha')
    (H : ∀ (c : W _⦋0⦌) (hc : ω.app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation σ').obj
        (partAtLevel π σ' (i := 1) (l := 1) (j := 2) le_rfl (Fin.le_last _) r')))
        (ρ' : SSet.Edge a c),
      ω.app _ ρ'.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation σ').map (dropFirst r' (le_refl (1 : Fin 3)))) →
      β.app _ ρ'.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ p, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 1) (Fin.le_last 1) (le_refl 2) r' c
        hc).map (sectionAt F hF σ'))) p fun _ => q) :
    ∀ p, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) r₁ b
      hb).map (sectionAt F hF σ))) p fun _ => q := by
  have hs := isCorrespondenceSection_sectionAt F hF σ
  have hs' := isCorrespondenceSection_sectionAt F hF σ'
  obtain ⟨c, ρ', hc, hρ', hρ'β⟩ :=
    exists_restriction hW (dropFirst r' (le_refl (1 : Fin 3))) a ha'
  have hmove : ∀ p, IsSlotInjective (levelEdgeMap ((moveEdge (Fin.zero_le 1) (Fin.le_last 1)
      (le_refl 2) r' a ha').map (sectionAt F hF σ'))) p fun _ => q := by
    intro p
    obtain ⟨d, rfl⟩ := (leafPosition hs' _).surjective p
    have hsub : ∀ {i : Fin 3} (hi : i ≤ 2), Subsingleton
        (Fin (partAtLevel π σ' (i := i) (l := 2) (j := 2) hi le_rfl r').leaves.card) := fun hi =>
      Fin.subsingleton_iff_le_one.2 (card_leaves_last hi).le
    let d' :
        Fin (partAtLevel π σ' (i := 1) (l := 2) (j := 2) (Fin.le_last _) le_rfl r').leaves.card :=
      ⟨0, Nat.lt_of_lt_of_eq Nat.one_pos (card_leaves_last (σ := σ') _).symm⟩
    obtain ⟨d₀, hd₀⟩ := exists_leaves_single (dropFirst r' (Fin.le_last (1 : Fin 3))) d'
    obtain rfl : d₀ = d := (hsub (Fin.zero_le 2)).elim _ _
    refine isSlotInjective_move hs' (Fin.zero_le 1) (Fin.le_last 1) (le_refl 2) (le_refl 1)
      (le_refl 2) (dropFirst r' (le_refl 1)) (dropFirst r' (Fin.le_last 1)) a ha' c hc ρ' hρ' hρ'β
      (leavesMap_monotone _ hm₂)
      (d' := d') ((Finset.mem_filter.1 (hd₀.symm.subset (Finset.mem_singleton_self _))).2)
      (fun _ => q) fun eg heg _ => isSlotInjective_of_eqOn (fun u _ => ?_) (H c hc ρ' hρ' hρ'β _)
    obtain ⟨u', rfl⟩ := (leafPosition hs' _).surjective u
    obtain ⟨v, hv⟩ := exists_leaves_single (dropFirst r' (le_refl (1 : Fin 3))) u'
    rw [fibre_eq_leaves hs' heg, hv, Finset.map_singleton, Finset.sum_singleton]
  exact forall_isSlotInjective_move_small hs (le_refl 0) (Fin.zero_le 1) (Fin.le_last 1) (le_refl 0)
    (le_refl 1) (dropLast hkeep (Fin.zero_le 1)) (dropLast hkeep le_rfl) a b ha hb ρ hρ hρβ
    (leavesMap_monotone _ hm) q
    (forall_isSlotInjective_move_of_composite F hF hθ₀ hθ₁ h h' hr hr' hone hm hm' a ha ha' q hq
      hmove)

end Composite

namespace UnitAssociative

open LanglandsStatement LanglandsStatement.FactorisationOperad

section Select

universe w

variable {p m : ℕ} (ι : Fin m → Fin p) (hι : Function.Injective ι)

open scoped Classical in
/-- **The selection of some steps.**  The others are forgotten. -/
def selectSteps : steps.{w} p ⟶ steps m where
  index := (fun a => if h : ∃ c, ι c = a then some h.choose else none : Fin p → Option (Fin m))
  label _ _ _ i := i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label (b : Fin m) _ j := by
    have h : ∃ c, ι c = ι b := ⟨b, rfl⟩
    exact ⟨ι b, (dif_pos h).trans (congrArg some (hι h.choose_spec)), j, rfl, rfl⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total (b : Fin m) _ (a a' : Fin p) h h' hne := by
    have key : ∀ {a : Fin p}, (if h : ∃ c, ι c = a then some h.choose else none) = some b →
        a = ι b := fun {a} ha => by
      split at ha
      · next h => rw [← Option.some_injective _ ha, h.choose_spec]
      · cases ha
    obtain ⟨-, ha, -⟩ := h
    obtain ⟨-, ha', -⟩ := h'
    exact absurd ((key ha).trans (key ha').symm) hne

/-- A selected step goes to its position, the others to the base point. -/
theorem positionMap_selectSteps_eq_some {a : Fin p} {b : Fin m} :
    positionMap toFinPtd.{w} (selectSteps ι hι) a = some b ↔ ι b = a := by
  classical
  change (if h : ∃ c, ι c = a then some h.choose else none) = some b ↔ _
  constructor
  · intro hb
    split at hb
    · next h => rw [← Option.some_injective _ hb, h.choose_spec]
    · cases hb
  · intro hb
    have h : ∃ c, ι c = a := ⟨b, hb⟩
    rw [dif_pos h, hι (h.choose_spec.trans hb.symm)]

end Select

variable {p q' m : ℕ} (f : Fin p →o Fin q') (hf : Function.Surjective f) (b₀ : Fin q')
  (ι : Fin (m + 1) →o Fin p) (hι : StrictMono ι) (hfι : ∀ a, f a = b₀ ↔ ∃ c, ι c = a)

include hfι in
/-- Convolution followed by the selection of an output is the selection of the steps over it
followed by their convolution. -/
theorem stepsMap_comp_selectSteps :
    stepsMap.{u + 1} f hf ≫ selectSteps (fun _ : Fin 1 => b₀)
        (Function.injective_of_subsingleton _) =
      selectSteps ι hι.injective ≫ stepsMap (all (m + 1)) (surjective_all m) := by
  have hone : ∀ a : Fin p, positionMap toFinPtd.{u + 1} (stepsMap f hf ≫
      selectSteps (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _)) a =
        some (0 : Fin 1) ↔ f a = b₀ := fun a => by
    refine (Eq.congr_left ((positionMap_comp (π := toFinPtd.{u + 1}) (stepsMap f hf)
      (selectSteps (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _)) a).trans
      (congrArg (Option.bind · (positionMap toFinPtd.{u + 1} (selectSteps (fun _ : Fin 1 => b₀)
        (Function.injective_of_subsingleton _)))) (positionMap_stepsMap f hf a)))).trans ?_
    exact (positionMap_selectSteps_eq_some.{u + 1} _ _).trans eq_comm
  have hsel : ∀ a : Fin p, positionMap toFinPtd.{u + 1} (selectSteps ι hι.injective ≫
      stepsMap (all (m + 1)) (surjective_all m)) a = some (0 : Fin 1) ↔ ∃ c, ι c = a := fun a => by
    refine (Eq.congr_left (positionMap_comp (π := toFinPtd.{u + 1}) (selectSteps ι hι.injective)
      (stepsMap (all (m + 1)) (surjective_all m)) a)).trans
      ⟨fun h => ?_, fun ⟨c, hc⟩ => ?_⟩
    · obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.1 h
      exact ⟨c, (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hc⟩
    · exact (congrArg (Option.bind · _)
        ((positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).2 hc)).trans rfl
  refine Hom.ext_of (funext fun (a : Fin p) => ?_)
    (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) fun c j a a' => ?_
  · refine Option.ext fun (z : Fin 1) => ?_
    rw [Subsingleton.elim z 0]
    exact ((hone a).trans (hfι a)).trans (hsel a).symm
  change Fin 1 at c
  change Fin p at a a'
  obtain rfl : c = 0 := Subsingleton.elim _ _
  constructor
  · rintro ⟨⟨-, ha, -⟩, ⟨-, ha', -⟩, h⟩
    obtain ⟨x, hx⟩ := (hfι a).1 ((hone a).1 ha)
    obtain ⟨x', hx'⟩ := (hfι a').1 ((hone a').1 ha')
    have hlt : a < a' := by
      rcases h with ⟨_, -, _, -, -, -, -, -, h⟩ | ⟨_, _, -, -, h⟩
      · exact h
      · exact h.elim
    refine ⟨⟨rfl, (hsel a).2 ⟨x, hx⟩, j, trivial⟩, ⟨rfl, (hsel a').2 ⟨x', hx'⟩, j, trivial⟩,
      Or.inr ⟨x, x', (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).2 hx,
        (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).2 hx', rfl, rfl, ?_⟩⟩
    exact hι.lt_iff_lt.1 (hx.symm ▸ hx'.symm ▸ hlt)
  · rintro ⟨⟨-, ha, -⟩, ⟨-, ha', -⟩, h⟩
    have hb := (hfι a).2 ((hsel a).1 ha)
    have hb' := (hfι a').2 ((hsel a').1 ha')
    have hlt : a < a' := by
      rcases h with ⟨_, -, _, -, -, -, h⟩ | ⟨x, x', hx, hx', -, -, h⟩
      · exact h.elim
      · rw [← (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hx,
          ← (positionMap_selectSteps_eq_some.{u + 1} ι hι.injective).1 hx']
        exact hι h
    exact ⟨⟨rfl, (hone a).2 hb, j, trivial⟩, ⟨rfl, (hone a').2 hb', j, trivial⟩,
      Or.inl ⟨b₀, (positionMap_selectSteps_eq_some.{u + 1} (b := (0 : Fin 1)) (fun _ : Fin 1 => b₀)
        (Function.injective_of_subsingleton _)).2 rfl, j, congrArg some hb,
        congrArg some hb', trivial, hb, hb', hlt⟩⟩

/-- Convolution, then the selection of one output. -/
abbrev spectatorSteps : ComposableArrows FactorisationOperad.{u + 1} 2 :=
  ComposableArrows.mk₂ (stepsMap f hf)
    (selectSteps (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _))

/-- The selection of steps, then their convolution. -/
abbrev selectedSteps : ComposableArrows FactorisationOperad.{u + 1} 2 :=
  ComposableArrows.mk₂ (selectSteps ι hι.injective) (stepsMap (all (m + 1)) (surjective_all m))

include hfι in
/-- Both have one composite. -/
theorem whiskerLeft_spectatorSteps :
    (spectatorSteps.{u} f hf b₀).whiskerLeft
        (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor =
      (selectedSteps.{u} ι hι).whiskerLeft
        (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor :=
  ComposableArrows.ext₁ rfl rfl ((stepsMap_comp_selectSteps f hf b₀ ι hι hfι).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- The selected output is kept. -/
theorem positionMap_spectatorSteps :
    positionMap toFinPtd ((spectatorSteps.{u} f hf b₀).map (homOfLE (Fin.le_last (1 : Fin 3)))) b₀ =
      some (0 : Fin 1) :=
  (positionMap_selectSteps_eq_some (a := b₀) (b := (0 : Fin 1)) (fun _ : Fin 1 => b₀)
    (Function.injective_of_subsingleton _)).2 rfl

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation toFinPtd.{u + 1})} {k : Type u} [CommRing k]
  [Algebra ℚ k] {β : W ⟶ DGAlgebra k}
  (F : nerve FactorisationOperad.{u + 1} ⟶ correspondenceFamily ω β (moduleFamilyProj k))
  (hF : F ≫ correspondenceFamily.proj ω β (moduleFamilyProj k) = 𝟙 _)

include hι hfι in
/-- **Steps with spectators.**  The convolution of some steps of many is slot injective at a point
over their output as soon as the selection of these steps moves by quasi-isomorphisms at a point
over it and the convolution of these steps alone is slot injective at the restriction. -/
theorem forall_isSlotInjective_move_spectator (hW : SSet.leftFibrations (lift ω β))
    (a b : W _⦋0⦌)
    (ha : ω.app _ a = ComposableArrows.mk₀
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).obj
        (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (ha' : ω.app _ a = ComposableArrows.mk₀ ((SubOperation.toOperation (selectedSteps.{u} ι hι)).obj
      (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 2) le_rfl (Fin.zero_le _) (0 : Fin 1))))
    (hb : ω.app _ b = ComposableArrows.mk₀
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).obj
        (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := 1) le_rfl (Fin.zero_le _) b₀)))
    (hb₁ : ω.app _ b = ComposableArrows.mk₀ ((SubOperation.toOperation
      (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf))).obj
        (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _) b₀)))
    (ρ : SSet.Edge a b) (hρ : ω.app _ ρ.edge = ComposableArrows.mk₁
      ((SubOperation.toOperation (spectatorSteps.{u} f hf b₀)).map
        (dropLast (positionMap_spectatorSteps f hf b₀) (Fin.zero_le 1))))
    (hρβ : β.app _ ρ.edge = (DGAlgebra k).σ 0 (β.app _ a)) (q : ℤ)
    (hq : FirstMoveQuasiIso F hF (σ := selectedSteps.{u} ι hι) (0 : Fin 1) a ha')
    (H : ∀ (c : W _⦋0⦌) (hc : ω.app _ c = ComposableArrows.mk₀ ((SubOperation.toOperation
        (ComposableArrows.mk₁ (stepsMap.{u + 1} (all (m + 1)) (surjective_all m)))).obj
          (partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _)
            (0 : Fin 1))))
        (ρ' : SSet.Edge a c),
      ω.app _ ρ'.edge = ComposableArrows.mk₁
        ((SubOperation.toOperation (selectedSteps.{u} ι hι)).map
          (dropFirst (0 : Fin 1) (le_refl (1 : Fin 3)))) →
      β.app _ ρ'.edge = (DGAlgebra k).σ 0 (β.app _ a) →
      ∀ i, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1)
        (0 : Fin 1) c hc).map (sectionAt F hF
          (ComposableArrows.mk₁ (stepsMap.{u + 1} (all (m + 1)) (surjective_all m)))))) i
            fun _ => q) :
    ∀ i, IsSlotInjective (levelEdgeMap ((moveEdge (le_refl 0) (Fin.zero_le 1) (le_refl 1) b₀ b
      hb₁).map (sectionAt F hF (ComposableArrows.mk₁ (stepsMap.{u + 1} f hf))))) i fun _ => q := by
  have hfirst : (spectatorSteps.{u} f hf b₀).whiskerLeft
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap.{u + 1} f hf) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hlast : (selectedSteps.{u} ι hι).whiskerLeft
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor =
        ComposableArrows.mk₁ (stepsMap.{u + 1} (all (m + 1)) (surjective_all m)) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine (forall_isSlotInjective_move_restrict F hF hfirst rfl rfl (Fin.zero_le 1) HEq.rfl b hb
    hb₁ q).1 ?_
  refine forall_isSlotInjective_move_of_selection F hF
    (θ := (SimplexCategory.δ (1 : Fin 3)).toOrderHom) rfl rfl rfl
    (whiskerLeft_spectatorSteps f hf b₀ ι hι hfι).symm (r₀ := (0 : Fin 1)) HEq.rfl HEq.rfl
    ?_ (fun x x' c c' h hc hc' => ?_) (fun x x' c c' h hc hc' => ?_) hW
    (positionMap_spectatorSteps f hf b₀)
    (fun x x' c c' _ _ _ => (Subsingleton.elim (α := Fin 1) c c').le)
    a b ha ha' hb ρ hρ hρβ q hq fun c hc ρ' hρ' hρ'β => ?_
  · rw [Finset.card_eq_one]
    refine ⟨b₀, Finset.ext fun x => ?_⟩
    exact SubOperation.mem_leaves.trans
      ((positionMap_selectSteps_eq_some (a := (x : Fin q')) (b := (0 : Fin 1))
        (fun _ : Fin 1 => b₀) (Function.injective_of_subsingleton _)).trans
        (eq_comm.trans Finset.mem_singleton.symm))
  · obtain rfl := Option.some_injective _ hc
    obtain rfl := Option.some_injective _ hc'
    exact f.monotone h
  · obtain rfl := (positionMap_selectSteps_eq_some ι hι.injective).1 hc
    obtain rfl := (positionMap_selectSteps_eq_some ι hι.injective).1 hc'
    exact hι.le_iff_le.1 h
  · have hc₁ := hc.trans (congrArg ComposableArrows.mk₀ (toOperation_obj_eq hlast
      (x := partAtLevel toFinPtd _ (i := 0) (l := 0) (j := (1 : Fin 2)) le_rfl (Fin.zero_le _)
        (0 : Fin 1)) rfl rfl rfl HEq.rfl))
    exact (forall_isSlotInjective_move_restrict F hF hlast (i := (1 : Fin 3))
      (j := 2) rfl rfl (Fin.le_last 1) HEq.rfl c hc
      hc₁ q).2 (H c hc₁ ρ' hρ' hρ'β)

/-- The steps over the first output of the left bracketing. -/
theorem joinFirst_eq_zero_iff (a : Fin 3) :
    joinFirst a = 0 ↔ ∃ c : Fin 2, Fin.castSucc c = a := by
  fin_cases a <;> decide

/-- The steps over the last output of the right bracketing. -/
theorem joinLast_eq_one_iff (a : Fin 3) : joinLast a = 1 ↔ ∃ c : Fin 2, Fin.succ c = a := by
  fin_cases a <;> decide

end UnitAssociative

end LanglandsTheory

end
