import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.LanglandsTheory.UnitAssociative.PartValues

/-!
# Maps of a family on correspondences over an operation

At a point of the space over an operation a map of the family gives a map from the tuple of the
inputs to the output.  The tuple has at each input the value of the source at the restriction of the
point to this input, and the output is the value of the target at the restriction of the point to
it.

## Main definitions and results

* `LanglandsStatement.inputsOver σ r`: the inputs of an output.
* `LanglandsStatement.wholeOperation σ r`: the operation, with its restrictions
  `LanglandsStatement.toInput` and `LanglandsStatement.toOutput`.
* `LanglandsStatement.exists_edge_at`: the map at a point.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat LanglandsTheory

noncomputable section

namespace LanglandsStatement

/-- The map to one position that keeps all positions. -/
abbrev allPositions (n : ℕ) : FinPtd.of.{u} n ⟶ FinPtd.of 1 :=
  fun _ => some (0 : Fin 1)

/-- The map to one position that keeps one element of a finite set. -/
def onePosition {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : FinPtd.of.{u} S.card ⟶ FinPtd.of 1 :=
  fun j => if S.orderEmbOfFin rfl j = i then some (0 : Fin 1) else none

/-- It keeps that element alone. -/
theorem isSome_onePosition_iff {n : ℕ} (S : Finset (Fin n)) (i : Fin n) (j : Fin S.card) :
    (onePosition S i j : Option (Fin 1)).isSome ↔ S.orderEmbOfFin rfl j = i := by
  change (if S.orderEmbOfFin rfl j = i then some (0 : Fin 1) else none).isSome ↔ _
  split <;> simp_all

/-- Maps to one position are equal if they keep the same positions. -/
theorem mk₁_eq_of_isSome {n m : ℕ} (hm : m = 1) (g : FinPtd.of.{u} n ⟶ FinPtd.of m)
    (g' : FinPtd.of.{u} n ⟶ FinPtd.of 1)
    (h : ∀ i, (g i : Option (Fin m)).isSome = (g' i : Option (Fin 1)).isSome) :
    ComposableArrows.mk₁ g = ComposableArrows.mk₁ g' := by
  subst hm
  refine congrArg ComposableArrows.mk₁ (funext fun i => ?_)
  have h' := h i
  rcases hg : (g i : Option (Fin 1)) with _ | a <;> rcases hg' : (g' i : Option (Fin 1)) with _ | b
  · rfl
  · rw [hg, hg'] at h'
    exact nomatch h'
  · rw [hg, hg'] at h'
    exact nomatch h'
  · exact congrArg some (Subsingleton.elim a b)

/-- A map from one position to one that keeps it is the identity. -/
theorem mk₁_eq_allPositions {n m : ℕ} (hn : n = 1) (hm : m = 1)
    (g : FinPtd.of.{u} n ⟶ FinPtd.of m) (h : ∀ i, (g i : Option (Fin m)).isSome) :
    ComposableArrows.mk₁ g = ComposableArrows.mk₁ (allPositions 1) := by
  subst hn
  exact mk₁_eq_of_isSome hm g _ h

variable {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W B E : SSet.{u + 1}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {p : E ⟶ B ⊗ NFin.{u + 1}}
  (σ : ComposableArrows O 1) (r : Fin (π.obj (σ.obj 1)).card)

/-- The inputs of an output. -/
abbrev inputsOver : Finset (Fin (π.obj (σ.obj 0)).card) :=
  {i | positionMap π (σ.map (homOfLE (Fin.zero_le 1))) i = some r}

/-- The operation of a morphism with a given output. -/
abbrev wholeOperation : Operation π :=
  ⟨σ.obj 0, σ.obj 1, σ.map (homOfLE (Fin.zero_le 1)), r⟩

/-- The restriction to an input. -/
def toInput (i : Fin (π.obj (σ.obj 0)).card)
    (hi : positionMap π (σ.map (homOfLE (Fin.zero_le 1))) i = some r) :
    wholeOperation σ r ⟶ Operation.identity (σ.obj 0) i :=
  ⟨𝟙 _, σ.map (homOfLE (Fin.zero_le 1)), by simp, hi⟩

/-- The restriction to the output. -/
def toOutput : wholeOperation σ r ⟶ Operation.identity (σ.obj 1) r :=
  ⟨σ.map (homOfLE (Fin.zero_le 1)), 𝟙 _, by simp, by rw [positionMap_id]⟩

variable {σ r} (x : (correspondenceFamily ω β p) _⦋1⦌)

/-- An edge of the parts that keeps the level goes to a coCartesian edge. -/
theorem exists_coCartesian {x₀ y₀ : SubOperation π x.1} (f : x₀ ⟶ y₀)
    (hf : x₀.level = y₀.level) (z : PartPoint ω x.1 x₀) (q : PartPoint ω x.1 y₀)
    (w : SSet.Edge z.val q.val)
    (hw : ω.app _ w.edge = ComposableArrows.mk₁ ((SubOperation.toOperation x.1).map f)) :
    ∃ c : SSet.Edge (x.2.1.app _ z.point) (x.2.1.app _ q.point), IsCoCartesianEdge p c.edge ∧
      p.app _ c.edge = (β.app _ w.edge, ComposableArrows.mk₁
        (show FinPtd.of.{u + 1} x₀.leaves.card ⟶ FinPtd.of y₀.leaves.card from
          SubOperation.leavesMap f)) := by
  obtain ⟨e, he, he'⟩ := exists_edge f w.edge hw z q w.src_eq w.tgt_eq
  refine ⟨e.map x.2.1, x.2.2.2 _ ((congrArg SubOperation.IsLevelEdge he).mpr hf), ?_⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app x.2.2.1 (op ⦋1⦌)) e.edge).trans
    (Prod.ext ?_ ?_)
  · exact congrArg (β.app _) he'
  exact (congrArg ((nerveMap (SubOperation.toFinPtd x.1)).app (op ⦋1⦌)) he).trans
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- Maps of operations with equal morphisms are equal if their parts are. -/
theorem mk₁_eq_of_hom_eq {ρ : Operation π} {X Y : O} {g g' : X ⟶ Y} {i : Fin (π.obj Y).card}
    (hg : g = g') (φ : ρ ⟶ ⟨X, Y, g, i⟩) (φ' : ρ ⟶ ⟨X, Y, g', i⟩)
    (h₁ : Operation.Hom.pre φ = Operation.Hom.pre φ')
    (h₂ : Operation.Hom.post φ = Operation.Hom.post φ') :
    ComposableArrows.mk₁ φ = ComposableArrows.mk₁ φ' := by
  subst hg
  exact congrArg ComposableArrows.mk₁ (Operation.Hom.ext h₁ h₂)

/-- Where there is one leaf those over it are kept. -/
theorem isSome_leavesMap_iff {n : ℕ} {σ : ComposableArrows O n} {y₀ y₁ : SubOperation π σ}
    (g : y₀ ⟶ y₁) {b : Fin (π.obj (σ.obj y₁.level)).card} (hb : y₁.leaves = {b})
    (j : Fin y₀.leaves.card) : (SubOperation.leavesMap g j).isSome ↔
      positionMap π (σ.map (homOfLE g.level_le)) (y₀.leaves.orderEmbOfFin rfl j) = some b := by
  have h : ∀ d, y₁.leaves.orderEmbOfFin rfl d = b := fun d =>
    Finset.mem_singleton.1 (hb ▸ y₁.leaves.orderEmbOfFin_mem rfl d)
  rw [Option.isSome_iff_exists]
  refine ⟨fun ⟨d, hd⟩ => ((leavesMap_eq_some_iff g).1 hd).trans (congrArg some (h d)), fun hj => ?_⟩
  have hc : 0 < y₁.leaves.card := by simp [hb]
  exact ⟨⟨0, hc⟩, (leavesMap_eq_some_iff g).2 (hj.trans (congrArg some (h _).symm))⟩

/-- A point over a part of a restricted chain is one over the part of the whole chain. -/
theorem exists_restrict {n m : ℕ} {σ : ComposableArrows O n} (τ : Fin (m + 1) →o Fin (n + 1))
    {q : SubOperation π (σ.whiskerLeft τ.monotone.functor)} (v : PartPoint ω _ q) :
    ∃ v' : PartPoint ω σ ((SubOperation.restrict σ τ).obj q),
      v'.point = (partPoints.restrict ω σ τ).app _ v.point ∧ v'.val = v.val := by
  have h₁ : partPoints.restrict ω σ τ ≫ pullback.fst (nerveMap (SubOperation.toOperation σ)) ω =
    pullback.fst _ ω ≫ nerveMap (SubOperation.restrict σ τ) := pullback.lift_fst _ _ _
  have h₂ : partPoints.restrict ω σ τ ≫ pullback.snd (nerveMap (SubOperation.toOperation σ)) ω =
    pullback.snd _ ω := pullback.lift_snd _ _ _
  refine ⟨⟨(partPoints.restrict ω σ τ).app _ v.point, ?_⟩, rfl,
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) v.point⟩
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) v.point).trans ?_
  exact (congrArg ((nerveMap (SubOperation.restrict σ τ)).app (op ⦋0⦌)) v.fst_point).trans
    (ComposableArrows.ext₀ rfl)

/-- A level of a chain keeps its positions. -/
theorem positionMap_map_refl {n : ℕ} (σ : ComposableArrows O n) (j : Fin (n + 1))
    (a : Fin (π.obj (σ.obj j)).card) : positionMap π (σ.map (homOfLE (le_refl j))) a = some a := by
  rw [show σ.map (homOfLE (le_refl j)) = 𝟙 _ from σ.map_id _, positionMap_id]

/-- A part with the output at its level has this output as its leaf. -/
theorem leaves_output {n : ℕ} (σ : ComposableArrows O n) {i j : Fin (n + 1)} (h : i ≤ j)
    (a : Fin (π.obj (σ.obj j)).card) :
    (⟨i, j, j, h, le_rfl, a⟩ : SubOperation π σ).leaves = {a} :=
  Finset.ext fun b => SubOperation.mem_leaves.trans (by
    rw [positionMap_map_refl, Option.some.injEq, Finset.mem_singleton])

/-- There is one such leaf. -/
theorem card_leaves_output {n : ℕ} (σ : ComposableArrows O n) {i j : Fin (n + 1)} (h : i ≤ j)
    (a : Fin (π.obj (σ.obj j)).card) :
    (⟨i, j, j, h, le_rfl, a⟩ : SubOperation π σ).leaves.card = 1 :=
  (congrArg Finset.card (leaves_output σ h a)).trans (Finset.card_singleton a)

/-- A restriction to the output keeps all leaves. -/
theorem isSome_leavesMap_output {n : ℕ} {σ : ComposableArrows O n} {i i' l j : Fin (n + 1)}
    {h : i ≤ j} {h' : i' ≤ l} {h'' : l ≤ j} {a : Fin (π.obj (σ.obj j)).card}
    (g : (⟨i', l, j, h', h'', a⟩ : SubOperation π σ) ⟶ ⟨i, j, j, h, le_rfl, a⟩)
    (b : Fin (⟨i', l, j, h', h'', a⟩ : SubOperation π σ).leaves.card) :
    (SubOperation.leavesMap g b).isSome :=
  (isSome_leavesMap_iff g (leaves_output σ h a) b).2
    (SubOperation.mem_leaves.1 (Finset.orderEmbOfFin_mem _ rfl b))

/-- **A map of the family at a point over its operation.** -/
theorem exists_edge_at (r : Fin (π.obj (x.1.obj 1)).card) (z : W _⦋0⦌)
    (hz : ω.app _ z = ComposableArrows.mk₀ (wholeOperation x.1 r)) :
    ∃ (a b : E _⦋0⦌) (m : SSet.Edge a b),
      p.app _ m.edge = (B.σ 0 (β.app _ z),
        ComposableArrows.mk₁ (allPositions (inputsOver x.1 r).card)) ∧
      (∀ i hi (v : PartPoint ω ((correspondenceFamily ω β p).δ 1 x).1 ⟨0, 0, 0, le_rfl, le_rfl, i⟩)
          (w : SSet.Edge z v.val), ω.app _ w.edge = ComposableArrows.mk₁ (toInput x.1 r i hi) →
        ∃ c : SSet.Edge a (((correspondenceFamily ω β p).δ 1 x).2.1.app _ v.point),
          IsCoCartesianEdge p c.edge ∧ p.app _ c.edge = (β.app _ w.edge,
            ComposableArrows.mk₁ (onePosition (inputsOver x.1 r) i))) ∧
      ∀ (v : PartPoint ω ((correspondenceFamily ω β p).δ 0 x).1 ⟨0, 0, 0, le_rfl, le_rfl, r⟩)
          (w : SSet.Edge z v.val), ω.app _ w.edge = ComposableArrows.mk₁ (toOutput x.1 r) →
        ∃ c : SSet.Edge b (((correspondenceFamily ω β p).δ 0 x).2.1.app _ v.point),
          IsCoCartesianEdge p c.edge ∧ p.app _ c.edge = (β.app _ w.edge,
            ComposableArrows.mk₁ (allPositions 1)) := by
  let z₀ := pointOf (ω := ω) (σ := x.1) ⟨0, 0, 1, le_rfl, Fin.zero_le 1, r⟩ z hz
  let z₁ := pointOf (ω := ω) (σ := x.1) ⟨0, 1, 1, Fin.zero_le 1, le_rfl, r⟩ z hz
  let e := moveEdge (ω := ω) (σ := x.1) (le_refl 0) (Fin.zero_le 1) (le_refl 1) r z hz
  refine ⟨x.2.1.app _ z₀.point, x.2.1.app _ z₁.point, e.map x.2.1, ?_, fun i hi v w hw => ?_,
    fun v w hw => ?_⟩
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app x.2.2.1 (op ⦋1⦌)) e.edge).trans
      (Prod.ext ?_ ?_)
    · exact (congrArg (β.app _) (snd_moveEdge (ω := ω) (σ := x.1) (le_refl 0) (Fin.zero_le 1)
        (le_refl 1) r z hz)).trans (SSet.σ_naturality_apply β (0 : Fin 1) z)
    · let f := moveHom x.1 (le_refl 0) (Fin.zero_le 1) (le_refl 1) r
      refine (congrArg ((nerveMap (SubOperation.toFinPtd x.1)).app (op ⦋1⦌)) (fst_moveEdge (ω := ω)
        (σ := x.1) (le_refl 0) (Fin.zero_le 1) (le_refl 1) r z hz)).trans ?_
      refine Eq.trans ?_ (mk₁_eq_of_isSome (n := (inputsOver x.1 r).card)
        (card_leaves_output x.1 (Fin.zero_le 1) r) (SubOperation.leavesMap f) (allPositions _)
          (isSome_leavesMap_output f))
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  · obtain ⟨v', h₁, h₂⟩ := exists_restrict _ v
    let f : (⟨0, 0, 1, le_rfl, Fin.zero_le 1, r⟩ : SubOperation π x.1) ⟶
      ⟨0, 0, 0, le_rfl, le_rfl, i⟩ := ⟨le_rfl, le_rfl, Fin.zero_le 1, hi⟩
    obtain ⟨c, hc, hc'⟩ := exists_coCartesian x f rfl z₀ v' (SSet.Edge.mk w.edge
      (w.src_eq.trans (val_pointOf _ z hz).symm) (w.tgt_eq.trans h₂.symm))
        (hw.trans (mk₁_eq_of_hom_eq (x.1.map_id _).symm _ _ (x.1.map_id _).symm rfl))
    refine ⟨SSet.Edge.mk c.edge c.src_eq (c.tgt_eq.trans (congrArg (x.2.1.app _) h₁)), hc,
      hc'.trans (Prod.ext rfl (mk₁_eq_of_isSome (card_leaves_output x.1 le_rfl i)
        (SubOperation.leavesMap f) _ fun j => Bool.eq_iff_iff.2
          ((isSome_leavesMap_iff f (leaves_output x.1 le_rfl i) j).trans
            ((Iff.of_eq (congrArg (· = some i) (positionMap_map_refl x.1 0 _))).trans
              (Option.some_inj.trans (isSome_onePosition_iff _ _ _).symm)))))⟩
  · obtain ⟨v', h₁, h₂⟩ := exists_restrict _ v
    let f : (⟨0, 1, 1, Fin.zero_le 1, le_rfl, r⟩ : SubOperation π x.1) ⟶
      ⟨1, 1, 1, le_rfl, le_rfl, r⟩ :=
        ⟨Fin.zero_le 1, le_rfl, le_rfl, positionMap_map_refl x.1 1 r⟩
    obtain ⟨c, hc, hc'⟩ := exists_coCartesian x f rfl z₁ v' (SSet.Edge.mk w.edge
      (w.src_eq.trans (val_pointOf _ z hz).symm) (w.tgt_eq.trans h₂.symm))
        (hw.trans (mk₁_eq_of_hom_eq (x.1.map_id _).symm _ _ rfl (x.1.map_id _).symm))
    refine ⟨SSet.Edge.mk c.edge c.src_eq (c.tgt_eq.trans (congrArg (x.2.1.app _) h₁)), hc,
      hc'.trans (Prod.ext rfl (mk₁_eq_allPositions (card_leaves_output x.1 (Fin.zero_le 1) r)
        (card_leaves_output x.1 le_rfl r) (SubOperation.leavesMap f)
          (isSome_leavesMap_output f)))⟩

end LanglandsStatement

end
