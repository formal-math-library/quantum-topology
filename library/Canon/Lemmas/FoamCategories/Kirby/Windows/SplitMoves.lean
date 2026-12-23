/-
Moves with retractions between configurations.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.CircledBlocks
import Canon.Lemmas.FoamCategories.Kirby.Windows.ConfigMoves
import Canon.Lemmas.FoamCategories.Kirby.Windows.LevelSplit
import Canon.Lemmas.FoamCategories.Kirby.Windows.Slide

/-!
# Split moves

A split move is the lift of a map of three stages with a retraction, as births of circles and
slides have.  Changes of configurations at one segment that put in at most one circle have split
moves, also where other circles make the classes of maps larger.  Where these are free, split
moves are local moves and all local moves agree with them up to units.

## Main definitions

* `FoamCat.IsSplitMove`: split moves.

## Main results

* `FoamCat.IsCircleChange.circled`: a changed word as circles put in.
* `FoamCat.IsWindowChange.exists_isLift_block`: moves as lifts of maps of the blocks.
* `FoamCat.IsWindowChange.exists_isSplitMove`: existence.
* `FoamCat.IsWindowChange.eqUpToUnit_moves`: uniqueness in free windows.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece

variable {k : Type} [CommRing k] {n b pos : ℕ}

/-- The map lifts a map of three stages with a retraction. -/
def IsSplitMove (pos : ℕ) {S S' : List TowerStage} {hS : towerAfter n S = b}
    {hS' : towerAfter n S' = b} (f : towerArrow k n S hS ⟶ towerArrow k n S' hS') : Prop :=
  ∃ (x y z x' y' z' : TowerStage) (m c : ℕ) (hB : towerAfter m [x, y, z] = c)
    (hB' : towerAfter m [x', y', z'] = c)
    (g : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB')
    (R : towerArrow k m [x', y', z'] hB' ⟶ towerArrow k m [x, y, z] hB),
    g ≫ R = 𝟙 _ ∧ IsLift pos g f

variable {r : ℕ} {d : ℕ} {T T' : List (ℕ × List PlanarPiece)}

/-- **A changed word** is circles put in and moves. -/
theorem IsCircleChange.circled (h : IsCircleChange d T T') :
    ∃ T₀, CircledSegments T T₀ d ∧ SideMove T₀ T' := by
  obtain ⟨T₁, T₃, fwd, a, w, w', x, hw, rfl, rfl, hm, hc⟩ := h
  obtain ⟨e, hx⟩ := hc.orient hw fwd
  obtain ⟨f, f'⟩ := orientWord_move hm.symm (hc.spec hw).1 fwd
  refine ⟨T₁ ++ ((orientWord fwd a w).1, (orientWord fwd a x).2) :: T₃,
    Nat.zero_add d ▸ (CircledSegments.refl (T := T₁ ++ orientWord fwd a w :: T₃)).put
      (v := (orientWord fwd a w).2) hx,
    sideMove_cut ⟨f.trans e, ?_⟩⟩
  rw [← e]
  exact f'

variable {u v : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece} {q q' : ℕ → ℤ} {j t : ℕ}
  {l : TangleLayer r} {σ : Segment r}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b)))
  (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q') (hl : ls[j]? = some l)

include hp h hl in
/-- A change at one segment that puts in `d` circles up to moves. -/
theorem IsWindowChange.exists_circled {x : List PlanarPiece}
    (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) x)
    (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) x d) :
    ∃ T, CircledSegments
        (layerThrough l (configPieces u ls base ν W j) (configPieces u ls base ν W (j + 1))) T d ∧
      SideMove T
        (layerThrough l (configPieces u ls base ν' W' j)
          (configPieces u ls base ν' W' (j + 1))) := by
  obtain ⟨g, hT, fn, -⟩ := h.layerThrough_eq hp hl
  obtain ⟨T₁, T₃, e, e'⟩ := exists_cut_getElem? g
  exact IsCircleChange.circled ⟨T₁, T₃, segmentForward j σ, _, _, _, x, fn, e, hT.trans (e' _),
    hx, hc⟩

section Block

variable {S₁ S₂ : List TowerStage} {m c : ℕ}
  {hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
  {hS' : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') = b}
  (hbase : base none = 1)
  (eB : configBlock u ls base ν W q l j = S₁) (eB' : configBlock u ls base ν' W' q' l j = S₂)
  (hm : (belowMultiplicities u ls base ν j).sum = m) (hb : towerAfter m S₁ = c)
  (hb' : towerAfter m S₂ = c)

include h hl hbase eB eB' hm

/-- The two blocks in the towers. -/
theorem IsWindowChange.exists_window_eq :
    ∃ pre post : List TowerStage, pre.length = 2 * j ∧ towerAfter u.length pre = m ∧
      stateTower ls base ν (configPieces u ls base ν W) q = pre ++ (S₁ ++ post) ∧
      stateTower ls base ν' (configPieces u ls base ν' W') q' = pre ++ (S₂ ++ post) := by
  obtain ⟨pre, post, hlen, e, e', hpre, -, -⟩ := h.exists_window hbase hl
  exact ⟨pre, post, hlen, hpre.trans hm, eB ▸ e, eB' ▸ e'⟩

/-- **Every map of the blocks has a lift.** -/
theorem IsWindowChange.exists_lift_block (g : towerArrow k m S₁ hb ⟶ towerArrow k m S₂ hb') :
    ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS', IsLift (2 * j) g f := by
  obtain ⟨pre, post, hlen, hpre, e, e'⟩ := h.exists_window_eq hl hbase eB eB' hm
  have hpost : towerAfter c post = b := by
    have := hS
    rwa [e, towerAfter_append, hpre, towerAfter_append, hb] at this
  obtain ⟨f, hf⟩ := exists_isLift g e e' hpre hpost (hS := hS) (hS' := hS')
  exact ⟨f, hlen ▸ hf⟩

/-- **A map that lifts one of three stages at the place of the blocks lifts one of the blocks**,
nonzero or with a retraction if that is. -/
theorem IsWindowChange.exists_isLift_block {x y z x' y' z' : TowerStage} {m' c' : ℕ}
    {hB : towerAfter m' [x, y, z] = c'} {hB' : towerAfter m' [x', y', z'] = c'}
    {g : towerArrow k m' [x, y, z] hB ⟶ towerArrow k m' [x', y', z'] hB'}
    {f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS'} (hf : IsLift (2 * j) g f) :
    ∃ G : towerArrow k m S₁ hb ⟶ towerArrow k m S₂ hb', IsLift (2 * j) G f ∧
      (g ≠ 0 → G ≠ 0) ∧ ((∃ R, g ≫ R = 𝟙 _) → ∃ R, G ≫ R = 𝟙 _) := by
  obtain ⟨pre, post, hlen, hpre, e, e'⟩ := h.exists_window_eq hl hbase eB eB' hm
  have hf₀ := hf
  obtain ⟨A, Q, hA, hQ, eA, eA', hlA, -⟩ := hf₀
  obtain ⟨rfl, i₁⟩ := List.append_inj (eA.symm.trans e) (hlA.trans hlen.symm)
  have i₂ := List.append_cancel_left (eA'.symm.trans e')
  obtain ⟨rfl, -⟩ := List.append_inj i₁ (by rw [← eB]; rfl)
  obtain ⟨rfl, -⟩ := List.append_inj i₂ (by rw [← eB']; rfl)
  obtain rfl := hpre.symm.trans hA
  obtain rfl := hb.symm.trans hB
  exact ⟨g, hf, id, id⟩

end Block

variable [Nontrivial k] {x : List PlanarPiece}
  (hbase : base none = 1)
  (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) x)
  (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
    (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) x d)
  (hq : q j + q (j + 1) = q' j + q' (j + 1) + d)
  {hS : towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) q) = b}
  {hS' : towerAfter u.length (stateTower ls base ν' (configPieces u ls base ν' W') q') = b}

include hp h hl hbase hx hc hq

/-- **A change with at most one circle has a split move.** -/
theorem IsWindowChange.exists_isSplitMove (hd : d ≤ 1) :
    ∃ f : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS', IsSplitMove (2 * j) f := by
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := h.exists_window hbase hl
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨T, cT, mT⟩ := h.exists_circled hp hl hx hc
  obtain ⟨G, R, hR⟩ := exists_retraction_sideBlocks (k := k) (h.config.isState.layerSides hj)
    (h.config'.isState.layerSides hj) (sum_sideBottoms_config h.config hj)
    ((sum_sideBottoms_config h.config' hj).trans (congrArg List.sum h.outside_eq.1.symm)) cT mT
    hb hb' rfl (by simp only at hq ⊢; omega) hd
  obtain ⟨f, hf⟩ := h.exists_lift_block hl hbase rfl rfl rfl hb hb' G (hS := hS) (hS' := hS')
  exact ⟨f, _, _, _, _, _, _, _, _, hb, hb', G, R, hR, hf⟩

omit hbase in
/-- **From a window without circle the classes are free on one.** -/
theorem IsWindowChange.hasFreeHom_block {m c : ℕ}
    (hm : (belowMultiplicities u ls base ν j).sum = m)
    (hb : towerAfter m (configBlock u ls base ν W q l j) = c)
    (hb' : towerAfter m (configBlock u ls base ν' W' q' l j) = c)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2) :
    HasFreeHom (k := k) (towerArrow k m _ hb) (towerArrow k m _ hb') := by
  subst hm
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨T, cT, mT⟩ := h.exists_circled hp hl hx hc
  exact hasFreeHom_circledBlocks (k := k) (h.config.isState.layerSides hj)
    (h.config'.isState.layerSides hj) (sum_sideBottoms_config h.config hj)
    ((sum_sideBottoms_config h.config' hj).trans (congrArg List.sum h.outside_eq.1.symm)) cT mT
    hb hb' rfl (by omega) hfree

omit [Nontrivial k]

variable {k : Type} [Field k]
  {f f' : towerArrow k u.length _ hS ⟶ towerArrow k u.length _ hS'}
  (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
    (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)

include hfree

/-- **In a free window split moves are local moves.** -/
theorem IsWindowChange.isStageMove (hf : IsSplitMove (2 * j) f) :
    IsStageMove (2 * j) _ _ hS hS' f := by
  obtain ⟨x', y', z', x'', y'', z'', m', c', hB, hB', g, R, hR, hlift⟩ := hf
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := h.exists_window hbase hl
  obtain ⟨G, hG, -, hret⟩ := h.exists_isLift_block hl hbase rfl rfl rfl hb hb' hlift
  obtain ⟨R', hR'⟩ := hret ⟨R, hR⟩
  exact hG.isStageMove
    ((h.hasFreeHom_block hp hl hx hc hq rfl hb hb' hfree).ne_zero_of_retraction hR')

/-- **In a free window local moves agree up to units.** -/
theorem IsWindowChange.eqUpToUnit_moves (hf : IsStageMove (2 * j) _ _ hS hS' f)
    (hf' : IsStageMove (2 * j) _ _ hS hS' f') : EqUpToUnit k f f' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g, hg, hl₁⟩ := hf.exists_isLift
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g', hg', hl₂⟩ := hf'.exists_isLift
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := h.exists_window hbase hl
  obtain ⟨G, hG, hne, -⟩ := h.exists_isLift_block hl hbase rfl rfl rfl hb hb' hl₁
  obtain ⟨G', hG', hne', -⟩ := h.exists_isLift_block hl hbase rfl rfl rfl hb hb' hl₂
  exact hG.eqUpToUnit hG' ((h.hasFreeHom_block hp hl hx hc hq rfl hb hb' hfree).eqUpToUnit
    (hne hg) (hne' hg'))

end FoamCat

end
