/-
A shift added at one level, carried up from the lowest.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.ShiftMove
import Canon.Lemmas.FoamCategories.Kirby.Windows.SplitMoves
import Canon.Lemmas.FoamCategories.Kirby.Windows.TurnRun

/-!
# Shifts raised at one level

A configuration has one tower for every level at which a given amount is added to the shift, and
moves of shifts lead from that with the lowest level raised to all the others.  At a window whose classes
are free on one, all local moves between these towers are one move carried along the raises, also
where the raised level changes inside the window.  So composites of local moves in different
windows can be compared in the towers with the lowest level raised.

## Main definitions

* `FoamCat.shiftBump`: shifts raised at one level.
* `FoamCat.IsShiftRaise`: moves of the raised level, each one up.

## Main results

* `FoamCat.IsConfig.exists_isShiftRaise`: raises exist.
* `FoamCat.IsWindowChange.eqUpToUnit_raise`: local moves are carried along them.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- The shifts `q`, raised by `z` at the level `l`. -/
def shiftBump (z : ℤ) (q : ℕ → ℤ) (l i : ℕ) : ℤ :=
  q i + if i = l then z else 0

/-- A local move followed by an isomorphism of the same three stages is a local move. -/
theorem IsStageMove.comp_lift {k : Type} [CommRing k] {n b pos : ℕ}
    {S S' S'' : List TowerStage} {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}
    {hS'' : towerAfter n S'' = b} {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    (hf : IsStageMove pos S S' hS hS' f) {x y z x' y' z' : TowerStage} {m c : ℕ}
    {hB : towerAfter m [x, y, z] = c} {hB' : towerAfter m [x', y', z'] = c}
    {e : towerArrow k m [x, y, z] hB ⟶ towerArrow k m [x', y', z'] hB'} [IsIso e]
    {E : towerArrow k n S' hS' ⟶ towerArrow k n S'' hS''} (hE : IsLift pos e E) :
    IsStageMove pos S S'' hS hS'' (f ≫ E) := by
  obtain ⟨x₀, y₀, z₀, x₁, y₁, z₁, md, cd, h₀, h₁, g, hg, lf⟩ := hf.exists_isLift
  obtain ⟨A, R, hA, -, -, eA', hlA, -⟩ := id lf
  obtain ⟨pre, post, hpre, -, eE, -, hl, -⟩ := id hE
  obtain ⟨rfl, i₁⟩ := List.append_inj (eA'.symm.trans eE) (hlA.trans hl.symm)
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at i₁
  obtain ⟨rfl, rfl, rfl, -⟩ := i₁
  obtain rfl : md = m := hA.symm.trans hpre
  obtain rfl : cd = c := h₁.symm.trans hB
  exact (lf.comp hE).isStageMove (comp_isIso_ne_zero hg e)

variable {r : ℕ} {u : List Bool} {ls : List (TangleLayer r)} {base : Option (Fin r) → ℕ}
  {k : Type} [CommRing k] {b : ℕ}

section Raise

variable (k) in
/-- **Raises**: from the tower of a configuration with the shift raised at a level to that
with it raised as much at the level above, a move of the shift. -/
def IsShiftRaise (z : ℤ) (ν : ℕ × ℕ → ℕ) (P : ℕ → List (ℕ × List PlanarPiece)) (q : ℕ → ℤ)
    (hS : ∀ p, towerAfter u.length (stateTower ls base ν P p) = b)
    (e : ∀ i, towerArrow k u.length (stateTower ls base ν P (shiftBump z q i)) (hS _) ⟶
      towerArrow k u.length (stateTower ls base ν P (shiftBump z q (i + 1))) (hS _)) : Prop :=
  ∀ i < ls.length, IsShiftMove (2 * i) z (e i)

variable {z : ℤ} {ν : ℕ × ℕ → ℕ} {W : ℕ × ℕ → List PlanarPiece} {q : ℕ → ℤ}

/-- **Raises exist.** -/
theorem IsConfig.exists_isShiftRaise
    (hS : ∀ p, towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) p) = b) :
    ∃ e, IsShiftRaise k z ν (configPieces u ls base ν W) q hS e := by
  have key : ∀ i, ∃ e : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q i)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q (i + 1))) (hS _),
      i < ls.length → IsShiftMove (2 * i) z e := by
    intro i
    by_cases hi : i < ls.length
    · obtain ⟨pre, post, hlen, -, e₀, e₁⟩ := stateTower_surgery_layer (base := base) (μ := ν)
        (μ' := ν) (P := configPieces u ls base ν W) (P' := configPieces u ls base ν W)
        (q := shiftBump z q i) (q' := shiftBump z q (i + 1)) hi (fun _ _ _ => rfl)
        (fun j h h' => by simp [shiftBump, h, h']) fun _ _ _ => rfl
      obtain ⟨e, he⟩ := exists_isShiftMove (k := k) (hS := hS _) (hS₂ := hS _) (a := z)
        (pre := pre) (post := post) (hₓ := junctionBalance ls base i)
        (hz := junctionBalance ls base (i + 1)) (y := layerStage ν ls[i] i)
        (u := sideWord (configPieces u ls base ν W i))
        (v := sideWord (configPieces u ls base ν W (i + 1)))
        (qx := junctionBalance ls base i + q i)
        (qx' := junctionBalance ls base i + shiftBump z q i i)
        (qz := junctionBalance ls base (i + 1) + q (i + 1))
        (qz' := junctionBalance ls base (i + 1) + shiftBump z q (i + 1) (i + 1))
        (by simp [shiftBump]; ring) (by simp [shiftBump]; ring)
        (e₀.trans (by simp [stateStage, shiftBump]))
        (e₁.trans (by simp [stateStage, shiftBump]))
      exact ⟨e, fun _ => hlen ▸ he⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using key
  exact ⟨e, he⟩

variable {hS : ∀ p, towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) p) = b}
  {e : ∀ i, towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q i)) (hS _) ⟶
    towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q (i + 1))) (hS _)}

/-- Composites of raises are isomorphisms. -/
theorem IsShiftRaise.isIso (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e) {l : ℕ}
    (hl : l ≤ ls.length) : IsIso (seqComp e l) :=
  isIso_seqComp l fun i hi => (he i (hi.trans_le hl)).isIso

variable {ν' : ℕ × ℕ → ℕ} {W' : ℕ × ℕ → List PlanarPiece}
  {hS' : ∀ p, towerAfter u.length
    (stateTower ls base ν' (configPieces u ls base ν' W') p) = b}
  {e' : ∀ i, towerArrow k u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q i)) (hS' _) ⟶
    towerArrow k u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q (i + 1))) (hS' _)}

/-- A local move between the lowest raised towers passes the raises. -/
theorem IsShiftRaise.exists_localMove
    (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e)
    (he' : IsShiftRaise k z ν' (configPieces u ls base ν' W') q hS' e') {j : ℕ}
    {g₀ : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q 0)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q 0)) (hS' _)}
    (hg : IsStageMove (2 * j) _ _ (hS _) (hS' _) g₀) :
    ∀ {l : ℕ}, l ≤ ls.length → ∃ g : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q l)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q l)) (hS' _),
      IsStageMove (2 * j) _ _ (hS _) (hS' _) g ∧ g₀ ≫ seqComp e' l = seqComp e l ≫ g
  | 0, _ => ⟨g₀, hg, (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | l + 1, hl => by
    obtain ⟨g, hg', eg⟩ := IsShiftRaise.exists_localMove he he' hg (Nat.le_of_succ_le hl)
    obtain ⟨g₂, h₂, e₂⟩ := (he l hl).exists_localMove (he' l hl) hg'
    refine ⟨g₂, h₂, ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e' l) eg).trans
      ((Category.assoc _ _ _).trans ((congrArg (seqComp e l ≫ ·) e₂).trans
        (Category.assoc _ _ _).symm)))

end Raise

section Carry

variable {k : Type} [Field k] {v : List Bool} {z : ℤ} {ν ν' : ℕ × ℕ → ℕ}
  {W W' : ℕ × ℕ → List PlanarPiece} {q : ℕ → ℤ} {j t : ℕ} {σ : Segment r} {l : TangleLayer r}
  {hS : ∀ p, towerAfter u.length (stateTower ls base ν (configPieces u ls base ν W) p) = b}
  {hS' : ∀ p, towerAfter u.length
    (stateTower ls base ν' (configPieces u ls base ν' W') p) = b}
  {e : ∀ i, towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q i)) (hS _) ⟶
    towerArrow k u.length
      (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q (i + 1))) (hS _)}
  {e' : ∀ i, towerArrow k u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q i)) (hS' _) ⟶
    towerArrow k u.length
      (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q (i + 1))) (hS' _)}

/-- **Local moves are carried along the raises.**  At a window without circle whose change is a
move of words, a local move from the tower raised at `l₁` to that raised at `l₂`, equal levels or
both at the window, is up to a unit the move between the lowest raised towers. -/
theorem IsWindowChange.eqUpToUnit_raise
    (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
      (v.map fun b => (none, b))) (hbase : base none = 1)
    (h : ∀ p p' : ℕ → ℤ, (∀ i, i ≠ j → i ≠ j + 1 → p i = p' i) →
      IsWindowChange u ls base (j, t) σ ν ν' W W' p p')
    (hl : ls[j]? = some l) {x : List PlanarPiece}
    (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) x)
    (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) x 0)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base ν W j)
      (configPieces u ls base ν W (j + 1)), IsCapsCups p.1 p.2)
    (he : IsShiftRaise k z ν (configPieces u ls base ν W) q hS e)
    (he' : IsShiftRaise k z ν' (configPieces u ls base ν' W') q hS' e') {l₁ l₂ : ℕ}
    (hlev : l₁ = l₂ ∨ (l₁ = j ∨ l₁ = j + 1) ∧ (l₂ = j ∨ l₂ = j + 1)) (h₁ : l₁ ≤ ls.length)
    {g₀ : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q 0)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q 0)) (hS' _)}
    (hg₀ : IsStageMove (2 * j) _ _ (hS _) (hS' _) g₀)
    {g : towerArrow k u.length
        (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q l₁)) (hS _) ⟶
      towerArrow k u.length
        (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q l₂)) (hS' _)}
    (hg : IsStageMove (2 * j) _ _ (hS _) (hS' _) g) :
    EqUpToUnit k (seqComp e l₁ ≫ g) (g₀ ≫ seqComp e' l₂) := by
  have hj : j < ls.length := (List.getElem?_eq_some_iff.1 hl).1
  have unique : ∀ {a a' : ℕ}, (a = a' ∨ (a = j ∨ a = j + 1) ∧ (a' = j ∨ a' = j + 1)) →
      ∀ f f' : towerArrow k u.length
          (stateTower ls base ν (configPieces u ls base ν W) (shiftBump z q a)) (hS _) ⟶
        towerArrow k u.length
          (stateTower ls base ν' (configPieces u ls base ν' W') (shiftBump z q a')) (hS' _),
      IsStageMove (2 * j) _ _ (hS _) (hS' _) f →
        IsStageMove (2 * j) _ _ (hS _) (hS' _) f' → EqUpToUnit k f f' := by
    intro a a' ha f f' hf hf'
    have hout : ∀ i, i ≠ j → i ≠ j + 1 → shiftBump z q a i = shiftBump z q a' i := fun i h₁ h₂ => by
      rcases ha with rfl | ⟨ha, ha'⟩
      · rfl
      · simp [shiftBump, show i ≠ a by omega, show i ≠ a' by omega]
    refine (h _ _ hout).eqUpToUnit_moves hp hl hbase hx hc ?_ hfree hf hf'
    rcases ha with rfl | ⟨rfl | rfl, rfl | rfl⟩ <;> simp [shiftBump] <;> ring
  obtain ⟨g₁, hg₁, eg⟩ := he.exists_localMove he' hg₀ h₁
  rcases hlev with rfl | ⟨rfl | rfl, rfl | rfl⟩
  · rw [eg]
    exact (unique (Or.inl rfl) g g₁ hg hg₁).comp_left _
  · rw [eg]
    exact (unique (Or.inl rfl) g g₁ hg hg₁).comp_left _
  · -- up one level inside the window
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, le⟩ := he' _ hj
    have hg₂ := hg₁.comp_lift le
    have := (unique (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩) g _ hg hg₂).comp_left (seqComp e _)
    refine this.trans (.of_eq ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e' _) eg.symm).trans (Category.assoc _ _ _))
  · -- down one level inside the window
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, le⟩ := he' _ hj
    have hg₂ := hg.comp_lift le
    obtain ⟨c, hu⟩ := (unique (Or.inl rfl) _ g₁ hg₂ hg₁).comp_left (seqComp e _)
    have := (he' _ hj).isIso
    refine ⟨c, (cancel_mono (e' _)).1 ?_⟩
    exact (Category.assoc _ _ _).trans (hu.trans ((congrArg ((c : k) • ·)
      (eg.symm.trans (Category.assoc _ _ _).symm)).trans (Linear.smul_comp _ _ _ _ _ _).symm))
  · rw [eg]
    exact (unique (Or.inl rfl) g g₁ hg hg₁).comp_left _

end Carry

end FoamCat

end
