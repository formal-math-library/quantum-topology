/-
Moves along one chain of a doubled diagram, read in the cut state.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceWindows
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.CutMoves

/-!
# Transport along pieces

Two states of a doubled diagram that differ at one layer are refined from two cut states that
differ in one window.  If the classes of maps between those windows are free on one, all moves
along the chain in the refined window are a scalar times one map of the cut states, read through
the refinements; the scalar is not zero if the moves are isomorphisms.  The same holds for moves
in the further layers.

## Main results

* `FoamCat.IsRefinement.exists_eq_smul_freeLift`, `FoamCat.IsRefinement.exists_eq_smul_bottom`:
  moves in a refined window, also one over a straight lowest stage.
* `FoamCat.IsPushedState.exists_eq_smul_lower`, `FoamCat.IsPushedState.exists_eq_smul_upper`:
  **moves in a block**.
* `FoamCat.IsPushedState.exists_eq_smul_cut`: **moves in the further layers**.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {k : Type} [Field k] {n b : ℕ} {S S' : List TowerStage}
  {hS : towerAfter n S = b} {hS' : towerAfter n S' = b}

section Refinement

variable {p q m e m' e' : ℕ} {s : TowerStage} {A B : List RefinedItem}
  {X Y L Bk X' Y' L' Bk' : List TowerStage} {P : ℕ → List TowerStage}
  {hP : ∀ x, towerAfter n (P x) = b}
  {F : ∀ x, towerArrow k n (P x) (hP x) ⟶ towerArrow k n (P (x + 1)) (hP (x + 1))}
  {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}

/-- **Moves in a refined window** are a scalar times a map of the windows, if the maps between
these are free on one. -/
theorem IsRefinement.exists_eq_smul_freeLift {s' : TowerStage} (es : s = s')
    (h : IsWindowPair n b p q m e m' e' s A B X Y L Bk X' Y' L' Bk')
    (hlen : Bk.length = Bk'.length ∧ X.length = X'.length ∧ Y.length = Y'.length ∧
      L.length = L'.length)
    (hf : IsFreeLift (1 + (itemsCoarse A).length) (X.length + L.length + Y.length) f)
    {θ : towerArrow k n S hS ⟶ towerArrow k n (P 0) (hP 0)} {t : ℕ}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n (P t) (hP t)}
    (hθ : IsRefinement n s [] (A ++ (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B))) θ)
    (hθ' : IsRefinement n s' []
      (A ++ (X'.map Sum.inl ++ .inr (L', Bk') :: (Y'.map Sum.inl ++ B))) θ')
    {pos : ℕ → ℕ} {Q : ℕ → Prop}
    (hF : ∀ x < t, 1 + (itemsFine A).length ≤ pos x ∧
      pos x + 3 ≤ 1 + (itemsFine A).length + (X.length + Bk.length + Y.length) ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos x) G (F x) ∧ (Q x → IsIso G)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k n (P x) (hP x)) F t = c • (f ≫ θ') ∧
      ((∀ x < t, Q x) → c ≠ 0) := by
  subst es
  obtain ⟨m₀, c₀, B₀, B₀', hB₀, hB₀', G, hl, hl', hfree, hG, hlift⟩ := hf
  obtain ⟨eS, -⟩ := hθ.shape
  obtain ⟨eS', -⟩ := hθ'.shape
  obtain ⟨pre, post, hpre, -, e₀, e₀', hp, -⟩ := id hlift
  have cut : ∀ (X L Bk Y : List TowerStage),
      s :: ([] ++ itemsCoarse (A ++ (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B)))) =
        (s :: itemsCoarse A) ++ ((X ++ (L ++ Y)) ++ itemsCoarse B) := fun X L Bk Y => by
    simp [itemsCoarse, List.flatMap_map]
  rw [cut] at eS eS'
  have hl₀ : (s :: itemsCoarse A).length = pre.length := by simp; omega
  obtain ⟨rfl, e₁⟩ := List.append_inj (e₀.symm.trans eS) hl₀.symm
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (by simp; omega)
  obtain ⟨-, e₁'⟩ := List.append_inj (e₀'.symm.trans eS') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e₁' (by
    obtain ⟨-, h₁, h₂, h₃⟩ := hlen
    simp; omega)
  obtain rfl : m₀ = p :=
    hpre.symm.trans ((towerAfter_stage_cons n _ _).trans h.prefix_fits.towerAfter_eq.1)
  obtain rfl : c₀ = q :=
    hB₀.symm.trans (towerAfter_window h.below.1 (towerAfter_window h.blocks.1.coarse h.above.1))
  obtain ⟨c, e, hc⟩ := IsRefinement.exists_eq_smul_moves h ⟨hlen.1, hlen.2.1, hlen.2.2.1⟩ hfree hG
    hlift hθ rfl hθ' hF
  exact ⟨c, by simpa using e, hc⟩

/-- **Moves in the lowest refined window** and the straight stage under it are a scalar times a
map of the windows above that stage, if the maps between these are free on one. -/
theorem IsRefinement.exists_eq_smul_bottom {s' : TowerStage} (es : s = s') (hs : s.word = [])
    (h : IsWindowPair n b p q m e m' e' s [] B [] Y L Bk [] Y' L' Bk')
    (hlen : Bk.length = Bk'.length ∧ Y.length = Y'.length ∧ L.length = L'.length)
    (hf : IsFreeLift 1 (L.length + Y.length) f)
    {θ : towerArrow k n S hS ⟶ towerArrow k n (P 0) (hP 0)} {t : ℕ}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n (P t) (hP t)}
    (hθ : IsRefinement n s [] (.inr (L, Bk) :: (Y.map Sum.inl ++ B)) θ)
    (hθ' : IsRefinement n s' [] (.inr (L', Bk') :: (Y'.map Sum.inl ++ B)) θ')
    {pos : ℕ → ℕ} {Q : ℕ → Prop}
    (hF : ∀ x < t, pos x + 3 ≤ 1 + (Bk.length + Y.length) ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos x) G (F x) ∧ (Q x → IsIso G)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k n (P x) (hP x)) F t = c • (f ≫ θ') ∧
      ((∀ x < t, Q x) → c ≠ 0) := by
  subst es
  obtain ⟨eS, eT⟩ := hθ.shape
  obtain ⟨eS', eT'⟩ := hθ'.shape
  obtain ⟨m₀, c₀, B₀, B₀', hB₀, hB₀', G, hl, hl', hfree, hG, hlift⟩ := hf
  obtain ⟨pre, post, hpre, -, e₀, e₀', hp, -⟩ := id hlift
  have cut : ∀ L Bk Y : List TowerStage, s :: ([] ++ itemsCoarse (.inr (L, Bk) :: (Y.map Sum.inl ++
      B))) = [s] ++ ((L ++ Y) ++ itemsCoarse B) := fun L Bk Y => by
    simp [itemsCoarse, List.flatMap_map]
  rw [cut] at eS eS'
  obtain ⟨rfl, e₁⟩ := List.append_inj (e₀.symm.trans eS) (by simp [hp])
  obtain ⟨rfl, -⟩ := List.append_inj e₁ (by simp [hl])
  obtain ⟨-, e₁'⟩ := List.append_inj (e₀'.symm.trans eS') rfl
  obtain ⟨rfl, -⟩ := List.append_inj e₁' (by
    obtain ⟨-, h₁, h₂⟩ := hlen
    simp; omega)
  obtain rfl : m₀ = p := hpre.symm.trans h.prefix_fits.towerAfter_eq.1
  have hq : towerAfter m₀ (L ++ Y) = q :=
    towerAfter_window h.below.1 (towerAfter_window h.blocks.1.coarse h.above.1)
  obtain rfl : c₀ = q := hB₀.symm.trans hq
  -- the straight stage under the window is the same before and after
  have hshift : itemsShift (.inr (L', Bk') :: (Y'.map Sum.inl ++ B)) =
      itemsShift (.inr (L, Bk) :: (Y.map Sum.inl ++ B)) := by
    simp [itemsShift, h.shift]
  set d := itemsShift (.inr (L, Bk) :: (Y.map Sum.inl ++ B))
  rw [hshift] at eT'
  have hw : loweredStage s d = straightStage (s.hShift - d) (s.qShift - d) :=
    Prod.ext rfl (Prod.ext rfl hs)
  have fine : ∀ Bk Y L : List TowerStage,
      itemsFine (.inr (L, Bk) :: (Y.map Sum.inl ++ B)) = (Bk ++ Y) ++ itemsFine B :=
    fun Bk Y L => by simpa using itemsFine_blockWindow [] Y L Bk B
  rw [hw, List.nil_append, fine] at eT eT'
  have hn : n = m₀ := by
    simpa [towerAfter, TowerStage.word, hs, wordAfter] using hpre
  subst hn
  have hs₁ : towerAfter n [straightStage (s.hShift - d) (s.qShift - d)] = n := rfl
  have hE : towerAfter n (Bk ++ Y) = c₀ :=
    towerAfter_window h.below.1 (towerAfter_window h.blocks.1.fine h.above.1)
  have hE' : towerAfter n (Bk' ++ Y') = c₀ :=
    towerAfter_window h.below.2 (towerAfter_window h.blocks.2.fine h.above.2)
  have hW : towerAfter n (straightStage (s.hShift - d) (s.qShift - d) :: (Bk ++ Y)) = c₀ :=
    towerAfter_window hs₁ hE
  obtain ⟨W', hW', G', hlen', eW, hG', hiso⟩ := exists_passWindow (S := P) (f := F) (Q := Q)
    (pre := []) (post := itemsFine B) (pos := pos)
    (W := straightStage (s.hShift - d) (s.qShift - d) :: (Bk ++ Y))
    (by rw [eT]; simp) rfl hW t fun x hx => by
      obtain ⟨h₁, h₂⟩ := hF x hx
      exact ⟨Nat.zero_le _, by simp at h₁ ⊢; omega, h₂⟩
  obtain rfl : W' = straightStage (s.hShift - d) (s.qShift - d) :: (Bk' ++ Y') := by
    refine (List.append_inj (t₁ := itemsFine B) (t₂ := itemsFine B)
      (by simpa using eW.symm.trans eT') ?_).1
    rw [hlen']
    simp [hlen.1, hlen.2.1]
  have hb := extendBelow_straight_bijective (k := k) (s.hShift - d) (s.qShift - d) hs₁ hE hE' hW
    hW'
  obtain ⟨g, rfl⟩ := hb.2 G'
  obtain ⟨c, e, hc⟩ := IsRefinement.exists_eq_smul_window h (hD := hB₀) (hD' := hB₀') (hE := hE)
    (hE' := hE') (g := G) (g₁ := g) hfree hG hθ hθ' hlift
    (hG'.of_extendBelow hs₁ rfl rfl (by rw [eqToHom_refl, eqToHom_refl]; simp; rfl))
  refine ⟨c, e, fun hQ => hc ?_⟩
  have : IsIso (extendBelow [straightStage (s.hShift - d) (s.qShift - d)] hs₁ hE hE' hW hW' g) :=
    hiso hQ
  obtain ⟨g', hg'⟩ := (extendBelow_straight_bijective (k := k) (s.hShift - d) (s.qShift - d) hs₁
    hE' hE hW' hW).2
      (inv (extendBelow [straightStage (s.hShift - d) (s.qShift - d)] hs₁ hE hE' hW hW' g))
  have hret : g ≫ g' = 𝟙 _ := by
    refine (extendBelow_straight_bijective (k := k) (s.hShift - d) (s.qShift - d) hs₁ hE hE hW
      hW).1 ?_
    simp only at hg' ⊢
    rw [← extendBelow_comp (hB' := hE') (h' := hW'), extendBelow_id, hg', IsIso.hom_inv_id]
  exact (HasFreeHom.refinedWindow h.below.1 h.blocks.1 h.above.1 h.below.2 h.blocks.2 h.above.2
    h.shift (hE := hE) (hE' := hE') hfree).ne_zero_of_retraction hret

end Refinement

namespace IsPushedState

variable {r : ℕ} {D : TangleStrand r → List (TangleStrand r)} {u v : List Bool}
  {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ i : ℕ}
  {base base' : Option (Fin r) → ℕ} {a : ℕ} {μ' μ'' : ℕ × ℕ → ℕ} {qf qf' : ℕ → ℤ}
  {f₀ f₀' : ℕ × ℕ → ℕ → ℕ} {ν ν' : ℕ × ℕ → ℕ} {q q' s s' : ℕ → ℤ}
  {Ml Mu Ml' Mu' : List (List ℕ)} {γ γ' : TowerStage} {S S' : List TowerStage}
  {hS : towerAfter u.length S = v.length} {hS' : towerAfter u.length S' = v.length}
  {P : ℕ → List TowerStage} {hP : ∀ x, towerAfter u.length (P x) = v.length}
  {F : ∀ x, towerArrow k u.length (P x) (hP x) ⟶ towerArrow k u.length (P (x + 1)) (hP (x + 1))}
  {f : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'}
  {θ : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hP 0)} {t : ℕ}
  {θ' : towerArrow k u.length S' hS' ⟶ towerArrow k u.length (P t) (hP t)}
  {pos : ℕ → ℕ} {Q : ℕ → Prop}
  (h : IsPushedState D T T' mid j₀ base base' μ' a qf f₀ ν q q' Ml Mu)
  (h' : IsPushedState D T T' mid j₀ base base' μ'' a qf' f₀' ν' s s' Ml' Mu')

include h h'

/-- **Moves in a block below the further layers** are a scalar times the change of its layer,
read through the refinements. -/
theorem exists_eq_smul_lower
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hi : i < j₀) (hit : i < T.layers.length)
    (hf₀ : ∀ l t, l ≠ i → f₀ (l, t) = f₀' (l, t)) (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hμ : ∀ l t, (l < blockBottom D T.layers i ∨ blockBottom D T.layers (i + 1) ≤ l) →
      μ' (l, t) = μ'' (l, t))
    (hM : Ml = Ml' ∧ Mu = Mu') (hq : ∀ l, l ≠ i → l ≠ i + 1 → q l = s l) (hq' : q' = s')
    (hmid : h.middle = h'.middle)
    (h0 : stateStage T.layers base h.lowerBundles q 0 =
      stateStage T.layers base h'.lowerBundles s 0)
    (hbot : i = 0 → (stateStage T.layers base h.lowerBundles q 0).word = [])
    (hp : (sideBottoms (h.lowerBundles i)).sum = (sideBottoms (h'.lowerBundles i)).sum)
    (ht : (sideTops (h.lowerBundles (i + 1))).sum = (sideTops (h'.lowerBundles (i + 1))).sum)
    (hθ : IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ)
    (hθ' : IsRefinement u.length (stateStage T.layers base h'.lowerBundles s 0) []
      (h'.items γ) θ')
    (hf : IsFreeLift (2 * i) 3 f)
    (hF : ∀ x < t, 2 * blockBottom D T.layers i ≤ pos x ∧
      pos x + 3 ≤ 2 * blockBottom D T.layers (i + 1) + 1 ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos x) G (F x) ∧ (Q x → IsIso G)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k u.length (P x) (hP x)) F t =
        c • (f ≫ θ') ∧ ((∀ x < t, Q x) → c ≠ 0) := by
  obtain ⟨A, B, X, X', _, _, _, _, _, _, eX, eX', eI, eI', hc, hfine, hpair⟩ :=
    h.exists_window_lower h' hγ hi hit hf₀ hν hμ hM hq hq' hmid h0 hp ht
  rw [eI] at hθ
  rw [eI'] at hθ'
  have hb := h.length_block hit
  have hb' := h'.length_block hit
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · obtain rfl : A = [] := by
      rcases A with _ | ⟨x, A⟩
      · rfl
      · obtain ⟨d, hd⟩ : ∃ d, j₀ = d + 1 := ⟨j₀ - 1, by omega⟩
        have e : x = .inr ([layerStage ν T.layers[0] 0], h.block 0) := by
          have := congrArg List.head? eI
          simpa [items, refinedPairs, hd, List.range'_succ, List.getElem?_eq_getElem hit] using
            this.symm
        subst e
        simp [itemsCoarse] at hc
    simp only [if_pos] at eX eX'
    subst eX eX'
    simp only [List.map_nil, List.nil_append] at hθ hθ'
    obtain ⟨eS, -⟩ := hθ.shape
    obtain ⟨eS', -⟩ := hθ'.shape
    obtain ⟨_, _, W, W', _, _, _, hW, hW', -, -, P₀, Q₀, -, -, e, e', hP₀, -⟩ := id hf
    obtain rfl := List.length_eq_zero_iff.1 hP₀
    rw [← h0] at eS'
    rw [show stateStage T.layers base h.lowerBundles q 0 = straightStage _ _ from
      Prod.ext rfl (Prod.ext rfl (hbot rfl))] at eS eS'
    obtain ⟨x, W, rfl⟩ := List.exists_cons_of_length_eq_add_one hW
    obtain ⟨y, W', rfl⟩ := List.exists_cons_of_length_eq_add_one hW'
    obtain rfl := (List.cons.inj (e.symm.trans eS)).1
    obtain rfl := (List.cons.inj (e'.symm.trans eS')).1
    refine IsRefinement.exists_eq_smul_bottom (pos := pos) (Q := Q) h0 (hbot rfl) hpair
      ⟨by omega, rfl, by simp only [List.length_singleton]⟩
      (IsFreeLift.dropBelow (pre := []) hf e e' rfl (by simpa using hW) (by simpa using hW'))
      hθ hθ' fun x hx => ?_
    obtain ⟨-, h₂, h₃⟩ := hF x hx
    refine ⟨?_, h₃⟩
    simp [blockBottom] at h₂ hb ⊢
    omega
  · refine IsRefinement.exists_eq_smul_freeLift (pos := pos) (Q := Q) h0 hpair
      ⟨by omega, by rw [eX, eX']; split <;> rfl, rfl, by simp only [List.length_singleton]⟩ ?_
      hθ hθ' fun x hx => ?_
    · rw [hc, eX, if_neg hpos.ne', max_eq_left (by omega)]
      exact hf
    · obtain ⟨h₁, h₂, h₃⟩ := hF x hx
      have := blockBottom_succ (D := D)
        (List.getElem?_eq_getElem (show 0 < T.layers.length by omega))
      have := List.length_pos_iff.2
        (isPath_laneBlock h.doubling (T.layers[0]'(by omega))).1
      have := blockBottom_mono (D := D) T.layers (show 0 + 1 ≤ i from hpos)
      refine ⟨by omega, ?_, h₃⟩
      rw [hfine, eX, if_neg hpos.ne']
      simp
      omega

/-- **Moves in a block above the further layers** are a scalar times the change of its layer,
read through the refinements. -/
theorem exists_eq_smul_upper
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hi : j₀ ≤ i) (hit : i < T.layers.length)
    (hf₀ : ∀ l t, l ≠ i → f₀ (l, t) = f₀' (l, t)) (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hμ : ∀ l t, (l < blockBottom D T.layers i + mid.length ∨
      blockBottom D T.layers (i + 1) + mid.length ≤ l) → μ' (l, t) = μ'' (l, t))
    (hM : Ml = Ml' ∧ Mu = Mu') (hq : q = s) (hq' : ∀ l, l ≠ i → l ≠ i + 1 → q' l = s' l)
    (hmid : h.middle = h'.middle)
    (hp : (sideBottoms (h.upperBundles i)).sum = (sideBottoms (h'.upperBundles i)).sum)
    (ht : (sideTops (h.upperBundles (i + 1))).sum = (sideTops (h'.upperBundles (i + 1))).sum)
    (hθ : IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ)
    (hθ' : IsRefinement u.length (stateStage T.layers base h'.lowerBundles s 0) []
      (h'.items γ) θ')
    (hf : IsFreeLift (2 * i + 2) 3 f)
    (hF : ∀ x < t, 2 * (blockBottom D T.layers i + mid.length) ≤ pos x ∧
      pos x + 3 ≤ 2 * (blockBottom D T.layers (i + 1) + mid.length) + 1 ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos x) G (F x) ∧ (Q x → IsIso G)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k u.length (P x) (hP x)) F t =
        c • (f ≫ θ') ∧ ((∀ x < t, Q x) → c ≠ 0) := by
  obtain ⟨A, B, _, _, _, _, _, _, h0, eI, eI', hc, hfine, hpair⟩ :=
    h.exists_window_upper h' hγ hi hit hf₀ hν hμ hM hq hq' hmid hp ht
  rw [eI] at hθ
  rw [eI'] at hθ'
  have hb := h.length_block hit
  have hb' := h'.length_block hit
  refine IsRefinement.exists_eq_smul_freeLift (pos := pos) (Q := Q) h0 hpair
    ⟨by omega, rfl, rfl, by simp only [List.length_singleton]⟩ (hc ▸ hf) hθ hθ'
    fun x hx => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hF x hx
  refine ⟨by omega, ?_, h₃⟩
  simp only [List.length_singleton]
  omega

/-- **Moves in the further layers** are a scalar times the change of the stage over them, read
through the refinements. -/
theorem exists_eq_smul_cut
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hγ' : IsStageBlock (sideTops (h'.lowerBundles j₀)).sum (sideBottoms (h'.upperBundles j₀)).sum
      [γ'] h'.middle)
    (hd : blockShift [γ] h.middle = blockShift [γ'] h'.middle)
    (hf₀ : ∀ l t, f₀ (l, t) = f₀' (l, t)) (hν : ∀ l t, ν (l, t) = ν' (l, t))
    (hμ : ∀ l t, (l < blockBottom D T.layers j₀ ∨
      blockBottom D T.layers j₀ + mid.length ≤ l) → μ' (l, t) = μ'' (l, t))
    (hq : ∀ l, l ≠ j₀ → q l = s l) (hq' : ∀ l, l ≠ j₀ → q' l = s' l)
    (hθ : IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ)
    (hθ' : IsRefinement u.length (stateStage T.layers base h'.lowerBundles s 0) []
      (h'.items γ') θ')
    (hf : IsFreeLift (2 * j₀) 3 f)
    (hF : ∀ x < t, 2 * blockBottom D T.layers j₀ ≤ pos x ∧
      pos x + 3 ≤ 2 * (blockBottom D T.layers j₀ + mid.length) + 1 ∧
      ∃ (x₁ x₂ x₃ y₁ y₂ y₃ : TowerStage) (l₀ l' : ℕ) (hl : towerAfter l₀ [x₁, x₂, x₃] = l')
        (hl' : towerAfter l₀ [y₁, y₂, y₃] = l')
        (G : towerArrow k l₀ [x₁, x₂, x₃] hl ⟶ towerArrow k l₀ [y₁, y₂, y₃] hl'),
        IsLift (pos x) G (F x) ∧ (Q x → IsIso G)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k u.length (P x) (hP x)) F t =
        c • (f ≫ θ') ∧ ((∀ x < t, Q x) → c ≠ 0) := by
  obtain ⟨A, B, _, _, _, _, _, _, h0, eI, eI', hc, hfine, hpair⟩ :=
    h.exists_window_cut h' hγ hγ' hd hf₀ hν hμ hq hq'
  rw [eI] at hθ
  rw [eI'] at hθ'
  have hle : blockBottom D T.layers j₀ + mid.length ≤ T'.layers.length := by
    have := blockBottom_mono (D := D) T.layers h.lt.le
    have := h.length_layers
    omega
  have hm : h.middle.length + 1 = 2 * mid.length :=
    length_innerPairs (List.length_pos_iff.2 h.mid_ne) hle
  have hm' : h'.middle.length + 1 = 2 * mid.length :=
    length_innerPairs (List.length_pos_iff.2 h.mid_ne) hle
  refine IsRefinement.exists_eq_smul_freeLift (pos := pos) (Q := Q) h0 hpair
    ⟨by omega, rfl, rfl, rfl⟩ (hc ▸ hf) hθ hθ'
    fun x hx => ?_
  obtain ⟨h₁, h₂, h₃⟩ := hF x hx
  refine ⟨by omega, ?_, h₃⟩
  simp only [List.length_singleton]
  omega

end IsPushedState

end FoamCat

end
