/-
Squares of changes of configurations.
-/
import Canon.Lemmas.FoamCategories.Kirby.Windows.SplitMoves
import Canon.Lemmas.FoamCategories.Kirby.Windows.SquareConfig

/-!
# Squares of changes of configurations

Four configurations differ at two segments.  If the layers are apart the two changes commute up to
a unit, and so they do in one layer if the first block has no circle.  In neighbouring layers some
split moves make a commuting square, and two moves that end at the last configuration in windows
without circle are completed to a square by split moves that leave the first.

## Main results

* `FoamCat.IsWindowChange.eqUpToUnit_far`: layers apart.
* `FoamCat.IsWindowChange.eqUpToUnit_sameLayer`: one layer.
* `FoamCat.IsSplitSquare.exists_commSquare`, `FoamCat.IsSplitSquare.exists_square`: neighbouring
  layers.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

open PlanarPiece in
/-- Circles put into one more entry. -/
theorem CircledSegments.set {T U : List (ℕ × List PlanarPiece)} {d e t a : ℕ}
    {v w : List PlanarPiece} (h : CircledSegments T U d) (ht : U[t]? = some (a, v))
    (hw : CirclesIn a v w e) : CircledSegments T (U.set t (a, w)) (d + e) := by
  obtain ⟨U₁, U₃, rfl, hset⟩ := exists_cut_getElem? ht
  rw [hset]
  exact h.put hw

open PlanarPiece in
/-- Moves in one more entry. -/
theorem SideMove.set {T U : List (ℕ × List PlanarPiece)} (h : SideMove T U) (t : ℕ)
    {x y : ℕ × List PlanarPiece} (hxy : y.1 = x.1 ∧ WordMove x.1 x.2 y.2) :
    SideMove (T.set t x) (U.set t y) := by
  induction h generalizing t with
  | nil => exact List.Forall₂.nil
  | cons h₁ h₂ ih =>
    cases t
    exacts [.cons hxy h₂, .cons h₁ (ih _)]

/-- Retractions compose. -/
theorem retraction_comp {C : Type*} [Category C] {X Y Z : C} {f : X ⟶ Y} {r : Y ⟶ X} {g : Y ⟶ Z}
    {r' : Z ⟶ Y} (h : f ≫ r = 𝟙 X) (h' : g ≫ r' = 𝟙 Y) : (f ≫ g) ≫ r' ≫ r = 𝟙 X := by
  rw [Category.assoc, ← Category.assoc g r' r, h', Category.id_comp, h]

variable {k : Type} [Field k] {r : ℕ} {u v : List Bool} {ls : List (TangleLayer r)}
  {base : Option (Fin r) → ℕ} {ν : Bool → Bool → ℕ × ℕ → ℕ}
  {W : Bool → Bool → ℕ × ℕ → List PlanarPiece} {q : Bool → Bool → ℕ → ℤ} {b : ℕ}
  (hp : IsPath TangleStrand.reverse PEmpty.elim PEmpty.elim (u.map fun b => (none, b)) ls
    (v.map fun b => (none, b))) (hbase : base none = 1)
  {j j' t t' : ℕ} {σ σ' : Segment r} {l : TangleLayer r}
  {hS : ∀ a c, towerAfter u.length
    (stateTower ls base (ν a c) (configPieces u ls base (ν a c) (W a c)) (q a c)) = b}
  {f₁ : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS true false)}
  {f₂ : towerArrow k u.length _ (hS true false) ⟶ towerArrow k u.length _ (hS true true)}
  {e₂ : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS false true)}
  {e₁ : towerArrow k u.length _ (hS false true) ⟶ towerArrow k u.length _ (hS true true)}
  (L : ∀ c, IsWindowChange u ls base (j, t) σ (ν false c) (ν true c) (W false c) (W true c)
    (q false c) (q true c))
  (R : ∀ a, IsWindowChange u ls base (j', t') σ' (ν a false) (ν a true) (W a false) (W a true)
    (q a false) (q a true))

omit hp hbase in
/-- A change far from a layer leaves its block. -/
theorem IsWindowChange.configBlock_eq {ν ν' : ℕ × ℕ → ℕ} {W W' : ℕ × ℕ → List PlanarPiece}
    {q q' : ℕ → ℤ} (h : IsWindowChange u ls base (j', t') σ' ν ν' W W' q q')
    (hfar : j + 1 < j' ∨ j' + 1 < j) (l : TangleLayer r) :
    configBlock u ls base ν' W' q' l j = configBlock u ls base ν W q l j ∧
      belowMultiplicities u ls base ν' j = belowMultiplicities u ls base ν j := by
  obtain ⟨l', -, hσ⟩ := segmentAt_eq_some.1 h.segment
  have hend : ∀ P : ℕ × ℕ, (P = σ'.tail ∨ P = σ'.head) → P.1 = j' ∨ P.1 = j' + 1 := fun P hP => by
    rcases ((isEnd_layerSegments hσ).1 P).1 (hP.imp Eq.symm Eq.symm) with ⟨e, -⟩ | ⟨e, -⟩
    exacts [Or.inl e, Or.inr e]
  have hP : ∀ i, i = j ∨ i = j + 1 →
      configPieces u ls base ν' W' i = configPieces u ls base ν W i := fun i hi =>
    configPieces_congr (fun P => (h.words_eq (i, P)
      (fun e => by have := hend (i, P) (Or.inl e); simp only at this; omega)
      (fun e => by have := hend (i, P) (Or.inr e); simp only at this; omega)).symm)
      fun i' s hi' => (h.mult_eq (i', s) fun e => by
        have := congrArg Prod.fst e
        simp only at this
        omega).symm
  have hq : ∀ i, i = j ∨ i = j + 1 → q' i = q i := fun i hi =>
    (h.shift_eq i (by simp only; omega) (by simp only; omega)).symm
  have hy : layerStage ν' l j = layerStage ν l j := layerStage_congr l fun s =>
    (h.mult_eq (j, s) fun e => by
      have := congrArg Prod.fst e
      simp only at this
      omega).symm
  refine ⟨?_, ?_⟩
  · simp [configBlock, stateStage, hP j (Or.inl rfl), hP (j + 1) (Or.inr rfl), hq j (Or.inl rfl),
      hq (j + 1) (Or.inr rfl), hy]
  · rcases j with _ | i
    · rfl
    · simp only [belowMultiplicities]
      cases ls[i]? with
      | none => rfl
      | some l₂ => exact List.map_congr_left fun s _ => (h.mult_eq (i, s) fun e => by
          have := congrArg Prod.fst e
          simp only at this
          omega).symm

include hp hbase L R in
/-- **Changes in layers apart commute up to a unit.** -/
theorem IsWindowChange.eqUpToUnit_far (hjj : j + 1 < j') (hl : ls[j]? = some l)
    {l' : TangleLayer r} (hl' : ls[j']? = some l') {d d' : ℕ} {x x' : List PlanarPiece}
    (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
      (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
      (W true false σ.tail ++ W true false σ.head) x)
    (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
      (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
      (W false false σ.tail ++ W false false σ.head) x d)
    (hq : q false false j + q false false (j + 1) = q true false j + q true false (j + 1) + d)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base (ν false false) (W false false) j)
      (configPieces u ls base (ν false false) (W false false) (j + 1)), IsCapsCups p.1 p.2)
    (hx' : WordMove (startMultiplicity j' (belowMultiplicities u ls base (ν false false) j')
      (aboveMultiplicities u ls base (ν false false) (j' + 1)) σ')
      (W false true σ'.tail ++ W false true σ'.head) x')
    (hc' : CirclesIn (startMultiplicity j' (belowMultiplicities u ls base (ν false false) j')
      (aboveMultiplicities u ls base (ν false false) (j' + 1)) σ')
      (W false false σ'.tail ++ W false false σ'.head) x' d')
    (hq' : q false false j' + q false false (j' + 1) =
      q false true j' + q false true (j' + 1) + d')
    (hfree' : ∀ p ∈ layerThrough l' (configPieces u ls base (ν false false) (W false false) j')
      (configPieces u ls base (ν false false) (W false false) (j' + 1)), IsCapsCups p.1 p.2)
    (h₁ : IsStageMove (2 * j) _ _ (hS false false) (hS true false) f₁)
    (h₂ : IsStageMove (2 * j') _ _ (hS true false) (hS true true) f₂)
    (k₂ : IsStageMove (2 * j') _ _ (hS false false) (hS false true) e₂)
    (k₁ : IsStageMove (2 * j) _ _ (hS false true) (hS true true) e₁) :
    EqUpToUnit k (f₁ ≫ f₂) (e₂ ≫ e₁) := by
  obtain ⟨-, -, -, -, -, -, hb, hb'⟩ := (L false).exists_window hbase hl
  obtain ⟨-, -, -, -, -, -, hd, hd'⟩ := (R false).exists_window hbase hl'
  obtain ⟨e00, m01⟩ := (R false).configBlock_eq (j := j) (Or.inl hjj) l
  obtain ⟨e10, -⟩ := (R true).configBlock_eq (j := j) (Or.inl hjj) l
  obtain ⟨d00, n10⟩ := (L false).configBlock_eq (j := j') (Or.inr hjj) l'
  obtain ⟨d01, -⟩ := (L true).configBlock_eq (j := j') (Or.inr hjj) l'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₁, ng₁, i₁⟩ := h₁.exists_isLift
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₂, ng₂, i₂⟩ := h₂.exists_isLift
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₃, ng₃, i₃⟩ := k₂.exists_isLift
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₄, ng₄, i₄⟩ := k₁.exists_isLift
  obtain ⟨G₁, l₁, n₁, -⟩ := (L false).exists_isLift_block hl hbase rfl rfl rfl hb hb' i₁
  obtain ⟨G₄, l₄, n₄, -⟩ := (L true).exists_isLift_block hl hbase e00 e10 (congrArg List.sum m01)
    hb hb' i₄
  obtain ⟨G₃, l₃, n₃, -⟩ := (R false).exists_isLift_block hl' hbase rfl rfl rfl hd hd' i₃
  obtain ⟨G₂, l₂, n₂, -⟩ := (R true).exists_isLift_block hl' hbase d00 d01
    (congrArg List.sum n10) hd hd' i₂
  have fG := (L false).hasFreeHom_block hp hl (k := k) hx hc hq rfl hb hb' hfree
  have fH := (R false).hasFreeHom_block hp hl' (k := k) hx' hc' hq' rfl hd hd' hfree'
  exact IsLift.eqUpToUnit_far (k := k) (fG.eqUpToUnit (n₁ ng₁) (n₄ ng₄))
    (fH.eqUpToUnit (n₃ ng₃) (n₂ ng₂)) l₁ l₂ l₃ l₄ rfl (by simp [configBlock]; omega)

include hbase L in
/-- **Changes in one layer commute up to a unit.** -/
theorem IsWindowChange.eqUpToUnit_sameLayer
    (R : ∀ a, IsWindowChange u ls base (j, t') σ' (ν a false) (ν a true) (W a false) (W a true)
      (q a false) (q a true)) (hl : ls[j]? = some l) {d : ℕ}
    {T : List (ℕ × List PlanarPiece)}
    (hc : CircledSegments (layerThrough l (configPieces u ls base (ν false false) (W false false) j)
      (configPieces u ls base (ν false false) (W false false) (j + 1))) T d)
    (hm : SideMove T (layerThrough l (configPieces u ls base (ν true true) (W true true) j)
      (configPieces u ls base (ν true true) (W true true) (j + 1))))
    (hq : q false false j + q false false (j + 1) = q true true j + q true true (j + 1) + d)
    (hfree : ∀ p ∈ layerThrough l (configPieces u ls base (ν false false) (W false false) j)
      (configPieces u ls base (ν false false) (W false false) (j + 1)), IsCapsCups p.1 p.2)
    (h₁ : IsSplitMove (2 * j) f₁) (h₂ : IsSplitMove (2 * j) f₂) (k₂ : IsSplitMove (2 * j) e₂)
    (k₁ : IsSplitMove (2 * j) e₁) :
    EqUpToUnit k (f₁ ≫ f₂) (e₂ ≫ e₁) := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hl
  obtain ⟨-, -, -, -, -, -, hb₀, hb₁⟩ := (L false).exists_window hbase hl
  obtain ⟨-, -, -, -, -, -, -, hb₂⟩ := (R false).exists_window hbase hl
  obtain ⟨-, -, -, -, -, -, -, hb₃⟩ := (R true).exists_window hbase hl
  obtain ⟨m₁, c₁⟩ := (L false).outside_eq
  obtain ⟨m₂, c₂⟩ := (R false).outside_eq
  simp only at hb₀ hb₁ hb₂ hb₃ m₁ c₁ m₂ c₂
  rw [← m₁, ← c₁] at hb₃
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₁, R₁, r₁, i₁⟩ := h₁
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₂, R₂, r₂, i₂⟩ := h₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₃, R₃, r₃, i₃⟩ := k₂
  obtain ⟨_, _, _, _, _, _, _, _, _, _, g₄, R₄, r₄, i₄⟩ := k₁
  obtain ⟨G₁, l₁, -, s₁⟩ := (L false).exists_isLift_block hl hbase rfl rfl rfl hb₀ hb₁ i₁
  obtain ⟨G₂, l₂, -, s₂⟩ := (R true).exists_isLift_block hl hbase rfl rfl
    (congrArg List.sum m₁.symm) hb₁ hb₃ i₂
  obtain ⟨G₃, l₃, -, s₃⟩ := (R false).exists_isLift_block hl hbase rfl rfl rfl hb₀ hb₂ i₃
  obtain ⟨G₄, l₄, -, s₄⟩ := (L true).exists_isLift_block hl hbase rfl rfl
    (congrArg List.sum m₂.symm) hb₂ hb₃ i₄
  obtain ⟨R₁, q₁⟩ := s₁ ⟨_, r₁⟩
  obtain ⟨R₂, q₂⟩ := s₂ ⟨_, r₂⟩
  obtain ⟨R₃, q₃⟩ := s₃ ⟨_, r₃⟩
  obtain ⟨R₄, q₄⟩ := s₄ ⟨_, r₄⟩
  have hn := (sum_sideBottoms_config (L false).config hj)
  have hn' : (sideBottoms (configPieces u ls base (ν true true) (W true true) j)).sum =
      (belowMultiplicities u ls base (ν false false) j).sum := by
    rw [sum_sideBottoms_config (R true).config' hj, ← (R true).outside_eq.1, ← m₁]
  have hfr := hasFreeHom_circledBlocks (k := k) ((L false).config.isState.layerSides hj)
    ((R true).config'.isState.layerSides hj) hn hn' hc hm hb₀ hb₃ rfl (by omega) hfree
  exact IsLift.eqUpToUnit_same hfr (hfr.ne_zero_of_retraction (retraction_comp q₁ q₂))
    (hfr.ne_zero_of_retraction (retraction_comp q₃ q₄)) l₁ l₂ l₃ l₄

variable {cu cd : List PlanarPiece}

include hp hbase in
/-- **Changes in neighbouring layers commute**: some split moves make a commuting square. -/
theorem IsSplitSquare.exists_commSquare {l' : TangleLayer r}
    (h : IsSplitSquare u ls base ν W j t t' σ σ' cu cd)
    (L : ∀ c, IsWindowChange u ls base (j, t) σ (ν false c) (ν true c) (W false c) (W true c)
      (q false c) (q true c))
    (R : ∀ a, IsWindowChange u ls base (j + 1, t') σ' (ν a false) (ν a true) (W a false) (W a true)
      (q a false) (q a true))
    (hl : ls[j]? = some l) (hl' : ls[j + 1]? = some l') {d d' : ℕ} (hd : d ≤ 1) (hd' : d' ≤ 1)
    (hlo : ∃ x, WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W true false σ.tail ++ if σ.head = σ'.tail then cu else W true false σ.head) x ∧
      CirclesIn (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W false false σ.tail ++ if σ.head = σ'.tail then [] else W false false σ.head) x d)
    (hhi : ∃ x, WordMove (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ')
        (W false true σ'.tail ++ if σ'.head = σ.tail then cd else W false true σ'.head) x ∧
      CirclesIn (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ')
        (W false false σ'.tail ++ if σ'.head = σ.tail then [] else W false false σ'.head) x d')
    (qlo : q false false j + q false false (j + 1) = q true false j + q true false (j + 1) + d)
    (qhi : q false false (j + 1) + q false false (j + 2) =
      q false true (j + 1) + q false true (j + 2) + d')
    (qmid : q true true (j + 1) + q false false (j + 1) =
      q true false (j + 1) + q false true (j + 1)) :
    ∃ (F : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS true false))
      (F₂ : towerArrow k u.length _ (hS true false) ⟶ towerArrow k u.length _ (hS true true))
      (E : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS false true))
      (E₁ : towerArrow k u.length _ (hS false true) ⟶ towerArrow k u.length _ (hS true true)),
      IsSplitMove (2 * j) F ∧ IsSplitMove (2 * (j + 1)) F₂ ∧ IsSplitMove (2 * (j + 1)) E ∧
        IsSplitMove (2 * j) E₁ ∧ F ≫ F₂ = E ≫ E₁ := by
  obtain ⟨x₀, hx₀, hc₀⟩ := hlo
  obtain ⟨x₁, hx₁, hc₁⟩ := hhi
  obtain ⟨sLo, cLo⟩ := h.isCircleChange_lower hp hl hl' hx₀ hc₀
  obtain ⟨sHi, cHi⟩ := h.isCircleChange_upper hp hl hl' hx₁ hc₁
  obtain ⟨TL, cL, mL⟩ := cLo.circled
  obtain ⟨TH, cH, mH⟩ := cHi.circled
  have qx : ∀ a b, q a b j = q a false j := fun a b => by
    cases b
    · rfl
    · exact ((R a).shift_eq j (by simp) (by simp only; omega)).symm
  have qw : ∀ a b, q a b (j + 2) = q false b (j + 2) := fun a b => by
    cases a
    · rfl
    · exact ((L b).shift_eq (j + 2) (by simp) (by simp only; omega)).symm
  have qJ : ∀ a b, q a b (j + 1) =
      q a false (j + 1) + (q false b (j + 1) - q false false (j + 1)) := fun a b => by
    cases a <;> cases b <;> omega
  have yx : ∀ a b, layerStage (ν a b) l j = layerStage (ν a false) l j := fun a b => by
    cases b
    · rfl
    · exact layerStage_congr l fun s => (h.mult_upper a _ (by simp)).symm
  have yw : ∀ a b, layerStage (ν a b) l' (j + 1) = layerStage (ν false b) l' (j + 1) :=
    fun a b => by
    cases a
    · rfl
    · exact layerStage_congr l' fun s => (h.mult_lower b _ (by simp)).symm
  have ml : ∀ a b, (belowMultiplicities u ls base (ν a b) j).sum =
      (belowMultiplicities u ls base (ν false false) j).sum := fun a b => by
    have hj := (List.getElem?_eq_some_iff.1 hl).1.le
    rw [← (h.config a b).isState.bottoms_eq j hj, h.pieces_lower a b,
      (h.config a false).isState.bottoms_eq j hj]
    cases a
    · rfl
    · exact congrArg List.sum (L false).outside_eq.1.symm
  have mh : ∀ a b, (belowMultiplicities u ls base (ν a b) (j + 1)).sum =
      (belowMultiplicities u ls base (ν a false) (j + 1)).sum := fun a b => by
    cases b
    · rfl
    · exact congrArg List.sum (R a).outside_eq.1.symm
  -- the blocks
  let SL : Bool → Bool → List TowerStage := fun a b =>
    [(junctionBalance ls base j, junctionBalance ls base j + q a false j,
        sideWord (configPieces u ls base (ν a false) (W a false) j)), layerStage (ν a false) l j,
      (junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q a b (j + 1),
        sideWord (configPieces u ls base (ν a b) (W a b) (j + 1)))]
  let SH : Bool → Bool → List TowerStage := fun a b =>
    [(junctionBalance ls base (j + 1), junctionBalance ls base (j + 1) + q a b (j + 1),
        sideWord (configPieces u ls base (ν a b) (W a b) (j + 1))),
      layerStage (ν false b) l' (j + 1),
      (junctionBalance ls base (j + 2), junctionBalance ls base (j + 2) + q false b (j + 2),
        sideWord (configPieces u ls base (ν false b) (W false b) (j + 2)))]
  have eL : ∀ a b, configBlock u ls base (ν a b) (W a b) (q a b) l j = SL a b := fun a b => by
    simp only [SL, configBlock, stateStage, yx a b, qx a b, h.pieces_lower a b]
  have eH : ∀ a b, configBlock u ls base (ν a b) (W a b) (q a b) l' (j + 1) = SH a b :=
    fun a b => by
    simp only [SH, configBlock, stateStage, yw a b, qw a b, h.pieces_upper a b]
  have tL : ∀ a b, towerAfter (belowMultiplicities u ls base (ν false false) j).sum (SL a b) =
      (aboveMultiplicities u ls base (ν false b) (j + 1)).sum := fun a b => by
    obtain ⟨-, -, -, -, -, -, t₀, t₁⟩ := (L b).exists_window hbase hl
    have e : (belowMultiplicities u ls base (ν false b) j).sum =
        (belowMultiplicities u ls base (ν false false) j).sum := ml false b
    rw [← eL a b, ← e]
    cases a
    exacts [t₀, t₁]
  have tH : ∀ a b, towerAfter (belowMultiplicities u ls base (ν a false) (j + 1)).sum (SH a b) =
      (aboveMultiplicities u ls base (ν false false) (j + 2)).sum := fun a b => by
    obtain ⟨-, -, -, -, -, -, t₀, t₁⟩ := (R a).exists_window hbase hl'
    have e : (aboveMultiplicities u ls base (ν a false) (j + 2)).sum =
        (aboveMultiplicities u ls base (ν false false) (j + 2)).sum := by
      have hj := (List.getElem?_eq_some_iff.1 hl').1
      rw [← (h.config a false).isState.tops_eq _ hj, h.pieces_upper a false,
        (h.config false false).isState.tops_eq _ hj]
    rw [← eH a b, ← e]
    cases b
    exacts [t₀, t₁]
  -- maps of the blocks
  obtain ⟨F₀, lF⟩ := (L false).exists_lift_block (k := k) hl hbase (eL false false) (eL true false)
    rfl (tL false false) (tL true false) 0 (hS := hS false false) (hS' := hS true false)
  obtain ⟨H₀, lH⟩ := (R true).exists_lift_block (k := k) hl' hbase (eH true false) (eH true true)
    rfl (tH true false) (tH true true) 0 (hS := hS true false) (hS' := hS true true)
  obtain ⟨E₀, lE⟩ := (R false).exists_lift_block (k := k) hl' hbase (eH false false) (eH false true)
    rfl (tH false false) (tH false true) 0 (hS := hS false false) (hS' := hS false true)
  obtain ⟨G₀, lG⟩ := (L true).exists_lift_block (k := k) hl hbase (eL false true) (eL true true)
    (ml false true) (tL false true) (tL true true) 0 (hS := hS false true) (hS' := hS true true)
  have hmid : ∀ a b,
      sideBottoms (levelPieces (levelWord u ls (j + 1)) (midMultiplicities ν j l l' σ σ')
        (aboveMultiplicities u ls base (ν false b) (j + 1)) (upperWords W j σ σ' cd b) (j + 1)) =
      sideTops (levelPieces (levelWord u ls (j + 1))
        (belowMultiplicities u ls base (ν a false) (j + 1)) (midMultiplicities ν j l l' σ σ')
        (lowerWords W j σ σ' cu a) (j + 1)) := fun a b =>
    (h.isLevel_upper hp hl hl' b).spec.2.1.trans (h.isLevel_lower hp hl hl' a).spec.2.2.1.symm
  obtain ⟨G', G'', H', H'', F, F₂, E, E₁,
    ⟨⟨RG, hG⟩, ⟨RG', hG'⟩, ⟨RH, hH⟩, ⟨RH', hH'⟩⟩, ⟨lF', lF₂, lE', lE₁⟩, he⟩ :=
    exists_adjacentLayers (k := k)
    (μ := fun a => ν a false) (μ' := fun b => ν false b) (J := j)
    (m := fun a => (belowMultiplicities u ls base (ν a false) (j + 1)).sum)
    (c := fun b => (aboveMultiplicities u ls base (ν false b) (j + 1)).sum)
    (Z := fun a b => configPieces u ls base (ν a b) (W a b) (j + 1))
    (ql := fun a => junctionBalance ls base (j + 1) + q a false (j + 1))
    (qh := fun b => q false b (j + 1) - q false false (j + 1))
    (hx := junctionBalance ls base j) (hJ := junctionBalance ls base (j + 1))
    (hw := junctionBalance ls base (j + 2))
    (qx := fun a => junctionBalance ls base j + q a false j)
    (qJ := fun a b => junctionBalance ls base (j + 1) + q a b (j + 1))
    (qw := fun b => junctionBalance ls base (j + 2) + q false b (j + 2))
    (pos := 2 * j) sLo sHi
    (fun a => by
      rw [(h.config a false).isState.bottoms_eq j (List.getElem?_eq_some_iff.1 hl).1.le]
      exact ml a false)
    (fun a => congrArg List.sum (h.isLevel_lower hp hl hl' a).spec.2.1)
    (fun b => congrArg List.sum (h.isLevel_upper hp hl hl' b).spec.2.1)
    (fun b => congrArg List.sum (h.isLevel_upper hp hl hl' b).spec.2.2.1)
    hd hd' cL mL cH mH hmid (h.sideMove_level hp hl hl')
    (fun a b => (h.config a b).isState.planar _ (List.getElem?_eq_some_iff.1 hl').1.le)
    (fun a b => by rw [qJ a b]; ring)
    (by omega) (by omega)
    tL tH lF lH lE lG
  exact ⟨F, F₂, E, E₁, ⟨_, _, _, _, _, _, _, _, tL false false, tL true false, G', RG, hG, lF'⟩,
    ⟨_, _, _, _, _, _, _, _, tH true false, tH true true, H'', RH', hH', lF₂⟩,
    ⟨_, _, _, _, _, _, _, _, tH false false, tH false true, H', RH, hH, lE'⟩,
    ⟨_, _, _, _, _, _, _, _, tL false true, tL true true, G'', RG', hG', lE₁⟩, he⟩

include hp hbase in
/-- **Changes in neighbouring layers.**  Moves that end at the last configuration, in windows
without circle, are completed to a square by split moves that leave the first. -/
theorem IsSplitSquare.exists_square {l' : TangleLayer r}
    (h : IsSplitSquare u ls base ν W j t t' σ σ' cu cd)
    (L : ∀ c, IsWindowChange u ls base (j, t) σ (ν false c) (ν true c) (W false c) (W true c)
      (q false c) (q true c))
    (R : ∀ a, IsWindowChange u ls base (j + 1, t') σ' (ν a false) (ν a true) (W a false) (W a true)
      (q a false) (q a true))
    (hl : ls[j]? = some l) (hl' : ls[j + 1]? = some l') {d d' : ℕ} (hd : d ≤ 1) (hd' : d' ≤ 1)
    (hlo : ∃ x, WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W true false σ.tail ++ if σ.head = σ'.tail then cu else W true false σ.head) x ∧
      CirclesIn (startMultiplicity j (belowMultiplicities u ls base (ν false false) j)
        (aboveMultiplicities u ls base (ν false false) (j + 1)) σ)
        (W false false σ.tail ++ if σ.head = σ'.tail then [] else W false false σ.head) x d)
    (hhi : ∃ x, WordMove (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ')
        (W false true σ'.tail ++ if σ'.head = σ.tail then cd else W false true σ'.head) x ∧
      CirclesIn (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν false false) (j + 1))
        (aboveMultiplicities u ls base (ν false false) (j + 2)) σ')
        (W false false σ'.tail ++ if σ'.head = σ.tail then [] else W false false σ'.head) x d')
    (hlo₁ : ∃ x, WordMove (startMultiplicity j (belowMultiplicities u ls base (ν false true) j)
        (aboveMultiplicities u ls base (ν false true) (j + 1)) σ)
        (W true true σ.tail ++ W true true σ.head) x ∧
      CirclesIn (startMultiplicity j (belowMultiplicities u ls base (ν false true) j)
        (aboveMultiplicities u ls base (ν false true) (j + 1)) σ)
        (W false true σ.tail ++ W false true σ.head) x d)
    (hhi₁ : ∃ x, WordMove (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν true false) (j + 1))
        (aboveMultiplicities u ls base (ν true false) (j + 2)) σ')
        (W true true σ'.tail ++ W true true σ'.head) x ∧
      CirclesIn (startMultiplicity (j + 1)
        (belowMultiplicities u ls base (ν true false) (j + 1))
        (aboveMultiplicities u ls base (ν true false) (j + 2)) σ')
        (W true false σ'.tail ++ W true false σ'.head) x d')
    (qlo : q false false j + q false false (j + 1) = q true false j + q true false (j + 1) + d)
    (qhi : q false false (j + 1) + q false false (j + 2) =
      q false true (j + 1) + q false true (j + 2) + d')
    (qmid : q true true (j + 1) + q false false (j + 1) =
      q true false (j + 1) + q false true (j + 1))
    (flo : ∀ p ∈ layerThrough l (configPieces u ls base (ν false true) (W false true) j)
      (configPieces u ls base (ν false true) (W false true) (j + 1)), IsCapsCups p.1 p.2)
    (fhi : ∀ p ∈ layerThrough l' (configPieces u ls base (ν true false) (W true false) (j + 1))
      (configPieces u ls base (ν true false) (W true false) (j + 2)), IsCapsCups p.1 p.2)
    (h₂ : IsStageMove (2 * (j + 1)) _ _ (hS true false) (hS true true) f₂)
    (k₁ : IsStageMove (2 * j) _ _ (hS false true) (hS true true) e₁) :
    ∃ (F : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS true false))
      (E : towerArrow k u.length _ (hS false false) ⟶ towerArrow k u.length _ (hS false true)),
      IsSplitMove (2 * j) F ∧ IsSplitMove (2 * (j + 1)) E ∧ EqUpToUnit k (F ≫ f₂) (E ≫ e₁) := by
  obtain ⟨F, F₂, E, E₁, hF, hF₂, hE, hE₁, he⟩ :=
    h.exists_commSquare (k := k) (hS := hS) hp hbase L R hl hl' hd hd' hlo hhi qlo qhi qmid
  obtain ⟨y₀, hy₀, hd₀⟩ := hlo₁
  obtain ⟨y₁, hy₁, hd₁⟩ := hhi₁
  have := (R false).shift_eq j (by simp) (by simp only; omega)
  have := (R true).shift_eq j (by simp) (by simp only; omega)
  have := (L false).shift_eq (j + 2) (by simp) (by simp only; omega)
  have := (L true).shift_eq (j + 2) (by simp) (by simp only; omega)
  have qL : q false true j + q false true (j + 1) =
      q true true j + q true true (j + 1) + (d : ℤ) := by omega
  have qR : q true false (j + 1) + q true false (j + 2) =
      q true true (j + 1) + q true true (j + 2) + (d' : ℤ) := by omega
  exact ⟨F, E, hF, hE, (((R true).eqUpToUnit_moves hp hl' hbase hy₁ hd₁ qR fhi h₂
      ((R true).isStageMove hp hl' hbase hy₁ hd₁ qR fhi hF₂)).comp_left F).trans
    ((EqUpToUnit.of_eq he).trans (((L true).eqUpToUnit_moves hp hl hbase hy₀ hd₀ qL flo
      ((L true).isStageMove hp hl hbase hy₀ hd₀ qL flo hE₁) k₁).comp_left E))⟩

omit hbase in
include hp in
/-- **Two segments of one layer** get their circles at once. -/
theorem IsWindowChange.exists_circled_both {ν ν' ν'' : ℕ × ℕ → ℕ}
    {W W' W'' : ℕ × ℕ → List PlanarPiece} {q q' q'' : ℕ → ℤ} {d d' : ℕ} {x x' : List PlanarPiece}
    (h : IsWindowChange u ls base (j, t) σ ν ν' W W' q q')
    (h' : IsWindowChange u ls base (j, t') σ' ν' ν'' W' W'' q' q'') (hne : t ≠ t')
    (hl : ls[j]? = some l)
    (hx : WordMove (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W' σ.tail ++ W' σ.head) x)
    (hc : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν j)
      (aboveMultiplicities u ls base ν (j + 1)) σ) (W σ.tail ++ W σ.head) x d)
    (hx' : WordMove (startMultiplicity j (belowMultiplicities u ls base ν' j)
      (aboveMultiplicities u ls base ν' (j + 1)) σ') (W'' σ'.tail ++ W'' σ'.head) x')
    (hc' : CirclesIn (startMultiplicity j (belowMultiplicities u ls base ν' j)
      (aboveMultiplicities u ls base ν' (j + 1)) σ') (W' σ'.tail ++ W' σ'.head) x' d') :
    ∃ T, CircledSegments
        (layerThrough l (configPieces u ls base ν W j) (configPieces u ls base ν W (j + 1))) T
          (d + d') ∧
      SideMove T (layerThrough l (configPieces u ls base ν'' W'' j)
        (configPieces u ls base ν'' W'' (j + 1))) := by
  obtain ⟨g, hT, fn, -⟩ := h.layerThrough_eq hp hl
  obtain ⟨g', hT', fn', -⟩ := h'.layerThrough_eq hp hl
  rw [hT] at g' hT'
  rw [List.getElem?_set_ne hne] at g'
  obtain ⟨e, ho⟩ := hc.orient fn (segmentForward j σ)
  obtain ⟨f, f'⟩ := orientWord_move hx.symm (hc.spec fn).1 (segmentForward j σ)
  obtain ⟨e', ho'⟩ := hc'.orient fn' (segmentForward j σ')
  obtain ⟨f₁, f₁'⟩ := orientWord_move hx'.symm (hc'.spec fn').1 (segmentForward j σ')
  refine ⟨_, Nat.zero_add d ▸ (CircledSegments.refl.set g ho) |>.set
    (by rw [List.getElem?_set_ne hne]; exact g') ho', ?_⟩
  rw [hT']
  refine SideMove.set (SideMove.set (List.forall₂_same.2 fun _ _ => ⟨rfl, .refl _ _⟩) t ?_) t' ?_
  · exact ⟨f.trans e, (congrArg (WordMove · _ _) e).mp f'⟩
  · exact ⟨f₁.trans e', (congrArg (WordMove · _ _) e').mp f₁'⟩

end FoamCat

end
