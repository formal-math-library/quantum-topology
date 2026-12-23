/-
Towers in which some stages are replaced by blocks.
-/
import Canon.Lemmas.FoamCategories.Kirby.RegionHoms
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.ShiftCarry
import Canon.Lemmas.FoamCategories.Kirby.Windows.Squares

/-!
# Refined towers

A tower refines by replacing some of its stages by blocks with isotopic words; the shifts by
which the blocks differ come out of the lowest stage.  The map between the two towers carries
them one after the other, from the highest block down.  A map of a window without blocks commutes
with it up to the scalars with which it passes straight strands, exactly for a single stage, and
a map of a window with one block becomes a map of the refined window.

## Main definitions

* `FoamCat.RefinedItem`, `FoamCat.itemsCoarse`, `FoamCat.itemsFine`: the two towers.
* `FoamCat.blockShift`, `FoamCat.itemsShift`: the shifts that come out of the lowest stage.
* `FoamCat.IsRefinement`: the map between the towers.

## Main results

* `FoamCat.exists_isRefinement`: it exists and is an isomorphism.
* `FoamCat.IsRefinement.comm_plain`: maps of windows without blocks.
* `FoamCat.exists_refinedWindow`: maps of windows with one block.
-/

open CategoryTheory BarNatan Bicategory

noncomputable section

namespace FoamCat

/-- A part of a refined tower: a stage that stays, or stages with the block that replaces them. -/
abbrev RefinedItem := TowerStage ⊕ (List TowerStage × List TowerStage)

/-- The coarse stages. -/
def itemsCoarse (R : List RefinedItem) : List TowerStage :=
  R.flatMap (Sum.elim (fun x => [x]) Prod.fst)

/-- The refined stages. -/
def itemsFine (R : List RefinedItem) : List TowerStage :=
  R.flatMap (Sum.elim (fun x => [x]) Prod.snd)

/-- The shift by which a block differs from the stages that it replaces. -/
def blockShift (L Bk : List TowerStage) : ℤ :=
  ((2 * stagesHShift Bk + wordCrossings (stagesWord Bk)) -
    (2 * stagesHShift L + wordCrossings (stagesWord L))) / 2

/-- The shift that comes out of the lowest stage. -/
def itemsShift (R : List RefinedItem) : ℤ :=
  (R.map (Sum.elim (fun _ => 0) fun B => blockShift B.1 B.2)).sum

/-- A stage with both shifts lowered by `d`. -/
def loweredStage (s : TowerStage) (d : ℤ) : TowerStage :=
  (s.hShift - d, s.qShift - d, s.word)

/-- Stages and a block with isotopic words and the same difference of their two shifts. -/
structure IsStageBlock (m e : ℕ) (L Bk : List TowerStage) : Prop where
  coarse : towerAfter m L = e
  fine : towerAfter m Bk = e
  isotopy : IsotopyMove m (stagesWord L) (stagesWord Bk)
  parity : 2 ∣ (2 * stagesHShift Bk + wordCrossings (stagesWord Bk)) -
    (2 * stagesHShift L + wordCrossings (stagesWord L))
  shifts : stagesQShift L - stagesHShift L = stagesQShift Bk - stagesHShift Bk

/-- The parts fit, from `m` strands to `b`. -/
def IsRefinable : ℕ → List RefinedItem → ℕ → Prop
  | m, [], b => m = b
  | m, .inl x :: R, b => IsRefinable (towerAfter m [x]) R b
  | m, .inr B :: R, b =>
    IsStageBlock m (towerAfter m B.1) B.1 B.2 ∧ IsRefinable (towerAfter m B.1) R b

variable {k : Type} [CommRing k] {n b : ℕ} {s : TowerStage}

/-- A chosen isomorphism between two regions, if they have one. -/
def regionMap {m e : ℕ} (S T : List TowerStage) (hS : towerAfter m S = e)
    (hT : towerAfter m T = e) : towerArrow k m S hS ⟶ towerArrow k m T hT :=
  open scoped Classical in
  if h : Nonempty (towerArrow k m S hS ≅ towerArrow k m T hT) then h.some.hom else 0

theorem isIso_regionMap {m e : ℕ} {S T : List TowerStage} (hS : towerAfter m S = e)
    (hT : towerAfter m T = e) (hw : IsotopyMove m (stagesWord S) (stagesWord T))
    (hh : 2 * stagesHShift S + wordCrossings (stagesWord S) =
      2 * stagesHShift T + wordCrossings (stagesWord T))
    (hq : stagesQShift S - stagesQShift T = stagesHShift S - stagesHShift T) :
    IsIso (regionMap (k := k) S T hS hT) := by
  have h : Nonempty (towerArrow k m S hS ≅ towerArrow k m T hT) :=
    (nonempty_iso_stages (k := k) hw hS hT hh hq).map fun i => tangleKomIso i
  rw [regionMap, dif_pos h]
  infer_instance

/-- The lowest stage gives up a shift. -/
theorem isIso_regionMap_lowered {n₁ : ℕ} (s : TowerStage) (D d : ℤ)
    (h : towerAfter n [loweredStage s D] = n₁)
    (h' : towerAfter n [loweredStage s (D + d), straightStage d d] = n₁) :
    IsIso (regionMap (k := k) [loweredStage s D] [loweredStage s (D + d), straightStage d d]
      h h') := by
  have hw : stagesWord [loweredStage s D] =
      stagesWord [loweredStage s (D + d), straightStage d d] := by
    simp [stagesWord, loweredStage]
  refine isIso_regionMap _ _ (IsotopyMove.of_eq hw) ?_ ?_
  · rw [hw]
    simp [stagesHShift, loweredStage, TowerStage.hShift]
    omega
  · simp [stagesHShift, stagesQShift, loweredStage, TowerStage.hShift, TowerStage.qShift]
    omega

/-- A block absorbs its shift. -/
theorem IsStageBlock.isIso_regionMap {m e : ℕ} {L Bk : List TowerStage}
    (h : IsStageBlock m e L Bk)
    (hL : towerAfter m (straightStage (blockShift L Bk) (blockShift L Bk) :: L) = e)
    (hBk : towerAfter m Bk = e) :
    IsIso (regionMap (k := k) _ _ hL hBk) := by
  obtain ⟨c, hc⟩ := h.parity
  have e₁ : blockShift L Bk = c := by rw [blockShift, hc]; omega
  have e₂ := h.shifts
  have hw : stagesWord (straightStage (blockShift L Bk) (blockShift L Bk) :: L) = stagesWord L :=
    rfl
  refine FoamCat.isIso_regionMap _ _ (by rw [hw]; exact h.isotopy) ?_ ?_
  · simp only [hw, stagesHShift, List.map_cons, List.sum_cons, TowerStage.hShift] at hc ⊢
    omega
  · simp only [stagesHShift, stagesQShift, List.map_cons, List.sum_cons, TowerStage.hShift,
      TowerStage.qShift] at hc e₂ ⊢
    omega

theorem itemsCoarse_append (A B : List RefinedItem) :
    itemsCoarse (A ++ B) = itemsCoarse A ++ itemsCoarse B :=
  List.flatMap_append

theorem itemsFine_append (A B : List RefinedItem) :
    itemsFine (A ++ B) = itemsFine A ++ itemsFine B :=
  List.flatMap_append

theorem itemsShift_append (A B : List RefinedItem) :
    itemsShift (A ++ B) = itemsShift A + itemsShift B := by
  simp [itemsShift]

theorem itemsShift_plain (X : List TowerStage) : itemsShift (X.map Sum.inl) = 0 := by
  induction X <;> simp_all [itemsShift]

theorem itemsFine_plain (X : List TowerStage) : itemsFine (X.map Sum.inl) = X := by
  induction X <;> simp_all [itemsFine]

/-- **The strands above the two towers.** -/
theorem IsRefinable.towerAfter_eq : ∀ {m : ℕ} {R : List RefinedItem} {b : ℕ},
    IsRefinable m R b → towerAfter m (itemsCoarse R) = b ∧ towerAfter m (itemsFine R) = b
  | _, [], _, h => ⟨h, h⟩
  | m, .inl x :: R, b, h => by
    obtain ⟨h₁, h₂⟩ := IsRefinable.towerAfter_eq (R := R) h
    exact ⟨(towerAfter_stage_cons m x _).trans h₁, (towerAfter_stage_cons m x _).trans h₂⟩
  | m, .inr B :: R, b, ⟨hB, h⟩ => by
    obtain ⟨h₁, h₂⟩ := IsRefinable.towerAfter_eq h
    exact ⟨towerAfter_window hB.coarse h₁, towerAfter_window hB.fine h₂⟩

theorem isRefinable_append : ∀ {A : List RefinedItem} {m : ℕ} {R : List RefinedItem} {b : ℕ},
    IsRefinable m (A ++ R) b ↔ ∃ l, IsRefinable m A l ∧ IsRefinable l R b
  | [], m, R, b => ⟨fun h => ⟨m, rfl, h⟩, fun ⟨_, e, h⟩ => by subst e; exact h⟩
  | .inl x :: A, m, R, b => isRefinable_append (A := A)
  | .inr B :: A, m, R, b =>
    ⟨fun ⟨hB, h⟩ => let ⟨l, h₁, h₂⟩ := isRefinable_append.1 h; ⟨l, ⟨hB, h₁⟩, h₂⟩,
      fun ⟨l, ⟨hB, h₁⟩, h₂⟩ => ⟨hB, isRefinable_append.2 ⟨l, h₁, h₂⟩⟩⟩

/-- **The map between the towers**: the block on top carries first. -/
def IsRefinement (n : ℕ) (s : TowerStage) : ∀ (_ : List TowerStage) (_ : List RefinedItem)
    {b : ℕ} {S T : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b},
    (towerArrow k n S hS ⟶ towerArrow k n T hT) → Prop
  | pre, [], _, S, T, hS, hT, θ =>
    S = s :: pre ∧ T = loweredStage s 0 :: pre ∧
      ∃ h : S = T, θ = eqToHom (towerArrow_congr h hS hT)
  | pre, .inl x :: R, _, _, _, _, _, θ => IsRefinement n s (pre ++ [x]) R θ
  | pre, .inr B :: R, b, S, T, hS, hT, θ =>
    ∃ (D d : ℤ) (n₁ m e : ℕ) (M : List TowerStage) (hM : towerAfter n M = b)
      (hs : towerAfter n [loweredStage s D] = n₁)
      (hs' : towerAfter n [loweredStage s (D + d), straightStage d d] = n₁)
      (hL : towerAfter m (straightStage d d :: B.1) = e) (hBk : towerAfter m B.2 = e)
      (hpre : towerAfter n₁ pre = m) (θ₁ : towerArrow k n S hS ⟶ towerArrow k n M hM)
      (θ₂ : towerArrow k n M hM ⟶ towerArrow k n T hT),
      D = itemsShift R ∧ d = blockShift B.1 B.2 ∧ IsRefinement n s (pre ++ B.1) R θ₁ ∧
        IsCarryStep (regionMap _ _ hs hs') (regionMap _ _ hL hBk) pre (itemsFine R) hpre θ₂ ∧
        θ = θ₁ ≫ θ₂

variable {pre : List TowerStage} {R : List RefinedItem} {S T : List TowerStage}
  {hS : towerAfter n S = b} {hT : towerAfter n T = b}
  {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}

/-- **The two towers of a refinement.** -/
theorem IsRefinement.shape : ∀ {R : List RefinedItem} {pre : List TowerStage}
    {S T : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b}
    {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}, IsRefinement n s pre R θ →
    S = s :: (pre ++ itemsCoarse R) ∧
      T = loweredStage s (itemsShift R) :: (pre ++ itemsFine R)
  | [], _, _, _, _, _, _, ⟨eS, eT, _⟩ => by
    simpa [itemsCoarse, itemsFine, itemsShift] using ⟨eS, eT⟩
  | .inl x :: R, _, _, _, _, _, _, h => by
    simpa [itemsCoarse, itemsFine, itemsShift] using IsRefinement.shape (R := R) h
  | .inr B :: R, _, _, _, _, _, _,
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, h, hc, _⟩ => by
    obtain ⟨eS, -⟩ := IsRefinement.shape h
    obtain ⟨_, _, _, _, _, _, _, -, -, -, eT, -⟩ := hc
    exact ⟨by simpa [itemsCoarse] using eS,
      by simpa [itemsFine, itemsShift, add_comm] using eT⟩

/-- **Refinements exist.** -/
theorem exists_isRefinement : ∀ {R : List RefinedItem} {pre : List TowerStage}
    {S T : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b},
    IsRefinable (towerAfter (towerAfter n [s]) pre) R b →
    S = s :: (pre ++ itemsCoarse R) → T = loweredStage s (itemsShift R) :: (pre ++ itemsFine R) →
    ∃ θ : towerArrow k n S hS ≅ towerArrow k n T hT, IsRefinement n s pre R θ.hom
  | [], pre, S, T, hS, hT, _, eS, eT => by
    have hl : loweredStage s 0 = s := by simp [loweredStage, TowerStage.hShift, TowerStage.qShift,
      TowerStage.word]
    simp only [itemsCoarse, itemsFine, itemsShift, List.flatMap_nil, List.append_nil,
      List.map_nil, List.sum_nil] at eS eT
    have h : S = T := by rw [eS, eT, hl]
    exact ⟨eqToIso (towerArrow_congr h hS hT), eS, eT, h, rfl⟩
  | .inl x :: R, pre, S, T, hS, hT, hR, eS, eT => by
    refine exists_isRefinement (R := R) (pre := pre ++ [x]) ?_ ?_ ?_
    · rw [towerAfter_append]; exact hR
    · simpa [itemsCoarse] using eS
    · simpa [itemsFine, itemsShift] using eT
  | .inr B :: R, pre, S, T, hS, hT, ⟨hB, hR⟩, eS, eT => by
    obtain ⟨-, hF⟩ := hR.towerAfter_eq
    have hM : towerAfter n (loweredStage s (itemsShift R) :: ((pre ++ B.1) ++ itemsFine R)) = b :=
      (towerAfter_stage_cons n _ _).trans
        (towerAfter_window (towerAfter_window rfl hB.coarse) hF)
    obtain ⟨θ₁, h₁⟩ := exists_isRefinement (R := R) (pre := pre ++ B.1) (hS := hS) (hT := hM)
      (by rw [towerAfter_append]; exact hR)
      (by simpa [itemsCoarse] using eS) rfl
    have hL : towerAfter (towerAfter (towerAfter n [s]) pre)
        (straightStage (blockShift B.1 B.2) (blockShift B.1 B.2) :: B.1) = _ :=
      (towerAfter_stage_cons _ _ _).trans hB.coarse
    have := isIso_regionMap_lowered (k := k) (n := n) (n₁ := towerAfter n [s]) s (itemsShift R)
      (blockShift B.1 B.2) rfl rfl
    have := hB.isIso_regionMap (k := k) hL hB.fine
    obtain ⟨θ₂, h₂⟩ := exists_isCarryStep (hS := hM) (hT := hT)
      (σ := regionMap (k := k) (m := n) (e := towerAfter n [s]) [loweredStage s (itemsShift R)]
        [loweredStage s (itemsShift R + blockShift B.1 B.2),
          straightStage (blockShift B.1 B.2) (blockShift B.1 B.2)] rfl rfl)
      (ι := regionMap (k := k) _ _ hL hB.fine) (pre := pre) (post := itemsFine R) rfl hF
      (by simp) (by simpa [itemsFine, itemsShift, add_comm] using eT)
    exact ⟨θ₁ ≪≫ θ₂, _, _, _, _, _, _, hM, rfl, rfl, hL, hB.fine, rfl, θ₁.hom, θ₂.hom, rfl, rfl,
      h₁, h₂, rfl⟩

/-- Stages that stay. -/
theorem isRefinement_plain : ∀ {X : List TowerStage} {pre : List TowerStage},
    IsRefinement n s pre (X.map Sum.inl ++ R) θ ↔ IsRefinement n s (pre ++ X) R θ
  | [], pre => by simp
  | x :: X, pre => by
    rw [List.map_cons, List.cons_append]
    exact (isRefinement_plain (X := X) (pre := pre ++ [x])).trans (by simp)

/-- The product of the scalars with which a map passes the shifts of the blocks. -/
def hopScalar (a : ℤ → k) (R : List RefinedItem) : k :=
  (R.map (Sum.elim (fun _ => 1) fun B => a (blockShift B.1 B.2))).prod

theorem hopScalar_one (R : List RefinedItem) : hopScalar (fun _ => (1 : k)) R = 1 := by
  induction R with
  | nil => rfl
  | cons x R ih => cases x <;> simp_all [hopScalar]

theorem isUnit_hopScalar {a : ℤ → k} (ha : ∀ d, IsUnit (a d)) (R : List RefinedItem) :
    IsUnit (hopScalar a R) := by
  induction R with
  | nil => exact isUnit_one
  | cons x R ih =>
    cases x with
    | inl x => simpa [hopScalar] using ih
    | inr B => simpa [hopScalar] using (ha _).mul ih

/-- **The blocks above a window** let a map pass up to their scalars. -/
theorem IsRefinement.comm_suffix {p q : ℕ} {u D D' : List TowerStage}
    {hD : towerAfter p D = q} {hD' : towerAfter p D' = q}
    {g : towerArrow k p D hD ⟶ towerArrow k p D' hD'} {a : ℤ → k}
    (ha : ∀ d, HopsPast d (a d) g) (hu : towerAfter (towerAfter n [s]) u = p) :
    ∀ {B : List RefinedItem} {v : List TowerStage} {m : ℕ}, towerAfter q v = m →
      IsRefinable m B b → ∀ {S T S' T' : List TowerStage} {hS : towerAfter n S = b}
      {hT : towerAfter n T = b} {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}
      {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
      {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'},
      IsRefinement n s (u ++ (D ++ v)) B θ → IsRefinement n s (u ++ (D' ++ v)) B θ' →
      ∀ {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
        {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'}, IsLift (1 + u.length) g f →
        IsLift (1 + u.length) g f' → f ≫ θ' = hopScalar a B • (θ ≫ f') := by
  intro B
  induction B with
  | nil =>
    intro v m _ _ S T S' T' hS hT hS' hT' θ θ' hθ hθ' f f' hf hf'
    obtain ⟨-, -, rfl, rfl⟩ := hθ
    obtain ⟨-, -, rfl, rfl⟩ := hθ'
    obtain rfl := hf.eq hf'
    simp [hopScalar]
  | cons x B ih =>
    intro v m hv hB S T S' T' hS hT hS' hT' θ θ' hθ hθ' f f' hf hf'
    cases x with
    | inl x =>
      simp only [IsRefinement, List.append_assoc] at hθ hθ'
      have hv' : towerAfter q (v ++ [x]) = towerAfter m [x] := by rw [towerAfter_append, hv]
      simpa [hopScalar] using ih hv' hB hθ hθ' hf hf'
    | inr L =>
      obtain ⟨hLb, hB⟩ := hB
      obtain ⟨_, _, n₁, m₁, e₁, M, hM, hs, hs', hL, hBk, hpre, θ₁, θ₂, rfl, rfl, h₁, h₂, rfl⟩ := hθ
      obtain ⟨_, _, n₂, m₂, e₂, M', hM', ks, ks', kL, kBk, kpre, φ₁, φ₂, rfl, rfl, k₁, k₂, rfl⟩ :=
        hθ'
      obtain rfl : n₁ = towerAfter n [s] := hs.symm.trans rfl
      obtain rfl : n₂ = towerAfter n [s] := ks.symm.trans rfl
      obtain rfl : m₁ = m := hpre.symm.trans
        (towerAfter_window hu (towerAfter_window hD hv))
      obtain rfl : m₂ = m₁ := kpre.symm.trans
        (towerAfter_window hu (towerAfter_window hD' hv))
      obtain rfl : e₁ = e₂ := hBk.symm.trans kBk
      have he : towerAfter m₂ L.1 = e₁ := (towerAfter_stage_cons _ _ _).symm.trans hL
      obtain ⟨eS, eM⟩ := h₁.shape
      obtain ⟨eS', eM'⟩ := k₁.shape
      rw [he] at hB
      obtain ⟨-, hF⟩ := hB.towerAfter_eq
      obtain ⟨f₁, hf₁⟩ := exists_isLift g (S := M) (S' := M') (hS := hM) (hS' := hM')
        (pre := loweredStage s (itemsShift B) :: u) (post := v ++ (L.1 ++ itemsFine B))
        (by simp [eM]) (by simp [eM']) ((towerAfter_stage_cons n _ _).trans hu)
        (towerAfter_window hv (towerAfter_window he hF))
      rw [List.length_cons, Nat.add_comm] at hf₁
      have hv' : towerAfter q (v ++ L.1) = e₁ := by rw [towerAfter_append, hv, he]
      have e₁' : f ≫ φ₁ = hopScalar a B • (θ₁ ≫ f₁) :=
        ih hv' hB (by simpa [List.append_assoc] using h₁) (by simpa [List.append_assoc] using k₁)
          hf hf₁
      have e₂' : f₁ ≫ φ₂ = a (blockShift L.1 L.2) • (θ₂ ≫ f') :=
        h₂.comm_below k₂ hu hv (ha _) hf₁ hf' hF
      rw [← Category.assoc, e₁', Linear.smul_comp, Category.assoc, e₂', Linear.comp_smul,
        smul_smul, mul_comm]
      simp [hopScalar]

/-- **The blocks below a window**: a square for the parts above gives one for the whole. -/
theorem IsRefinement.comm_prefix {p q l : ℕ} {R R' : List RefinedItem}
    {v E E' w : List TowerStage} {hE : towerAfter p E = q} {hE' : towerAfter p E' = q}
    (hv : towerAfter l v = p) (hw : towerAfter q w = b) (eR : itemsFine R = v ++ (E ++ w))
    (eR' : itemsFine R' = v ++ (E' ++ w)) (hd : itemsShift R = itemsShift R')
    {g' : towerArrow k p E hE ⟶ towerArrow k p E' hE'} :
    ∀ {A : List RefinedItem} {pre : List TowerStage},
      IsRefinable (towerAfter (towerAfter n [s]) pre) A l →
      ∀ {S T S' T' : List TowerStage} {hS : towerAfter n S = b}
      {hT : towerAfter n T = b} {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}
      {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
      {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
      {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'},
      (∀ {M M' : List TowerStage} {hM : towerAfter n M = b} {hM' : towerAfter n M' = b}
        {θ₀ : towerArrow k n S hS ⟶ towerArrow k n M hM}
        {θ₀' : towerArrow k n S' hS' ⟶ towerArrow k n M' hM'},
        IsRefinement n s (pre ++ itemsCoarse A) R θ₀ →
        IsRefinement n s (pre ++ itemsCoarse A) R' θ₀' →
        ∀ {f' : towerArrow k n M hM ⟶ towerArrow k n M' hM'},
          IsLift (1 + (pre ++ itemsCoarse A).length + v.length) g' f' → f ≫ θ₀' = θ₀ ≫ f') →
      IsRefinement n s pre (A ++ R) θ → IsRefinement n s pre (A ++ R') θ' →
      ∀ {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'},
        IsLift (1 + pre.length + (itemsFine A).length + v.length) g' f' → f ≫ θ' = θ ≫ f' := by
  intro A
  induction A with
  | nil =>
    intro pre _ S T S' T' hS hT hS' hT' θ θ' f rest hθ hθ' f' hf'
    simp only [itemsCoarse, List.flatMap_nil, List.append_nil] at rest
    exact rest hθ hθ' (by simpa [itemsFine] using hf')
  | cons x A ih =>
    intro pre hA S T S' T' hS hT hS' hT' θ θ' f rest hθ hθ' f' hf'
    cases x with
    | inl x =>
      simp only [List.cons_append, IsRefinement] at hθ hθ'
      refine ih (pre := pre ++ [x]) (by rw [towerAfter_append]; exact hA) ?_ hθ hθ' ?_
      · intro M M' hM hM' θ₀ θ₀' h h' f'' hf''
        refine rest ?_ ?_ ?_
        · simpa [itemsCoarse] using h
        · simpa [itemsCoarse] using h'
        · simpa [itemsCoarse] using hf''
      · convert hf' using 1
        simp [itemsFine]
        omega
    | inr L =>
      obtain ⟨hLb, hA⟩ := hA
      rw [List.cons_append] at hθ hθ'
      obtain ⟨_, _, n₁, m₁, e₁, M, hM, hs, hs', hL, hBk, hpre, θ₁, θ₂, eD, rfl, h₁, h₂, rfl⟩ := hθ
      obtain ⟨_, _, n₂, m₂, e₂, M', hM', ks, ks', kL, kBk, kpre, φ₁, φ₂, eD', rfl, k₁, k₂, rfl⟩ :=
        hθ'
      obtain rfl : n₁ = towerAfter n [s] := hs.symm.trans rfl
      obtain rfl : n₂ = towerAfter n [s] := ks.symm.trans rfl
      obtain rfl : m₁ = m₂ := hpre.symm.trans kpre
      obtain rfl : e₁ = e₂ := hBk.symm.trans kBk
      have he : towerAfter m₁ L.1 = e₁ := (towerAfter_stage_cons _ _ _).symm.trans hL
      rw [hpre, he] at hA
      obtain ⟨eS, eM⟩ := h₁.shape
      obtain ⟨eS', eM'⟩ := k₁.shape
      obtain ⟨hC, hF⟩ := hA.towerAfter_eq
      have hl : towerAfter e₁ (itemsFine A ++ v) = p := towerAfter_window hF hv
      obtain ⟨f₁, hf₁⟩ := exists_isLift g' (S := M) (S' := M') (hS := hM) (hS' := hM')
        (pre := loweredStage s (itemsShift (A ++ R)) :: ((pre ++ L.1) ++ (itemsFine A ++ v)))
        (post := w) (by simp [eM, itemsFine_append, eR])
        (by simp [eM', itemsFine_append, eR', itemsShift_append, hd])
        ((towerAfter_stage_cons n _ _).trans
          (towerAfter_window (towerAfter_window hpre he) hl)) hw
      have hd' : itemsShift (A ++ R) = itemsShift (A ++ R') := by simp [itemsShift_append, hd]
      have e₁' : f ≫ φ₁ = θ₁ ≫ f₁ := by
        refine ih (pre := pre ++ L.1) ?_ ?_ h₁ k₁ ?_
        · rw [towerAfter_append, hpre, he]; exact hA
        · intro M M' hM hM' θ₀ θ₀' h h' f'' hf''
          refine rest ?_ ?_ ?_
          · simpa [itemsCoarse] using h
          · simpa [itemsCoarse] using h'
          · simpa [itemsCoarse] using hf''
        · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf₁
      replace eD := eD.trans hd'
      subst eD eD'
      have e₂' : f₁ ≫ φ₂ = θ₂ ≫ f' := h₂.comm_above k₂ (v := itemsFine A ++ v)
        (D := E) (D' := E') (w := w)
        (by rw [itemsFine_append, eR]; simp) (by rw [itemsFine_append, eR']; simp) hl hw
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf₁)
        (by simpa [itemsFine, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hf')
      rw [← Category.assoc, e₁', Category.assoc, e₂']
      simp

/-- **Maps of windows without blocks** commute with refinements up to the scalars with which
they pass straight strands: exactly, if they pass them exactly. -/
theorem IsRefinement.comm_plain {p q : ℕ} {A B : List RefinedItem} {D D' : List TowerStage}
    {hD : towerAfter p D = q} {hD' : towerAfter p D' = q}
    {g : towerArrow k p D hD ⟶ towerArrow k p D' hD'} {a : ℤ → k}
    (ha : ∀ d, HopsPast d (a d) g) (hA : IsRefinable (towerAfter n [s]) A p)
    (hB : IsRefinable q B b) {S T S' T' : List TowerStage} {hS : towerAfter n S = b}
    {hT : towerAfter n T = b} {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}
    {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    (hθ : IsRefinement n s [] (A ++ (D.map Sum.inl ++ B)) θ)
    (hθ' : IsRefinement n s [] (A ++ (D'.map Sum.inl ++ B)) θ')
    {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
    {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
    (hf : IsLift (1 + (itemsCoarse A).length) g f)
    (hf' : IsLift (1 + (itemsFine A).length) g f') :
    f ≫ θ' = hopScalar a B • (θ ≫ f') := by
  rw [← Linear.comp_smul]
  refine IsRefinement.comm_prefix (p := p) (v := []) (E := D) (E' := D') (w := itemsFine B)
    (g' := hopScalar a B • g) (l := p) (rfl : towerAfter p [] = p) hB.towerAfter_eq.2
    (by simp [itemsFine_append, itemsFine_plain]) (by simp [itemsFine_append, itemsFine_plain])
    (by simp [itemsShift_append, itemsShift_plain]) (pre := []) hA ?_ hθ hθ' ?_
  · intro M M' hM hM' θ₀ θ₀' h h' f'' hf''
    rw [List.nil_append, isRefinement_plain] at h h'
    obtain ⟨eS, eM⟩ := h.shape
    obtain ⟨eS', eM'⟩ := h'.shape
    obtain ⟨f₁, hf₁⟩ := exists_isLift g (S := M) (S' := M') (hS := hM) (hS' := hM')
      (pre := loweredStage s (itemsShift B) :: itemsCoarse A) (post := itemsFine B)
      (by simp [eM]) (by simp [eM'])
      ((towerAfter_stage_cons n _ _).trans hA.towerAfter_eq.1) hB.towerAfter_eq.2
    rw [List.length_cons, Nat.add_comm] at hf₁
    have e : f'' = hopScalar a B • f₁ := (by simpa using hf'' : IsLift _ _ f'').eq (hf₁.smul _)
    rw [e, Linear.comp_smul]
    exact IsRefinement.comm_suffix ha hA.towerAfter_eq.1 (v := []) (m := q) rfl hB
      (by simpa using h) (by simpa using h') hf hf₁
  · simpa using hf'.smul (hopScalar a B)

/-- The stages of a window around one block. -/
theorem itemsFine_blockWindow (X Y : List TowerStage) (L Bk : List TowerStage)
    (B : List RefinedItem) :
    itemsFine (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B)) =
      X ++ (Bk ++ Y) ++ itemsFine B := by
  rw [itemsFine_append, itemsFine_plain, ← List.singleton_append, itemsFine_append,
    itemsFine_append, itemsFine_plain]
  simp [itemsFine]

/-- **Maps of windows with one block** become maps of the refined windows: nonzero maps nonzero
ones, isomorphisms isomorphisms, and the squares commute up to the scalars of the blocks above. -/
theorem exists_refinedWindow {p q m e m' e' : ℕ} {X Y L Bk X' Y' L' Bk' : List TowerStage}
    (hX : towerAfter p X = m) (hB₀ : IsStageBlock m e L Bk) (hY : towerAfter e Y = q)
    (hX' : towerAfter p X' = m') (hB₀' : IsStageBlock m' e' L' Bk') (hY' : towerAfter e' Y' = q)
    (hd : blockShift L Bk = blockShift L' Bk')
    {hD : towerAfter p (X ++ (L ++ Y)) = q} {hE : towerAfter p (X ++ (Bk ++ Y)) = q}
    {hD' : towerAfter p (X' ++ (L' ++ Y')) = q} {hE' : towerAfter p (X' ++ (Bk' ++ Y')) = q}
    (g : towerArrow k p (X ++ (L ++ Y)) hD ⟶ towerArrow k p (X' ++ (L' ++ Y')) hD') :
    ∃ g' : towerArrow k p (X ++ (Bk ++ Y)) hE ⟶ towerArrow k p (X' ++ (Bk' ++ Y')) hE',
      (g ≠ 0 → g' ≠ 0) ∧ (IsIso g → IsIso g') ∧
      ∀ {n b : ℕ} {s : TowerStage} {A B : List RefinedItem} {a : ℤ → k},
        (∀ d, HopsPast d (a d) g) → IsRefinable (towerAfter n [s]) A p → IsRefinable q B b →
        ∀ {S T S' T' : List TowerStage} {hS : towerAfter n S = b} {hT : towerAfter n T = b}
          {hS' : towerAfter n S' = b} {hT' : towerAfter n T' = b}
          {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
          {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'},
          IsRefinement n s [] (A ++ (X.map Sum.inl ++ .inr (L, Bk) :: (Y.map Sum.inl ++ B))) θ →
          IsRefinement n s []
            (A ++ (X'.map Sum.inl ++ .inr (L', Bk') :: (Y'.map Sum.inl ++ B))) θ' →
          ∀ {f : towerArrow k n S hS ⟶ towerArrow k n S' hS'}
            {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'},
            IsLift (1 + (itemsCoarse A).length) g f → IsLift (1 + (itemsFine A).length) g' f' →
            f ≫ θ' = hopScalar a B • (θ ≫ f') := by
  set d := blockShift L Bk with d_def
  have hL : towerAfter m (straightStage d d :: L) = e :=
    (towerAfter_stage_cons _ _ _).trans hB₀.coarse
  have hL' : towerAfter m' (straightStage d d :: L') = e' :=
    (towerAfter_stage_cons _ _ _).trans hB₀'.coarse
  have : IsIso (regionMap (k := k) _ _ hL hB₀.fine) := hB₀.isIso_regionMap hL hB₀.fine
  have : IsIso (regionMap (k := k) _ _ hL' hB₀'.fine) := by
    have key : ∀ d', d' = blockShift L' Bk' →
        ∀ h : towerAfter m' (straightStage d' d' :: L') = e',
          IsIso (regionMap (k := k) _ _ h hB₀'.fine) := by
      rintro _ rfl h
      exact hB₀'.isIso_regionMap h hB₀'.fine
    exact key d hd hL'
  obtain ⟨κ, hκ⟩ := exists_isWindowCarry (hD := hD) (hE := hE)
    (ι := regionMap (k := k) _ _ hL hB₀.fine) hX hY
  obtain ⟨κ', hκ'⟩ := exists_isWindowCarry (hD := hD') (hE := hE')
    (ι := regionMap (k := k) _ _ hL' hB₀'.fine) hX' hY'
  set G := extendBelow [straightStage d d] (rfl : towerAfter p [straightStage d d] = p) hD hD'
    (towerAfter_hop _ d d hD).1 (towerAfter_hop _ d d hD').1 g with G_def
  refine ⟨κ.inv ≫ G ≫ κ'.hom, fun hg => ?_, fun hg => ?_, ?_⟩
  · have hG : G ≠ 0 := fun h => hg ((extendBelow_straight_bijective (k := k) d d rfl hD hD'
      (towerAfter_hop _ d d hD).1 (towerAfter_hop _ d d hD').1).1 (by
        refine h.trans ?_
        simp [extendBelow]))
    exact isIso_comp_ne_zero κ.inv (comp_isIso_ne_zero hG κ'.hom)
  · have : IsIso G := by
      simp only [G_def, extendBelow]
      have : IsIso (towerArrow k p [straightStage d d]
          (rfl : towerAfter p [straightStage d d] = p) ◁ g) :=
        (whiskerLeftIso _ (@asIso _ _ _ _ g hg)).isIso_hom
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance
        (@IsIso.comp_isIso _ _ _ _ _ _ _ this inferInstance)
    infer_instance
  intro n b s A B a ha hA hB S T S' T' hS hT hS' hT' θ θ' hθ hθ' f f' hf hf'
  rw [← Linear.comp_smul]
  refine IsRefinement.comm_prefix (p := p) (v := []) (E := X ++ (Bk ++ Y)) (E' := X' ++ (Bk' ++ Y'))
    (w := itemsFine B) (g' := hopScalar a B • (κ.inv ≫ G ≫ κ'.hom)) (l := p)
    (rfl : towerAfter p [] = p)
    hB.towerAfter_eq.2 (by rw [itemsFine_blockWindow]; simp)
    (by rw [itemsFine_blockWindow]; simp) ?_ (pre := []) hA ?_ hθ hθ' ?_
  · simp [itemsShift, ← hd, ← d_def]
  · intro M M' hM hM' θ₀ θ₀' h h' f'' hf''
    rw [List.nil_append, isRefinement_plain] at h h'
    obtain ⟨_, _, n₁, m₁, e₁, N, hN, hs, hs', kL, kBk, hpre, θ₁, θ₂, rfl, rfl, h₁, h₂, rfl⟩ := h
    obtain ⟨_, _, n₂, m₂, e₂, N', hN', ks, ks', kL', kBk', kpre, φ₁, φ₂, eD', ed', k₁, k₂, rfl⟩ :=
      h'
    obtain rfl : n₁ = towerAfter n [s] := hs.symm.trans rfl
    obtain rfl : n₂ = towerAfter n [s] := ks.symm.trans rfl
    obtain rfl : m₁ = m := hpre.symm.trans (towerAfter_window hA.towerAfter_eq.1 hX)
    obtain rfl : m₂ = m' := kpre.symm.trans (towerAfter_window hA.towerAfter_eq.1 hX')
    obtain rfl : e₁ = e := kBk.symm.trans hB₀.fine
    obtain rfl : e₂ = e' := kBk'.symm.trans hB₀'.fine
    replace eD' := eD'.trans (show itemsShift (Y'.map Sum.inl ++ B) =
      itemsShift (Y.map Sum.inl ++ B) by simp [itemsShift_append, itemsShift_plain])
    replace ed' := ed'.trans hd.symm
    subst eD' ed'
    rw [isRefinement_plain] at h₁ k₁
    rw [itemsFine_append, itemsFine_plain] at h₂ k₂
    obtain ⟨eS, eN⟩ := h₁.shape
    obtain ⟨eS', eN'⟩ := k₁.shape
    obtain ⟨f₁, hf₁⟩ := exists_isLift g (S := N) (S' := N') (hS := hN) (hS' := hN')
      (pre := loweredStage s (itemsShift B) :: itemsCoarse A) (post := itemsFine B)
      (by simp [eN]) (by simp [eN'])
      ((towerAfter_stage_cons n _ _).trans hA.towerAfter_eq.1) hB.towerAfter_eq.2
    obtain ⟨f₂, hf₂⟩ := exists_isLift (κ.inv ≫ G ≫ κ'.hom) (S := M) (S' := M') (hS := hM)
      (hS' := hM') (pre := loweredStage s (itemsShift B + d) :: itemsCoarse A)
      (post := itemsFine B)
      (by
        obtain ⟨_, _, _, _, _, _, _, -, -, -, e, -⟩ := h₂
        simp [e, d, itemsShift_append, itemsShift_plain])
      (by
        obtain ⟨_, _, _, _, _, _, _, -, -, -, e, -⟩ := k₂
        simp [e, d, itemsShift_append, itemsShift_plain])
      ((towerAfter_stage_cons n _ _).trans hA.towerAfter_eq.1) hB.towerAfter_eq.2
    rw [List.length_cons, Nat.add_comm] at hf₁ hf₂
    have e₀ : f'' = hopScalar a B • f₂ := (by simpa using hf'' : IsLift _ _ f'').eq (hf₂.smul _)
    have e₁' : f ≫ φ₁ = hopScalar a B • (θ₁ ≫ f₁) :=
      IsRefinement.comm_suffix ha hA.towerAfter_eq.1 (v := []) (m := q) rfl hB
        (by simpa [List.append_assoc] using h₁) (by simpa [List.append_assoc] using k₁) hf hf₁
    have e₂' : f₁ ≫ φ₂ = θ₂ ≫ f₂ :=
      h₂.comm_across k₂ hA.towerAfter_eq.1 hB.towerAfter_eq.2 hκ hκ' (by simp [G_def, d]) hf₁ hf₂
    rw [← Category.assoc, e₁', Linear.smul_comp, Category.assoc, e₂', e₀]
    simp
  · simpa using hf'.smul (hopScalar a B)

/-- **Refined windows have free maps if the windows have.** -/
theorem HasFreeHom.refinedWindow {p q m e m' e' : ℕ} {X Y L Bk X' Y' L' Bk' : List TowerStage}
    (hX : towerAfter p X = m) (hB₀ : IsStageBlock m e L Bk) (hY : towerAfter e Y = q)
    (hX' : towerAfter p X' = m') (hB₀' : IsStageBlock m' e' L' Bk') (hY' : towerAfter e' Y' = q)
    (hd : blockShift L Bk = blockShift L' Bk')
    {hD : towerAfter p (X ++ (L ++ Y)) = q} {hE : towerAfter p (X ++ (Bk ++ Y)) = q}
    {hD' : towerAfter p (X' ++ (L' ++ Y')) = q} {hE' : towerAfter p (X' ++ (Bk' ++ Y')) = q}
    (h : HasFreeHom (k := k) (towerArrow k p (X ++ (L ++ Y)) hD)
      (towerArrow k p (X' ++ (L' ++ Y')) hD')) :
    HasFreeHom (k := k) (towerArrow k p (X ++ (Bk ++ Y)) hE)
      (towerArrow k p (X' ++ (Bk' ++ Y')) hE') := by
  set d := blockShift L Bk with d_def
  have hL : towerAfter m (straightStage d d :: L) = e :=
    (towerAfter_stage_cons _ _ _).trans hB₀.coarse
  have hL' : towerAfter m' (straightStage (blockShift L' Bk') (blockShift L' Bk') :: L') = e' :=
    (towerAfter_stage_cons _ _ _).trans hB₀'.coarse
  have := hB₀.isIso_regionMap (k := k) hL hB₀.fine
  have := hB₀'.isIso_regionMap (k := k) hL' hB₀'.fine
  obtain ⟨κ, -⟩ := exists_isWindowCarry (hD := hD) (hE := hE)
    (ι := regionMap (k := k) _ _ hL hB₀.fine) hX hY
  obtain ⟨κ', -⟩ := exists_isWindowCarry (hD := hD') (hE := hE')
    (ι := regionMap (k := k) _ _ hL' hB₀'.fine) hX' hY'
  rw [← hd] at κ'
  obtain ⟨D, hs, hf⟩ := h
  have hb := extendBelow_straight_bijective (k := k) d d
    (rfl : towerAfter p [straightStage d d] = p) hD hD' (towerAfter_hop _ d d hD).1
    (towerAfter_hop _ d d hD').1
  refine ⟨κ.inv ≫ extendBelow [straightStage d d] (rfl : towerAfter p [straightStage d d] = p) hD
    hD' (towerAfter_hop _ d d hD).1 (towerAfter_hop _ d d hD').1 D ≫ κ'.hom, fun f => ?_,
    fun c hc => hf c (hb.1 ?_)⟩
  · obtain ⟨g, hg⟩ := hb.2 (κ.hom ≫ f ≫ κ'.inv)
    obtain ⟨c, rfl⟩ := hs g
    refine ⟨c, ?_⟩
    dsimp only at hg
    erw [extendBelow_smul] at hg
    refine Eq.trans ?_ ((congrArg (κ.inv ≫ ·) ((congrArg (· ≫ κ'.hom) hg.symm).trans
      (Linear.smul_comp _ _ _ c _ _))).trans (Linear.comp_smul _ _ _ _ c _))
    simp
  · dsimp only
    rw [← cancel_epi κ.inv, ← cancel_mono κ'.hom]
    erw [extendBelow_smul, Linear.comp_smul, Linear.smul_comp, Category.assoc, hc]
    simp [extendBelow]

end FoamCat

end
