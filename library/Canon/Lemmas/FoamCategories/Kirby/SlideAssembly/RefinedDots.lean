/-
Dots of a doubled diagram at the ends of blocks, in the refined towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceWindows
import Canon.Lemmas.FoamCategories.Kirby.Windows.PointDots

/-!
# Dots in refined towers

A refinement keeps the stages at the ends of the blocks, and a map of one stage passes straight
strands exactly.  So a dot at such a stage of the cable of a doubled diagram is the dot at the
same point of the same stage of the cut state, exactly and at all shifts.  In the cable the strand
of a mark at a parallel is counted bundle by bundle.

## Main results

* `FoamCat.IsRefinement.exists_pointDot`: dots at stages that stay.
* `FoamCat.IsPushedState.exists_pointDot_lower`, `FoamCat.IsPushedState.exists_pointDot_upper`:
  **dots at the ends of blocks**.
* `FoamCat.TangleMarking.markedStrand_of_lanePlace`: the strand of a mark at a parallel.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

/-- **Dots at stages that stay** commute with refinements exactly. -/
theorem IsRefinement.exists_pointDot {k : Type} [CommRing k] {n b p : ℕ} {s X X' : TowerStage}
    {A B : List RefinedItem} (hA : IsRefinable (towerAfter n [s]) A p)
    (hB : IsRefinable (towerAfter p [X]) B b) {S T S' T' : List TowerStage}
    {hS : towerAfter n S = b} {hT : towerAfter n T = b} {hS' : towerAfter n S' = b}
    {hT' : towerAfter n T' = b} {θ : towerArrow k n S hS ⟶ towerArrow k n T hT}
    {θ' : towerArrow k n S' hS' ⟶ towerArrow k n T' hT'}
    (hθ : IsRefinement n s [] (A ++ .inl X :: B) θ)
    (hθ' : IsRefinement n s [] (A ++ .inl X' :: B) θ') {P : ℕ ⊕ ℕ}
    {f' : towerArrow k n T hT ⟶ towerArrow k n T' hT'}
    (hf' : IsPointDot (1 + (itemsFine A).length) P f') :
    ∃ f : towerArrow k n S hS ⟶ towerArrow k n S' hS',
      IsPointDot (1 + (itemsCoarse A).length) P f ∧ f ≫ θ' = θ ≫ f' := by
  obtain ⟨m, c, h, q, w, hw, x, hx, lf⟩ := hf'
  obtain ⟨pre, post, hpre, hpost, eT, eT', hl, -⟩ := id lf
  obtain ⟨eS, eF⟩ := hθ.shape
  obtain ⟨eS', eF'⟩ := hθ'.shape
  have cut : ∀ {U : TowerStage} {C : List RefinedItem} {d : ℤ},
      loweredStage s d :: ([] ++ itemsFine (A ++ .inl U :: C)) =
        (loweredStage s d :: itemsFine A) ++ ([U] ++ itemsFine C) := fun {U C d} => by
    simp [itemsFine]
  obtain ⟨rfl, e, rfl⟩ := cut_stage ((eF.trans cut).symm.trans eT) (by simp; omega)
  obtain ⟨-, e', -⟩ := cut_stage ((eF'.trans cut).symm.trans eT') (by simp)
  subst e e'
  obtain rfl : m = p := by
    rw [← hpre, towerAfter_stage_cons]
    exact hA.towerAfter_eq.2
  obtain rfl : towerAfter m [(h, q, w)] = c := id hw
  obtain ⟨f, hf⟩ := exists_isLift (B := [(h, q, w)]) (B' := [(h, q + 2, w)]) (hB := hw)
    (hB' := hw) (stageDot (k := k) h q w hw x) (S := S) (S' := S') (hS := hS) (hS' := hS')
    (pre := s :: itemsCoarse A) (post := itemsCoarse B) (by simp [eS, itemsCoarse])
    (by simp [eS', itemsCoarse]) ((towerAfter_stage_cons n _ _).trans hA.towerAfter_eq.1)
    hB.towerAfter_eq.1
  rw [List.length_cons, Nat.add_comm] at hf
  refine ⟨f, ⟨_, _, h, q, w, hw, x, hx, hf⟩, ?_⟩
  have := IsRefinement.comm_plain (a := fun _ => (1 : k)) (D := [(h, q, w)])
    (D' := [(h, q + 2, w)]) (fun d => HopsPast.single d _) hA hB hθ hθ' hf lf
  simpa [hopScalar_one] using this

variable {r : ℕ} {D : TangleStrand r → List (TangleStrand r)} {u v : List Bool}
  {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
  {base base' : Option (Fin r) → ℕ} {a : ℕ} {μ' : ℕ × ℕ → ℕ} {qf qf' : ℕ → ℤ}
  {f : ℕ × ℕ → ℕ → ℕ} {ν : ℕ × ℕ → ℕ} {q q' s s' : ℕ → ℤ} {Ml Mu : List (List ℕ)}

/-- The ends of the blocks are at different levels. -/
theorem blockBottom_lt (hD : IsDoubling D) (ls : List (TangleLayer r)) {i l : ℕ} (h : i < l)
    (hl : l ≤ ls.length) : blockBottom D ls i < blockBottom D ls l := by
  have := blockBottom_succ (D := D) (List.getElem?_eq_getElem (show i < ls.length by omega))
  have := blockBottom_mono (D := D) ls (show i + 1 ≤ l from h)
  have := List.length_pos_iff.2 (isPath_laneBlock hD (ls[i]'(by omega))).1
  omega

namespace IsPushedState

variable (h : IsPushedState D T T' mid j₀ base base' μ' a qf f ν q q' Ml Mu)
include h

/-- The numbers of the stages up to a level below the further layers. -/
theorem length_lowerPairs {l : ℕ} (hl : l ≤ j₀) :
    (itemsCoarse (refinedPairs T.layers base ν h.lowerBundles q h.block 0 l)).length = 2 * l ∧
      (itemsFine (refinedPairs T.layers base ν h.lowerBundles q h.block 0 l)).length =
        2 * blockBottom D T.layers l := by
  obtain ⟨sL, -, bL, -⟩ := h.fits_halves
  have := h.lt
  obtain ⟨A, e, -, hc, hf, -⟩ := exists_refinedPairs_last (ls := T.layers) (base := base)
    (μ := ν) (μ' := ν) (P := h.lowerBundles) (P' := h.lowerBundles) (q := q) (q' := q)
    (Bk := h.block) (Bk' := h.block) (j := 0) (d := l) (by omega)
    (fun _ _ _ => ⟨rfl, rfl, fun _ => rfl⟩)
    fun i _ hi => ⟨sL i (by omega), bL i (by omega)⟩
  rw [Nat.zero_add] at e
  have hf' := hf (blockBottom D T.layers) fun i _ hi => h.length_block (by omega)
  have e₁ := congrArg (List.length ∘ itemsCoarse) e
  have e₂ := congrArg (List.length ∘ itemsFine) e
  simp only [Function.comp, itemsCoarse_append, itemsFine_append, List.length_append] at e₁ e₂
  simp [itemsCoarse, itemsFine, blockBottom] at e₁ e₂ hc hf' ⊢
  omega

variable (h' : IsPushedState D T T' mid j₀ base base' μ' a qf' f ν s s' Ml Mu)
include h'

/-- The same blocks and further layers at all shifts of the ends of the blocks. -/
theorem block_eq_of_shifts {o : ℕ} (ho : o ≤ blockBottom D T.layers j₀ ∨
      blockBottom D T.layers j₀ + mid.length ≤ o) (hqf : ∀ x, x ≠ o → qf' x = qf x) :
    h.block = h'.block ∧ h.middle = h'.middle := by
  refine ⟨funext fun i => h.block_congr h' fun _ _ _ _ _ => rfl, ?_⟩
  refine innerPairs_congr ?_ (fun _ _ _ => rfl) fun k h₀ h₁ => (hqf _ (by omega)).symm
  have := blockBottom_mono (D := D) T.layers h.lt.le
  have := h.length_layers
  omega

/-- **A dot at the end of a block below the further layers** is the dot at the same point of the
cut state. -/
theorem exists_pointDot_lower {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    {l : ℕ} (hl : 0 < l) (hlj : l ≤ j₀)
    (hqf : ∀ x, x ≠ blockBottom D T.layers l → qf' x = qf x) {k : Type} [CommRing k]
    {S S₁ R R₁ : List TowerStage} {hS : towerAfter u.length S = v.length}
    {hR : towerAfter u.length R = v.length} {hS₁ : towerAfter u.length S₁ = v.length}
    {hR₁ : towerAfter u.length R₁ = v.length}
    {θ : towerArrow k u.length S hS ⟶ towerArrow k u.length R hR}
    {θ₁ : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length R₁ hR₁}
    (hθ : IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ)
    (hθ₁ : IsRefinement u.length (stateStage T.layers base h'.lowerBundles s 0) [] (h'.items γ) θ₁)
    {P : ℕ ⊕ ℕ} {f₁ : towerArrow k u.length R hR ⟶ towerArrow k u.length R₁ hR₁}
    (hf₁ : IsPointDot (2 * blockBottom D T.layers l) P f₁) :
    ∃ g : towerArrow k u.length S hS ⟶ towerArrow k u.length S₁ hS₁,
      IsPointDot (2 * l) P g ∧ g ≫ θ₁ = θ ≫ f₁ := by
  obtain ⟨sL, -, bL, -⟩ := h.fits_halves
  have hlt := h.lt
  obtain ⟨eBk, eM⟩ := h.block_eq_of_shifts h' (.inl (blockBottom_mono _ hlj)) hqf
  have hne : ∀ i ≤ T.layers.length, i ≠ l → blockBottom D T.layers i ≠ blockBottom D T.layers l :=
    fun i hi hil => by
      rcases lt_or_gt_of_ne hil with hg | hg
      · exact (blockBottom_lt h.doubling _ hg (by omega)).ne
      · exact (blockBottom_lt h.doubling _ hg hi).ne'
  have hs : ∀ i ≤ j₀, i ≠ l → stateStage T.layers base h.lowerBundles q i =
      stateStage T.layers base h'.lowerBundles s i := fun i hi hil => by
    simp only [stateStage, ← h.shift_lower i hi, ← h'.shift_lower i hi,
      hqf _ (hne i (by omega) hil)]
    rfl
  have hs' : ∀ i, j₀ ≤ i → i ≤ T.layers.length → stateStage T.layers base h.upperBundles q' i =
      stateStage T.layers base h'.upperBundles s' i := fun i hi hiT => by
    have := blockBottom_mono (D := D) T.layers (hlj.trans hi)
    have := List.length_pos_iff.2 h.mid_ne
    simp only [stateStage, ← h.shift_upper i hi hiT, ← h'.shift_upper i hi hiT,
      hqf _ (show blockBottom D T.layers i + mid.length ≠ blockBottom D T.layers l by omega)]
    rfl
  obtain ⟨A, eA, eA', hc, hfine, hA⟩ := exists_refinedPairs_last (ls := T.layers) (base := base)
    (μ := ν) (μ' := ν) (P := h.lowerBundles) (P' := h'.lowerBundles) (q := q) (q' := s)
    (Bk := h.block) (Bk' := h'.block) (j := 0) (d := l) (by omega)
    (fun i _ hi => ⟨hs i (by omega) (by omega), congrFun eBk i, fun _ => rfl⟩)
    fun i _ hi => ⟨sL i (by omega), bL i (by omega)⟩
  rw [Nat.zero_add] at eA eA' hA
  obtain ⟨x, A, rfl⟩ : ∃ x A', A = x :: A' := by
    rcases A with _ | ⟨x, A'⟩
    · simp [itemsCoarse] at hc
      omega
    · exact ⟨x, A', rfl⟩
  simp only [List.cons_append, List.cons.injEq] at eA eA'
  obtain ⟨rfl, eA⟩ := eA
  let B := refinedPairs T.layers base ν h.lowerBundles q h.block l (j₀ - l) ++
    (.inr ([γ], h.middle) :: .inl (stateStage T.layers base h.upperBundles q' j₀) ::
      refinedPairs T.layers base ν h.upperBundles q' h.block j₀ (T.layers.length - j₀))
  have split : ∀ (W : ℕ → List (ℕ × List PlanarPiece)) (p : ℕ → ℤ) (Bk : ℕ → List TowerStage),
      refinedPairs T.layers base ν W p Bk 0 j₀ = refinedPairs T.layers base ν W p Bk 0 l ++
        refinedPairs T.layers base ν W p Bk l (j₀ - l) := fun W p Bk => by
    have := refinedPairs_add (ls := T.layers) (base := base) (μ := ν) (P := W) (q := p) (Bk := Bk)
      0 l (j₀ - l)
    rwa [Nat.add_sub_cancel' hlj, Nat.zero_add] at this
  have e : h.items γ = A ++ .inl (stateStage T.layers base h.lowerBundles q l) :: B := by
    rw [items, split, eA]
    simp [B]
  have e₁ : h'.items γ = A ++ .inl (stateStage T.layers base h'.lowerBundles s l) :: B := by
    rw [items, split, eA'.2, ← refinedPairs_congr (μ := ν) (P := h.lowerBundles) (q := q)
        (Bk := h.block)
        (fun i a b => ⟨hs (i + 1) (by omega) (by omega), congrFun eBk i, fun _ => rfl⟩),
      ← hs' j₀ le_rfl hlt.le,
      ← refinedPairs_congr (μ := ν) (P := h.upperBundles) (q := q') (Bk := h.block)
        (fun i a b => ⟨hs' (i + 1) (by omega) (by omega), congrFun eBk i, fun _ => rfl⟩),
      ← eM]
    simp [B]
  rw [e] at hθ
  rw [← hs 0 (Nat.zero_le _) hl.ne, e₁] at hθ₁
  have hA' : IsRefinable (towerAfter u.length [stateStage T.layers base h.lowerBundles q 0]) A
      (sideBottoms (h.lowerBundles l)).sum := by
    change IsRefinable (towerAfter (sideBottoms (h.lowerBundles 0)).sum [_]) A _ at hA
    rwa [h.strands_ends.1] at hA
  have hB : IsRefinable (towerAfter (sideBottoms (h.lowerBundles l)).sum
      [stateStage T.layers base h.lowerBundles q l]) B v.length := by
    refine isRefinable_append.2 ⟨_, ?_, h.isRefinable_above hγ⟩
    simp only [towerAfter, stateStage]
    rw [show wordAfter _ _ = _ from (fits_sideWord (sL l hlj)).2]
    have := isRefinable_refinedPairs (ls := T.layers) (base := base) (μ := ν)
      (P := h.lowerBundles) (q := q) (Bk := h.block) (j := l) (d := j₀ - l) (by omega)
      fun i a b hi => ⟨bL i (by omega) hi, sL (i + 1) (by omega)⟩
    rwa [Nat.add_sub_cancel' hlj] at this
  have hcA : 1 + (itemsCoarse A).length = 2 * l := by
    simp [itemsCoarse] at hc ⊢
    omega
  have hfA : 1 + (itemsFine A).length = 2 * blockBottom D T.layers l := by
    have := hfine (blockBottom D T.layers) fun i _ hi => h.length_block (by omega)
    simp [itemsFine, blockBottom] at this ⊢
    omega
  rw [← hfA] at hf₁
  obtain ⟨g, hg, hgθ⟩ := IsRefinement.exists_pointDot hA' hB hθ hθ₁ hf₁
  exact ⟨g, hcA ▸ hg, hgθ⟩

/-- **A dot at the end of a block above the further layers** is the dot at the same point of the
cut state. -/
theorem exists_pointDot_upper {γ : TowerStage}
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    {l : ℕ} (hl : j₀ ≤ l) (hlT : l ≤ T.layers.length)
    (hqf : ∀ x, x ≠ blockBottom D T.layers l + mid.length → qf' x = qf x)
    {k : Type} [CommRing k]
    {S S₁ R R₁ : List TowerStage} {hS : towerAfter u.length S = v.length}
    {hR : towerAfter u.length R = v.length} {hS₁ : towerAfter u.length S₁ = v.length}
    {hR₁ : towerAfter u.length R₁ = v.length}
    {θ : towerArrow k u.length S hS ⟶ towerArrow k u.length R hR}
    {θ₁ : towerArrow k u.length S₁ hS₁ ⟶ towerArrow k u.length R₁ hR₁}
    (hθ : IsRefinement u.length (stateStage T.layers base h.lowerBundles q 0) [] (h.items γ) θ)
    (hθ₁ : IsRefinement u.length (stateStage T.layers base h'.lowerBundles s 0) [] (h'.items γ) θ₁)
    {P : ℕ ⊕ ℕ} {f₁ : towerArrow k u.length R hR ⟶ towerArrow k u.length R₁ hR₁}
    (hf₁ : IsPointDot (2 * (blockBottom D T.layers l + mid.length)) P f₁) :
    ∃ g : towerArrow k u.length S hS ⟶ towerArrow k u.length S₁ hS₁,
      IsPointDot (2 * l + 2) P g ∧ g ≫ θ₁ = θ ≫ f₁ := by
  obtain ⟨-, sU, -, bU⟩ := h.fits_halves
  have hlt := h.lt
  have hmid := List.length_pos_iff.2 h.mid_ne
  have hbl := blockBottom_mono (D := D) T.layers hl
  obtain ⟨eBk, eM⟩ := h.block_eq_of_shifts h' (.inr (by omega)) hqf
  have hs : ∀ i ≤ j₀, stateStage T.layers base h.lowerBundles q i =
      stateStage T.layers base h'.lowerBundles s i := fun i hi => by
    have := blockBottom_mono (D := D) T.layers hi
    simp only [stateStage, ← h.shift_lower i hi, ← h'.shift_lower i hi,
      hqf _ (show blockBottom D T.layers i ≠ blockBottom D T.layers l + mid.length by omega)]
    rfl
  have hs' : ∀ i, j₀ ≤ i → i ≤ T.layers.length → i ≠ l →
      stateStage T.layers base h.upperBundles q' i =
        stateStage T.layers base h'.upperBundles s' i := fun i hi hiT hil => by
    have : blockBottom D T.layers i ≠ blockBottom D T.layers l := by
      rcases lt_or_gt_of_ne hil with hg | hg
      · exact (blockBottom_lt h.doubling _ hg hlT).ne
      · exact (blockBottom_lt h.doubling _ hg hiT).ne'
    simp only [stateStage, ← h.shift_upper i hi hiT, ← h'.shift_upper i hi hiT,
      hqf _ (show blockBottom D T.layers i + mid.length ≠ blockBottom D T.layers l + mid.length by
        omega)]
    rfl
  obtain ⟨A, eA, eA', hc, hfine, hA⟩ := exists_refinedPairs_last (ls := T.layers) (base := base)
    (μ := ν) (μ' := ν) (P := h.upperBundles) (P' := h'.upperBundles) (q := q') (q' := s')
    (Bk := h.block) (Bk' := h'.block) (j := j₀) (d := l - j₀) (by omega)
    (fun i a b => ⟨hs' i a (by omega) (by omega), congrFun eBk i, fun _ => rfl⟩)
    fun i a b => ⟨sU i a (by omega), bU i a⟩
  rw [Nat.add_sub_cancel' hl] at eA eA' hA
  set low := refinedPairs T.layers base ν h.lowerBundles q h.block 0 j₀ with hlow
  have hlow' : low = refinedPairs T.layers base ν h'.lowerBundles s h'.block 0 j₀ :=
    refinedPairs_congr fun i _ b => ⟨hs (i + 1) (by omega), congrFun eBk i, fun _ => rfl⟩
  let B := refinedPairs T.layers base ν h.upperBundles q' h.block l (T.layers.length - l)
  have split : ∀ (W : List RefinedItem) (R : ℕ → List (ℕ × List PlanarPiece)) (p : ℕ → ℤ)
      (Bk : ℕ → List TowerStage) (C : List RefinedItem) (y : RefinedItem),
      y :: refinedPairs T.layers base ν R p Bk j₀ (l - j₀) = C →
      W ++ y :: refinedPairs T.layers base ν R p Bk j₀ (T.layers.length - j₀) =
        W ++ (C ++ refinedPairs T.layers base ν R p Bk l (T.layers.length - l)) := by
    intro W R p Bk C y e
    rw [show T.layers.length - j₀ = (l - j₀) + (T.layers.length - l) by omega, refinedPairs_add,
      Nat.add_sub_cancel' hl, ← e]
    rfl
  have e : h.items γ = (low ++ .inr ([γ], h.middle) :: A) ++
      .inl (stateStage T.layers base h.upperBundles q' l) :: B := by
    have := split (low ++ [.inr ([γ], h.middle)]) _ _ _ _ _ eA
    simp only [items, B, ← hlow, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
    exact this
  have e₁ : h'.items γ = (low ++ .inr ([γ], h.middle) :: A) ++
      .inl (stateStage T.layers base h'.upperBundles s' l) :: B := by
    have hB : B = refinedPairs T.layers base ν h'.upperBundles s' h'.block l
        (T.layers.length - l) :=
      refinedPairs_congr fun i a b => ⟨hs' (i + 1) (by omega) (by omega) (by omega),
        congrFun eBk i, fun _ => rfl⟩
    have := split (low ++ [.inr ([γ], h.middle)]) _ _ _ _ _ eA'
    simp only [items, hB, ← hlow', ← eM, List.append_assoc, List.cons_append,
      List.nil_append] at this ⊢
    exact this
  rw [e] at hθ
  rw [← hs 0 (Nat.zero_le _), e₁] at hθ₁
  have hA' : IsRefinable (towerAfter u.length [stateStage T.layers base h.lowerBundles q 0])
      (low ++ .inr ([γ], h.middle) :: A) (sideBottoms (h.upperBundles l)).sum := by
    rw [h.strands_ends.2.1]
    obtain ⟨i, h₁, hb, h₃⟩ := isRefinable_append.1 (h.isRefinable_below hγ)
    exact isRefinable_append.2 ⟨i, h₁, hb, by rw [h₃]; exact hA⟩
  have hB : IsRefinable (towerAfter (sideBottoms (h.upperBundles l)).sum
      [stateStage T.layers base h.upperBundles q' l]) B v.length := by
    simp only [towerAfter, stateStage]
    rw [show wordAfter _ _ = _ from (fits_sideWord (sU l hl hlT)).2]
    have := isRefinable_refinedPairs (ls := T.layers) (base := base) (μ := ν)
      (P := h.upperBundles) (q := q') (Bk := h.block) (j := l) (d := T.layers.length - l)
      (by omega) fun i a b hi => ⟨bU i (by omega) hi, sU (i + 1) (by omega) hi⟩
    rwa [Nat.add_sub_cancel' hlT, h.strands_ends.2.2] at this
  obtain ⟨cl, fl⟩ := h.length_lowerPairs le_rfl
  rw [← hlow] at cl fl
  have hcA : 1 + (itemsCoarse (low ++ .inr ([γ], h.middle) :: A)).length = 2 * l + 2 := by
    rw [itemsCoarse_append, ← List.singleton_append (l := A), itemsCoarse_append]
    simp only [List.length_append, cl, hc]
    simp [itemsCoarse]
    omega
  have hfA : 1 + (itemsFine (low ++ .inr ([γ], h.middle) :: A)).length =
      2 * (blockBottom D T.layers l + mid.length) := by
    have hf' := hfine (blockBottom D T.layers) fun i a b => h.length_block (by omega)
    have hm := length_innerPairs (u := u) (base' := base') (μ' := μ') (a := a) (qf := qf)
      hmid (ls := T'.layers) (o := blockBottom D T.layers j₀) (by
        have := blockBottom_mono (D := D) T.layers hlt.le
        have := h.length_layers
        omega)
    rw [itemsFine_append, ← List.singleton_append (l := A), itemsFine_append]
    simp only [List.length_append, fl]
    rw [Nat.add_sub_cancel' hl] at hf'
    simp [itemsFine, middle] at hf' hm ⊢
    omega
  rw [← hfA] at hf₁
  obtain ⟨g, hg, hgθ⟩ := IsRefinement.exists_pointDot hA' hB hθ hθ₁ hf₁
  exact ⟨g, hcA ▸ hg, hgθ⟩

end IsPushedState

/-- **The strand of a mark at a parallel**: the bundles before it, the parallels before it in its
bundle, and its place along the parallel. -/
theorem TangleMarking.markedStrand_of_lanePlace (M : TangleMarking T') (m : Fin r → ℕ) {c : Fin r}
    {w : List (TangleStrand r)} {P a₀ : ℕ} {x : TangleStrand r} {up : Bool}
    (hw : levelWord u T'.layers (M.point c).1 = w.flatMap D)
    (hP : (M.point c).2 = lanePlace D w P a₀) (hx : w[P]? = some x) (ha₀ : a₀ < (D x).length)
    (hz : (D x)[laneIndex (D x).length x.2 a₀]? = some (some c, up)) (a : ℕ) :
    M.markedStrand m c a = ((w.take P).map fun y => cabledWidth (cableBase m) (D y)).sum +
      cabledWidth (cableBase m) ((D x).take (laneIndex (D x).length x.2 a₀)) +
      if up then a else m c - 1 - a := by
  have hlt := laneIndex_lt x.2 ha₀
  have hp := (getElem?_flatMap_flatPlace hx hlt).trans hz
  have e : (w.flatMap D).take (flatPlace D w P (laneIndex (D x).length x.2 a₀)) =
      (w.take P).flatMap D ++ (D x).take (laneIndex (D x).length x.2 a₀) := by
    obtain ⟨hi, ex⟩ := List.getElem?_eq_some_iff.1 hx
    have ew : w.flatMap D = (w.take P).flatMap D ++ (D x ++ (w.drop (P + 1)).flatMap D) := by
      rw [← List.flatMap_cons, ← List.flatMap_append, ← ex, ← List.drop_eq_getElem_cons hi,
        List.take_append_drop]
    have el : flatPlace D w P (laneIndex (D x).length x.2 a₀) =
        ((w.take P).flatMap D).length + laneIndex (D x).length x.2 a₀ := by
      simp [flatPlace, List.length_flatMap]
    rw [el, ew, List.take_length_add_append, List.take_append_of_le_length hlt.le]
  simp only [markedStrand, hw, hP, lanePlace_eq hx, hp, Option.elim_some, e]
  simp [cabledWidth, List.flatMap, List.sum_flatten, List.map_map,
    Function.comp_def]

end FoamCat

end
