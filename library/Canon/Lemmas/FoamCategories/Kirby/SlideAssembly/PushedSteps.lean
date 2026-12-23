/-
Local moves of an annulus in a doubled diagram, one block at a time.
-/
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PieceTransport
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.WayStates

/-!
# Steps of an annulus in a doubled diagram

An annulus of a doubled diagram has reached some segments; the cable is then refined from the cut
state whose segments carry the multiplicities of their chains together.  While it goes on through
the segments of one block, or of the further layers, the multiplicities change there alone, so the
cut state changes in one window, and the local moves of the annulus are a scalar times a map of
that window with free classes, read through the refinements.

## Main definitions

* `FoamCat.laneMultiplicity`: the multiplicities of the chains of the parallels.

## Main results

* `FoamCat.IsPushedLanes.exists_laneState`: the states.
* `FoamCat.IsPushedState.exists_eq_smul_grownLower`,
  `FoamCat.IsPushedState.exists_eq_smul_grownUpper`,
  `FoamCat.IsPushedState.exists_eq_smul_grownCut`: **the steps**.
* `FoamCat.exists_eq_smul_seqComp_add`: steps follow one another.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat

variable {r : ℕ}

/-- The multiplicity of the chain of each parallel of a segment, nothing elsewhere. -/
def laneMultiplicity (D : TangleStrand r → List (TangleStrand r)) (ls : List (TangleLayer r))
    (path : ℕ × ℕ → ℕ → List (ℕ × ℕ)) (μ : ℕ × ℕ → ℕ) (s : ℕ × ℕ) (k : ℕ) : ℕ :=
  (segmentAt ls s).elim 0 fun σ =>
    if k < (D σ.strand).length then chainMultiplicity path μ s k else 0

variable {D : TangleStrand r → List (TangleStrand r)} {u v : List Bool}
  {T T' : FramedTangle r u v} {mid : List (TangleLayer r)} {j₀ : ℕ}
  {path : ℕ × ℕ → ℕ → List (ℕ × ℕ)} {m m' : Fin r → ℕ} {a : ℕ} {Js Js' : List (ℕ × ℕ)}
  {qf qf' q q' s s' : ℕ → ℤ} {ν ν' : ℕ × ℕ → ℕ} {Ml Mu Ml' Mu' : List (List ℕ)}

/-- **The states along the chains**, with any totals that agree at the segments. -/
theorem IsPushedLanes.exists_laneState
    (hP : IsPushedLanes D u T.layers T'.layers j₀ mid.length path) (hD : IsDoubling D)
    (hends : ∀ b : Bool, D (none, b) = [(none, b)])
    (hlayers : T'.layers = (T.layers.take j₀).flatMap (laneBlock D) ++ mid ++
      (T.layers.drop j₀).flatMap (laneBlock D))
    (hne : mid ≠ []) (hmid : oddCrossings (cableBase m') mid = 0) (hpos : 0 < j₀)
    (hlt : j₀ < T.layers.length)
    (hm : ∀ x : TangleStrand r,
      Odd (cableBase m x.1) ↔ Odd (cabledWidth (cableBase m') (D x)))
    (hJ : CarriesPairs T'.layers m' a Js)
    (hchain : ∀ s σ k, segmentAt T.layers s = some σ → k < (D σ.strand).length →
      ∀ t ∈ path s k, ∀ t' ∈ path s k, t ∈ Js → t' ∈ Js)
    (hinside : ∀ i l, T.layers[i]? = some l → ∀ k, 0 < k → k < (laneBlock D l).length →
      qf (pushedBottom D T.layers j₀ mid.length i + k) = 0)
    (hlow : ∀ i ≤ j₀, qf (blockBottom D T.layers i) = q i)
    (hupp : ∀ i, j₀ ≤ i → i ≤ T.layers.length →
      qf (blockBottom D T.layers i + mid.length) = q' i)
    (hν : ∀ s σ, segmentAt T.layers s = some σ →
      chainTotal D T.layers path (grownMultiplicity T'.layers m' Js) s = ν s) :
    ∃ Ml Mu, IsPushedState D T T' mid j₀ (cableBase m) (cableBase m')
      (grownMultiplicity T'.layers m' Js) a qf
      (laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js)) ν q q' Ml Mu := by
  obtain ⟨Ml, Mu, hs⟩ := hP.exists_isPushedState (T := T) (T' := T') (m := m) (a := a) hD hends
    hlayers hne hmid hpos hlt hm hJ hchain hinside hlow hupp
  exact ⟨Ml, Mu, hs.congr_valid
    (fun s σ hσ k hk => by simp [laneMultiplicity, hσ, hk]) hν⟩

/-- Chains that avoid a change of the multiplicities do not see it. -/
theorem laneMultiplicity_congr (hP : IsPushedLanes D u T.layers T'.layers j₀ mid.length path)
    {μ μ' : ℕ × ℕ → ℕ} {l t k : ℕ}
    (h : ∀ b t', blockBottom D T.layers l + (if l < j₀ then 0 else mid.length) ≤ b →
      b < blockBottom D T.layers (l + 1) + (if l < j₀ then 0 else mid.length) →
      μ (b, t') = μ' (b, t')) :
    laneMultiplicity D T.layers path μ (l, t) k = laneMultiplicity D T.layers path μ' (l, t) k := by
  rcases hσ : segmentAt T.layers (l, t) with _ | σ
  · simp [laneMultiplicity, hσ]
  simp only [laneMultiplicity, hσ, Option.elim_some]
  split_ifs with hk
  · rcases hc : path (l, t) k with _ | ⟨⟨b, t'⟩, C⟩
    · simp [chainMultiplicity, hc]
    · simp only [chainMultiplicity, hc, List.head?_cons, Option.elim_some]
      obtain ⟨h₁, h₂⟩ := hP.level _ σ k hσ hk (b, t') (by simp [hc])
      exact h b t' h₁ h₂
  · rfl

/-- Segments with the same pairs have the same multiplicity. -/
theorem grownMultiplicity_congr {ls : List (TangleLayer r)} {t : ℕ × ℕ}
    (h : t ∈ Js ↔ t ∈ Js') :
    grownMultiplicity ls m' Js t = grownMultiplicity ls m' Js' t := by
  simp only [grownMultiplicity, h]

/-- The open ends carry one strand. -/
theorem laneRow_open (hP : IsPushedLanes D u T.layers T'.layers j₀ mid.length path)
    (hends : ∀ b : Bool, D (none, b) = [(none, b)]) (hJ : CarriesPairs T'.layers m' a Js)
    {s : ℕ × ℕ} {σ : Segment r} (hσ : segmentAt T.layers s = some σ) (hc : σ.strand.1 = none)
    (b : Bool) :
    laneRow D (laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js) s) (none, b) =
      [1] := by
  obtain ⟨c, d, hs⟩ : ∃ c d, σ.strand = (c, d) := ⟨_, _, rfl⟩
  obtain rfl : c = none := by rw [hs] at hc; exact hc
  have hlen : (D σ.strand).length = 1 := by simp [hs, hends]
  have hj := hP.joins s σ hσ 0 (none, d) (by omega) (by simp [hs, hends, laneIndex])
  obtain ⟨t, C, et⟩ := List.exists_cons_of_ne_nil hj.ne_nil
  obtain ⟨τ, hτ, ec⟩ := hj.exists_segmentAt (show t ∈ path s 0 by simp [et])
  have ht : t ∉ Js := fun ht => by
    obtain ⟨c, hc, -⟩ := hJ t ht τ hτ
    exact absurd (ec.symm.trans hc) (by simp)
  simp [laneRow, hends, laneIndex, laneMultiplicity, hσ, hlen, chainMultiplicity, et,
    grownMultiplicity_eq hτ, ec, ht, cableBase]

namespace IsPushedState

variable (hP : IsPushedLanes D u T.layers T'.layers j₀ mid.length path)
  (h : IsPushedState D T T' mid j₀ (cableBase m) (cableBase m')
    (grownMultiplicity T'.layers m' Js) a qf
    (laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js)) ν q q' Ml Mu)

include hP h

/-- At the bottom no parallel turns. -/
theorem word_bottom (hJ : CarriesPairs T'.layers m' a Js) :
    (stateStage T.layers (cableBase m) h.lowerBundles q 0).word = [] := by
  have h0 := List.getElem?_eq_getElem (show 0 < T.layers.length by have := h.lt; omega)
  have key : h.lowerBundles 0 = (levelWord u T.layers 0).map fun _ => (1, []) := by
    refine List.ext_getElem? fun P => ?_
    simp only [lowerBundles, bundleLevel, if_neg h.pos.ne, belowRows, aboveRows, h0,
      Option.elim_some, List.getElem?_zipWith, List.zip_eq_zipWith, List.getElem?_map]
    rcases hy : (levelWord u T.layers 0)[P]? with _ | y
    · rfl
    obtain ⟨b, rfl⟩ : ∃ b, y = (none, b) := by
      simp only [levelWord, List.getElem?_map, Option.map_eq_some_iff] at hy
      obtain ⟨b, -, rfl⟩ := hy
      exact ⟨b, rfl⟩
    obtain ⟨t, σ, ht, hσ, ec, -⟩ := (exists_segment_of_slots (k := P) h0).1 _ rfl (none, b)
      (by rw [← (levelWord_eq T.isPath).1 0 _ h0]; exact hy)
    simp [ht, laneRow_open hP h.ends hJ hσ ec b, h.ends, cableBase, rowWord, junctionWord]
  have nil : ∀ n : ℕ, sideWord (List.replicate n (1, [])) = [] := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, sideWord, ih]
  simp only [stateStage, TowerStage.word, key, List.map_const', nil]

variable (h' : IsPushedState D T T' mid j₀ (cableBase m) (cableBase m')
    (grownMultiplicity T'.layers m' Js') a qf'
    (laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js')) ν' s s' Ml' Mu')

include h'

omit hP in
/-- The rows next to the further layers agree when no pair changes there. -/
theorem middle_eq_of_grown
    (hlo : ∀ t, ((blockBottom D T.layers j₀, t) ∈ Js ↔ (blockBottom D T.layers j₀, t) ∈ Js'))
    (hhi : ∀ b t, b + 1 = blockBottom D T.layers j₀ + mid.length →
      ((b, t) ∈ Js ↔ (b, t) ∈ Js')) :
    Ml = Ml' ∧ Mu = Mu' := by
  refine ⟨split_rows_unique h.above_lower.1 h'.above_lower.1 ?_,
    split_rows_unique h.below_upper.1 h'.below_upper.1 ?_⟩
  · rw [← h.above_lower.2, ← h'.above_lower.2]
    exact aboveMultiplicities_congr_level fun t => grownMultiplicity_congr (hlo t)
  · rw [← h.below_upper.2, ← h'.below_upper.2]
    exact belowMultiplicities_congr fun b t hb => grownMultiplicity_congr (hhi b t hb)

variable {k : Type} [Field k] {γ γ' : TowerStage} {S S' : List TowerStage}
  {hS : towerAfter u.length S = v.length} {hS' : towerAfter u.length S' = v.length}
  {f : towerArrow k u.length S hS ⟶ towerArrow k u.length S' hS'}
  {P : ℕ → List TowerStage} {hPs : ∀ x, towerAfter u.length (P x) = v.length}
  {F : ∀ x, towerArrow k u.length (P x) (hPs x) ⟶ towerArrow k u.length (P (x + 1)) (hPs (x + 1))}
  {θ : towerArrow k u.length S hS ⟶ towerArrow k u.length (P 0) (hPs 0)} {n : ℕ}
  {θ' : towerArrow k u.length S' hS' ⟶ towerArrow k u.length (P n) (hPs n)} {lev : ℕ → ℕ}

/-- **Steps in a block below the further layers.** -/
theorem exists_eq_smul_grownLower (hJ : CarriesPairs T'.layers m' a Js)
    (hJ' : CarriesPairs T'.layers m' a Js') {i : ℕ} (hi : i < j₀)
    (hC : ∀ b t, (b < blockBottom D T.layers i ∨ blockBottom D T.layers (i + 1) ≤ b) →
      ((b, t) ∈ Js ↔ (b, t) ∈ Js'))
    (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hqf : ∀ l, l ≠ blockBottom D T.layers i → l ≠ blockBottom D T.layers (i + 1) → qf l = qf' l)
    (hq : ∀ l, l ≠ i → l ≠ i + 1 → q l = s l) (hq0 : q 0 = s 0) (hq' : q' = s')
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hθ : IsRefinement u.length (stateStage T.layers (cableBase m) h.lowerBundles q 0) []
      (h.items γ) θ)
    (hθ' : IsRefinement u.length (stateStage T.layers (cableBase m) h'.lowerBundles s 0) []
      (h'.items γ) θ')
    (hf : IsFreeLift (2 * i) 3 f)
    (hF : ∀ x < n, blockBottom D T.layers i ≤ lev x ∧ lev x < blockBottom D T.layers (i + 1) ∧
      IsStageMove (2 * lev x) (P x) (P (x + 1)) (hPs x) (hPs (x + 1)) (F x)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k u.length (P x) (hPs x)) F n =
      c • (f ≫ θ') := by
  have hlt := h.lt
  have hit : i < T.layers.length := by omega
  have hB := blockBottom_mono (D := D) T.layers (show i + 1 ≤ j₀ from hi)
  have hlen := List.length_pos_iff.2 h.mid_ne
  have hf₀ : ∀ l t, l ≠ i →
      laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js) (l, t) =
        laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js') (l, t) :=
    fun l t hl => funext fun k => laneMultiplicity_congr hP fun b t' h₁ h₂ =>
      grownMultiplicity_congr (hC b t' (by
        rcases Nat.lt_or_gt_of_ne hl with g | g
        · have := blockBottom_mono (D := D) T.layers (show l + 1 ≤ i from g)
          split_ifs at h₂ <;> omega
        · have := blockBottom_mono (D := D) T.layers (show i + 1 ≤ l from g)
          omega))
  obtain ⟨rfl, rfl⟩ := middle_eq_of_grown h h'
    (fun t => hC _ t (.inr hB)) fun b t hb => hC b t (.inr (by omega))
  have hmid : h.middle = h'.middle := innerPairs_congr
    (by have := h.length_layers; have := blockBottom_mono (D := D) T.layers hlt.le; omega)
    (fun k hk t => grownMultiplicity_congr (hC _ t (.inr (by omega))))
    fun k h₀ _ => hqf _ (by
      have := blockBottom_mono (D := D) T.layers (show i ≤ j₀ by omega); omega) (by omega)
  have hbot : i = 0 → (stateStage T.layers (cableBase m) h.lowerBundles q 0).word = [] :=
    fun _ => h.word_bottom hP hJ
  have h0 : stateStage T.layers (cableBase m) h.lowerBundles q 0 =
      stateStage T.layers (cableBase m) h'.lowerBundles s 0 := by
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · refine Prod.ext rfl (Prod.ext (by simp [stateStage, hq0]) ?_)
      show TowerStage.word _ = TowerStage.word _
      rw [h.word_bottom hP hJ, h'.word_bottom hP hJ']
    · simp only [stateStage, hq 0 hpos.ne (by omega),
        h.lowerBundles_congr h' (l := 0) (fun j t e => absurd e (Nat.succ_ne_zero j))
          (fun t => hf₀ 0 t hpos.ne) fun e => absurd e h.pos.ne]
  obtain ⟨c, hc, -⟩ := h.exists_eq_smul_lower h' (pos := fun x => 2 * lev x)
    (Q := fun _ => False) hγ hi hit hf₀ hν
    (fun l t hl => grownMultiplicity_congr (hC l t hl)) ⟨rfl, rfl⟩ hq hq' hmid h0 hbot
    (by
      rw [(h.lowerBundles_spec hi.le).2.2.1, (h'.lowerBundles_spec hi.le).2.2.1]
      rcases i with _ | l
      · rfl
      · simp only [belowRows, fun t => hf₀ l t (by omega)])
    (by
      rw [(h.lowerBundles_spec hi).2.2.2.1, (h'.lowerBundles_spec hi).2.2.2.1]
      simp only [aboveRows, fun t => hf₀ (i + 1) t (by omega)])
    hθ hθ' hf fun x hx => by
      obtain ⟨h₁, h₂, hm⟩ := hF x hx
      obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, l₀, l', hl, hl', G, -, hG⟩ := hm.exists_isLift
      exact ⟨by omega, by omega,
        x₁, x₂, x₃, y₁, y₂, y₃, l₀, l', hl, hl', G, hG, fun e => e.elim⟩
  exact ⟨c, hc⟩

/-- **Steps in a block above the further layers.** -/
theorem exists_eq_smul_grownUpper {i : ℕ} (hi : j₀ ≤ i) (hit : i < T.layers.length)
    (hC : ∀ b t, (b < blockBottom D T.layers i + mid.length ∨
      blockBottom D T.layers (i + 1) + mid.length ≤ b) → ((b, t) ∈ Js ↔ (b, t) ∈ Js'))
    (hν : ∀ l t, l ≠ i → ν (l, t) = ν' (l, t))
    (hqf : ∀ l, l ≠ blockBottom D T.layers i + mid.length →
      l ≠ blockBottom D T.layers (i + 1) + mid.length → qf l = qf' l)
    (hq : q = s) (hq' : ∀ l, l ≠ i → l ≠ i + 1 → q' l = s' l)
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hθ : IsRefinement u.length (stateStage T.layers (cableBase m) h.lowerBundles q 0) []
      (h.items γ) θ)
    (hθ' : IsRefinement u.length (stateStage T.layers (cableBase m) h'.lowerBundles s 0) []
      (h'.items γ) θ')
    (hf : IsFreeLift (2 * i + 2) 3 f)
    (hF : ∀ x < n, blockBottom D T.layers i + mid.length ≤ lev x ∧
      lev x < blockBottom D T.layers (i + 1) + mid.length ∧
      IsStageMove (2 * lev x) (P x) (P (x + 1)) (hPs x) (hPs (x + 1)) (F x)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k u.length (P x) (hPs x)) F n =
      c • (f ≫ θ') := by
  have hlt := h.lt
  have hlen := List.length_pos_iff.2 h.mid_ne
  have hB := blockBottom_mono (D := D) T.layers hi
  have hf₀ : ∀ l t, l ≠ i →
      laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js) (l, t) =
        laneMultiplicity D T.layers path (grownMultiplicity T'.layers m' Js') (l, t) :=
    fun l t hl => funext fun k => laneMultiplicity_congr hP fun b t' h₁ h₂ =>
      grownMultiplicity_congr (hC b t' (by
        rcases Nat.lt_or_gt_of_ne hl with g | g
        · have := blockBottom_mono (D := D) T.layers (show l + 1 ≤ i from g)
          split_ifs at h₂ <;> omega
        · have := blockBottom_mono (D := D) T.layers (show i + 1 ≤ l from g)
          rw [if_neg (show ¬ l < j₀ by omega)] at h₁
          omega))
  obtain ⟨rfl, rfl⟩ := middle_eq_of_grown h h'
    (fun t => hC _ t (.inl (by omega))) fun b t hb => hC b t (.inl (by omega))
  have hmid : h.middle = h'.middle := innerPairs_congr
    (by have := h.length_layers; have := blockBottom_mono (D := D) T.layers hlt.le; omega)
    (fun k hk t => grownMultiplicity_congr (hC _ t (.inl (by omega))))
    fun k h₀ _ => hqf _ (by omega) (by
      have := blockBottom_mono (D := D) T.layers (show i ≤ i + 1 by omega); omega)
  obtain ⟨c, hc, -⟩ := h.exists_eq_smul_upper h' (pos := fun x => 2 * lev x)
    (Q := fun _ => False) hγ hi hit hf₀ hν
    (fun l t hl => grownMultiplicity_congr (hC l t hl)) ⟨rfl, rfl⟩ hq hq' hmid
    (by
      rw [(h.upperBundles_spec hi hit.le).2.2.1, (h'.upperBundles_spec hi hit.le).2.2.1]
      rcases i with _ | l
      · rfl
      · simp only [belowRows, fun t => hf₀ l t (by omega)])
    (by
      rw [(h.upperBundles_spec (by omega) hit).2.2.2.1,
        (h'.upperBundles_spec (by omega) hit).2.2.2.1]
      simp only [aboveRows, fun t => hf₀ (i + 1) t (by omega)])
    hθ hθ' hf fun x hx => by
      obtain ⟨h₁, h₂, hm⟩ := hF x hx
      obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, l₀, l', hl, hl', G, -, hG⟩ := hm.exists_isLift
      exact ⟨by omega, by omega, x₁, x₂, x₃, y₁, y₂, y₃, l₀, l', hl, hl', G, hG, fun e => e.elim⟩
  exact ⟨c, hc⟩

/-- **Steps in the further layers.** -/
theorem exists_eq_smul_grownCut
    (hC : ∀ b t, (b < blockBottom D T.layers j₀ ∨ blockBottom D T.layers j₀ + mid.length ≤ b) →
      ((b, t) ∈ Js ↔ (b, t) ∈ Js'))
    (hν : ν = ν') (hq : ∀ l, l ≠ j₀ → q l = s l) (hq' : ∀ l, l ≠ j₀ → q' l = s' l)
    (hγ : IsStageBlock (sideTops (h.lowerBundles j₀)).sum (sideBottoms (h.upperBundles j₀)).sum
      [γ] h.middle)
    (hγ' : IsStageBlock (sideTops (h'.lowerBundles j₀)).sum
      (sideBottoms (h'.upperBundles j₀)).sum [γ'] h'.middle)
    (hd : blockShift [γ] h.middle = blockShift [γ'] h'.middle)
    (hθ : IsRefinement u.length (stateStage T.layers (cableBase m) h.lowerBundles q 0) []
      (h.items γ) θ)
    (hθ' : IsRefinement u.length (stateStage T.layers (cableBase m) h'.lowerBundles s 0) []
      (h'.items γ') θ')
    (hf : IsFreeLift (2 * j₀) 3 f)
    (hF : ∀ x < n, blockBottom D T.layers j₀ ≤ lev x ∧
      lev x < blockBottom D T.layers j₀ + mid.length ∧
      IsStageMove (2 * lev x) (P x) (P (x + 1)) (hPs x) (hPs (x + 1)) (F x)) :
    ∃ c : k, θ ≫ seqComp (X := fun x => towerArrow k u.length (P x) (hPs x)) F n =
      c • (f ≫ θ') := by
  obtain ⟨c, hc, -⟩ := h.exists_eq_smul_cut h' (pos := fun x => 2 * lev x)
    (Q := fun _ => False) hγ hγ' hd
    (fun l t => funext fun k => laneMultiplicity_congr hP fun b t' h₁ h₂ =>
      grownMultiplicity_congr (hC b t' (by
        by_cases g : l < j₀
        · have := blockBottom_mono (D := D) T.layers (show l + 1 ≤ j₀ from g)
          rw [if_pos g] at h₂
          omega
        · have := blockBottom_mono (D := D) T.layers (Nat.le_of_not_lt g)
          rw [if_neg g] at h₁
          omega)))
    (fun l t => by rw [hν])
    (fun l t hl => grownMultiplicity_congr (hC l t hl)) hq hq' hθ hθ' hf fun x hx => by
      obtain ⟨h₁, h₂, hm⟩ := hF x hx
      obtain ⟨x₁, x₂, x₃, y₁, y₂, y₃, l₀, l', hl, hl', G, -, hG⟩ := hm.exists_isLift
      exact ⟨by omega, by omega, x₁, x₂, x₃, y₁, y₂, y₃, l₀, l', hl, hl', G, hG, fun e => e.elim⟩
  exact ⟨c, hc⟩

end IsPushedState

/-- **Steps follow one another**, with the product of their scalars. -/
theorem exists_eq_smul_seqComp_add {k : Type} [Field k] {C : Type*} [Category C] [Preadditive C]
    [Linear k C] {X : ℕ → C} (F : ∀ x, X x ⟶ X (x + 1)) {S₀ S S' : C} {θ₀ : S₀ ⟶ X 0} {p n : ℕ}
    {G : S₀ ⟶ S} {θ : S ⟶ X p} {g : S ⟶ S'} {θ' : S' ⟶ X (p + n)} {c c' : k}
    (e : θ₀ ≫ seqComp F p = c • (G ≫ θ))
    (e' : θ ≫ seqComp (X := fun x => X (p + x)) (fun x => F (p + x)) n = c' • (g ≫ θ')) :
    ∃ d : k, θ₀ ≫ seqComp F (p + n) = d • ((G ≫ g) ≫ θ') := by
  refine ⟨c * c', ?_⟩
  rw [seqComp_add, reassoc_of% e]
  simp [Linear.smul_comp, Linear.comp_smul, smul_smul, e']

end FoamCat

end
