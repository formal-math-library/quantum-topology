/-
One segment of a cabled layer changes by two parallels.
-/
import Canon.Lemmas.FoamCategories.Kirby.BlockSteps

/-!
# A changed segment of a layer

A block consists of the junction below a layer, the cabled layer and the junction above it.  The
multiplicities beyond the two junctions are the outer ones of the segments.  When one segment
gains two parallels, the block passes a circle, a saddle or moves only, as the outer
multiplicities of the segment tell; no other segment may have more parallels than all its outer
ones.

## Main definitions

* `FoamCat.IsOuter`: the outer multiplicities of a segment.
* `FoamCat.blockWord`: the word of junction, cabled layer and junction.

## Main results

* `FoamCat.isStepWord_block`: a changed segment.
-/

open BarNatan Diagram.Layered

namespace FoamCat

open PlanarPiece

variable {r : ℕ}

/-- The multiplicity `X` is beyond a junction at an end of the segment `t` of the layer. -/
def IsOuter (l : TangleLayer r) (A C : List ℕ) (t X : ℕ) : Prop :=
  (∃ i : ℕ, (bottomSlots l)[i]? = some t ∧ A[i]? = some X) ∨
    ∃ i : ℕ, (topSlots l)[i]? = some t ∧ C[i]? = some X

/-- The word of a block: junction, cabled layer, junction. -/
def blockWord (a : ℕ) (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) (μ : ℕ → ℕ)
    (A C : List ℕ) : List PlanarPiece :=
  rowWord a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) ++
    (cableLayer e l).map PlanarPiece.ofLayer ++
    rowWord a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C

/-- An entry of a list of slots cut into straight strands, the piece, straight strands. -/
theorem getElem?_slots (p c q : ℕ) (mid : List ℕ) (i t : ℕ) :
    (List.range p ++ mid ++ List.range' c q)[i]? = some t ↔
      (i < p ∧ t = i) ∨ (p ≤ i ∧ mid[i - p]? = some t) ∨
        (p + mid.length ≤ i ∧ i < p + mid.length + q ∧ t + p + mid.length = c + i) := by
  rw [List.getElem?_append, List.getElem?_append]
  simp only [List.length_append, List.length_range]
  by_cases h : i < p
  · rw [if_pos (by omega), if_pos h, List.getElem?_range h, Option.some.injEq]
    refine ⟨fun e => Or.inl ⟨h, e.symm⟩, ?_⟩
    rintro (⟨-, e⟩ | ⟨e, -⟩ | ⟨e, -, -⟩)
    exacts [e.symm, by omega, by omega]
  by_cases h' : i < p + mid.length
  · rw [if_pos h', if_neg h]
    refine ⟨fun e => Or.inr (Or.inl ⟨by omega, e⟩), ?_⟩
    rintro (⟨e, -⟩ | ⟨-, e⟩ | ⟨e, -, -⟩)
    exacts [absurd e h, e, absurd e (by omega)]
  rw [if_neg h', List.getElem?_eq_none (l := mid) (show mid.length ≤ i - p by omega)]
  by_cases h'' : i - (p + mid.length) < q
  · simp [h, List.getElem?_range' h'']
    omega
  · rw [List.getElem?_eq_none (l := List.range' c q) (by simp; omega)]
    simp [h]
    omega

/-- The rows change at one entry. -/
theorem map_update_eq_set {slots : List ℕ} {i s : ℕ} (hnd : slots.Nodup)
    (hi : slots[i]? = some s) (μ : ℕ → ℕ) (v : ℕ) :
    slots.map (Function.update μ s v) = (slots.map μ).set i v := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_set]
  split
  · subst i
    simp
  · rename_i hne
    exact Function.update_of_ne (fun e => hne ((hnd.getElem_inj_iff).1 e).symm) _ _

theorem map_update_of_notMem {slots : List ℕ} {s : ℕ} (h : s ∉ slots) (μ : ℕ → ℕ) (v : ℕ) :
    slots.map (Function.update μ s v) = slots.map μ :=
  List.map_congr_left fun t ht => Function.update_of_ne (fun e : t = s => h (e ▸ ht)) _ _

/-- A peak is seen at some entry. -/
theorem hasNoPeak_of_getElem? : ∀ {A M C : List ℕ},
    (∀ (i : ℕ) (x y z : ℕ), A[i]? = some x → M[i]? = some y → C[i]? = some z → ¬(x < y ∧ z < y)) →
      HasNoPeak A M C
  | x :: A, y :: M, z :: C, h => ⟨h 0 x y z rfl rfl rfl,
      hasNoPeak_of_getElem? fun i a b c ha hb hc => h (i + 1) a b c (by simpa using ha)
        (by simpa using hb) (by simpa using hc)⟩
  | [], _, _, _ => by simp [HasNoPeak]
  | _ :: _, [], _, _ => by simp [HasNoPeak]
  | _ :: _, _ :: _, [], _ => by simp [HasNoPeak]

variable {a : ℕ} {A C : List ℕ}

/-- A row over a word cut into three parts. -/
theorem IsTurnRow.exists_split {w₁ w₂ w₃ : List (TangleStrand r)} {B₁ B₂ B₃ : List ℕ}
    (h₁ : B₁.length = w₁.length) (h₂ : B₂.length = w₂.length)
    (h : IsTurnRow a (w₁ ++ w₂ ++ w₃) A (B₁ ++ B₂ ++ B₃)) :
    ∃ A₁ A₂ A₃ : List ℕ, A = A₁ ++ A₂ ++ A₃ ∧
      IsTurnRow a w₁ A₁ B₁ ∧ IsTurnRow a w₂ A₂ B₂ ∧ IsTurnRow a w₃ A₃ B₃ := by
  obtain ⟨ha, hb⟩ := h.take_drop (w₁ ++ w₂).length
  obtain ⟨hl, -⟩ := h.length_eq
  rw [List.take_left, List.take_left' (by simp [h₁, h₂])] at ha
  rw [List.drop_left, List.drop_left' (by simp [h₁, h₂])] at hb
  obtain ⟨hc, hd⟩ := ha.take_drop w₁.length
  rw [List.take_left, List.take_left' h₁] at hc
  rw [List.drop_left, List.drop_left' h₁] at hd
  exact ⟨_, _, _, by rw [List.take_append_drop, List.take_append_drop], hc, hd, hb⟩

/-- The same for the row above. -/
theorem IsTurnRow.exists_split_above {w₁ w₂ w₃ : List (TangleStrand r)} {B₁ B₂ B₃ : List ℕ}
    (h₁ : B₁.length = w₁.length) (h₂ : B₂.length = w₂.length)
    (h : IsTurnRow a (w₁ ++ w₂ ++ w₃) (B₁ ++ B₂ ++ B₃) C) :
    ∃ C₁ C₂ C₃ : List ℕ, C = C₁ ++ C₂ ++ C₃ ∧
      IsTurnRow a w₁ B₁ C₁ ∧ IsTurnRow a w₂ B₂ C₂ ∧ IsTurnRow a w₃ B₃ C₃ := by
  obtain ⟨ha, hb⟩ := h.take_drop (w₁ ++ w₂).length
  rw [List.take_left, List.take_left' (by simp [h₁, h₂])] at ha
  rw [List.drop_left, List.drop_left' (by simp [h₁, h₂])] at hb
  obtain ⟨hc, hd⟩ := ha.take_drop w₁.length
  rw [List.take_left, List.take_left' h₁] at hc
  rw [List.drop_left, List.drop_left' h₁] at hd
  exact ⟨_, _, _, by rw [List.take_append_drop, List.take_append_drop], hc, hd, hb⟩

theorem IsTurnRow.pair {x y : TangleStrand r} {A₂ B₂ : List ℕ} (h : IsTurnRow a [x, y] A₂ B₂) :
    ∃ α β α' β', A₂ = [α, β] ∧ B₂ = [α', β'] ∧ IsTurnback a α α' ∧ IsTurnback a β β' := by
  match A₂, B₂, h with
  | [α, β], [α', β'], h => exact ⟨α, β, α', β', rfl, rfl, h.1, h.2.1⟩
  | [], _, h => exact h.elim
  | [_], [], h => exact h.elim
  | [_], _ :: _, h => exact h.2.elim
  | _ :: _ :: _, [], h => exact h.elim
  | _ :: _ :: _, [_], h => exact h.2.elim
  | _ :: _ :: _ :: _, _ :: _ :: [], h => exact h.2.2.elim
  | [_, _], _ :: _ :: _ :: _, h => exact h.2.2.elim
  | _ :: _ :: _ :: _, _ :: _ :: _ :: _, h => exact h.2.2.elim

/-- An entry outside the two middle ones of a row. -/
theorem getElem?_middle {A₁ A₃ : List ℕ} (x y : ℕ) {p : ℕ} (hp : A₁.length = p) (i : ℕ) :
    (A₁ ++ [x, y] ++ A₃)[i]? =
      if i < p then A₁[i]? else if i = p then some x else if i = p + 1 then some y
      else A₃[i - (p + 2)]? := by
  subst hp
  rw [List.getElem?_append, List.getElem?_append]
  simp only [List.length_append, List.length_cons, List.length_nil]
  by_cases h : i < A₁.length
  · simp [h, show i < A₁.length + 2 by omega]
  by_cases h₀ : i = A₁.length
  · subst h₀; simp
  by_cases h₁ : i = A₁.length + 1
  · subst h₁; simp
  simp [h, h₀, h₁, show ¬ i < A₁.length + 2 by omega]

/-- An entry of a row without its two middle ones. -/
theorem getElem?_outside {A₁ A₃ : List ℕ} (x y : ℕ) {p : ℕ} (hp : A₁.length = p) (i : ℕ) :
    (A₁ ++ A₃)[i]? = (A₁ ++ [x, y] ++ A₃)[if i < p then i else i + 2]? := by
  subst hp
  rw [getElem?_middle x y rfl, List.getElem?_append]
  by_cases h : i < A₁.length
  · simp [h]
  · simp [h, show ¬ i + 2 < A₁.length by omega, show i + 2 ≠ A₁.length by omega,
      show i + 2 ≠ A₁.length + 1 by omega, show i + 2 - (A₁.length + 2) = i - A₁.length by omega]

variable {k : Type} [CommRing k] [Nontrivial k] {b s : ℕ} {μ : ℕ → ℕ}
  {e e' : ℕ → List (TangleStrand r)}

omit [Nontrivial k] in
/-- The three possibilities, by the outer multiplicities. -/
theorem IsChange.of_outer {n L R : ℕ} {w w' : List PlanarPiece} {P : ℕ → Prop}
    (h : IsChange k n b L R w w') (hL : P L) (hR : P R) (hP : ∀ X, P X → X = L ∨ X = R) :
    ((∀ X, P X → X = b) → IsStepWord k 1 n w w') ∧
    ((∀ X, P X → X = b + 2) → IsStepWord k (-1) n w w') ∧
    (P b → P (b + 2) → WordMove n w w' ∧ IsStepWord k 0 n w w') :=
  ⟨fun hb => h.1 (hb L hL) (hb R hR), fun hb => h.2.1 (hb L hL) (hb R hR), fun h₁ h₂ =>
    h.2.2 (by rcases hP b h₁ with e | e <;> rcases hP (b + 2) h₂ with e' | e' <;> omega)⟩

section Kinds

variable {pw qw : List (TangleStrand r)}

/-- **A changed segment of a crossing layer.** -/
theorem isChange_crossLayer (x y : TangleStrand r) (o : Bool)
    (hab : a ≤ b) (hb : μ s = b) (hs : s < pw.length + 2 + qw.length)
    (he : ∀ t < pw.length + 2 + qw.length, (e t).length = μ t)
    (he' : ∀ t < pw.length + 2 + qw.length, (e' t).length = Function.update μ s (b + 2) t) :
    let l : TangleLayer r := (pw, .inr (.inr (.inr (x, y, o))), qw)
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) →
    IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C →
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A
      ((bottomSlots l).map (Function.update μ s (b + 2))) →
    IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) C →
    (∀ X, IsOuter l A C s X → X = b ∨ X = b + 2) →
    (∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y) →
    ∃ L R, IsOuter l A C s L ∧ IsOuter l A C s R ∧ (∀ X, IsOuter l A C s X → X = L ∨ X = R) ∧
      IsChange k A.sum b L R (blockWord a e l μ A C)
        (blockWord a e' l (Function.update μ s (b + 2)) A C) := by
  intro l hA hC hA' hC' hout hp
  set p := pw.length
  set q := qw.length
  have hbot : bottomSlots l = List.range p ++ [p, p + 1] ++ List.range' (p + 2) q := rfl
  have htop : topSlots l = List.range p ++ [p + 1, p] ++ List.range' (p + 2) q := rfl
  have hdom : l.dom TangleStrand.reverse PEmpty.elim = pw ++ [x, y] ++ qw := rfl
  have hcod : l.cod TangleStrand.reverse PEmpty.elim = pw ++ [y, x] ++ qw := rfl
  rw [hdom, hbot] at hA hA'
  rw [hcod, htop] at hC hC'
  simp only [List.map_append, List.map_cons, List.map_nil] at hA hC
  obtain ⟨PC, C₂, QC, rfl, hPC, hC₂, hQC⟩ := hC.exists_split_above (by simp [p]) rfl
  obtain ⟨β, α, β₁, α₁, h₂, rfl, hβ, hα⟩ := hC₂.pair
  cases h₂
  have hlP : PC.length = p := hPC.length_eq.2
  have hlQ : QC.length = q := hQC.length_eq.2
  obtain ⟨hlA, -⟩ := hA.length_eq
  have hlA : A.length = p + 2 + q := by simp [p, q] at hlA ⊢; omega
  have hget : ∀ i t : ℕ, (bottomSlots l)[i]? = some t ↔ i = t ∧ t < p + 2 + q := fun i t => by
    rw [hbot, getElem?_slots]
    rcases Nat.lt_trichotomy i (p + 1) with h | rfl | h
    · by_cases h' : i < p
      · simp only [h', List.length_cons, List.length_nil]; simp [show ¬ p ≤ i by omega]; omega
      · obtain rfl : i = p := by omega
        simp; omega
    · simp; omega
    · simp [show ¬ i < p by omega, show i - p ≥ 2 by omega, List.getElem?_eq_none]
      omega
  have htopv : ∀ i t : ℕ, (topSlots l)[i]? = some t → t < p + 2 + q ∧
      i = if t = p then p + 1 else if t = p + 1 then p else t := fun i t h => by
    rw [htop, getElem?_slots] at h
    rcases h with ⟨h₁, rfl⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂, h₃⟩
    · exact ⟨by omega, by split_ifs <;> omega⟩
    · rcases lt_or_ge (i - p) 2 with h' | h'
      · rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl <;> simp at h₂ <;> subst h₂ <;>
          exact ⟨by omega, by simp⟩
      · simp [List.getElem?_eq_none (show [p + 1, p].length ≤ i - p by simpa using h')] at h₂
    · simp only [List.length_cons, List.length_nil] at h₁ h₂ h₃
      exact ⟨by omega, by split_ifs <;> omega⟩
  -- the middle row and the row of the ends above it
  set M := (List.range p).map μ ++ [μ p, μ (p + 1)] ++ (List.range' (p + 2) q).map μ
  set C₀ := PC ++ [α₁, β₁] ++ QC
  have hMC : IsTurnRow a (pw ++ [x, y] ++ qw) M C₀ :=
    (hPC.append (w' := [x, y]) (As' := [μ p, μ (p + 1)]) (Bs' := [α₁, β₁])
      ⟨hα, hβ, trivial⟩).append hQC
  have hM : ∀ t, t < p + 2 + q → M[t]? = some (μ t) := fun t ht => by
    have := (hget t t).2 ⟨rfl, ht⟩
    rw [hbot] at this
    have h := congrArg (Option.map μ) this
    rwa [← List.getElem?_map, List.map_append, List.map_append] at h
  have houter : ∀ t, t < p + 2 + q → ∀ X, IsOuter l A (PC ++ [β₁, α₁] ++ QC) t X ↔
      (A[t]? = some X ∨ C₀[t]? = some X) := by
    intro t ht X
    have hswap : (PC ++ [β₁, α₁] ++ QC)[if t = p then p + 1 else if t = p + 1 then p else t]? =
        C₀[t]? := by
      rw [getElem?_middle _ _ hlP, getElem?_middle _ _ hlP]
      split_ifs <;> first | rfl | omega
    refine ⟨?_, ?_⟩
    · rintro (⟨i, hi, hX⟩ | ⟨i, hi, hX⟩)
      · obtain ⟨rfl, -⟩ := (hget i t).1 hi
        exact Or.inl hX
      · obtain ⟨-, rfl⟩ := htopv i t hi
        exact Or.inr (hswap ▸ hX)
    · rintro (hX | hX)
      · exact Or.inl ⟨t, (hget t t).2 ⟨rfl, ht⟩, hX⟩
      · refine Or.inr ⟨_, ?_, hswap.symm ▸ hX⟩
        rw [htop, getElem?_slots]
        rcases Nat.lt_trichotomy t (p + 1) with h | rfl | h
        · by_cases h' : t < p
          · simp [show t ≠ p by omega, show t ≠ p + 1 by omega, h']
          · obtain rfl : t = p := by omega
            simp
        · simp
        · simp [show t ≠ p by omega, show t ≠ p + 1 by omega]
          omega
  have hpk : HasNoPeak A M C₀ := hasNoPeak_of_getElem? fun i X m Z hX hm hZ => by
    have ht : i < p + 2 + q := hlA ▸ (List.getElem?_eq_some_iff.1 hX).1
    obtain rfl : m = μ i := Option.some_injective _ (hm.symm.trans (hM i ht))
    obtain ⟨Y, hY, hle⟩ := hp i X ((houter i ht X).2 (Or.inl hX))
    rcases (houter i ht Y).1 hY with h | h
    · obtain rfl : X = Y := Option.some_injective _ (hX.symm.trans h)
      omega
    · obtain rfl : Z = Y := Option.some_injective _ (hZ.symm.trans h)
      omega
  -- the ends of the changed segment
  obtain ⟨L, hL⟩ : ∃ L, A[s]? = some L := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨R, hR⟩ : ∃ R, C₀[s]? = some R := ⟨_, List.getElem?_eq_getElem (by simp [C₀]; omega)⟩
  refine ⟨L, R, (houter s hs L).2 (Or.inl hL), (houter s hs R).2 (Or.inr hR), fun X hX => ?_, ?_⟩
  · rcases (houter s hs X).1 hX with h | h
    exacts [Or.inl (Option.some_injective _ (h.symm.trans hL)),
      Or.inr (Option.some_injective _ (h.symm.trans hR))]
  -- the two blocks
  have hnd : (bottomSlots l).Nodup := List.nodup_iff_getElem?_ne_getElem?.2 fun i j hij hj he => by
    rw [List.getElem?_eq_getElem hj] at he
    have h₁ := ((hget i _).1 he).1
    have h₂ := ((hget j _).1 (List.getElem?_eq_getElem hj)).1
    omega
  have hset : (bottomSlots l).map (Function.update μ s (b + 2)) = M.set s (b + 2) := by
    rw [map_update_eq_set hnd ((hget s s).2 ⟨rfl, hs⟩), hbot]
    simp [M]
  have hblock : ∀ (ν : ℕ → ℕ) (f : ℕ → List (TangleStrand r)),
      (∀ t < p + 2 + q, (f t).length = ν t) →
      IsTurnRow a (pw ++ [x, y] ++ qw) A
        ((List.range p ++ [p, p + 1] ++ List.range' (p + 2) q).map ν) →
      IsTurnRow a (pw ++ [y, x] ++ qw) ((List.range p ++ [p + 1, p] ++ List.range' (p + 2) q).map ν)
        (PC ++ [β₁, α₁] ++ QC) →
      WordMove A.sum (blockWord a f l ν A (PC ++ [β₁, α₁] ++ QC))
        (pairRow a (pw ++ [x, y] ++ qw) A ((bottomSlots l).map ν) C₀ ++
          (grid o α₁ β₁).map (PlanarPiece.move PC.sum)) := by
    intro ν f hf hνA hνC
    simp only [List.map_append, List.map_cons, List.map_nil] at hνA hνC
    obtain ⟨P₁, P₂, P₃, eC, h₁, h₂, h₃⟩ := hνC.exists_split_above (by simp [p]) rfl
    obtain ⟨γ, δ, γ', δ', e₂, rfl, hγ, hδ⟩ := h₂.pair
    cases e₂
    obtain ⟨e₁, e₃⟩ := List.append_inj eC (by simp [hlP, h₁.length_eq.2, p])
    obtain ⟨rfl, e₄⟩ := List.append_inj e₁ (by simp [hlP, h₁.length_eq.2, p])
    cases e₄
    subst e₃
    have hwd : (cableLayer f l).map PlanarPiece.ofLayer =
        (grid o (ν p) (ν (p + 1))).map (PlanarPiece.move ((List.range p).map ν).sum) := by
      rw [show l = (pw, .inr (.inr (.inr (x, y, o))), qw) from rfl, map_ofLayer_cableLayer_cross,
        hf p (by omega), hf (p + 1) (by omega)]
      congr 3
      unfold leftCount
      exact congrArg List.sum (List.map_congr_left fun t ht => hf t (by
        have := List.mem_range.1 ht; omega))
    rw [blockWord, hwd, hdom, hcod, hbot, htop]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact cross_block o hνA h₁ h₃ hδ hγ
  have hv : IsCrossingWord C₀.sum ((grid o α₁ β₁).map (PlanarPiece.move PC.sum)) := by
    rw [show C₀.sum = PC.sum + (α₁ + β₁) + QC.sum by simp [C₀, Nat.add_assoc]]
    exact (isCrossingWord_grid o α₁ β₁).move PC.sum QC.sum
  have hL₂ := hout L ((houter s hs L).2 (Or.inl hL))
  have hR₂ := hout R ((houter s hs R).2 (Or.inr hR))
  have key := isChange_pairRow_crossings (k := k) (n := A.sum) (pre := []) (i := s) (L := L)
    (R := R) hab (movesToCaps_of_forall (by simp) trivial) rfl trivial hA hMC hpk hL
    (hb ▸ hM s hs) hR hL₂ hR₂ hv
  rw [← hset, show M = (bottomSlots l).map μ by simp [hbot, M]] at key
  simp only [List.nil_append] at key
  exact key.of_move
    (hblock μ e he (by simp only [List.map_append, List.map_cons, List.map_nil]; exact hA)
      (by simp only [List.map_append, List.map_cons, List.map_nil]; exact hC))
    (hblock _ e' he' hA' hC')

/-- The middle row next to a cup or a cap. -/
theorem getElem?_straightSlots (p q i t : ℕ) :
    (List.range p ++ List.range' (p + 1) q)[i]? = some t ↔
      i < p + q ∧ t = if i < p then i else i + 1 := by
  have h := getElem?_slots p (p + 1) q [] i t
  rw [List.append_nil] at h
  rw [h]
  simp
  split_ifs <;> omega

theorem nodup_straightSlots (p q : ℕ) : (List.range p ++ List.range' (p + 1) q).Nodup := by
  refine List.nodup_iff_getElem?_ne_getElem?.2 fun i j hij hj he => ?_
  rw [List.getElem?_eq_getElem hj] at he
  have h₁ := ((getElem?_straightSlots p q i _).1 he).2
  have h₂ := ((getElem?_straightSlots p q j _).1 (List.getElem?_eq_getElem hj)).2
  split_ifs at h₁ h₂ <;> omega

/-- The slots of a piece with two ends on one side. -/
theorem getElem?_doubleSlots (p q i t : ℕ) :
    (List.range p ++ [p, p] ++ List.range' (p + 1) q)[i]? = some t ↔
      i < p + 2 + q ∧ t = if i < p then i else if i < p + 2 then p else i - 1 := by
  rw [getElem?_slots]
  by_cases h : i < p
  · simp [h, show ¬ p ≤ i by omega]; omega
  by_cases h' : i < p + 2
  · rcases (show i = p ∨ i = p + 1 by omega) with rfl | rfl <;> simp [eq_comm] <;> omega
  · simp [h, h', show i - p ≥ 2 by omega, List.getElem?_eq_none]; omega

/-- The outer multiplicities next to a cup or a cap. -/
theorem exists_iff_straight_double {p q t : ℕ} (hne : t ≠ p) (A B : List ℕ) (X : ℕ)
    (ht : t < p + 1 + q) :
    let i := if t < p then t else t - 1
    ((∃ j : ℕ, (List.range p ++ List.range' (p + 1) q)[j]? = some t ∧ A[j]? = some X) ↔
      A[i]? = some X) ∧
    ((∃ j : ℕ, (List.range p ++ [p, p] ++ List.range' (p + 1) q)[j]? = some t ∧ B[j]? = some X) ↔
      B[if i < p then i else i + 2]? = some X) := by
  intro i
  refine ⟨⟨fun ⟨j, hj, hX⟩ => ?_, fun hX => ⟨i, (getElem?_straightSlots p q i t).2 ?_, hX⟩⟩,
    ⟨fun ⟨j, hj, hX⟩ => ?_, fun hX => ⟨_, (getElem?_doubleSlots p q _ t).2 ?_, hX⟩⟩⟩
  · obtain ⟨-, h⟩ := (getElem?_straightSlots p q j t).1 hj
    obtain rfl : j = i := by simp only [i]; split_ifs at h ⊢ <;> omega
    exact hX
  · simp only [i]; split_ifs <;> omega
  · obtain ⟨-, h⟩ := (getElem?_doubleSlots p q j t).1 hj
    obtain rfl : j = if i < p then i else i + 2 := by
      simp only [i]; split_ifs at h ⊢ <;> omega
    exact hX
  · simp only [i]; split_ifs <;> omega

/-- The two ends of the piece itself. -/
theorem exists_iff_double_piece {p q : ℕ} {B₁ B₃ : List ℕ} (hl : B₁.length = p) (L R X : ℕ) :
    (∃ j : ℕ, (List.range p ++ [p, p] ++ List.range' (p + 1) q)[j]? = some p ∧
      (B₁ ++ [L, R] ++ B₃)[j]? = some X) ↔ X = L ∨ X = R := by
  refine ⟨fun ⟨j, hj, hX⟩ => ?_, fun hX => ?_⟩
  · obtain ⟨-, h⟩ := (getElem?_doubleSlots p q j p).1 hj
    rw [getElem?_middle L R hl] at hX
    split_ifs at h <;> first | omega | skip
    rcases (show j = p ∨ j = p + 1 by omega) with rfl | rfl <;> simp at hX
    exacts [Or.inl hX.symm, Or.inr hX.symm]
  · rcases hX with rfl | rfl
    · exact ⟨p, (getElem?_doubleSlots p q p p).2 ⟨by omega, by simp⟩, by
        rw [getElem?_middle _ _ hl]; simp⟩
    · exact ⟨p + 1, (getElem?_doubleSlots p q (p + 1) p).2 ⟨by omega, by simp⟩, by
        rw [getElem?_middle _ _ hl]; simp⟩

/-- **A changed segment of a cup layer.** -/
theorem isChange_cupLayer (x : TangleStrand r)
    (hab : a ≤ b) (hb : μ s = b) (hs : s < pw.length + 1 + qw.length)
    (he : ∀ t < pw.length + 1 + qw.length, (e t).length = μ t)
    (he' : ∀ t < pw.length + 1 + qw.length, (e' t).length = Function.update μ s (b + 2) t) :
    let l : TangleLayer r := (pw, .inr (.inr (.inl x)), qw)
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) →
    IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C →
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A
      ((bottomSlots l).map (Function.update μ s (b + 2))) →
    IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) C →
    (∀ X, IsOuter l A C s X → X = b ∨ X = b + 2) →
    (∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y) →
    ∃ L R, IsOuter l A C s L ∧ IsOuter l A C s R ∧ (∀ X, IsOuter l A C s X → X = L ∨ X = R) ∧
      IsChange k A.sum b L R (blockWord a e l μ A C)
        (blockWord a e' l (Function.update μ s (b + 2)) A C) := by
  intro l hA hC hA' hC' hout hp
  set p := pw.length
  set q := qw.length
  set x' := TangleStrand.reverse x
  have hbot : bottomSlots l = List.range p ++ List.range' (p + 1) q := rfl
  have htop : topSlots l = List.range p ++ [p, p] ++ List.range' (p + 1) q := rfl
  have hdom : l.dom TangleStrand.reverse PEmpty.elim = pw ++ qw := by simp [l, Layer.dom, Piece.dom]
  have hcod : l.cod TangleStrand.reverse PEmpty.elim = pw ++ [x, x'] ++ qw := rfl
  rw [hdom, hbot] at hA hA'
  rw [hcod, htop] at hC hC'
  simp only [List.map_append, List.map_cons, List.map_nil] at hA hC
  obtain ⟨PC, C₂, QC, rfl, hPC, hC₂, hQC⟩ := hC.exists_split_above (by simp [p]) rfl
  obtain ⟨μp, μp', L₀, R₀, e₂, rfl, hL₀, hR₀⟩ := hC₂.pair
  cases e₂
  have hlP : PC.length = p := hPC.length_eq.2
  have hlQ : QC.length = q := hQC.length_eq.2
  have hlA : A.length = p + q := by have := hA.length_eq.1; simpa [p, q] using this
  set M := (List.range p).map μ ++ (List.range' (p + 1) q).map μ
  set C' := PC ++ QC
  have hMC : IsTurnRow a (pw ++ qw) M C' := hPC.append hQC
  have houter : ∀ t, t < p + 1 + q → t ≠ p → ∀ X, IsOuter l A (PC ++ [L₀, R₀] ++ QC) t X ↔
      (A[if t < p then t else t - 1]? = some X ∨ C'[if t < p then t else t - 1]? = some X) := by
    intro t ht hne X
    obtain ⟨h₁, h₂⟩ := exists_iff_straight_double hne A (PC ++ [L₀, R₀] ++ QC) X ht
    rw [IsOuter, hbot, htop, h₁, h₂, ← getElem?_outside L₀ R₀ hlP]
  have hpiece : ∀ X, IsOuter l A (PC ++ [L₀, R₀] ++ QC) p X ↔ X = L₀ ∨ X = R₀ := by
    intro X
    rw [IsOuter, hbot, htop, exists_iff_double_piece hlP]
    refine or_iff_right_of_imp fun ⟨j, hj, _⟩ => ?_
    have h := ((getElem?_straightSlots p q j p).1 hj).2
    split_ifs at h <;> omega
  have hM : ∀ i t : ℕ, (List.range p ++ List.range' (p + 1) q)[i]? = some t → M[i]? = some (μ t) :=
    fun i t h => by
      have h' := congrArg (Option.map μ) h
      rwa [← List.getElem?_map, List.map_append] at h'
  have hpk : HasNoPeak A M C' := hasNoPeak_of_getElem? fun i X m Z hX hm hZ => by
    have hi : i < p + q := hlA ▸ (List.getElem?_eq_some_iff.1 hX).1
    set t := if i < p then i else i + 1
    have ht : t < p + 1 + q := by simp only [t]; split_ifs <;> omega
    have hne : t ≠ p := by simp only [t]; split_ifs <;> omega
    have ei : (if t < p then t else t - 1) = i := by simp only [t]; split_ifs <;> omega
    obtain rfl : m = μ t := Option.some_injective _
      (hm.symm.trans (hM i t ((getElem?_straightSlots p q i t).2 ⟨hi, rfl⟩)))
    obtain ⟨Y, hY, hle⟩ := hp t X ((houter t ht hne X).2 (Or.inl (ei.symm ▸ hX)))
    rcases (houter t ht hne Y).1 hY with h | h
    · rw [ei] at h
      obtain rfl : X = Y := Option.some_injective _ (hX.symm.trans h)
      omega
    · rw [ei] at h
      obtain rfl : Z = Y := Option.some_injective _ (hZ.symm.trans h)
      omega
  have hblock : ∀ (ν : ℕ → ℕ) (f : ℕ → List (TangleStrand r)),
      (∀ t < p + 1 + q, (f t).length = ν t) →
      IsTurnRow a (pw ++ qw) A ((List.range p ++ List.range' (p + 1) q).map ν) →
      IsTurnRow a (pw ++ [x, x'] ++ qw) ((List.range p ++ [p, p] ++ List.range' (p + 1) q).map ν)
        (PC ++ [L₀, R₀] ++ QC) →
      WordMove A.sum (blockWord a f l ν A (PC ++ [L₀, R₀] ++ QC))
        (pairRow a (pw ++ qw) A ((bottomSlots l).map ν) C' ++
          (cupPiece a x x' (ν p) L₀ R₀).map (PlanarPiece.move PC.sum)) := by
    intro ν f hf hνA hνC
    simp only [List.map_append, List.map_cons, List.map_nil] at hνA hνC
    obtain ⟨P₁, P₂, P₃, eC, h₁, h₂, h₃⟩ := hνC.exists_split_above (by simp [p]) rfl
    obtain ⟨γ, δ, γ', δ', e₂, rfl, hγ, hδ⟩ := h₂.pair
    cases e₂
    obtain ⟨e₁, e₃⟩ := List.append_inj eC (by simp [hlP, h₁.length_eq.2, p])
    obtain ⟨rfl, e₄⟩ := List.append_inj e₁ (by simp [hlP, h₁.length_eq.2, p])
    cases e₄
    subst e₃
    have hwd : (cableLayer f l).map PlanarPiece.ofLayer =
        (nestedCups (ν p)).map (PlanarPiece.move ((List.range p).map ν).sum) := by
      rw [show l = (pw, .inr (.inr (.inl x)), qw) from rfl, map_ofLayer_cableLayer_cup,
        hf p (by omega)]
      congr 3
      unfold leftCount
      exact congrArg List.sum (List.map_congr_left fun t ht => hf t (by
        have := List.mem_range.1 ht; omega))
    rw [blockWord, hwd, hdom, hcod, hbot, htop]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact cup_block hνA h₁ h₃ hγ hδ
  have hμ := hblock μ e he (by simp only [List.map_append]; exact hA)
    (by simp only [List.map_append, List.map_cons, List.map_nil]; exact hC)
  have hμ' := hblock _ e' he' hA' hC'
  rw [show (bottomSlots l).map μ = M by simp [hbot, M]] at hμ
  obtain ⟨f, f'⟩ := fits_pairRow hA hMC
  by_cases hsp : s = p
  · subst s
    have hsame : (bottomSlots l).map (Function.update μ p (b + 2)) = M := by
      rw [map_update_of_notMem, hbot, List.map_append]
      rw [hbot]
      intro h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
      have h := ((getElem?_straightSlots p q i p).1 (by rw [List.getElem?_eq_getElem hi, he])).2
      split_ifs at h <;> omega
    rw [hsame, Function.update_self] at hμ'
    rw [hb] at hμ
    have hL := hout L₀ ((hpiece L₀).2 (Or.inl rfl))
    have hR := hout R₀ ((hpiece R₀).2 (Or.inr rfl))
    refine ⟨L₀, R₀, (hpiece L₀).2 (Or.inl rfl), (hpiece R₀).2 (Or.inr rfl),
      fun X hX => (hpiece X).1 hX, ?_⟩
    refine IsChange.of_move ?_ hμ hμ'
    exact isChange_cupPiece (q := QC.sum) (x := x) rfl hab hL hR (isCapsCups_pairRow hA hMC hpk) f
      (by rw [f', List.sum_append])
  · set i := if s < p then s else s - 1
    have hi : (List.range p ++ List.range' (p + 1) q)[i]? = some s :=
      (getElem?_straightSlots p q i s).2 (by simp only [i]; split_ifs <;> omega)
    have hset : (bottomSlots l).map (Function.update μ s (b + 2)) = M.set i (b + 2) := by
      rw [hbot, map_update_eq_set (nodup_straightSlots p q) hi, List.map_append]
    rw [hset, Function.update_of_ne (fun h => hsp h.symm)] at hμ'
    have hi' : i < p + q := ((getElem?_straightSlots p q i s).1 hi).1
    obtain ⟨L, hL⟩ : ∃ L, A[i]? = some L := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨R, hR⟩ : ∃ R, C'[i]? = some R := ⟨_, List.getElem?_eq_getElem (by simp [C']; omega)⟩
    have hoL := (houter s hs hsp L).2 (Or.inl hL)
    have hoR := (houter s hs hsp R).2 (Or.inr hR)
    refine ⟨L, R, hoL, hoR, fun X hX => ?_, ?_⟩
    · rcases (houter s hs hsp X).1 hX with h | h
      exacts [Or.inl (Option.some_injective _ (h.symm.trans hL)),
        Or.inr (Option.some_injective _ (h.symm.trans hR))]
    refine IsChange.of_move ?_ hμ hμ'
    refine isChange_pairRow_cups hab hA hMC hpk hL (hb ▸ hM i s hi) hR (hout L hoL) (hout R hoR) ?_
    obtain ⟨Y, hY, hle⟩ := hp p L₀ ((hpiece L₀).2 (Or.inl rfl))
    have h := (movesToCups_cupPiece (x := x) (x' := x') hL₀ hR₀
      (by rcases (hpiece Y).1 hY with rfl | rfl <;> omega)).move PC.sum QC.sum
    rwa [Nat.add_zero, ← List.sum_append] at h

/-- **A changed segment of a cap layer.** -/
theorem isChange_capLayer (x : TangleStrand r)
    (hab : a ≤ b) (hb : μ s = b) (hs : s < pw.length + 1 + qw.length)
    (he : ∀ t < pw.length + 1 + qw.length, (e t).length = μ t)
    (he' : ∀ t < pw.length + 1 + qw.length, (e' t).length = Function.update μ s (b + 2) t) :
    let l : TangleLayer r := (pw, .inr (.inl x), qw)
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ) →
    IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C →
    IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A
      ((bottomSlots l).map (Function.update μ s (b + 2))) →
    IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) C →
    (∀ X, IsOuter l A C s X → X = b ∨ X = b + 2) →
    (∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y) →
    ∃ L R, IsOuter l A C s L ∧ IsOuter l A C s R ∧ (∀ X, IsOuter l A C s X → X = L ∨ X = R) ∧
      IsChange k A.sum b L R (blockWord a e l μ A C)
        (blockWord a e' l (Function.update μ s (b + 2)) A C) := by
  intro l hA hC hA' hC' hout hp
  set p := pw.length
  set q := qw.length
  set x₁ := TangleStrand.reverse x
  have hx : x.2 = !x₁.2 := (Bool.not_not _).symm
  have htop : topSlots l = List.range p ++ List.range' (p + 1) q := rfl
  have hbot : bottomSlots l = List.range p ++ [p, p] ++ List.range' (p + 1) q := rfl
  have hcod : l.cod TangleStrand.reverse PEmpty.elim = pw ++ qw := by simp [l, Layer.cod, Piece.cod]
  have hdom : l.dom TangleStrand.reverse PEmpty.elim = pw ++ [x₁, x] ++ qw := rfl
  rw [hdom, hbot] at hA hA'
  rw [hcod, htop] at hC hC'
  simp only [List.map_append, List.map_cons, List.map_nil] at hA hC
  obtain ⟨PA, A₂, QA, rfl, hPA, hA₂, hQA⟩ := hA.exists_split (by simp [p]) rfl
  obtain ⟨L₀, R₀, μp, μp', rfl, e₂, hL₀, hR₀⟩ := hA₂.pair
  cases e₂
  have hlP : PA.length = p := hPA.length_eq.1
  have hlQ : QA.length = q := hQA.length_eq.1
  have hlC : C.length = p + q := by have := hC.length_eq.2; simpa [p, q] using this
  set M := (List.range p).map μ ++ (List.range' (p + 1) q).map μ
  set A' := PA ++ QA
  have hAM : IsTurnRow a (pw ++ qw) A' M := hPA.append hQA
  have houter : ∀ t, t < p + 1 + q → t ≠ p → ∀ X, IsOuter l (PA ++ [L₀, R₀] ++ QA) C t X ↔
      (A'[if t < p then t else t - 1]? = some X ∨ C[if t < p then t else t - 1]? = some X) := by
    intro t ht hne X
    obtain ⟨h₁, h₂⟩ := exists_iff_straight_double hne C (PA ++ [L₀, R₀] ++ QA) X ht
    rw [IsOuter, hbot, htop, h₁, h₂, ← getElem?_outside L₀ R₀ hlP]
  have hpiece : ∀ X, IsOuter l (PA ++ [L₀, R₀] ++ QA) C p X ↔ X = L₀ ∨ X = R₀ := by
    intro X
    rw [IsOuter, hbot, htop, exists_iff_double_piece hlP]
    refine or_iff_left_of_imp fun ⟨j, hj, _⟩ => ?_
    have h := ((getElem?_straightSlots p q j p).1 hj).2
    split_ifs at h <;> omega
  have hM : ∀ i t : ℕ, (List.range p ++ List.range' (p + 1) q)[i]? = some t → M[i]? = some (μ t) :=
    fun i t h => by
      have h' := congrArg (Option.map μ) h
      rwa [← List.getElem?_map, List.map_append] at h'
  have hpk : HasNoPeak A' M C := hasNoPeak_of_getElem? fun i X m Z hX hm hZ => by
    have hi : i < p + q := hlC ▸ (List.getElem?_eq_some_iff.1 hZ).1
    set t := if i < p then i else i + 1
    have ht : t < p + 1 + q := by simp only [t]; split_ifs <;> omega
    have hne : t ≠ p := by simp only [t]; split_ifs <;> omega
    have ei : (if t < p then t else t - 1) = i := by simp only [t]; split_ifs <;> omega
    obtain rfl : m = μ t := Option.some_injective _
      (hm.symm.trans (hM i t ((getElem?_straightSlots p q i t).2 ⟨hi, rfl⟩)))
    obtain ⟨Y, hY, hle⟩ := hp t X ((houter t ht hne X).2 (Or.inl (ei.symm ▸ hX)))
    rcases (houter t ht hne Y).1 hY with h | h
    · rw [ei] at h
      obtain rfl : X = Y := Option.some_injective _ (hX.symm.trans h)
      omega
    · rw [ei] at h
      obtain rfl : Z = Y := Option.some_injective _ (hZ.symm.trans h)
      omega
  have hblock : ∀ (ν : ℕ → ℕ) (f : ℕ → List (TangleStrand r)),
      (∀ t < p + 1 + q, (f t).length = ν t) →
      IsTurnRow a (pw ++ [x₁, x] ++ qw) (PA ++ [L₀, R₀] ++ QA)
        ((List.range p ++ [p, p] ++ List.range' (p + 1) q).map ν) →
      IsTurnRow a (pw ++ qw) ((List.range p ++ List.range' (p + 1) q).map ν) C →
      WordMove (PA ++ [L₀, R₀] ++ QA).sum (blockWord a f l ν (PA ++ [L₀, R₀] ++ QA) C)
        ((capPiece a x₁ x (ν p) L₀ R₀).map (PlanarPiece.move PA.sum) ++
          pairRow a (pw ++ qw) A' ((topSlots l).map ν) C) := by
    intro ν f hf hνA hνC
    simp only [List.map_append, List.map_cons, List.map_nil] at hνA hνC
    obtain ⟨P₁, P₂, P₃, eA, h₁, h₂, h₃⟩ := hνA.exists_split (by simp [p]) rfl
    obtain ⟨γ, δ, γ', δ', rfl, e₂, hγ, hδ⟩ := h₂.pair
    cases e₂
    obtain ⟨e₁, e₃⟩ := List.append_inj eA (by simp [hlP, h₁.length_eq.1, p])
    obtain ⟨rfl, e₄⟩ := List.append_inj e₁ (by simp [hlP, h₁.length_eq.1, p])
    cases e₄
    subst e₃
    have hwd : (cableLayer f l).map PlanarPiece.ofLayer =
        (nestedCaps (ν p)).map (PlanarPiece.move ((List.range p).map ν).sum) := by
      rw [show l = (pw, .inr (.inl x), qw) from rfl, map_ofLayer_cableLayer_cap, hf p (by omega)]
      congr 3
      unfold leftCount
      exact congrArg List.sum (List.map_congr_left fun t ht => hf t (by
        have := List.mem_range.1 ht; omega))
    rw [blockWord, hwd, hdom, hcod, hbot, htop]
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact cap_block hνC h₁ h₃ hγ hδ
  have hμ := hblock μ e he (by simp only [List.map_append, List.map_cons, List.map_nil]; exact hA)
    (by simp only [List.map_append]; exact hC)
  have hμ' := hblock _ e' he' hA' hC'
  rw [show (topSlots l).map μ = M by simp [htop, M]] at hμ
  obtain ⟨f, f'⟩ := fits_pairRow hAM hC
  have hsum : (PA ++ [L₀, R₀] ++ QA).sum = PA.sum + (L₀ + R₀) + QA.sum := by
    simp [Nat.add_assoc]
  by_cases hsp : s = p
  · subst s
    have hsame : (topSlots l).map (Function.update μ p (b + 2)) = M := by
      rw [map_update_of_notMem, htop, List.map_append]
      rw [htop]
      intro h
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 h
      have h := ((getElem?_straightSlots p q i p).1 (by rw [List.getElem?_eq_getElem hi, he])).2
      split_ifs at h <;> omega
    rw [hsame, Function.update_self] at hμ'
    rw [hb] at hμ
    have hL := hout L₀ ((hpiece L₀).2 (Or.inl rfl))
    have hR := hout R₀ ((hpiece R₀).2 (Or.inr rfl))
    refine ⟨L₀, R₀, (hpiece L₀).2 (Or.inl rfl), (hpiece R₀).2 (Or.inr rfl),
      fun X hX => (hpiece X).1 hX, ?_⟩
    refine IsChange.of_move ?_ hμ hμ'
    exact isChange_capPiece (q := QA.sum) (x := x₁) (x' := x) hx hab hL hR
      (by rw [← List.sum_append]; exact isCapsCups_pairRow hAM hC hpk) hsum
  · set i := if s < p then s else s - 1
    have hi : (List.range p ++ List.range' (p + 1) q)[i]? = some s :=
      (getElem?_straightSlots p q i s).2 (by simp only [i]; split_ifs <;> omega)
    have hset : (topSlots l).map (Function.update μ s (b + 2)) = M.set i (b + 2) := by
      rw [htop, map_update_eq_set (nodup_straightSlots p q) hi, List.map_append]
    rw [hset, Function.update_of_ne (fun h => hsp h.symm)] at hμ'
    have hi' : i < p + q := ((getElem?_straightSlots p q i s).1 hi).1
    obtain ⟨L, hL⟩ : ∃ L, A'[i]? = some L := ⟨_, List.getElem?_eq_getElem (by simp [A']; omega)⟩
    obtain ⟨R, hR⟩ : ∃ R, C[i]? = some R := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hoL := (houter s hs hsp L).2 (Or.inl hL)
    have hoR := (houter s hs hsp R).2 (Or.inr hR)
    refine ⟨L, R, hoL, hoR, fun X hX => ?_, ?_⟩
    · rcases (houter s hs hsp X).1 hX with h | h
      exacts [Or.inl (Option.some_injective _ (h.symm.trans hL)),
        Or.inr (Option.some_injective _ (h.symm.trans hR))]
    obtain ⟨Y, hY, hle⟩ := hp p L₀ ((hpiece L₀).2 (Or.inl rfl))
    obtain ⟨g, g'⟩ := fits_capPiece hL₀ hR₀ x₁ x
    have key := isChange_pairRow_crossings (k := k) (n := (PA ++ [L₀, R₀] ++ QA).sum) (v := [])
      (pre := (capPiece a x₁ x (μ p) L₀ R₀).map (PlanarPiece.move PA.sum))
      hab (hsum ▸ (movesToCaps_capPiece (x := x₁) (x' := x) hL₀ hR₀
        (by rcases (hpiece Y).1 hY with rfl | rfl <;> omega)).move PA.sum QA.sum)
      (by rw [hsum, (g.move _).wordAfter_pad, g.wordAfter_move, g', List.sum_append, Nat.add_zero])
      (hsum ▸ (g.move _).pad _) hAM hC hpk hL (hb ▸ hM i s hi) hR (hout L hoL) (hout R hoR)
      (fun _ h => by simp at h)
    simp only [List.append_nil] at key
    exact key.of_move hμ hμ'

end Kinds

/-- **A changed segment of a layer.**  The block gains a circle if all outer multiplicities of
the segment are `b`, passes a saddle if all are `b + 2`, and only moves if both occur. -/
theorem isStepWord_block (l : TangleLayer r) (hab : a ≤ b) (hb : μ s = b) {j : ℕ}
    (hs : s < (layerSegments l j).length)
    (he : ∀ t < (layerSegments l j).length, (e t).length = μ t)
    (he' : ∀ t < (layerSegments l j).length, (e' t).length = Function.update μ s (b + 2) t)
    (hA : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A ((bottomSlots l).map μ))
    (hC : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim) ((topSlots l).map μ) C)
    (hA' : IsTurnRow a (l.dom TangleStrand.reverse PEmpty.elim) A
      ((bottomSlots l).map (Function.update μ s (b + 2))))
    (hC' : IsTurnRow a (l.cod TangleStrand.reverse PEmpty.elim)
      ((topSlots l).map (Function.update μ s (b + 2))) C)
    (hout : ∀ X, IsOuter l A C s X → X = b ∨ X = b + 2)
    (hp : ∀ t X, IsOuter l A C t X → ∃ Y, IsOuter l A C t Y ∧ μ t ≤ Y) :
    let w := blockWord a e l μ A C
    let w' := blockWord a e' l (Function.update μ s (b + 2)) A C
    ((∀ X, IsOuter l A C s X → X = b) → IsStepWord k 1 A.sum w w') ∧
    ((∀ X, IsOuter l A C s X → X = b + 2) → IsStepWord k (-1) A.sum w w') ∧
    (IsOuter l A C s b → IsOuter l A C s (b + 2) →
      WordMove A.sum w w' ∧ IsStepWord k 0 A.sum w w') := by
  suffices ∃ L R, IsOuter l A C s L ∧ IsOuter l A C s R ∧
      (∀ X, IsOuter l A C s X → X = L ∨ X = R) ∧ IsChange k A.sum b L R (blockWord a e l μ A C)
        (blockWord a e' l (Function.update μ s (b + 2)) A C) by
    obtain ⟨L, R, hL, hR, hX, h⟩ := this
    exact h.of_outer hL hR hX
  obtain ⟨pw, piece, qw⟩ := l
  rcases piece with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  all_goals
    simp only [layerSegments, List.length_append, List.length_mapIdx, List.length_cons,
      List.length_nil] at hs he he'
  · exact isChange_capLayer x hab hb hs he he' hA hC hA' hC' hout hp
  · exact isChange_cupLayer x hab hb hs he he' hA hC hA' hC' hout hp
  · exact isChange_crossLayer x y o hab hb hs he he' hA hC hA' hC' hout hp

end FoamCat
