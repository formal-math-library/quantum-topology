/-
Framings of the components of framed band sums.
-/
import Canon.FoamCategories.Kirby.BandSum
import Canon.Lemmas.FoamCategories.Kirby.CableTyping
import Canon.Lemmas.FoamCategories.Kirby.CrossingParity
import Mathlib.Tactic.Ring

/-!
# Framings of framed band sums

Signed numbers of crossings between components do not change under framed isotopy.  Doubling a
component `i` by a push-off named `c` adds to the signed self-crossings of `c` those of `i` and,
with the sign of the push-off, those between `c` and `i`.  The latter are even in number, so a
slid component gains the framing of `i` and twice the linking number.

## Main results

* `FoamCat.IsFramedBandSum.framing_eq`: the framings of a framed band sum.
-/

open Diagram.Layered

namespace FoamCat

variable {r : ℕ} {u v : List Bool} (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P]

/-- Signed numbers of crossings add up. -/
theorem crossingSum_append (A B : List (TangleLayer r)) :
    crossingSum P (A ++ B) = crossingSum P A + crossingSum P B := by
  simp [crossingSum]

/-- Straight strands on the sides carry no crossing. -/
theorem crossingSum_map_whisker (p q : List (TangleStrand r)) (ls : List (TangleLayer r)) :
    crossingSum P (ls.map (Layer.whisker p q)) = crossingSum P ls := by
  simp [crossingSum, Layer.whisker, Function.comp_def]

/-- **A move of framed isotopy keeps a signed number of crossings** over symmetric pairs. -/
theorem crossingSum_eq_of_tangleStep (hP : ∀ a b, P a b ↔ P b a)
    {ls ls' : List (TangleLayer r)} (h : TangleStep ls ls') :
    crossingSum P ls = crossingSum P ls' := by
  rcases h with ⟨B, C, M, M', p, q, hm, rfl, rfl⟩ |
    ⟨B, C, M, M', p, q, ⟨x, o, rfl, rfl⟩, rfl, rfl⟩
  all_goals simp only [crossingSum_append, crossingSum_map_whisker]
  · suffices key : crossingSum P M = crossingSum P M' by rw [key]
    rcases hm with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, f, o, rfl, rfl⟩
    case inr.inr.inr.inr.inr.inr.inr => exact f.elim
    · simp [crossingSum, add_comm]
    · simp [crossingSum, Piece.cup, Piece.cap]
    · simp [crossingSum, Piece.cup, Piece.cap]
    · obtain ⟨a, da⟩ := z; obtain ⟨b, db⟩ := x
      by_cases hab : P a b <;> cases o <;> cases da <;> cases db <;>
        simp [crossingSum, Piece.cross, Piece.cap, crossingSign, TangleStrand.reverse, hab,
          (hP a b).symm]
    · obtain ⟨a, da⟩ := z; obtain ⟨b, db⟩ := x
      by_cases hab : P a b <;> cases o <;> cases da <;> cases db <;>
        simp [crossingSum, Piece.cross, Piece.cup, crossingSign, TangleStrand.reverse, hab,
          (hP a b).symm]
    · obtain ⟨a, da⟩ := x; obtain ⟨b, db⟩ := y
      by_cases hab : P a b <;> cases o <;> cases da <;> cases db <;>
        simp [crossingSum, Piece.cross, crossingSign, hab, (hP a b).symm]
    · simp only [crossingSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        Piece.cross]
      abel
  · simp [crossingSum, Piece.cross, Piece.cup, Piece.cap]

/-- **Framed isotopy keeps a signed number of crossings** over symmetric pairs. -/
theorem FramedTangle.IsFramedIsotopic.crossingSum_eq (hP : ∀ a b, P a b ↔ P b a)
    {T T' : FramedTangle r u v} (h : T.IsFramedIsotopic T') :
    crossingSum P T.layers = crossingSum P T'.layers :=
  congrArg (Quot.lift (fun T : FramedTangle r u v => crossingSum P T.layers)
    fun _ _ h => crossingSum_eq_of_tangleStep P hP h) (Quot.eqvGen_sound h)

/-- A strand that passes others crosses each of them once. -/
theorem crossingSum_pass (z : TangleStrand r) (o : Bool) : ∀ p ws : List (TangleStrand r),
    crossingSum P (Layer.pass z o p ws) =
      (ws.map fun x => if P z.1 x.1 then crossingSign z x o else 0).sum
  | _, [] => rfl
  | p, x :: ws => by
    have h := crossingSum_pass z o (p ++ [x]) ws
    simp only [crossingSum] at h ⊢
    simp [Layer.pass, h, Piece.cross]

/-- A cabled crossing has the signed crossings of its grid, a cabled cup or cap none. -/
theorem crossingSum_cableLayer (e : ℕ → List (TangleStrand r)) (l : TangleLayer r) :
    crossingSum P (cableLayer e l) = match l.2.1 with
      | .inr (.inr (.inr (_, _, o))) => ((e l.1.length).map fun x =>
          ((e (l.1.length + 1)).map fun y => if P x.1 y.1 then crossingSign x y o else 0).sum).sum
      | _ => 0 := by
  obtain ⟨p, g, q⟩ := l
  rcases g with f | x | x | ⟨x, y, o⟩
  · exact f.elim
  · refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hl
    rfl
  · refine List.sum_eq_zero fun n hn => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hn
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hl
    rfl
  · simp only [cableLayer]
    generalize e (p.length + 1) = B
    suffices key : ∀ (A : List (TangleStrand r))
        (g : ℕ → List (TangleStrand r) × List (TangleStrand r)),
        crossingSum P (A.mapIdx fun j z =>
          (Layer.pass z o [] B).map (Layer.whisker (g j).1 (g j).2)).reverse.flatten =
            (A.map fun x => (B.map fun y => if P x.1 y.1 then crossingSign x y o else 0).sum).sum
      from key _ fun j => (_, _)
    intro A
    induction A with
    | nil => intro g; rfl
    | cons z A ih =>
      intro g
      rw [List.mapIdx_cons, List.reverse_cons, List.flatten_append, crossingSum_append,
        ih fun j => g (j + 1)]
      simp [crossingSum_map_whisker, crossingSum_pass, add_comm]

/-- **The self-crossings of a doubled diagram.** -/
theorem crossingSum_pushOffLayers (i : Fin r) (c : Option (Fin r)) (hc : c ≠ some i)
    (side flip : Bool) (k : Fin r) (ls : List (TangleLayer r)) :
    crossingSum (fun a b => a = some k ∧ b = some k) (pushOffLayers i c side flip ls) =
      crossingSum (fun a b => a = some k ∧ b = some k) ls +
        if some k = c then
          crossingSum (fun a b => a = some i ∧ b = some i) ls +
            (if flip then -1 else 1) *
              crossingSum (fun a b => a = some i ∧ b = some k ∨ a = some k ∧ b = some i) ls
        else 0 := by
  induction ls with
  | nil => simp [pushOffLayers, crossingSum]
  | cons l ls ih =>
    simp only [pushOffLayers, List.flatMap_cons] at ih ⊢
    rw [crossingSum_append, ih, crossingSum_cableLayer]
    have hl : ∀ (P : Option (Fin r) → Option (Fin r) → Prop) [DecidableRel P],
        crossingSum P (l :: ls) = crossingSum P [l] + crossingSum P ls := fun P _ => by
      simp [crossingSum]
    simp only [hl]
    obtain ⟨p, g, q⟩ := l
    rcases g with f | x | x | ⟨⟨a, da⟩, ⟨b, db⟩, o⟩
    · exact f.elim
    · simp [crossingSum]
    · simp [crossingSum]
    · have two : ∀ (n : ℕ) (z : TangleStrand r),
          (p ++ [(a, da), (b, db)] ++ q)[n]? = some z →
          (((layerSegments (p, Piece.cross (a, da) (b, db) o, q) 0)[n]?).elim []
            fun σ : Segment r => pushOffStrands i c side flip σ.strand) =
          pushOffStrands i c side flip z := fun n z hz => by
        have h := map_strand_layerSegments ((p, Piece.cross (a, da) (b, db) o, q) : TangleLayer r) 0
        simp only [Piece.cross] at h
        rw [← h, List.getElem?_map] at hz
        obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 hz
        simp [Piece.cross, hσ]
      have split : ∀ (f : TangleStrand r → ℤ) (x : TangleStrand r),
          ((pushOffStrands i c side flip x).map f).sum =
            f x + if x.1 = some i then f (c, x.2 != flip) else 0 := fun f x => by
        unfold pushOffStrands
        split_ifs <;> simp [add_comm]
      simp only [Piece.cross] at two
      simp only [two p.length (a, da) (by simp), two (p.length + 1) (b, db) (by simp), split]
      have e₁ : crossingSign (c, da != flip) (b, db) o =
          (if flip then -1 else 1) * crossingSign (a, da) (b, db) o := by
        cases da <;> cases db <;> cases flip <;> cases o <;> simp [crossingSign]
      have e₂ : crossingSign (a, da) (c, db != flip) o =
          (if flip then -1 else 1) * crossingSign (a, da) (b, db) o := by
        cases da <;> cases db <;> cases flip <;> cases o <;> simp [crossingSign]
      have e₃ : crossingSign (c, da != flip) (c, db != flip) o = crossingSign (a, da) (b, db) o := by
        cases da <;> cases db <;> cases flip <;> cases o <;> simp [crossingSign]
      simp only [crossingSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e₁, e₂, e₃]
      generalize crossingSign (a, da) (b, db) o = n
      clear two split hl ih e₁ e₂ e₃
      by_cases hk : some k = c
      · subst hk
        have hki : ¬ k = i := fun h => hc (congrArg some h)
        by_cases ha : a = some i <;> by_cases hb : b = some i <;>
          by_cases ha' : a = some k <;> by_cases hb' : b = some k <;>
          cases flip <;> simp_all [Ne.symm hki] <;> ring
      · have hk' : ¬ c = some k := fun h => hk h.symm
        simp [hk, hk']

/-- **Twice the linking number is the signed number of crossings between the components.** -/
theorem FramedTangle.two_mul_linkingNumber (T : FramedTangle r u v) {i j : Fin r} (h : i ≠ j) :
    2 * T.linkingNumber i j =
      crossingSum (fun a b => a = some i ∧ b = some j ∨ a = some j ∧ b = some i) T.layers := by
  rw [FramedTangle.linkingNumber, if_neg h]
  refine Int.mul_ediv_cancel' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_)
  have e := even_sum_layerWeight T i fun c => if c = some j then 1 else 0
  rw [even_iff_two_dvd, ← ZMod.natCast_eq_zero_iff, Nat.cast_list_sum, List.map_map] at e
  rw [← e, crossingSum, Int.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  obtain ⟨p, g, q⟩ := l
  rcases g with f | x | x | ⟨⟨a, da⟩, ⟨b, db⟩, o⟩
  · exact f.elim
  · simp [layerWeight]
  · simp [layerWeight]
  · have hji : ¬ j = i := fun e => h e.symm
    have hsgn : ((crossingSign (a, da) (b, db) o : ℤ) : ZMod 2) = 1 := by
      cases o <;> cases da <;> cases db <;> simp [crossingSign]
    simp only [Function.comp_apply, layerWeight]
    split_ifs <;> simp_all

/-- **The framings of a framed band sum**: the slid component gains the framing of `i` and, with
the sign of the band, twice their linking number; the other framings do not change. -/
theorem IsFramedBandSum.framing_eq {T T' : FramedTangle r u v} {i : Fin r}
    {J : Option (Fin r)} (h : IsFramedBandSum T T' i J) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ c : Fin r, T'.framing c =
      if some c = J then T.framing c + T.framing i + 2 * e * T.linkingNumber c i
      else T.framing c := by
  obtain ⟨-, T₀, T₁, h₀, ⟨j, p, q, z, w, -, hz, rfl, hlayers⟩, h₁⟩ := h
  obtain ⟨side, flip, l₁, l₂, e', hl⟩ : ∃ (side flip : Bool) (l₁ l₂ : TangleLayer r),
      T₁.layers = pushOffLayers i z.1 side flip (T₀.layers.take j) ++ [l₁, l₂] ++
        pushOffLayers i z.1 side flip (T₀.layers.drop j) ∧
      ∀ P : Option (Fin r) → Option (Fin r) → Prop, ∀ [DecidableRel P],
        crossingSum P [l₁, l₂] = 0 := by
    rcases hlayers with ⟨-, e⟩ | ⟨-, e⟩ <;>
      exact ⟨_, _, _, _, e, fun P _ => by simp [crossingSum, Piece.cap, Piece.cup]⟩
  refine ⟨if flip then -1 else 1, by cases flip <;> simp, fun k => ?_⟩
  have hP : ∀ (c d : Fin r) (a b : Option (Fin r)),
      (a = some c ∧ b = some d ∨ a = some d ∧ b = some c) ↔
        (b = some c ∧ a = some d ∨ b = some d ∧ a = some c) := fun _ _ _ _ => by tauto
  have hfr : ∀ (c : Fin r) (a b : Option (Fin r)),
      (a = some c ∧ b = some c) ↔ (b = some c ∧ a = some c) := fun _ _ _ => and_comm
  simp only [FramedTangle.framing, ← h₁.crossingSum_eq _ (hfr k), h₀.crossingSum_eq _ (hfr k),
    h₀.crossingSum_eq _ (hfr i)]
  obtain ⟨A, B, hAB, e'⟩ : ∃ A B, T₀.layers = A ++ B ∧
      T₁.layers = pushOffLayers i z.1 side flip A ++ [l₁, l₂] ++ pushOffLayers i z.1 side flip B :=
    ⟨_, _, (List.take_append_drop j _).symm, e'⟩
  by_cases hk : some k = z.1
  · have hki : k ≠ i := fun h => hz (by rw [← hk, h])
    rw [if_pos hk, mul_comm (2 : ℤ), mul_assoc,
      T.two_mul_linkingNumber hki, h₀.crossingSum_eq _ (hP k i)]
    simp only [hAB, e', crossingSum_append, hl, crossingSum_pushOffLayers i _ hz, if_pos hk,
      or_comm]
    ring
  · simp only [hAB, e', crossingSum_append, hl, crossingSum_pushOffLayers i _ hz, if_neg hk]
    ring

end FoamCat
