/-
The colourings of a closed ladder web are the colourings of a set of circles.
-/
import Canon.Lemmas.FoamCategories.Sl2.LadderMoveColouring

/-!
# The colourings of a closed web

Over an increasing sequence of zeros and twos the colourings of a closed ladder web are the
functions from a finite set of circles to the two pigments, and at every upright labelled `1` of
every region the pigment is that of one circle, up to exchanging the pigments.  Moves carry such
descriptions backwards.

## Main definitions

* `FoamCat.Sl2.IsCoord`, `FoamCat.Sl2.IsCube`: descriptions by circles.

## Main results

* `FoamCat.Sl2.IsCube.move`: descriptions along a move.
-/

open PresentedBicategory

namespace FoamCat.Sl2

variable {m : ℕ} {ι κ : Type*}

/-- A function on colourings is the colour of one of the circles, up to exchanging the colours. -/
def IsCoord {St : Type*} (φ : St ≃ (ι → Bool)) (f : St → Bool) : Prop :=
  ∃ i e, ∀ s, f s = xor e (φ s i)

variable {ℓ : Labels m} {u v mid mid' : List (Rung m)} {μ : Labels m} {c : Bool}

/-- The colourings of the closed web `w` over `ℓ`. -/
abbrev LadderColourings (ℓ : Labels m) (w : List (Rung m)) : Type :=
  ColouredPaths w (baseColouring ℓ) (baseColouring ℓ)

/-- The regions of a colouring, from the left. -/
def regionAt {w : List (Rung m)} (k : ℕ) (s : LadderColourings ℓ w) : Colouring m :=
  s.1.getD k (baseColouring ℓ)

/-- `φ` describes the colourings of `w` by circles: the pigment on every upright labelled `1` is
that of a circle up to exchanging the pigments. -/
def IsCube (ℓ : Labels m) (w : List (Rung m)) (φ : LadderColourings ℓ w ≃ (ι → Bool)) : Prop :=
  ∀ a q, w = a ++ q → ∀ ν, wordAct Rung.act q (some ℓ) = some ν → ∀ j, ν j = 1 →
    IsCoord φ fun s => regionAt a.length s true j

/-- The empty web has one colouring. -/
def nilCube (ℓ : Labels m) : LadderColourings ℓ [] ≃ (Fin 0 → Bool) where
  toFun _ := Fin.elim0
  invFun _ := Between.nilEquiv.symm ⟨rfl⟩
  left_inv _ := Between.nilEquiv.injective (Subsingleton.elim _ _)
  right_inv _ := Subsingleton.elim _ _

/-- The description of the empty web. -/
theorem isCube_nilCube (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2) : IsCube ℓ [] (nilCube ℓ) := by
  intro a q h ν hν j hj
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h.symm
  obtain rfl := Option.some.inj hν
  rcases h02 j with e | e <;> rw [e] at hj <;> simp at hj

/-- A path split at the ends of a middle piece. -/
theorem exists_split {w₁ w₂ w₃ : List (Fin (m - 1) × Bool × ℕ)} {L R : Colouring m}
    (s : Between Colouring.rungStep (w₁ ++ w₂ ++ w₃) L R) :
    ∃ (M N : Colouring m) (a : Between Colouring.rungStep w₁ L M)
      (b : Between Colouring.rungStep w₂ M N) (d : Between Colouring.rungStep w₃ N R),
      s = (a.append b).append d := by
  obtain ⟨⟨N, ab, d⟩, rfl⟩ := Between.append_surjective s
  obtain ⟨⟨M, a, b⟩, rfl⟩ := Between.append_surjective ab
  exact ⟨M, N, a, b, d, rfl⟩

/-- A colouring of a composite web, as a path of the composite of the coloured words. -/
def splitWords (u mid v : List (Rung m)) :
    LadderColourings ℓ (u ++ mid ++ v) ≃ Between Colouring.rungStep
      (u.map Rung.colour ++ mid.map Rung.colour ++ v.map Rung.colour)
      (baseColouring ℓ) (baseColouring ℓ) :=
  Equiv.subtypeEquivRight fun _ => by rw [List.map_append, List.map_append]

/-- The bijection of the colourings of two webs that differ by a move. -/
noncomputable def moveColourings (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) (e : MoveEquiv μ mid mid' c) :
    LadderColourings ℓ (u ++ mid ++ v) ≃
      (Fin (circleCount c) → Bool) × LadderColourings ℓ (u ++ mid' ++ v) :=
  (splitWords u mid v).trans <| (Between.replaceEquiv (u.map Rung.colour) (v.map Rung.colour)
    (fun L M h => e L M (by
      obtain ⟨d⟩ := h
      exact hasLabels_of_between d (hasLabels_baseColouring h02) hv)) (baseColouring ℓ)).trans
    (Equiv.prodCongr (Equiv.refl _) (splitWords u mid' v).symm)

/-- The circles of a web from those of the web after a move. -/
noncomputable def moveCube {n : ℕ} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) (e : MoveEquiv μ mid mid' c)
    (φ : LadderColourings ℓ (u ++ mid' ++ v) ≃ (Fin n → Bool)) :
    LadderColourings ℓ (u ++ mid ++ v) ≃ (Fin (circleCount c + n) → Bool) :=
  (moveColourings h02 hv e).trans
    ((Equiv.prodCongr (Equiv.refl _) φ).trans (Fin.appendEquiv (circleCount c) n))

/-- A coordinate of the web after a move is one of the web before it. -/
theorem IsCoord.of_move {n : ℕ} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) (e : MoveEquiv μ mid mid' c)
    {φ : LadderColourings ℓ (u ++ mid' ++ v) ≃ (Fin n → Bool)}
    {f : LadderColourings ℓ (u ++ mid' ++ v) → Bool} (hf : IsCoord φ f) (flip : Bool)
    {g : LadderColourings ℓ (u ++ mid ++ v) → Bool}
    (hg : ∀ s, g s = xor flip (f (moveColourings h02 hv e s).2)) :
    IsCoord (moveCube h02 hv e φ) g := by
  obtain ⟨i, d, hi⟩ := hf
  refine ⟨Fin.natAdd _ i, xor flip d, fun s => ?_⟩
  rw [hg, hi, Bool.xor_assoc]
  simp [moveCube, Fin.appendEquiv, Fin.append_right]

/-- The choice of a removed circle is a coordinate. -/
theorem isCoord_circle {n : ℕ} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) (e : MoveEquiv μ mid mid' c)
    (φ : LadderColourings ℓ (u ++ mid' ++ v) ≃ (Fin n → Bool)) (t : Fin (circleCount c))
    (flip : Bool) {g : LadderColourings ℓ (u ++ mid ++ v) → Bool}
    (hg : ∀ s, g s = xor flip ((moveColourings h02 hv e s).1 t)) :
    IsCoord (moveCube h02 hv e φ) g := by
  refine ⟨Fin.castAdd _ t, flip, fun s => ?_⟩
  rw [hg]
  simp [moveCube, Fin.appendEquiv, Fin.append_left]

/-- A colouring before a move, split, and the same colouring after it. -/
theorem exists_split_moveColourings (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) (e : MoveEquiv μ mid mid' c)
    (s : LadderColourings ℓ (u ++ mid ++ v)) :
    ∃ (M N : Colouring m) (hN : HasLabels N μ) (a : ColouredPaths u (baseColouring ℓ) M)
      (b : ColouredPaths mid M N) (d : ColouredPaths v N (baseColouring ℓ)),
      splitWords u mid v s = (a.append b).append d ∧
      (moveColourings h02 hv e s).1 = (e M N hN b).1 ∧
      splitWords u mid' v (moveColourings h02 hv e s).2 =
        (a.append (e M N hN b).2).append d := by
  obtain ⟨M, N, a, b, d, hs⟩ := exists_split (splitWords u mid v s)
  refine ⟨M, N, hasLabels_of_between d (hasLabels_baseColouring h02) hv, a, b, d, hs, ?_, ?_⟩ <;>
    simp only [moveColourings, Equiv.trans_apply, hs, Between.replaceEquiv_append,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Equiv.apply_symm_apply]

/-- The regions of a split colouring, in its left part. -/
theorem regionAt_left {s : LadderColourings ℓ (u ++ mid ++ v)} {M N : Colouring m}
    {a : ColouredPaths u (baseColouring ℓ) M} {b : ColouredPaths mid M N}
    {d : ColouredPaths v N (baseColouring ℓ)} (hs : splitWords u mid v s = (a.append b).append d)
    {k : ℕ} (hk : k ≤ u.length) : regionAt k s = a.1.getD k (baseColouring ℓ) := by
  have h : s.1 = ((a.append b).append d).1 := congrArg Subtype.val hs
  rw [regionAt, h, Between.getD_append_left _ _ (by simp; omega),
    Between.getD_append_left _ _ (by simpa using hk)]

/-- The regions of a split colouring, in its middle part. -/
theorem regionAt_middle {s : LadderColourings ℓ (u ++ mid ++ v)} {M N : Colouring m}
    {a : ColouredPaths u (baseColouring ℓ) M} {b : ColouredPaths mid M N}
    {d : ColouredPaths v N (baseColouring ℓ)} (hs : splitWords u mid v s = (a.append b).append d)
    {k : ℕ} (hk : k ≤ mid.length) (d₀ : Colouring m) :
    regionAt (u.length + k) s = b.1.getD k d₀ := by
  have h : s.1 = ((a.append b).append d).1 := congrArg Subtype.val hs
  have hu : u.length = (u.map Rung.colour).length := by simp
  rw [regionAt, h, Between.getD_append_left _ _ (by simp; omega), hu, Between.getD_append_right]
  have hb := b.2.1.length_eq
  simp only [List.length_map] at hb
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The regions of a split colouring, in its right part. -/
theorem regionAt_right {s : LadderColourings ℓ (u ++ mid ++ v)} {M N : Colouring m}
    {a : ColouredPaths u (baseColouring ℓ) M} {b : ColouredPaths mid M N}
    {d : ColouredPaths v N (baseColouring ℓ)} (hs : splitWords u mid v s = (a.append b).append d)
    (k : ℕ) :
    regionAt (u.length + mid.length + k) s = d.1.getD k (baseColouring ℓ) := by
  have h : s.1 = ((a.append b).append d).1 := congrArg Subtype.val hs
  have hu : u.length + mid.length = (u.map Rung.colour ++ mid.map Rung.colour).length := by simp
  rw [regionAt, h, hu, Between.getD_append_right]

/-- A position in a composite web is in its left part, inside its middle one, or in its right
part. -/
theorem position_cases {α : Type*} {u mid v a q : List α} (h : u ++ mid ++ v = a ++ q) :
    (∃ r, u = a ++ r ∧ q = r ++ mid ++ v) ∨
    (∃ r r', mid = r ++ r' ∧ r ≠ [] ∧ r' ≠ [] ∧ a = u ++ r ∧ q = r' ++ v) ∨
    ∃ r, a = u ++ mid ++ r ∧ v = r ++ q := by
  rcases List.append_eq_append_iff.1 h with ⟨r, rfl, rfl⟩ | ⟨r, hum, rfl⟩
  · exact Or.inr (Or.inr ⟨r, rfl, rfl⟩)
  · rcases List.append_eq_append_iff.1 hum with ⟨r', rfl, hmid⟩ | ⟨r', rfl, rfl⟩
    · by_cases hr : r = []
      · subst hr
        exact Or.inr (Or.inr ⟨[], by simp [hmid], by simp⟩)
      · by_cases hr' : r' = []
        · subst hr'
          exact Or.inl ⟨[], by simp, by simp [hmid]⟩
        · exact Or.inr (Or.inl ⟨r', r, hmid, hr', hr, rfl, rfl⟩)
    · exact Or.inl ⟨r', rfl, by simp⟩

/-- **Circles along a move.** -/
theorem IsCube.move {n : ℕ} (h02 : ∀ j, ℓ j = 0 ∨ ℓ j = 2)
    (hv : wordAct Rung.act v (some ℓ) = some μ) (hm : LadderMove μ mid mid' c)
    {e : MoveEquiv μ mid mid' c} (he : IsMiddleRead e)
    (hclosed : wordAct Rung.act (u ++ mid ++ v) (some ℓ) = some ℓ)
    (hclosed' : wordAct Rung.act (u ++ mid' ++ v) (some ℓ) = some ℓ)
    {φ : LadderColourings ℓ (u ++ mid' ++ v) ≃ (Fin n → Bool)}
    (hφ : IsCube ℓ (u ++ mid' ++ v) φ) :
    IsCube ℓ (u ++ mid ++ v) (moveCube h02 hv e φ) := by
  have hends : wordAct Rung.act mid' (some μ) = wordAct Rung.act mid (some μ) :=
    ends_eq hm hv hclosed hclosed'
  intro a q h ν hν j hj
  rcases position_cases h with ⟨r, rfl, rfl⟩ | ⟨r, r', rfl, hr, hr', rfl, rfl⟩ | ⟨r, rfl, rfl⟩
  · -- the left part
    have hν' : wordAct Rung.act (r ++ mid' ++ v) (some ℓ) = some ν := by
      rwa [wordAct_append, wordAct_append, hv, hends, ← hv, ← wordAct_append, ← wordAct_append]
    refine (hφ a (r ++ mid' ++ v) (by simp) ν hν' j hj).of_move h02 hv e false fun s => ?_
    obtain ⟨M, N, hN, a', b', d', hs, -, hs'⟩ := exists_split_moveColourings h02 hv e s
    rw [Bool.false_xor, regionAt_left hs (by simp), regionAt_left hs' (by simp)]
  · -- between the two rungs
    obtain ⟨k, l, hkl, rfl, rfl⟩ : ∃ k l, r ++ r' = [k, l] ∧ r = [k] ∧ r' = [l] :=
      two_parts hm hr hr'
    have hν' : wordAct Rung.act [l] (some μ) = some ν := by rwa [← hv, ← wordAct_append]
    obtain ⟨μ', hμ'⟩ : ∃ μ', wordAct Rung.act [k, l] (some μ) = some μ' := by
      rcases hh : wordAct Rung.act [k, l] (some μ) with _ | μ'
      · rw [wordAct_append, wordAct_append, hv, show ([k] ++ [l] : List (Rung m)) = [k, l] from rfl,
          hh, wordAct_none' u] at hclosed
        simp at hclosed
      · exact ⟨μ', rfl⟩
    obtain ⟨flip, ⟨j', hj', hread⟩ | ⟨j', hj', hread⟩ | ⟨t, hread⟩⟩ :=
      he k l μ' ν rfl hν' hμ' j hj
    · refine (hφ (u ++ mid') v (by simp) μ hv j' hj').of_move h02 hv e flip fun s => ?_
      obtain ⟨M, N, hN, a', b', d', hs, -, hs'⟩ := exists_split_moveColourings h02 hv e s
      rw [List.length_append, List.length_singleton, regionAt_middle hs (by simp) N,
        List.length_append]
      have h0 := regionAt_right hs' 0
      rw [Nat.add_zero, Between.getD_zero] at h0
      rw [h0, hread M N hN b']
    · have hμ'' : wordAct Rung.act (mid' ++ v) (some ℓ) = some μ' := by
        rwa [wordAct_append, hv, hends]
      refine (hφ u (mid' ++ v) (by simp) μ' hμ'' j' hj').of_move h02 hv e flip fun s => ?_
      obtain ⟨M, N, hN, a', b', d', hs, -, hs'⟩ := exists_split_moveColourings h02 hv e s
      rw [List.length_append, List.length_singleton, regionAt_middle hs (by simp) N,
        regionAt_left hs' le_rfl, hread M N hN b']
      congr 1
      have h0 := a'.getD_length (baseColouring ℓ)
      rw [List.length_map] at h0
      rw [h0]
    · refine isCoord_circle h02 hv e φ t flip fun s => ?_
      obtain ⟨M, N, hN, a', b', d', hs, hT, -⟩ := exists_split_moveColourings h02 hv e s
      rw [List.length_append, List.length_singleton, regionAt_middle hs (by simp) N, hT,
        hread M N hN b']
  · -- the right part
    refine (hφ (u ++ mid' ++ r) q (by simp) ν hν j hj).of_move h02 hv e false fun s => ?_
    obtain ⟨M, N, hN, a', b', d', hs, -, hs'⟩ := exists_split_moveColourings h02 hv e s
    rw [Bool.false_xor, List.length_append, List.length_append, regionAt_right hs,
      List.length_append, List.length_append, regionAt_right hs']
where
  /-- The zero object absorbs every word. -/
  wordAct_none' : ∀ w : List (Rung m), wordAct Rung.act w none = none
    | [] => rfl
    | l :: w => by rw [wordAct_cons, wordAct_none' w]; rfl
  /-- A move keeps the labels above it. -/
  ends_eq {μ : Labels m} {u v mid mid' : List (Rung m)} {c : Bool}
      (hm : LadderMove μ mid mid' c) (hv : wordAct Rung.act v (some ℓ) = some μ)
      (hclosed : wordAct Rung.act (u ++ mid ++ v) (some ℓ) = some ℓ)
      (hclosed' : wordAct Rung.act (u ++ mid' ++ v) (some ℓ) = some ℓ) :
      wordAct Rung.act mid' (some μ) = wordAct Rung.act mid (some μ) := by
    rcases h1 : wordAct Rung.act mid (some μ) with _ | μ₁
    · rw [wordAct_append, wordAct_append, hv, h1, wordAct_none' u] at hclosed
      simp at hclosed
    rcases h2 : wordAct Rung.act mid' (some μ) with _ | μ₂
    · rw [wordAct_append, wordAct_append, hv, h2, wordAct_none' u] at hclosed'
      simp at hclosed'
    exact congrArg some (move_ends hm h1 h2)
  /-- The middle of a move has two rungs. -/
  two_parts {μ : Labels m} {mid' r r' : List (Rung m)} {c : Bool}
      (hm : LadderMove μ (r ++ r') mid' c) (hr : r ≠ []) (hr' : r' ≠ []) :
      ∃ k l, r ++ r' = [k, l] ∧ r = [k] ∧ r' = [l] := by
    have hlen : (r ++ r').length = 2 := by
      generalize r ++ r' = w at hm
      cases hm <;> rfl
    rcases r with _ | ⟨k, _ | ⟨k', r⟩⟩
    · exact absurd rfl hr
    · rcases r' with _ | ⟨l, _ | ⟨l', r'⟩⟩
      · exact absurd rfl hr'
      · exact ⟨k, l, rfl, rfl, rfl⟩
      · simp at hlen
    · rcases r' with _ | ⟨l, r'⟩
      · exact absurd rfl hr'
      · simp at hlen
  /-- The two words of a move lead to the same labels. -/
  move_ends {μ μ₁ μ₂ : Labels m} {mid mid' : List (Rung m)} {c : Bool}
      (hm : LadderMove μ mid mid' c) (h1 : wordAct Rung.act mid (some μ) = some μ₁)
      (h2 : wordAct Rung.act mid' (some μ) = some μ₂) : μ₂ = μ₁ := by
    obtain ⟨-, e1⟩ := valid_toPlain h1
    obtain ⟨-, e2⟩ := valid_toPlain h2
    refine labelsRev_injective (e2.symm.trans (Eq.trans ?_ e1))
    funext k
    cases hm with
    | exchange k' l' => simp [PlainRung.labelsAfter]; ring
    | _ a =>
      all_goals
        rcases Int.units_eq_one_or a.1 with e | e <;>
          simp [PlainRung.labelsAfter, PlainRung.delta, Rung.toPlain, Rung.step, Rung.label,
            Step.reverse, e, show (1 : ℤˣ) ≠ -1 by decide] <;>
          ring

end FoamCat.Sl2
