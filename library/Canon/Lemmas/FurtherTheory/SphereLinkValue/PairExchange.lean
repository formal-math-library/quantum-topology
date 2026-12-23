import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedPairs

/-!
# Exchanging neighbouring pairs of ends

Two neighbouring pairs of lower ends of a tangle are exchanged by crossings in which the first pair
passes in front of the second.

## Main definitions and results

* `FurtherTheory.swapAt`: the crossings.
* `FurtherTheory.eq_of_isCut_closeAt`: a function of the tangles whose strings join the two ends of
  each pair that does not see the order of the pairs takes the same value whichever of two pairs of
  one component is closed, when it does so for the first two pairs.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB

namespace FurtherTheory

/-- A pair of strands `↑↓` passes in front of a strand, from its left to its right. -/
noncomputable def pairPass (s : Bool) : FramedHom [false, true, s] [s, false, true] :=
  FramedHom.stacking.comp (v := [false, s, true])
    (FramedHom.stacking.tensor (FramedHom.strands [false]) (FramedHom.crossing true true s))
    (FramedHom.stacking.tensor (FramedHom.crossing true false s) (FramedHom.strands [true]))

/-- A pair of strands `↑↓` passes in front of another pair, from its left to its right. -/
noncomputable def pairCross : FramedHom [false, true, false, true] [false, true, false, true] :=
  FramedHom.stacking.comp (v := [false, false, true, true])
    (FramedHom.stacking.tensor (pairPass false) (FramedHom.strands [true]))
    (FramedHom.stacking.tensor (FramedHom.strands [false]) (pairPass true))

/-- The neighbouring pairs `i` and `i + 1` are exchanged. -/
noncomputable def swapAt : (i m : ℕ) → FramedHom (cutWord m) (cutWord m)
  | 0, m + 2 => FramedHom.stacking.tensor pairCross (FramedHom.strands (cutWord m))
  | i + 1, m + 1 => FramedHom.stacking.tensor (FramedHom.strands [false, true]) (swapAt i m)
  | _, m => FramedHom.strands (cutWord m)

/-- A cup passes a strand. -/
theorem cup_comp_pairPass (s : Bool) :
    FramedHom.stacking.comp (u := [s]) (v := [false, true, s])
      (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [s]))
      (pairPass s) =
    FramedHom.stacking.tensor (w := []) (FramedHom.strands [s]) (FramedHom.cup false) :=
  FramedHom.stacking.cupLeft false s

/-- A cup passes a pair of strands. -/
theorem cup_comp_pairCross :
    FramedHom.stacking.comp (u := [false, true]) (v := [false, true, false, true])
      (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [false, true]))
      pairCross =
    FramedHom.stacking.tensor (w := []) (FramedHom.strands [false, true])
      (FramedHom.cup false) := by
  have h₁ : FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
      (FramedHom.strands [false, true]) = FramedHom.stacking.tensor (u := [false])
        (v := [false, true, false]) (FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
          (FramedHom.strands [false])) (FramedHom.strands [true]) :=
    ((eq_of_heq (FramedHom.stacking.tensor_assoc (u := []) (FramedHom.cup false)
      (FramedHom.strands [false]) (FramedHom.strands [true]))).trans
        (congrArg (FramedHom.stacking.tensor (u := []) (FramedHom.cup false))
          (FramedHom.stacking.tensor_strands [false] [true]))).symm
  have h₂ : FramedHom.stacking.tensor (u := [false]) (v := [false, false, true])
      (FramedHom.stacking.tensor (w := []) (FramedHom.strands [false]) (FramedHom.cup false))
        (FramedHom.strands [true]) = FramedHom.stacking.tensor (FramedHom.strands [false])
          (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [true])) :=
    eq_of_heq (FramedHom.stacking.tensor_assoc (w := []) (FramedHom.strands [false])
      (FramedHom.cup false) (FramedHom.strands [true]))
  have h₃ : FramedHom.stacking.tensor (FramedHom.strands [false])
      (FramedHom.stacking.tensor (w := []) (FramedHom.strands [true]) (FramedHom.cup false)) =
        FramedHom.stacking.tensor (w := []) (FramedHom.strands [false, true])
          (FramedHom.cup false) :=
    (eq_of_heq (FramedHom.stacking.tensor_assoc (x := []) (FramedHom.strands [false])
      (FramedHom.strands [true]) (FramedHom.cup false))).symm.trans
        (congrArg (fun k => FramedHom.stacking.tensor (w := []) k (FramedHom.cup false))
          (FramedHom.stacking.tensor_strands [false] [true]))
  have h₄ := FramedHom.stacking.tensor_comp (u := [false]) (v := [false, true, false])
    (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [false]))
    (pairPass false) (FramedHom.strands [true]) (FramedHom.strands [true])
  have h₅ := FramedHom.stacking.tensor_comp (FramedHom.strands [false]) (FramedHom.strands [false])
    (FramedHom.stacking.tensor (u := []) (FramedHom.cup false) (FramedHom.strands [true]))
    (pairPass true)
  rw [FramedHom.stacking.strands_comp] at h₄ h₅
  rw [cup_comp_pairPass] at h₄
  refine (congrArg (FramedHom.stacking.comp · pairCross) h₁).trans
    ((FramedHom.stacking.comp_assoc _ _ _).symm.trans ?_)
  refine (congrArg (FramedHom.stacking.comp · _) (h₄.symm.trans h₂)).trans (h₅.symm.trans ?_)
  exact (congrArg (FramedHom.stacking.tensor (FramedHom.strands [false]))
    (cup_comp_pairPass true)).trans h₃

theorem closeAt_comp_swapAt : ∀ {i m : ℕ}, i + 1 ≤ m →
    FramedHom.stacking.comp (closeAt i m) (swapAt i (m + 1)) = closeAt (i + 1) m
  | 0, m + 1, _ => by
    have h₁ : closeAt 0 (m + 1) = FramedHom.stacking.tensor (u := [false, true])
        (FramedHom.stacking.tensor (u := []) (FramedHom.cup false)
          (FramedHom.strands [false, true])) (FramedHom.strands (cutWord m)) :=
      ((eq_of_heq (FramedHom.stacking.tensor_assoc (u := []) (FramedHom.cup false)
        (FramedHom.strands [false, true]) (FramedHom.strands (cutWord m)))).trans
          (congrArg (FramedHom.stacking.tensor (u := []) (FramedHom.cup false))
            (FramedHom.stacking.tensor_strands [false, true] (cutWord m)))).symm
    refine (congrArg (FramedHom.stacking.comp · (swapAt 0 (m + 2))) h₁).trans
      ((FramedHom.stacking.tensor_comp (u := [false, true]) _ pairCross
        (FramedHom.strands (cutWord m)) (FramedHom.strands (cutWord m))).symm.trans ?_)
    rw [FramedHom.stacking.strands_comp, cup_comp_pairCross]
    exact eq_of_heq (FramedHom.stacking.tensor_assoc (w := []) (FramedHom.strands [false, true])
      (FramedHom.cup false) (FramedHom.strands (cutWord m)))
  | i + 1, m + 1, h => by
    refine (FramedHom.stacking.tensor_comp (FramedHom.strands _) (FramedHom.strands _)
      (closeAt i m) (swapAt i (m + 1))).symm.trans ?_
    rw [closeAt_comp_swapAt (Nat.le_of_succ_le_succ h), FramedHom.stacking.strands_comp]
    rfl

theorem closeAt_comp_swapAt_of_le : ∀ {i j m : ℕ}, i + 2 ≤ j → j ≤ m →
    FramedHom.stacking.comp (closeAt j m) (swapAt i (m + 1)) =
      FramedHom.stacking.comp (swapAt i m) (closeAt j m)
  | 0, j + 2, m + 2, _, _ => by
    have h₁ : closeAt (j + 2) (m + 2) = FramedHom.stacking.tensor
        (FramedHom.strands [false, true, false, true]) (closeAt j m) :=
      (eq_of_heq (FramedHom.stacking.tensor_assoc (FramedHom.strands [false, true])
        (FramedHom.strands [false, true]) (closeAt j m))).symm.trans
          (congrArg (FramedHom.stacking.tensor · (closeAt j m))
            (FramedHom.stacking.tensor_strands [false, true] [false, true]))
    rw [h₁]
    refine (FramedHom.stacking.tensor_comp (FramedHom.strands _) pairCross
      (closeAt j m) (FramedHom.strands _)).symm.trans (Eq.trans ?_
        (FramedHom.stacking.tensor_comp pairCross (FramedHom.strands _)
          (FramedHom.strands _) (closeAt j m)))
    rw [FramedHom.stacking.strands_comp, FramedHom.stacking.strands_comp,
      FramedHom.stacking.comp_strands, FramedHom.stacking.comp_strands]
  | i + 1, j + 1, m + 1, h, h' => by
    refine (FramedHom.stacking.tensor_comp (FramedHom.strands _) (FramedHom.strands _)
      (closeAt j m) (swapAt i (m + 1))).symm.trans (Eq.trans ?_
        (FramedHom.stacking.tensor_comp (FramedHom.strands _) (FramedHom.strands _)
          (swapAt i m) (closeAt j m)))
    rw [closeAt_comp_swapAt_of_le (by omega) (by omega)]

theorem closeAt_zero_comp_swapAt_succ (j m : ℕ) :
    FramedHom.stacking.comp (closeAt 0 m) (swapAt (j + 1) (m + 1)) =
      FramedHom.stacking.comp (swapAt j m) (closeAt 0 m) := by
  refine Eq.trans (b := FramedHom.stacking.tensor (FramedHom.cup false) (swapAt j m)) ?_ ?_
  · refine (FramedHom.stacking.tensor_comp (FramedHom.cup false) (FramedHom.strands _)
      (FramedHom.strands _) (swapAt j m)).symm.trans ?_
    rw [FramedHom.stacking.strands_comp, FramedHom.stacking.comp_strands]
  · refine Eq.trans ?_ ((FramedHom.stacking.tensor_comp (FramedHom.strands [])
      (FramedHom.cup false) (swapAt j m) (FramedHom.strands _)).trans ?_)
    · rw [FramedHom.stacking.strands_comp, FramedHom.stacking.comp_strands]
    · rw [FramedHom.stacking.strands_nil_tensor]
      rfl

/-! ### Tangles whose lower colours determine the upper ones -/

/-- The colours on the upper line of a class are determined by those on the lower line. -/
def IsDet {u v : List Bool} (f : FramedHom u v) : Prop :=
  ∀ α β β' : List Bool, f.Admits α β → f.Admits α β' → β = β'

/-- A class without closed components whose lower colours determine the upper ones makes no closed
component below another class. -/
theorem IsDet.noCircles_comp {u v w : List Bool} {f : FramedHom u v} (hf : IsDet f)
    (hc : f.NoCircles) {g : FramedHom v w} (hg : g.NoCircles) :
    (FramedHom.stacking.comp f g).NoCircles :=
  FramedHom.stacking.noCircles_comp_of_mid_unique hc hg fun α _ β β' h _ h' _ => hf α β β' h h'

theorem IsDet.comp {u v w : List Bool} {f : FramedHom u v} (hf : IsDet f) {g : FramedHom v w}
    (hg : IsDet g) : IsDet (FramedHom.stacking.comp f g) := by
  intro α β β' h h'
  obtain ⟨γ, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
  obtain ⟨γ', h₁', h₂'⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h'
  obtain rfl := hf α γ γ' h₁ h₁'
  exact hg γ β β' h₂ h₂'

theorem IsDet.tensor {u v w z : List Bool} {f : FramedHom u v} (hf : IsDet f)
    {g : FramedHom w z} (hg : IsDet g) : IsDet (FramedHom.stacking.tensor f g) := by
  intro α β β' h h'
  obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h
  obtain ⟨α₁', α₂', β₁', β₂', e, rfl, h₁', h₂'⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h'
  obtain ⟨rfl, rfl⟩ := List.append_inj e (h₁.length_eq.1.trans h₁'.length_eq.1.symm)
  rw [hf _ _ _ h₁ h₁', hg _ _ _ h₂ h₂']

theorem isDet_strands (w : List Bool) : IsDet (FramedHom.strands w) := fun _ _ _ h h' =>
  ((FramedHom.admits_strands_iff _).1 h).1.symm.trans ((FramedHom.admits_strands_iff _).1 h').1

theorem noCircles_strands (w : List Bool) : (FramedHom.strands w).NoCircles :=
  ⟨_, FramedTangleB.strands _, FramedHom.isClassOf_mk _ _⟩

theorem admits_crossing {S : Type*} {p s t : Bool} {α β : List S} :
    (FramedHom.crossing p s t).Admits α β ↔ ∃ x y, α = [x, y] ∧ β = [y, x] :=
  (FramedHom.isClassOf_mk _ _).admits_iff.trans (TangleB.admits_crossing_iff p (!s) (!t))

theorem isDet_crossing (p s t : Bool) : IsDet (FramedHom.crossing p s t) := by
  intro α β β' h h'
  obtain ⟨x, y, rfl, rfl⟩ := admits_crossing.1 h
  obtain ⟨x', y', e, rfl⟩ := admits_crossing.1 h'
  obtain ⟨rfl, rfl⟩ : x = x' ∧ y = y' := by simpa using e
  rfl

theorem noCircles_crossing (p s t : Bool) : (FramedHom.crossing p s t).NoCircles :=
  ⟨_, FramedTangleB.crossing p _ _, FramedHom.isClassOf_mk _ _⟩

theorem isDet_pairPass (s : Bool) : IsDet (pairPass s) :=
  ((isDet_strands [false]).tensor (isDet_crossing true true s)).comp (v := [false, s, true])
    ((isDet_crossing true false s).tensor (isDet_strands [true]))

theorem noCircles_pairPass (s : Bool) : (pairPass s).NoCircles :=
  ((isDet_strands [false]).tensor (isDet_crossing true true s)).noCircles_comp
    (v := [false, s, true]) (noCircles_tensor (noCircles_strands _) (noCircles_crossing _ _ _))
    (noCircles_tensor (noCircles_crossing _ _ _) (noCircles_strands _))

theorem isDet_pairCross : IsDet pairCross :=
  ((isDet_pairPass false).tensor (isDet_strands [true])).comp (v := [false, false, true, true])
    ((isDet_strands [false]).tensor (isDet_pairPass true))

theorem noCircles_pairCross : pairCross.NoCircles :=
  ((isDet_pairPass false).tensor (isDet_strands [true])).noCircles_comp
    (v := [false, false, true, true])
    (noCircles_tensor (noCircles_pairPass _) (noCircles_strands _))
    (noCircles_tensor (noCircles_strands _) (noCircles_pairPass _))

theorem isDet_swapAt : ∀ i m : ℕ, IsDet (swapAt i m)
  | 0, _ + 2 => isDet_pairCross.tensor (isDet_strands _)
  | i + 1, m + 1 => (isDet_strands _).tensor (isDet_swapAt i m)
  | 0, 0 => isDet_strands _
  | 0, 1 => isDet_strands _
  | _ + 1, 0 => isDet_strands _

theorem noCircles_swapAt : ∀ i m : ℕ, (swapAt i m).NoCircles
  | 0, _ + 2 => noCircles_tensor noCircles_pairCross (noCircles_strands _)
  | i + 1, m + 1 => noCircles_tensor (noCircles_strands _) (noCircles_swapAt i m)
  | 0, 0 => noCircles_strands _
  | 0, 1 => noCircles_strands _
  | _ + 1, 0 => noCircles_strands _

theorem admits_pairPass {S : Type*} [Nonempty S] {s : Bool} {α β : List S}
    (h : (pairPass s).Admits α β) : ∃ x y z, α = [x, y, z] ∧ β = [z, x, y] := by
  obtain ⟨γ, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
  obtain ⟨α₁, α₂, γ₁, γ₂, rfl, rfl, h₃, h₄⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₁
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₃
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨y, z, rfl, rfl⟩ := admits_crossing.1 h₄
  obtain ⟨α₁, α₂, γ₁, γ₂, e, rfl, h₅, h₆⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₂
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₆
  obtain ⟨x', y', rfl, rfl⟩ := admits_crossing.1 h₅
  obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ z = y' ∧ [y] = α₂ := by simpa using e
  exact ⟨x, y, z, rfl, rfl⟩

theorem admits_pairCross {S : Type*} [Nonempty S] {α β : List S} (h : pairCross.Admits α β) :
    ∃ x y z w, α = [x, y, z, w] ∧ β = [z, w, x, y] := by
  obtain ⟨γ, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 h
  obtain ⟨α₁, α₂, γ₁, γ₂, rfl, rfl, h₃, h₄⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₁
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₄
  obtain ⟨w, rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨x, y, z, rfl, rfl⟩ := admits_pairPass h₃
  obtain ⟨α₁, α₂, γ₁, γ₂, e, rfl, h₅, h₆⟩ := (FramedHom.stacking.admits_tensor_iff _ _).1 h₂
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₅
  obtain ⟨z', rfl⟩ := List.length_eq_one_iff.1 hl
  obtain ⟨x', y', w', rfl, rfl⟩ := admits_pairPass h₆
  obtain ⟨rfl, rfl, rfl, rfl⟩ : z = z' ∧ x = x' ∧ y = y' ∧ w = w' := by simpa using e
  exact ⟨x, y, z, w, rfl, rfl⟩

/-- The colours of two neighbouring pairs are exchanged. -/
theorem admits_swapAt {S : Type*} [Nonempty S] : ∀ {i m : ℕ}, i + 2 ≤ m → ∀ {α β : List S},
    (swapAt i m).Admits α β → ∃ c, α = pairColours m c ∧
      β = pairColours m fun j => c (if j = i then i + 1 else if j = i + 1 then i else j)
  | 0, m + 2, _, α, β, h => by
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff pairCross
      (FramedHom.strands (cutWord m))).1 h
    obtain ⟨x, y, z, w, rfl, rfl⟩ := admits_pairCross h₁
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₂
    obtain ⟨c, rfl⟩ := exists_pairColours m hl
    exact ⟨fun j b => match j with
      | 0 => cond b y x
      | 1 => cond b w z
      | j + 2 => c j b, rfl, by simp [pairColours]⟩
  | i + 1, m + 1, hi, α, β, h => by
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, h₁, h₂⟩ := (FramedHom.stacking.admits_tensor_iff
      (FramedHom.strands [false, true]) (swapAt i m)).1 h
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff _).1 h₁
    obtain ⟨x, y, rfl⟩ := List.length_eq_two.1 hl
    obtain ⟨c, rfl, rfl⟩ := admits_swapAt (Nat.le_of_succ_le_succ hi) h₂
    refine ⟨fun j b => match j with
      | 0 => cond b y x
      | j + 1 => c j b, rfl, ?_⟩
    simp only [pairColours, List.cons_append, List.nil_append]
    congr 2
    refine pairColours_eq_iff.2 fun j _ b => ?_
    simp only [Nat.add_right_cancel_iff]
    split_ifs <;> rfl

/-- A tangle whose strings join the ends of each pair remains one when pairs are exchanged. -/
theorem IsCut.swap {i m : ℕ} (hi : i + 2 ≤ m) {f : FramedHom (cutWord m) []} (h : IsCut f) :
    IsCut (FramedHom.stacking.comp (swapAt i m) f) := by
  rw [isCut_iff] at h ⊢
  refine ⟨(isDet_swapAt i m).noCircles_comp (noCircles_swapAt i m) h.1, fun j hj c hc => ?_⟩
  obtain ⟨β, h₁, h₂⟩ := (FramedHom.stacking.admits_comp_iff _ _).1 hc
  obtain ⟨c', e, rfl⟩ := admits_swapAt hi h₁
  rw [pairColours_eq_iff] at e
  have key : ∀ k < m, c k false = c k true := by
    intro k hk
    have := h.2 (if k = i then i + 1 else if k = i + 1 then i else k)
      (by split_ifs <;> omega) _ h₂
    rw [e k hk, e k hk]
    by_cases h₁ : k = i
    · simpa [h₁] using this
    · by_cases h₂ : k = i + 1
      · simpa [h₂] using this
      · simpa [h₁, h₂] using this
  exact key j hj

/-- **Two pairs of one component.** A function of the tangles whose strings join the ends of each
pair, which does not see the order of the pairs, takes the same value whichever of two pairs of one
component is closed, when it does so for the first two pairs. -/
theorem eq_of_isCut_closeAt {Z : Type*} {N : ∀ m : ℕ, FramedHom (cutWord m) [] → Z}
    (hswap : ∀ {i m : ℕ} (f : FramedHom (cutWord m) []), i + 2 ≤ m → IsCut f →
      N m (FramedHom.stacking.comp (swapAt i m) f) = N m f)
    (hfront : ∀ {m : ℕ} (T : FramedHom (cutWord (m + 2)) []),
      IsCut (FramedHom.stacking.comp (closeAt 0 (m + 1)) T) →
      IsCut (FramedHom.stacking.comp (closeAt 1 (m + 1)) T) →
      N (m + 1) (FramedHom.stacking.comp (closeAt 0 (m + 1)) T) =
        N (m + 1) (FramedHom.stacking.comp (closeAt 1 (m + 1)) T))
    {m i j : ℕ} (T : FramedHom (cutWord (m + 1)) []) (hi : i ≤ m) (hj : j ≤ m)
    (hci : IsCut (FramedHom.stacking.comp (closeAt i m) T))
    (hcj : IsCut (FramedHom.stacking.comp (closeAt j m) T)) :
    N m (FramedHom.stacking.comp (closeAt i m) T) =
      N m (FramedHom.stacking.comp (closeAt j m) T) := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi hcj hci (by omega)).symm
  obtain rfl | hlt := hij.eq_or_lt
  · rfl
  clear hij
  induction i generalizing T with
  | zero =>
    induction j generalizing T with
    | zero => omega
    | succ j ih =>
      rcases j with _ | j
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        exact hfront T hci hcj
      · have e₁ : FramedHom.stacking.comp (closeAt (j + 1) m)
            (FramedHom.stacking.comp (swapAt (j + 1) (m + 1)) T) =
            FramedHom.stacking.comp (closeAt (j + 2) m) T := by
          rw [← FramedHom.stacking.comp_assoc, closeAt_comp_swapAt hj]
        have e₂ : FramedHom.stacking.comp (closeAt 0 m)
            (FramedHom.stacking.comp (swapAt (j + 1) (m + 1)) T) =
            FramedHom.stacking.comp (swapAt j m)
              (FramedHom.stacking.comp (closeAt 0 m) T) := by
          rw [← FramedHom.stacking.comp_assoc, closeAt_zero_comp_swapAt_succ,
            FramedHom.stacking.comp_assoc]
        have := ih (by omega) (FramedHom.stacking.comp (swapAt (j + 1) (m + 1)) T)
          (by rw [e₂]; exact hci.swap hj) (by rw [e₁]; exact hcj) (by omega)
        rwa [e₁, e₂, hswap _ hj hci] at this
  | succ i ih =>
    have e₁ : FramedHom.stacking.comp (closeAt i m)
        (FramedHom.stacking.comp (swapAt i (m + 1)) T) =
        FramedHom.stacking.comp (closeAt (i + 1) m) T := by
      rw [← FramedHom.stacking.comp_assoc, closeAt_comp_swapAt hi]
    have e₂ : FramedHom.stacking.comp (closeAt j m)
        (FramedHom.stacking.comp (swapAt i (m + 1)) T) =
        FramedHom.stacking.comp (swapAt i m) (FramedHom.stacking.comp (closeAt j m) T) := by
      rw [← FramedHom.stacking.comp_assoc, closeAt_comp_swapAt_of_le hlt hj,
        FramedHom.stacking.comp_assoc]
    have := ih (FramedHom.stacking.comp (swapAt i (m + 1)) T) (by omega)
      (by rw [e₁]; exact hci) (by rw [e₂]; exact hcj.swap (by omega)) (by omega)
    rwa [e₁, e₂, hswap _ (by omega) hcj] at this

end FurtherTheory
