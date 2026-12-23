/-
Vertical segments are the units for stacking tangle diagram codes.
-/
import Canon.Khovanov.ArcAlgebra.Closure
import Canon.Khovanov.ArcAlgebra.Stack

/-!
# Vertical segments under stacking

## Main results

* `KhovanovArc.vertical_stack`, `KhovanovArc.stack_vertical`: stacking vertical segments above or
  below a code gives the code back, its crossings renumbered.
-/

open TangleB TemperleyLiebB

namespace KhovanovArc

/-- Joining every point `q j` of a pairing to a fresh arc from `mid j` to `out j` moves the point
`q j` to `out j` and closes no loop. -/
theorem foldl_joinStep_relay {X W J : Type*} [DecidableEq W] {e : X → X} (hne : ∀ x, e x ≠ x) (q : J → X) (hq : Function.Injective q) (base : J → W)
    (mid out : J → W) (hmid : Function.Injective mid) (hout : Function.Injective out)
    (hmo : ∀ i j, mid i ≠ out j) (pr : J → W × W)
    (hpr : ∀ j, pr j = (base j, mid j) ∨ pr j = (mid j, base j)) :
    ∀ js : List J, js.Nodup → ∀ (g : X → W) (s : (W → W) × ℕ), Function.Injective g →
      (∀ x, s.1 (g x) = g (e x)) →
      (∀ j ∈ js, g (q j) = base j ∧ s.1 (mid j) = out j ∧ s.1 (out j) = mid j ∧
        ∀ x, g x ≠ mid j ∧ g x ≠ out j) →
      ∀ g' : X → W, (∀ j ∈ js, g' (q j) = out j) → (∀ x, (∀ j ∈ js, x ≠ q j) → g' x = g x) →
        (∀ x, ((js.map pr).foldl joinStep s).1 (g' x) = g' (e x)) ∧
          ((js.map pr).foldl joinStep s).2 = s.2 := by
  classical
  intro js
  induction js with
  | nil =>
    intro _ g s _ hs _ g' _ hg'
    obtain rfl : g' = g := funext fun x => hg' x fun j hj => absurd hj List.not_mem_nil
    exact ⟨hs, rfl⟩
  | cons j js ih =>
    intro hnd g s hg hs hj g' hg1 hg2
    obtain ⟨hjs, hnd'⟩ := List.nodup_cons.1 hnd
    obtain ⟨hb, hm, ho, havoid⟩ := hj j List.mem_cons_self
    have hstep : joinStep s (pr j) = (splice s.1 (base j) (mid j), s.2) := by
      have h1 : s.1 (base j) ≠ mid j := by rw [← hb, hs]; exact (havoid _).1
      have h2 : s.1 (mid j) ≠ base j := by rw [hm, ← hb]; exact (havoid _).2.symm
      rcases hpr j with h | h <;> rw [h]
      · simp [joinStep, h1]
      · simp only [joinStep, if_neg h2, Prod.mk.injEq, and_true]
        funext w
        simp only [splice]
        by_cases hw : w = base j ∨ w = mid j
        · rw [if_pos hw, if_pos (Or.symm hw)]
        · rw [if_neg hw, if_neg (fun h' => hw (Or.symm h'))]
          by_cases h3 : s.1 w = base j
          · have h4 : s.1 w ≠ mid j := by rw [h3, ← hb]; exact (havoid _).1
            simp [h3, (h3 ▸ h4 : base j ≠ mid j)]
          · simp [h3]
    let g₁ : X → W := Function.update g (q j) (out j)
    have hg₁q : g₁ (q j) = out j := Function.update_self ..
    have hg₁ne : ∀ x, x ≠ q j → g₁ x = g x := fun x hx => Function.update_of_ne hx ..
    have hg₁inj : Function.Injective g₁ := by
      intro x y hxy
      by_cases hx : x = q j <;> by_cases hy : y = q j
      · rw [hx, hy]
      · rw [hx, hg₁q, hg₁ne y hy] at hxy; exact absurd hxy.symm (havoid y).2
      · rw [hy, hg₁q, hg₁ne x hx] at hxy; exact absurd hxy (havoid x).2
      · rw [hg₁ne x hx, hg₁ne y hy] at hxy; exact hg hxy
    have hs₁ : ∀ x, splice s.1 (base j) (mid j) (g₁ x) = g₁ (e x) := by
      intro x
      by_cases hx : x = q j
      · subst hx
        rw [hg₁q, hg₁ne _ (hne _)]
        have h1 : out j ≠ base j := by rw [← hb]; exact (havoid _).2.symm
        have h2 : mid j ≠ base j := by rw [← hb]; exact (havoid _).1.symm
        simp [splice, ho, h1, (hmo j j).symm, h2, ← hs, hb]
      · rw [hg₁ne x hx]
        have h1 : ¬(g x = base j ∨ g x = mid j) := by
          rintro (h | h)
          · exact hx (hg (h.trans hb.symm))
          · exact (havoid x).1 h
        simp only [splice, if_neg h1, hs]
        by_cases hex : e x = q j
        · rw [hex, hg₁q, if_pos hb, hm]
        · rw [hg₁ne _ hex, if_neg (fun h => hex (hg (h.trans hb.symm))), if_neg (havoid _).1]
    have hrest : ∀ i ∈ js, g₁ (q i) = base i ∧
        splice s.1 (base j) (mid j) (mid i) = out i ∧
        splice s.1 (base j) (mid j) (out i) = mid i ∧ ∀ x, g₁ x ≠ mid i ∧ g₁ x ≠ out i := by
      intro i hi
      have hij : i ≠ j := fun h => hjs (h ▸ hi)
      obtain ⟨hb', hm', ho', hav'⟩ := hj i (List.mem_cons_of_mem _ hi)
      have a1 : mid i ≠ base j := by rw [← hb]; exact (hav' _).1.symm
      have a2 : out i ≠ base j := by rw [← hb]; exact (hav' _).2.symm
      refine ⟨(hg₁ne _ (hq.ne hij)).trans hb', ?_, ?_, fun x => ?_⟩
      · simp [splice, hm', a1, a2, hmid.ne hij, (hmo j i).symm]
      · simp [splice, ho', a1, a2, hmid.ne hij, (hmo j i).symm]
      · by_cases hx : x = q j
        · rw [hx, hg₁q]
          exact ⟨(hmo i j).symm, hout.ne (Ne.symm hij)⟩
        · rw [hg₁ne x hx]; exact hav' x
    simp only [List.map_cons, List.foldl_cons, hstep]
    exact ih hnd' g₁ (splice s.1 (base j) (mid j), s.2) hg₁inj hs₁ hrest g'
      (fun i hi => hg1 i (List.mem_cons_of_mem _ hi)) fun x hx => by
        by_cases hxj : x = q j
        · rw [hxj, hg₁q]; exact hg1 j List.mem_cons_self
        · rw [hg₁ne x hxj]
          exact hg2 x fun i hi => (List.mem_cons.1 hi).elim (fun h => h ▸ hxj) (hx i)

variable {a m n : ℕ}

/-- A dart of `Vert D`, read as a dart of `D`. -/
def dartOfVerticalStack (D : PD a (2 * m)) (x : ((vertical m).stack D).Dart) : D.Dart :=
  Sum.map (Prod.map (Fin.cast (Nat.zero_add D.numCrossings)) id) id x

/-- A dart of `D Vert`, read as a dart of `D`. -/
def dartOfStackVertical (D : PD (2 * n) a) (x : (D.stack (vertical n)).Dart) : D.Dart :=
  Sum.map (Prod.map (Fin.cast (Nat.add_zero D.numCrossings)) id) id x

/-- **Vertical segments on top of a code give the code back**: the arcs, the closed components and
the strands in front are those of the code, after renumbering the crossings. -/
theorem vertical_stack (D : PD a (2 * m)) :
    (∀ x, dartOfVerticalStack D (((vertical m).stack D).edge x) =
        D.edge (dartOfVerticalStack D x)) ∧
      ((vertical m).stack D).loops = D.loops ∧
      ∀ k, ((vertical m).stack D).oddOver k = D.oddOver (Fin.cast (Nat.zero_add _) k) := by
  classical
  let g' : D.Dart → D.Dart ⊕ (vertical m).Dart :=
    Sum.elim (fun x => Sum.inl (Sum.inl x))
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i))) fun j => Sum.inr (Sum.inr (Sum.inr j)))
  obtain ⟨h1, h2⟩ := foldl_joinStep_relay (X := D.Dart) (W := D.Dart ⊕ (vertical m).Dart)
    D.edge_ne (fun j : Fin (2 * m) => Sum.inr (Sum.inr j)) (by intro i j h; simpa using h)
    (fun j => Sum.inl (Sum.inr (Sum.inr j))) (fun j => Sum.inr (Sum.inr (Sum.inl j)))
    (fun j => Sum.inr (Sum.inr (Sum.inr j))) (by intro i j h; simpa using h)
    (by intro i j h; simpa using h) (by simp) (fun j => (_, _)) (fun j => Or.inl rfl)
    (List.finRange (2 * m)) (List.nodup_finRange _) Sum.inl
    (Sum.map D.edge (vertical m).edge, (vertical m).loops + D.loops) Sum.inl_injective
    (fun _ => rfl) (fun j _ => ⟨rfl, rfl, rfl, fun x => by simp⟩) g' (fun _ _ => rfl)
    (fun x hx => by
      rcases x with x | i | j
      · rfl
      · rfl
      · exact absurd rfl (hx j (List.mem_finRange j)))
  have hincl : ∀ x, PD.stackIncl (vertical m) D x = g' (dartOfVerticalStack D x) := by
    rintro (⟨k, i⟩ | p | p)
    · induction k using Fin.addCases with
      | left k => exact k.elim0
      | right k =>
        exact (PD.stackIncl_natAdd (vertical m) D k i).trans
          (congrArg (fun k' => Sum.inl (Sum.inl (k', i)))
            (Fin.ext (Nat.zero_add k.1).symm : k = Fin.cast (Nat.zero_add D.numCrossings)
              (Fin.natAdd (vertical m).numCrossings k)))
    · rfl
    · rfl
  refine ⟨fun x => ?_, h2.trans (Nat.zero_add _), fun k => ?_⟩
  · have hinj : Function.Injective g' := by
      rintro (x | x | x) (y | y | y) h <;> simp [g'] at h <;> simp [h]
    exact hinj ((hincl _).symm.trans ((PD.stackIncl_stackEdge _ _ x).trans
      ((congrArg _ (hincl x)).trans (h1 _))))
  · induction k using Fin.addCases with
    | left k => exact k.elim0
    | right k =>
      exact (Fin.append_right (vertical m).oddOver D.oddOver k).trans
        (congrArg D.oddOver (Fin.ext (Nat.zero_add k.1).symm : k = Fin.cast (Nat.zero_add D.numCrossings)
          (Fin.natAdd (vertical m).numCrossings k)))

/-- **Vertical segments below a code give the code back**: the arcs, the closed components and
the strands in front are those of the code, after renumbering the crossings. -/
theorem stack_vertical (D : PD (2 * n) a) :
    (∀ x, dartOfStackVertical D ((D.stack (vertical n)).edge x) =
        D.edge (dartOfStackVertical D x)) ∧
      (D.stack (vertical n)).loops = D.loops ∧
      ∀ k, (D.stack (vertical n)).oddOver k = D.oddOver (Fin.cast (Nat.add_zero _) k) := by
  classical
  let g' : D.Dart → (vertical n).Dart ⊕ D.Dart :=
    Sum.elim (fun x => Sum.inr (Sum.inl x))
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i))) fun j => Sum.inr (Sum.inr (Sum.inr j)))
  obtain ⟨h1, h2⟩ := foldl_joinStep_relay (X := D.Dart) (W := (vertical n).Dart ⊕ D.Dart)
    D.edge_ne (fun j : Fin (2 * n) => Sum.inr (Sum.inl j)) (by intro i j h; simpa using h)
    (fun j => Sum.inr (Sum.inr (Sum.inl j))) (fun j => Sum.inl (Sum.inr (Sum.inr j)))
    (fun j => Sum.inl (Sum.inr (Sum.inl j))) (by intro i j h; simpa using h)
    (by intro i j h; simpa using h) (by simp) (fun j => (_, _)) (fun j => Or.inr rfl)
    (List.finRange (2 * n)) (List.nodup_finRange _) Sum.inr
    (Sum.map (vertical n).edge D.edge, D.loops + (vertical n).loops) Sum.inr_injective
    (fun _ => rfl) (fun j _ => ⟨rfl, rfl, rfl, fun x => by simp⟩) g' (fun _ _ => rfl)
    (fun x hx => by
      rcases x with x | i | j
      · rfl
      · exact absurd rfl (hx i (List.mem_finRange i))
      · rfl)
  have hincl : ∀ x, PD.stackIncl D (vertical n) x = g' (dartOfStackVertical D x) := by
    rintro (⟨k, i⟩ | p | p)
    · induction k using Fin.addCases with
      | left k => exact PD.stackIncl_castAdd D (vertical n) k i
      | right k => exact k.elim0
    · rfl
    · rfl
  refine ⟨fun x => ?_, h2.trans (Nat.add_zero _), fun k => ?_⟩
  · have hinj : Function.Injective g' := by
      rintro (x | x | x) (y | y | y) h <;> simp [g'] at h <;> simp [h]
    exact hinj ((hincl _).symm.trans ((PD.stackIncl_stackEdge _ _ x).trans
      ((congrArg _ (hincl x)).trans (h1 _))))
  · induction k using Fin.addCases with
    | left k => exact Fin.append_left D.oddOver _ k
    | right k => exact k.elim0

end KhovanovArc
