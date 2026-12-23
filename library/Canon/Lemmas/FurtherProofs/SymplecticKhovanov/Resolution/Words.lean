/-
The resolution of all crossings of a folded braid word.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Plaits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.StateCircles
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Cube

/-!
# The resolution of a braid word

A folded braid word puts small arcs and half twists below the line.  Its crossings can be kept or
resolved, and the submanifold with all crossings has a resolution.

## Main definitions

* `SymplecticKhovanov.ArcWord.partly x σ`: the word of the letters `x` with some crossings resolved.

## Main results

* `SymplecticKhovanov.exists_isResolvedCube`: the resolution.
-/

open EmbeddedKahler Function SeidelSmith Set SymplecticKhovanov.ArcWord

noncomputable section

namespace SymplecticKhovanov

variable {m n N : ℕ}

namespace ArcWord

/-- The arcs and half twists of one letter of a folded braid word; the crossing is kept (`none`) or
resolved. -/
def letter (x : Fin (n - 1) × Bool) : Option Bool → List (ℕ ⊕ ℕ × Bool)
  | none => .inr (2 * n - x.1, x.2) :: (nest (n - x.1) n).map .inl
  | some s => .inl (2 * n - 2 - x.1 + (x.2 != s).toNat) :: (nest (n - 1 - x.1) n).map .inl

/-- The arcs and half twists of a folded braid word of which some crossings are resolved. -/
def partly : ∀ {N : ℕ}, (Fin N → Fin (n - 1) × Bool) → (Fin N → Option Bool) →
    List (ℕ ⊕ ℕ × Bool)
  | 0, _, _ => []
  | N + 1, x, σ => letter (x (Fin.last N)) (σ (Fin.last N)) ++
      partly (fun l => x l.castSucc) fun l => σ l.castSucc

variable (x : Fin N → Fin (n - 1) × Bool)

/-- All crossings. -/
theorem partly_none : partly x (fun _ => none) = crossed [] (List.ofFn x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [partly, ih, List.ofFn_succ', List.concat_eq_append, crossed, crossed, List.foldl_append]
    rfl

/-- The letters of a word with resolved crossings. -/
def smoothed (S : Fin N → Bool) : List (Fin (n - 1) × Bool) :=
  List.ofFn fun l => ((x l).1, (x l).2 != S l)

theorem smoothed_succ (x : Fin (N + 1) → Fin (n - 1) × Bool) (S : Fin (N + 1) → Bool) :
    smoothed x S = smoothed (fun l => x l.castSucc) (fun l => S l.castSucc) ++
      [((x (Fin.last N)).1, (x (Fin.last N)).2 != S (Fin.last N))] := by
  rw [smoothed, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- No crossings. -/
theorem partly_some (S : Fin N → Bool) :
    partly x (fun l => some (S l)) = (lower [] (smoothed x S)).map .inl := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [partly, ih, smoothed_succ, lower_concat]
    simp [letter]

/-- One crossing. -/
theorem partly_update (S : Fin N → Bool) (k : Fin N) :
    partly x (update (fun l => some (S l)) k none) =
      (lower [] ((smoothed x S).drop (k + 1))).map .inl ++ letter (x k) none ++
        (lower [] ((smoothed x S).take k)).map .inl := by
  induction N with
  | zero => exact k.elim0
  | succ N ih =>
    have h1 : (smoothed (fun l => x l.castSucc) fun l => S l.castSucc).length = N :=
      List.length_ofFn
    rw [smoothed_succ, partly]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have h2 : (fun l : Fin N => update (fun l => some (S l)) (Fin.last N) none l.castSucc) =
          fun l => some (S l.castSucc) := by
        funext l
        exact update_of_ne (Fin.castSucc_lt_last l).ne _ _
      rw [h2, update_self, partly_some, List.drop_of_length_le (by simp [h1]),
        List.take_append_of_le_length (by simp [h1]), List.take_of_length_le (by simp [h1])]
      rfl
    · have h2 : (fun l : Fin N => update (fun l => some (S l)) k.castSucc none l.castSucc) =
          update (fun l => some (S l.castSucc)) k none :=
        update_comp_eq_of_injective _ (Fin.castSucc_injective N) k none
      rw [h2, update_of_ne (Fin.castSucc_lt_last k).ne', ih,
        List.drop_append_of_le_length (by simp [h1]), lower_concat,
        List.take_append_of_le_length (by simp [h1])]
      simp [letter]

end ArcWord

/-- **Nested arcs.** -/
theorem IsResolvedCube.exists_nest (hm : 1 ≤ m) {G : (Fin N → Option Bool) → GradedSubmanifold m}
    {V : Set (PlaneSpace (Slice m) N)} {θ : PlaneSpace (Slice m) N → ℝ} {r : ℝ}
    (h : IsResolvedCube G V θ r) {i : ℕ} (hi : i ≤ 2 * m) (q : ℕ) :
    ∃ (G' : (Fin N → Option Bool) → GradedSubmanifold (m + q)) (V' : _) (θ' : _) (r' : ℝ),
      IsResolvedCube G' V' θ' r' ∧ ∀ σ {m₀} {B : GradedSubmanifold m₀} {u}, IsMade B u (G σ) →
        IsMade B ((nest q i).map .inl ++ u) (G' σ) := by
  induction q with
  | zero => exact ⟨G, V, θ, r, h, fun _ _ _ _ => id⟩
  | succ q ih =>
    obtain ⟨G', V', θ', r', h', H⟩ := ih
    obtain ⟨G'', V'', θ'', r'', h'', H'⟩ := h'.exists_arc (by omega) (i := i + q) (by omega)
    exact ⟨G'', V'', θ'', r'', h'', fun σ _ _ _ hu => .arc (by omega) (H σ hu) (H' σ)⟩

/-- A small arc may lie on either side of another one. -/
theorem _root_.SeidelSmith.IsMade.arc_arc {m₀ : ℕ} (hm : 1 ≤ m₀) {B : GradedSubmanifold m₀}
    (hB : IsPlait (B.toClass hm)) {u : List (ℕ ⊕ ℕ × Bool)} {i : ℕ} {C : GradedSubmanifold m}
    {L : GradedSubmanifold (m + 1)} (h : IsMade B (.inl i :: u) C) (h' : IsArc (i + 2) C L) :
    IsMade B (.inl i :: .inl i :: u) L := by
  have h0 := h
  cases h0 with
  | @arc _ _ m A C hi hA hC =>
    have h1 : 1 ≤ m := hm.trans hA.le
    obtain ⟨M, hM⟩ := exists_isArc (i := i) (by omega) (by omega) C
    have h2 : 1 ≤ m + 1 := h1.trans (Nat.le_succ m)
    refine .arc (by omega) h (hM.congr ((toClass_eq_iff (by omega)).1 ?_))
    rw [← cupClass_toClass h2 (by omega) hM, ← cupClass_toClass h2 (by omega) h',
      ← cupClass_toClass h1 hi hC]
    exact (hA.isPlait hm hB).cupClass_cupClass le_rfl hi

/-- **The resolution of a folded braid word.** -/
theorem exists_isResolvedCube (hm : 1 ≤ m) (hn : n ≤ 2 * m) {B : GradedSubmanifold m}
    (hB : IsPlait (B.toClass hm)) (x : Fin N → Fin (n - 1) × Bool) :
    ∃ (m' : ℕ) (G : (Fin N → Option Bool) → GradedSubmanifold m') (V : _) (θ : _) (r : ℝ),
      IsResolvedCube G V θ r ∧ ∀ σ, IsMade B (partly x σ) (G σ) := by
  induction N with
  | zero =>
    exact ⟨m, fun _ => B, _, _, _, .zero B, fun _ => .nil⟩
  | succ N ih =>
    obtain ⟨m', G, V, θ, r, h, H⟩ := ih fun l => x l.castSucc
    have hm' : m ≤ m' := (H fun _ => none).le
    obtain ⟨i, ε, hx⟩ : ∃ i ε, x (Fin.last N) = (i, ε) := ⟨_, _, rfl⟩
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le (show i.val + 2 ≤ n by omega)
    obtain ⟨G₁, V₁, θ₁, r₁, h₁, H₁⟩ := h.exists_nest (by omega) (i := n) (by omega) (q + 1)
    obtain ⟨G₂, V₂, θ₂, r₂, h₂, H₂⟩ := h₁.exists_crossing (by omega) ⟨n + q + 1, by omega⟩ ε
    refine ⟨_, G₂, V₂, θ₂, r₂, h₂, fun σ => ?_⟩
    obtain ⟨τ, t, rfl⟩ : ∃ τ t, σ = Fin.snoc (α := fun _ => Option Bool) τ t :=
      ⟨_, _, (Fin.snoc_init_self σ).symm⟩
    obtain ⟨⟨C, hC, hC'⟩, h3⟩ := H₂ τ
    have h4 := H₁ _ (H τ)
    have e1 : n - i = q + 2 := by omega
    have e2 : n - 1 - i = q + 1 := by omega
    simp only [partly, Fin.snoc_last, Fin.snoc_castSucc, hx]
    cases t with
    | none =>
      have e3 : 2 * n - i = n + q + 1 + 1 := by omega
      rw [letter, e1, e3]
      exact (IsMade.arc (by simp only; omega) h4 hC).twist hC'
    | some t =>
      rw [letter, e2]
      have h5 := h3 t
      by_cases ht : t = ε
      · subst ht
        have e3 : 2 * n - 2 - i + (t != t).toNat = n + q := by simp; omega
        rw [e3]
        exact IsMade.arc_arc hm hB h4 (by simpa using h5)
      · have e3 : 2 * n - 2 - i + (ε != t).toNat = n + q + 1 := by
          rw [bne_iff_ne.2 (Ne.symm ht), Bool.toNat_true]
          omega
        rw [e3]
        exact .arc (by omega) h4 (by simpa [ht] using h5)

/-- **The resolution of a folded braid word**, with its vertices and edges as words. -/
theorem exists_isResolution_word (hm : 1 ≤ m) (hn : n ≤ 2 * m) {B : GradedSubmanifold m}
    (hB : IsPlait (B.toClass hm)) (w : List (Fin (n - 1) × Bool)) :
    ∃ (m' : ℕ) (K : GradedSubmanifold m') (L : (Fin w.length → Bool) → GradedSubmanifold m')
      (V : _) (θ : _) (r : ℝ),
      IsResolution (fibre m' fun l => (symmetricPoints m' l : ℂ)) (fibreVolume m') K.carrier
        K.grading (fun S => (L S).carrier) (fun S => (L S).grading) V θ r ∧ HasEvenFunction V ∧
      IsMade B (crossed [] w) K ∧ (∀ S, IsMade B ((lower [] (resolve w S)).map .inl) (L S)) ∧
      ∀ S k, ∃ E, HasResolution E (fun T => L (update S k (T 0))) (edgeSet r V S k) ∧
        IsMade B ((lower [] ((resolve w S).drop (k + 1))).map .inl ++ letter (w.get k) none ++
          (lower [] ((resolve w S).take k)).map .inl) E := by
  obtain ⟨m', G, V, θ, r, h, H⟩ := exists_isResolvedCube hm hn hB w.get
  refine ⟨m', _, _, V, θ, r, h.isResolution, h.hasEvenFunction, ?_, fun S => ?_,
    fun S k => ⟨_, h.hasResolution_edge S k, ?_⟩⟩
  · have h1 := H fun _ => none
    rwa [partly_none, List.ofFn_get] at h1
  · exact (congrArg (IsMade B · _) (partly_some w.get S)).mp (H fun l => some (S l))
  · have h1 := H (update (fun l => some (S l)) k none)
    rwa [partly_update] at h1

end SymplecticKhovanov
