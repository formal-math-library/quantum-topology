/-
Sites of slides between two tracked circles.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.BetaSites.Start
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.CircleDarts

/-!
# Sites of slides between two tracked circles

The algorithm leaves only bigons and squares off the marked faces and keeps the tracked faces
between two circles.  Then one double finger makes two fronts, and further ones bring both of them
to marked faces.  There the front with the first circle outside is the site of a slide over the
second one.

## Main results

* `FurtherProofs.BorderedSlides.exists_site`: the site.
-/

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice
open FurtherProofs.BorderedNice (IsSided IsFingerClass)

noncomputable section

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push LineMap.poke

/-- If every side meets a marked face, then there is a way from an unmarked face to a marked one
that does not come back to its first edge. -/
theorem exists_leads {M : SquareMap} (h : IsSided M) {x : M.Dart} (hx : ¬ M.marked x) :
    ∃ n, Leads {x} n (M.fA (M.sB x)) := by
  classical
  obtain ⟨τ, hτ, N, hN, hmin⟩ : ∃ τ : M.Dart → M.Dart, (∀ y, τ y = M.fA (M.sB y)) ∧
      ∃ N, M.marked (τ^[N] x) ∧ ∀ k < N, ¬ M.marked (τ^[k] x) := by
    obtain ⟨y, hy, hm⟩ := h x
    obtain ⟨i, hi⟩ := exists_marked_turn_zpow hy hm
    obtain ⟨k, hk⟩ := ((Equiv.Perm.sameCycle_inv).2 ⟨i, rfl⟩ :
      (turn M)⁻¹.SameCycle x ((turn M ^ i) x)).exists_nat_pow_eq
    have hex : ∃ k : ℕ, M.marked ((⇑(turn M)⁻¹)^[k] x) :=
      ⟨k, by rwa [Equiv.Perm.iterate_eq_pow, hk]⟩
    exact ⟨_, fun _ => rfl, Nat.find hex, Nat.find_spec hex, fun k => Nat.find_min hex⟩
  have hpos : N ≠ 0 := by
    rintro rfl
    exact hx hN
  have key : ∀ j < N, Leads {x} j (τ^[N - j] x) := by
    intro j
    induction j with
    | zero => exact fun _ => hN
    | succ j ih =>
      refine fun hj => ⟨fun e => hmin (j + 1) hj ?_, ?_⟩
      · rwa [show N = (j + 1) + (N - (j + 1)) by omega, iterate_add_apply,
          show τ^[N - (j + 1)] x = x from e] at hN
      · have h1 := ih (by omega)
        rwa [show N - j = (N - (j + 1)) + 1 by omega, iterate_succ_apply', hτ] at h1
  have h1 := key (N - 1) (by omega)
  rw [show N - (N - 1) = 1 by omega, iterate_one, hτ] at h1
  exact ⟨_, h1⟩

section

variable {R : (L : LineMap) → Tracking L.toMap → Prop}
  (hR : ∀ {L : LineMap} {T : Tracking L.toMap}, R L T → ∀ {t a : L.toMap.Dart}
    (h : L.toMap.CanPush t fun _ : Fin 1 => a) (hs : L.toMap.SameFace t a), ¬ L.fixedB t →
      R (L.poke h) (T.poke h hs))
  (hfree : ∀ {L : LineMap} {T : Tracking L.toMap}, R L T → ∀ {b x},
    T.along b x → ¬ L.fixedB x ∧ ¬ L.fixedB (L.toMap.fB x))
include hR hfree

/-- A double finger stays in a class that is closed under fingers of free edges. -/
theorem CanDouble.mem {L : LineMap} {T : Tracking L.toMap} (hL : R L T) {b : Bool}
    {s c : L.toMap.Dart} (h : CanDouble T b s c) :
    R ((L.poke h.canPush).poke h.canPush_inner) h.tracking := by
  refine hR (hR hL h.canPush h.sameFace ?_) h.canPush_inner h.sameFace_inner ?_
  · simpa using (hfree hL h.along).2
  · exact (hfree hL h.along_sA).1

/-- **Double fingers bring a front to a marked face.** -/
theorem IsPair.exists_marked {b : Bool} {m n : ℕ} {L : LineMap} {T : Tracking L.toMap}
    {s z : L.toMap.Dart} (hL : R L T) (h : IsPair T b s z m n) :
    ∃ (L' : LineMap) (T' : Tracking L'.toMap) (s' z' : L'.toMap.Dart),
      R L' T' ∧ IsPair T' b s' z' 0 n := by
  induction m generalizing L with
  | zero => exact ⟨L, T, s, z, hL, h⟩
  | succ m ih =>
    by_cases hm : L.toMap.marked s
    · exact ⟨L, T, s, z, hL, { h with leads_fst := by simpa [Leads] using hm }⟩
    · exact ih ((h.canDouble hm).mem hR hfree hL) (h.double hm)

end

/-- **The site of a slide of the first circle over the second one**: a tracked square between them,
with a marked face behind the first circle and an unmarked bigon behind the second one, in a map
with only bigons and squares off the marked faces. -/
theorem exists_site {P : LineMap → Prop} (hP : IsFingerClass P)
    {Q : (L : LineMap) → Tracking L.toMap → Prop}
    (hQ : ∀ {L : LineMap} {T : Tracking L.toMap}, P L → Q L T → ∀ {t a : L.toMap.Dart}
      (h : L.toMap.CanPush t fun _ : Fin 1 => a) (hs : L.toMap.SameFace t a), ¬ L.fixedB t →
        Q (L.poke h) (T.poke h hs))
    (hfree : ∀ {L : LineMap} {T : Tracking L.toMap}, P L → Q L T → ∀ x,
      T.onI x ∨ T.onJ x → ¬ L.fixedB x)
    {L : LineMap} (hL : P L) {T : Tracking L.toMap} (hT : Q L T) :
    ∃ (L' : LineMap) (T' : Tracking L'.toMap) (t e : L'.toMap.Dart), P L' ∧ Q L' T' ∧
      IsSided L'.toMap ∧ (∀ x, ¬ L'.toMap.marked x → L'.toMap.half x ≤ 2) ∧
      e = L'.toMap.sA (L'.toMap.sB t) ∧ T'.inside t ∧ T'.onI t ∧ T'.onJ e ∧
      L'.toMap.marked (L'.toMap.fB t) ∧
      L'.toMap.sA (L'.toMap.fB e) = L'.toMap.sB (L'.toMap.fB e) ∧
      ¬ L'.toMap.marked (L'.toMap.fB e) := by
  have hR : ∀ {L : LineMap} {T : Tracking L.toMap}, P L ∧ Q L T ∧ IsSided L.toMap →
      ∀ {t a : L.toMap.Dart} (h : L.toMap.CanPush t fun _ : Fin 1 => a)
        (hs : L.toMap.SameFace t a), ¬ L.fixedB t →
          P (L.poke h) ∧ Q (L.poke h) (T.poke h hs) ∧ IsSided (L.poke h).toMap :=
    fun hL _ _ h hs free => ⟨hP.poke hL.1 h hs free, hQ hL.1 hL.2.1 h hs free, hL.2.2.poke h⟩
  have hfree' : ∀ {L : LineMap} {T : Tracking L.toMap}, P L ∧ Q L T ∧ IsSided L.toMap →
      ∀ {b x}, T.along b x → ¬ L.fixedB x ∧ ¬ L.fixedB (L.toMap.fB x) := by
    intro L T hL b x hx
    rw [hP.fixedB_fB hL.1, and_self]
    refine hfree hL.1 hL.2.1 x ?_
    cases b
    exacts [.inr hx, .inl hx]
  obtain ⟨L₁, T₁, hL₁, hT₁, hs, hle⟩ := exists_tracking hP hQ hL hT
  obtain ⟨x, hx, -, hI, hJ, hm⟩ := T₁.exists_core
  have h₁ : CanDouble T₁ true (L₁.toMap.fB x) (L₁.toMap.sB (L₁.toMap.fB x)) :=
    { inside := by rwa [L₁.toMap.fB_fB]
      along := by rwa [L₁.toMap.fB_fB]
      along_sA := by rwa [L₁.toMap.fB_fB]
      half_eq := by
        rw [L₁.toMap.fB_fB]
        exact le_antisymm (hle _ (T₁.not_marked _ hx))
          (Tracking.two_le_half (b := true) (T := T₁) hI hJ)
      not_marked := hm
      sameFace := sameFace_sB _
      parity_eq := L₁.toMap.parity_sB _
      along_fB := by
        rw [← L₁.toMap.sB_fB, T₁.along_sB, L₁.toMap.fB_fB]
        exact hI }
  obtain ⟨m, hm'⟩ := exists_leads hs hm
  obtain ⟨n, hn⟩ : ∃ n, L₁.toMap.marked (innerEnd L₁.toMap (L₁.toMap.fB x)) ∧ n = 0 ∨
      ∃ k, Leads {innerEnd L₁.toMap (L₁.toMap.fB x)} k
        (L₁.toMap.fA (L₁.toMap.sB (innerEnd L₁.toMap (L₁.toMap.fB x)))) ∧ n = k + 1 := by
    by_cases h : L₁.toMap.marked (innerEnd L₁.toMap (L₁.toMap.fB x))
    · exact ⟨0, .inl ⟨h, rfl⟩⟩
    · obtain ⟨k, hk⟩ := exists_leads hs h
      exact ⟨k + 1, .inr ⟨k, hk, rfl⟩⟩
  obtain ⟨L₂, T₂, s₂, z₂, hL₂, h₂⟩ := (h₁.isPair hle hm' hn).exists_marked hR hfree'
    (h₁.mem hR hfree' ⟨hL₁, hT₁, hs⟩)
  obtain ⟨L₃, T₃, z, s, hL₃, h₃⟩ := h₂.symm.exists_marked hR hfree' hL₂
  have h : IsPair T₃ true s z 0 0 := h₃.symm
  have hms : L₃.toMap.marked s := by simpa [Leads] using h.leads_fst
  have hmz : L₃.toMap.marked z := by simpa [Leads] using h.leads_snd
  have he : L₃.toMap.sA (L₃.toMap.sB (L₃.toMap.fB s)) =
      L₃.toMap.sB (L₃.toMap.sA (L₃.toMap.fB s)) := sA_sB_comm h.half_eq
  have hi : L₃.toMap.fB (L₃.toMap.sB (L₃.toMap.sA (L₃.toMap.fB s))) = innerEnd L₃.toMap s :=
    (L₃.toMap.sB_fB _).symm
  refine ⟨L₃, T₃, L₃.toMap.fB s, _, hL₃.1, hL₃.2.1, hL₃.2.2, fun y hy => ?_, rfl, h.fst.inside,
    h.fst.along, ?_, by rwa [L₃.toMap.fB_fB], ?_, ?_⟩
  · have := h.half_le y hy
    rwa [if_neg fun h' => hy (h'.marked_iff.2 hms), if_neg fun h' => hy (h'.marked_iff.2 hmz)]
      at this
  · rw [he]
    exact (T₃.onJ_sB _).2 h.fst.along_sA
  · rw [he, hi, ← h.fst.sA_eq_innerEnd, L₃.toMap.sA_sA, h.fst.sA_eq_innerEnd, innerEnd,
      L₃.toMap.sB_sB]
  · rw [he, hi, innerEnd, L₃.toMap.marked_sB]
    exact h.fst.not_marked

end FurtherProofs.BorderedSlides
