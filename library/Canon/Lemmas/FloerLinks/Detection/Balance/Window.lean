/-
Sheets changed inside a window that is exact keep the exactness on the cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.NegativePart.Exactness
import Canon.Lemmas.FloerLinks.Detection.Tongue.FlipExact

/-!
# Changes inside a window

Let two configurations of sheets with negative sides differ only on some squares and let a window
hold both cubes of every square round their odd vertices.  If the new configuration is exact on
the window and every function constant along the old links in the window, vanishing on the old
negative sides there, can be changed off the other squares to one fitting the changed squares,
then exactness on the cubes passes from the old to the new configuration
(`FloerLinks.Detection.isCubeExact_of_window`): a bump or a shift of a rim only needs its own
small window.
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {lo hi : Vertex} {sheets sheets' : Set Square} {neg neg' : Square → Bool}

open Classical in
/-- **A change inside an exact window keeps exactness.** -/
theorem isCubeExact_of_window (W : Set Vertex) (C : Set Square)
    (hsame : ∀ s : Square, s.IsInner lo hi → s ∉ C →
      (s ∈ sheets' ↔ s ∈ sheets) ∧ (s ∈ sheets → neg' s = neg s))
    (hstar : ∀ s ∈ C, ∀ b, s.IsRowEnd b → ∀ r : Square, r.IsInner lo hi → r.IsRowEnd b →
      ∀ up, r.cubeOn up ∈ W)
    (hnew : ∀ A : Square → ℚ,
      (∀ b : Vertex, b.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi sheets' neg' A u fun s => s.IsRowEnd b) →
      ∃ φ : Vertex → ℚ, IsCubeCoboundary lo hi sheets' neg' A φ fun s => ∀ up, s.cubeOn up ∈ W)
    (hfix : ∀ G : Vertex → ℚ,
      (∀ d d', Relation.ReflTransGen (LinkedIn lo hi sheets W) d d' → G d = G d') →
      (∀ t ∈ sheets, t.IsInner lo hi → (∀ up, t.cubeOn up ∈ W) → G (t.cubeOn (neg t)) = 0) →
        ∃ G' : Vertex → ℚ,
          (∀ s : Square, s.IsInner lo hi → s ∉ C → ∀ up, G' (s.cubeOn up) = G (s.cubeOn up)) ∧
          ∀ s ∈ C, s.IsInner lo hi →
            (s ∉ sheets' → G' (s.cubeOn true) = G' (s.cubeOn false)) ∧
              (s ∈ sheets' → G' (s.cubeOn (neg' s)) = 0))
    (hexact : IsCubeExact lo hi sheets neg) : IsCubeExact lo hi sheets' neg' := by
  intro A hA
  obtain ⟨φ, hφ⟩ := hnew A hA
  choose! u hu using hA
  -- take the window potential off, and forget the changed squares
  set D : Square → ℚ := fun s =>
    if s ∈ sheets' then φ (s.cubeOn (neg' s)) else φ (s.cubeOn true) - φ (s.cubeOn false) with hD
  set B : Square → ℚ := fun s => if s ∈ C then 0 else A s - D s with hB
  have hzero : ∀ s : Square, s.IsInner lo hi → (∀ up, s.cubeOn up ∈ W) → A s - D s = 0 := by
    intro s hs hseen
    obtain ⟨h₁, h₂⟩ := hφ s hs hseen
    by_cases hm : s ∈ sheets' <;> simp [hD, hm, h₁, h₂]
  have hloc : ∀ b : Vertex, b.level % 2 = 1 → ∃ v : Vertex → ℚ,
      IsCubeCoboundary lo hi sheets neg B v fun s => s.IsRowEnd b := by
    intro b hb
    by_cases hC : ∃ s ∈ C, s.IsRowEnd b
    · obtain ⟨s, hsC, hsb⟩ := hC
      refine ⟨fun _ => 0, fun r hr hrb => ?_⟩
      have h0 : B r = 0 := by
        by_cases hrC : r ∈ C
        · simp [hB, hrC]
        · simp only [hB, if_neg hrC]
          exact hzero r hr (hstar s hsC b hsb r hr hrb)
      simp [h0]
    · refine ⟨fun c => u b c - φ c, fun r hr hrb => ?_⟩
      have hrC : r ∉ C := fun h => hC ⟨r, h, hrb⟩
      obtain ⟨h₁, h₂⟩ := hu b hb r hr hrb
      obtain ⟨hiff, hneg⟩ := hsame r hr hrC
      refine ⟨fun hns => ?_, fun hs => ?_⟩
      · have hns' : r ∉ sheets' := fun h => hns (hiff.1 h)
        simp only [hB, hD, if_neg hrC, if_neg hns', h₁ hns']
        ring
      · simp only [hB, hD, if_neg hrC, if_pos (hiff.2 hs), h₂ (hiff.2 hs), hneg hs]
  obtain ⟨G, hG⟩ := hexact B hloc
  -- at the changed squares the old potential vanishes
  have hconst : ∀ {c d}, Relation.ReflTransGen (LinkedIn lo hi sheets W) c d → G c = G d := by
    intro c d h
    induction h with
    | refl => rfl
    | tail _ h ih =>
      obtain ⟨hc, hd, s, hs, hin, up, rfl, rfl⟩ := h
      have hW : ∀ up', s.cubeOn up' ∈ W := fun up' => by
        cases up <;> cases up' <;> first | exact hc | exact hd
      have h0 : B s = 0 := by
        by_cases hsC : s ∈ C
        · simp [hB, hsC]
        · simp only [hB, if_neg hsC]
          exact hzero s hin hW
      have h₁ := (hG s hin trivial).1 hs
      rw [h0] at h₁
      cases up <;> simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> linarith
  obtain ⟨G', hoff, hon⟩ := hfix G (fun _ _ h => hconst h) fun t ht htin htW => by
    rw [← (hG t htin trivial).2 ht]
    by_cases htC : t ∈ C
    · simp [hB, htC]
    · simp only [hB, if_neg htC]
      exact hzero t htin htW
  refine ⟨fun c => G' c + φ c, fun s hs _ => ?_⟩
  by_cases hsC : s ∈ C
  · have h0 := hzero s hs fun up => hstar s hsC _ (Or.inl rfl) s hs (Or.inl rfl) up
    refine ⟨fun hns => ?_, fun hs' => ?_⟩
    · simp only [hD, if_neg hns] at h0
      have := (hon s hsC hs).1 hns
      linarith
    · simp only [hD, if_pos hs'] at h0
      have := (hon s hsC hs).2 hs'
      linarith
  · obtain ⟨hiff, hneg⟩ := hsame s hs hsC
    simp only [hoff s hs hsC]
    refine ⟨fun hns => ?_, fun hs' => ?_⟩
    · have h := (hG s hs trivial).1 fun hh => hns (hiff.2 hh)
      simp only [hB, hD, if_neg hsC, if_neg hns] at h
      linarith
    · have hold' : s ∈ sheets := hiff.1 hs'
      have h := (hG s hs trivial).2 hold'
      simp only [hB, hD, if_neg hsC, if_pos hs'] at h
      rw [hneg hold'] at h ⊢
      linarith

end FloerLinks.Detection
