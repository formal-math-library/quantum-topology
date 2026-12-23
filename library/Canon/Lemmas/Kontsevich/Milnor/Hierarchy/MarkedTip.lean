/-
A mark of the Kontsevich integral with marks passes a critical point.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigKey
import Canon.Lemmas.Kontsevich.Milnor.FormBound

/-!
# A mark passes a critical point

In the Kontsevich integral of a string picture with marks (`StringPicture.markedValue`), a mark
that stands at a critical point may be put on either of the two edges of the critical point: the
value of a linear functional that vanishes on the diagrams with a cycle or with a component
having two legs on the extra strand `*` is the same.

Indeed the two configurations differ by moving the foot of the chord of the mark along its
strand, from the end of one edge to the beginning of the next one.  No foot of a chord of the
word lies between these two places, since the chords live at heights strictly inside the
intervals of their edges; the feet of other marks at the critical point may lie between, but
moving past them changes the class by diagrams with a component having two legs on `*`
(`apply_keyedClass_move`).

## Main results

* `StringPicture.apply_cfgClass_update_next`: the class of a configuration, seen through such a
  functional, does not change when a mark at a critical point passes to the next edge.
* `StringPicture.IsCutOff.markedValue_tip`: the same for the Kontsevich integral with marks.
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} {N : StringPicture m}

/-- The class of a configuration, seen through a linear functional that vanishes on the diagrams
with a component having two legs on `*`, does not change when a mark at a critical point passes
from the edge before the critical point to the edge after it.  The chords of the word live at
heights strictly inside the intervals of their edges. -/
theorem apply_cfgClass_update_next (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : Function.Injective τ)
    (halive : ∀ j, N.Alive (w j).1 (τ j) ∧ N.Alive (w j).2 (τ j)) {q : Fin N.c} (hq : N.IsTip q)
    (hup : N.up (N.next q) = !N.up q) (hhi : N.up q = true → N.hi (N.next q) = N.hi q)
    (hlo : N.up q = false → N.lo (N.next q) = N.lo q) (μ : Fin n → Fin N.c × ℝ) (a : Fin n)
    (ha : μ a = (q, N.tipLevel q)) :
    ℓ (N.cfgClass w τ (Function.update μ a (N.next q, N.tipLevel q))) =
      ℓ (N.cfgClass w τ μ) := by
  classical
  set site := N.cfgSite w μ with hsite
  set key := N.cfgKey w τ μ with hkey
  set q₀ : (Fin d ⊕ Fin n) × Bool := (Sum.inr a, false) with hq₀
  set c := N.edgeKey (N.next q) (N.tipLevel q) ((a : ℕ) + 1) with hc
  have hkq₀ : key q₀ = N.edgeKey q (N.tipLevel q) ((a : ℕ) + 1) := by
    change N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) = _
    rw [ha]
  have hsq₀ : site q₀ = Sum.inl (N.strand q) := by
    change Sum.inl (N.strand (μ a).1) = _
    rw [ha]
  -- the configuration after the passage
  have hsite' : N.cfgSite w (Function.update μ a (N.next q, N.tipLevel q)) = site := by
    funext x
    rcases x with ⟨j | a', b⟩
    · rfl
    · cases b
      · by_cases h : a' = a
        · subst h
          change Sum.inl (N.strand (Function.update μ a' (N.next q, N.tipLevel q) a').1) =
            Sum.inl (N.strand (μ a').1)
          rw [Function.update_self, ha, hq.strand_next]
        · change Sum.inl (N.strand (Function.update μ a (N.next q, N.tipLevel q) a').1) =
            Sum.inl (N.strand (μ a').1)
          rw [Function.update_of_ne h]
      · rfl
  have hkey' : N.cfgKey w τ (Function.update μ a (N.next q, N.tipLevel q)) =
      Function.update key q₀ c := by
    funext x
    rcases x with ⟨j | a', b⟩
    · rw [Function.update_of_ne (by simp [hq₀])]
      rfl
    · cases b
      · by_cases h : a' = a
        · subst h
          rw [hq₀, Function.update_self]
          change N.edgeKey (Function.update μ a' (N.next q, N.tipLevel q) a').1
            (Function.update μ a' (N.next q, N.tipLevel q) a').2 ((a' : ℕ) + 1) = c
          rw [Function.update_self]
        · rw [Function.update_of_ne (by simp [hq₀, h])]
          change N.edgeKey (Function.update μ a (N.next q, N.tipLevel q) a').1
            (Function.update μ a (N.next q, N.tipLevel q) a').2 ((a' : ℕ) + 1) =
              N.edgeKey (μ a').1 (μ a').2 ((a' : ℕ) + 1)
          rw [Function.update_of_ne h]
      · rw [Function.update_of_ne (by simp [hq₀])]
        rfl
  have hnext : (N.next q : ℕ) = (q : ℕ) + 1 := hq.val_next
  -- the hypotheses of the move
  have hlt : key q₀ < c := by
    rw [hkq₀, hc, N.edgeKey_lt_iff]
    exact Or.inl (Fin.lt_def.mpr (by omega))
  have hne : ∀ x, site x = site q₀ → key x ≠ c := by
    rintro ⟨j | a', b⟩ hx hk
    · have h := (N.edgeKey_eq_iff.mp hk).2.2
      omega
    · cases b
      · obtain ⟨h1, -, h3⟩ := N.edgeKey_eq_iff.mp hk
        obtain rfl : a' = a := Fin.ext (by omega)
        rw [ha] at h1
        exact hq.next_ne h1.symm
      · rw [hsq₀] at hx
        exact absurd hx (by simp [hsite, cfgSite])
  have hstar : ∀ x, site x = Sum.inr () → ∃ a', x = (Sum.inr a', true) := by
    rintro ⟨j | a', b⟩ hx
    · exact absurd hx (by simp [hsite, cfgSite])
    · cases b
      · exact absurd hx (by simp [hsite, cfgSite])
      · exact ⟨a', rfl⟩
  have hko : key (otherFoot q₀) = toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0)) := rfl
  have hcm : (toLex (2 * (a : ℕ), toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) < key (otherFoot q₀) := by
    rw [hko, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp)
  have hcp : key (otherFoot q₀) < (toLex (2 * (a : ℕ) + 2, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) := by
    rw [hko, Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp)
  have hm : ∀ x, site x = Sum.inr () → key x < key (otherFoot q₀) →
      key x < (toLex (2 * (a : ℕ), toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) := by
    intro x hx hlt'
    obtain ⟨a', rfl⟩ := hstar x hx
    have h1 : 2 * (a' : ℕ) + 1 < 2 * (a : ℕ) + 1 := by
      have h2 : (toLex (2 * (a' : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) <
          toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0)) := hlt'
      simpa [Prod.Lex.toLex_lt_toLex] using h2
    change (toLex (2 * (a' : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) < _
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp only; omega)
  have hp : ∀ x, site x = Sum.inr () → key (otherFoot q₀) < key x →
      (toLex (2 * (a : ℕ) + 2, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) < key x := by
    intro x hx hlt'
    obtain ⟨a', rfl⟩ := hstar x hx
    have h1 : 2 * (a : ℕ) + 1 < 2 * (a' : ℕ) + 1 := by
      have h2 : (toLex (2 * (a : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ) <
          toLex (2 * (a' : ℕ) + 1, toLex ((0 : ℝ), 0)) := hlt'
      simpa [Prod.Lex.toLex_lt_toLex] using h2
    change _ < (toLex (2 * (a' : ℕ) + 1, toLex ((0 : ℝ), 0)) : ℕ ×ₗ ℝ ×ₗ ℕ)
    rw [Prod.Lex.toLex_lt_toLex]
    exact Or.inl (by simp only; omega)
  have hkinj : KeyInj site key := N.keyInj_cfg hw hτ μ
  have hmove := apply_keyedClass_move (starKinds m) ℓ
    (fun x hx => LinearMap.mem_ker.mp (hℓ hx)) (fun _ => Or.inl rfl) hkinj
    (q := q₀) (by rw [hsq₀]; simp) rfl hlt hne hcm hcp hm hp
  -- no foot of a chord of the word stands between the two places
  have hempty : (Finset.univ.filter fun b => site b = site q₀ ∧ key q₀ < key b ∧ key b < c ∧
      site (otherFoot b) ≠ Sum.inr ()) = ∅ := by
    refine Finset.filter_eq_empty_iff.mpr ?_
    rintro ⟨j | a', b⟩ - ⟨hb1, hb2, hb3, hb4⟩
    · have hal : N.Alive (N.footEdge w (j, b)) (τ j) := by
        cases b
        · exact (halive j).1
        · exact (halive j).2
      have hkb : key (Sum.inl j, b) = N.edgeKey (N.footEdge w (j, b)) (τ j) 0 := rfl
      rw [hkq₀, hkb, N.edgeKey_lt_iff] at hb2
      rw [hkb, hc, N.edgeKey_lt_iff] at hb3
      rcases hb2 with hb2 | ⟨hb2, hb2'⟩
      · rcases hb3 with hb3 | ⟨hb3, hb3'⟩
        · rw [Fin.lt_def] at hb2 hb3
          omega
        · rw [hb3] at hal hb3'
          have h1 : N.lo (N.next q) < τ j := hal.1
          have h2 : τ j < N.hi (N.next q) := hal.2
          unfold tipLevel Picture.tipLevel at hb3'
          cases hupq : N.up q
          · rw [hupq] at hup
            rw [hlo hupq] at h1
            simp only [hup, hupq, Bool.not_false, if_true, Bool.false_eq_true, if_false] at hb3'
            rcases hb3' with h | ⟨h, -⟩ <;> linarith
          · rw [hupq] at hup
            rw [hhi hupq] at h2
            simp only [hup, hupq, Bool.not_true, if_true, Bool.false_eq_true, if_false] at hb3'
            rcases hb3' with h | ⟨h, -⟩ <;> linarith
      · rw [← hb2] at hal
        have h1 : N.lo q < τ j := hal.1
        have h2 : τ j < N.hi q := hal.2
        unfold tipLevel Picture.tipLevel at hb2'
        cases hupq : N.up q
        · simp only [hupq, Bool.false_eq_true, if_false] at hb2'
          rcases hb2' with h | ⟨-, h⟩
          · linarith
          · omega
        · simp only [hupq, if_true] at hb2'
          rcases hb2' with h | ⟨-, h⟩
          · linarith
          · omega
    · cases b
      · exact hb4 rfl
      · rw [hsq₀] at hb1
        exact absurd hb1 (by simp [hsite, cfgSite])
  rw [hempty, Finset.sum_empty] at hmove
  unfold cfgClass
  rw [hsite', hkey']
  exact sub_eq_zero.mp hmove

/-- **A mark at a critical point may be put on either of its two edges.**  The Kontsevich
integral with marks, seen through a linear functional that vanishes on the diagrams with a
component having two legs on `*`, does not change when a mark at the critical point number `q`
passes from the edge `q` to the next edge. -/
theorem IsCutOff.markedValue_tip (hN : N.IsCutOff) (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (hℓ : starPart ℂ (starKinds m) ≤ LinearMap.ker ℓ) (d : ℕ) (μ₁ μ₂ : List (Fin N.c × ℝ))
    {q : Fin N.c} (hq : N.IsTip q) :
    N.markedValue ℓ d (μ₁ ++ (N.next q, N.tipLevel q) :: μ₂) =
      N.markedValue ℓ d (μ₁ ++ (q, N.tipLevel q) :: μ₂) :=
  N.markedValue_append_cons_congr ℓ d μ₁ μ₂ _ _ fun _ _ hw hτ hal =>
    apply_cfgClass_update_next ℓ hℓ (fun j => (hw j).ne) hτ.injective hal hq (hN.up_next q hq)
      (hN.hi_next q hq) (hN.lo_next q hq) _ _ (by simp)

end StringPicture

end Milnor

end Kontsevich

end
