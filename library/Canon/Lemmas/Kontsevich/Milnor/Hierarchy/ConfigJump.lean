/-
Places of the feet of a configuration of chords and marks on a string picture, and the move of a
mark along its strand.
-/
import Canon.Lemmas.Kontsevich.Milnor.Hierarchy.ConfigKey

/-!
# Moving a mark of a configuration

The feet of a configuration of chords and marks on a string picture are ordered along the
strands by their places (`StringPicture.cfgKey`).  This file compares places
(`StringPicture.edgeKey_lt_edgeKey`, `StringPicture.edgeKey_le_edgeKey`) and describes the
effect of moving a mark forward along its strand on the value of a linear functional that
vanishes on the diagrams with a component having two legs on `*`
(`StringPicture.apply_cfgClass_move`): the sum, over the feet of the chords that the mark
passes, of the differences of the values on the two diagrams in which the mark stands at the
place of the foot and the foot has been moved to `*`, just after and just before the chord of
the mark (`StringPicture.jumpClass`).
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Invariance Jacobi Jacobi.Forest

namespace StringPicture

variable {m d n : ℕ} (N : StringPicture m)

/-- The height of a point of an edge, counted along the direction of the string: the height on
an ascending edge, its opposite on a descending edge. -/
def along (e : Fin N.c) (t : ℝ) : ℝ := if N.up e then t else -t

variable {N}

/-- The height counted along the direction of the string determines the height. -/
theorem along_injective (e : Fin N.c) : Function.Injective (N.along e) := by
  intro t t' h
  unfold along at h
  split_ifs at h
  · exact h
  · exact neg_injective h

/-- The comparison of two places along the strings: the edges first, then the heights counted
along the direction of the string, then the last entries. -/
theorem edgeKey_lt_edgeKey {e e' : Fin N.c} {t t' : ℝ} {r r' : ℕ} :
    N.edgeKey e t r < N.edgeKey e' t' r' ↔
      e < e' ∨ e = e' ∧ (N.along e t < N.along e' t' ∨ N.along e t = N.along e' t' ∧ r < r') := by
  unfold edgeKey
  rw [Prod.Lex.toLex_lt_toLex]
  dsimp only
  rw [Fin.val_fin_lt, Fin.val_inj, Prod.Lex.toLex_lt_toLex]
  rfl

/-- The comparison of two places along the strings: the edges first, then the heights counted
along the direction of the string, then the last entries. -/
theorem edgeKey_le_edgeKey {e e' : Fin N.c} {t t' : ℝ} {r r' : ℕ} :
    N.edgeKey e t r ≤ N.edgeKey e' t' r' ↔
      e < e' ∨ e = e' ∧ (N.along e t < N.along e' t' ∨ N.along e t = N.along e' t' ∧ r ≤ r') := by
  unfold edgeKey
  rw [Prod.Lex.toLex_le_toLex]
  dsimp only
  rw [Fin.val_fin_lt, Fin.val_inj, Prod.Lex.toLex_le_toLex]
  rfl

/-- Changing the last entries of two places along the strings keeps their comparison, as soon as
the new last entries compare like the old ones when the two places are at one point. -/
theorem edgeKey_le_edgeKey_of {e e' : Fin N.c} {t t' : ℝ} {r r' ρ ρ' : ℕ}
    (h : N.edgeKey e t r ≤ N.edgeKey e' t' r')
    (hρ : e = e' → t = t' → r ≤ r' → ρ ≤ ρ') : N.edgeKey e t ρ ≤ N.edgeKey e' t' ρ' := by
  rw [edgeKey_le_edgeKey] at h ⊢
  rcases h with h | ⟨he, h | ⟨ht, hr⟩⟩
  · exact Or.inl h
  · exact Or.inr ⟨he, Or.inl h⟩
  · subst he
    exact Or.inr ⟨rfl, Or.inr ⟨ht, hρ rfl (along_injective e ht) hr⟩⟩


/-- The place on `*` with the first entry `v`. -/
def starKey (v : ℕ) : ℕ ×ₗ ℝ ×ₗ ℕ := toLex (v, toLex ((0 : ℝ), 0))

variable (N)

/-- The strand of a foot of a chord of the word. -/
@[simp]
theorem cfgSite_inl (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) (j : Fin d)
    (b : Bool) : N.cfgSite w μ (Sum.inl j, b) = Sum.inl (N.strand (N.footEdge w (j, b))) :=
  rfl

/-- The strand of the foot of the chord of a mark at the mark. -/
@[simp]
theorem cfgSite_inr_false (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) (a : Fin n) :
    N.cfgSite w μ (Sum.inr a, false) = Sum.inl (N.strand (μ a).1) :=
  rfl

/-- The second foot of the chord of a mark lies on `*`. -/
@[simp]
theorem cfgSite_inr_true (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) (a : Fin n) :
    N.cfgSite w μ (Sum.inr a, true) = Sum.inr () :=
  rfl

/-- The place of a foot of a chord of the word. -/
@[simp]
theorem cfgKey_inl (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ) (μ : Fin n → Fin N.c × ℝ)
    (j : Fin d) (b : Bool) :
    N.cfgKey w τ μ (Sum.inl j, b) = N.edgeKey (N.footEdge w (j, b)) (τ j) 0 :=
  rfl

/-- The place of the foot of the chord of a mark at the mark. -/
@[simp]
theorem cfgKey_inr_false (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) :
    N.cfgKey w τ μ (Sum.inr a, false) = N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) :=
  rfl

/-- The place on `*` of the second foot of the chord of a mark. -/
@[simp]
theorem cfgKey_inr_true (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) :
    N.cfgKey w τ μ (Sum.inr a, true) = starKey (2 * (a : ℕ) + 1) :=
  rfl

variable {N}

/-- The places on `*` are compared by their first entries. -/
theorem starKey_lt_starKey {v v' : ℕ} : starKey v < starKey v' ↔ v < v' := by
  unfold starKey
  rw [Prod.Lex.toLex_lt_toLex]
  simp

/-- The places on `*` are compared by their first entries. -/
theorem starKey_le_starKey {v v' : ℕ} : starKey v ≤ starKey v' ↔ v ≤ v' := by
  unfold starKey
  rw [Prod.Lex.toLex_le_toLex]
  simp only [le_refl, and_true]
  exact le_iff_lt_or_eq.symm

/-- Different first entries give different places on `*`. -/
theorem starKey_injective : Function.Injective starKey := by
  intro v v' h
  exact le_antisymm (starKey_le_starKey.1 h.le) (starKey_le_starKey.1 h.ge)

/-- Moving a mark along its strand does not change the strands of the feet. -/
theorem cfgSite_update (w : Fin d → Fin N.c × Fin N.c) (μ : Fin n → Fin N.c × ℝ) (a : Fin n)
    {x' : Fin N.c × ℝ} (hs : N.strand x'.1 = N.strand (μ a).1) :
    N.cfgSite w (Function.update μ a x') = N.cfgSite w μ := by
  funext x
  rcases x with ⟨j | a', b⟩
  · rfl
  · cases b
    · rw [cfgSite_inr_false, cfgSite_inr_false]
      by_cases h : a' = a
      · rw [h, Function.update_self, hs]
      · rw [Function.update_of_ne h]
    · rfl

/-- Moving a mark changes the place of its foot only. -/
theorem cfgKey_update (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ) (μ : Fin n → Fin N.c × ℝ)
    (a : Fin n) (x' : Fin N.c × ℝ) :
    N.cfgKey w τ (Function.update μ a x') =
      Function.update (N.cfgKey w τ μ) (Sum.inr a, false) (N.edgeKey x'.1 x'.2 ((a : ℕ) + 1)) := by
  funext x
  rcases x with ⟨j | a', b⟩
  · rw [Function.update_of_ne (by simp)]
    rfl
  · cases b
    · by_cases h : a' = a
      · rw [h, Function.update_self, cfgKey_inr_false, Function.update_self]
      · rw [Function.update_of_ne (by simpa using h), cfgKey_inr_false, cfgKey_inr_false,
          Function.update_of_ne h]
    · rw [Function.update_of_ne (by simp)]
      rfl


variable (N)

/-- The class of the diagram obtained from a configuration when the foot of the mark `a` takes
the place of the foot `b` of a chord of the word, and `b` goes to the place `v` on `*`. -/
def jumpClass (w : Fin d → Fin N.c × Fin N.c) (τ : Fin d → ℝ) (μ : Fin n → Fin N.c × ℝ)
    (a : Fin n) (b : Fin d × Bool) (v : ℕ) : TangleSpace ℂ (starKinds m) :=
  keyedClass ℂ (starKinds m)
    (Function.update (N.cfgSite w μ) (Sum.inl b.1, b.2) (Sum.inr ()))
    (Function.update (Function.update (N.cfgKey w τ μ) (Sum.inr a, false)
      (N.cfgKey w τ μ (Sum.inl b.1, b.2))) (Sum.inl b.1, b.2) (starKey v))

variable {N}

/-- Moving a mark forward along its strand: for a linear functional that vanishes on the
diagrams with a component having two legs on `*`, the value on the class of the configuration
changes by the sum, over the feet `b` of the chords of the word that the mark passes, of the
differences of the values on the two diagrams in which the mark stands at the place of `b` and
`b` has been moved to `*`, just after and just before the chord of the mark. -/
theorem apply_cfgClass_move (ℓ : TangleSpace ℂ (starKinds m) →ₗ[ℂ] ℂ)
    (hℓ : ∀ x ∈ starPart ℂ (starKinds m), ℓ x = 0) {w : Fin d → Fin N.c × Fin N.c}
    (hw : ∀ j, (w j).1 ≠ (w j).2) {τ : Fin d → ℝ} (hτ : Function.Injective τ)
    (μ : Fin n → Fin N.c × ℝ) (a : Fin n) {x' : Fin N.c × ℝ}
    (hs : N.strand x'.1 = N.strand (μ a).1)
    (hlt : N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) < N.edgeKey x'.1 x'.2 ((a : ℕ) + 1)) :
    ℓ (N.cfgClass w τ (Function.update μ a x')) - ℓ (N.cfgClass w τ μ) =
      ∑ b ∈ Finset.univ.filter (fun b : Fin d × Bool =>
          N.strand (N.footEdge w b) = N.strand (μ a).1 ∧
          N.edgeKey (μ a).1 (μ a).2 ((a : ℕ) + 1) < N.edgeKey (N.footEdge w b) (τ b.1) 0 ∧
          N.edgeKey (N.footEdge w b) (τ b.1) 0 < N.edgeKey x'.1 x'.2 ((a : ℕ) + 1)),
        (ℓ (N.jumpClass w τ μ a b (2 * (a : ℕ) + 2)) -
          ℓ (N.jumpClass w τ μ a b (2 * (a : ℕ)))) := by
  classical
  unfold cfgClass
  rw [cfgSite_update w μ a hs, cfgKey_update]
  rw [apply_keyedClass_move (starKinds m) ℓ hℓ (fun _ => Or.inl rfl) (N.keyInj_cfg hw hτ μ)
    (q := (Sum.inr a, false)) (by simp) rfl (c := N.edgeKey x'.1 x'.2 ((a : ℕ) + 1)) hlt ?_
    (cm := starKey (2 * (a : ℕ))) (cp := starKey (2 * (a : ℕ) + 2)) ?_ ?_ ?_ ?_]
  · symm
    refine Finset.sum_bij
      (fun (b : Fin d × Bool) _ => ((Sum.inl b.1, b.2) : (Fin d ⊕ Fin n) × Bool)) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb ⊢
      obtain ⟨-, h1, h2, h3⟩ := hb
      refine ⟨Finset.mem_univ _, ?_, h2, h3, ?_⟩
      · rw [cfgSite_inl, cfgSite_inr_false, h1]
      · cases hb2 : b.2 <;> simp [otherFoot]
    · rintro ⟨j, b⟩ _ ⟨j', b'⟩ _ h
      simpa using h
    · rintro ⟨j | a', b⟩ hb
      · rw [Finset.mem_filter] at hb
        obtain ⟨-, h1, h2, h3, -⟩ := hb
        refine ⟨(j, b), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, h2, h3⟩
        rw [cfgSite_inl, cfgSite_inr_false] at h1
        exact Sum.inl_injective h1
      · exfalso
        rw [Finset.mem_filter] at hb
        obtain ⟨-, h1, -, -, h4⟩ := hb
        cases b
        · exact h4 rfl
        · rw [cfgSite_inr_true, cfgSite_inr_false] at h1
          exact absurd h1 (by simp)
    · intro b _
      rfl
  · -- no foot of the strand has the new key
    rintro ⟨j | a', b⟩ hsx hk
    · rw [cfgKey_inl, edgeKey_eq_iff] at hk
      exact absurd hk.2.2 (by omega)
    · cases b
      · rw [cfgKey_inr_false, edgeKey_eq_iff] at hk
        have haa : a' = a := Fin.ext (by omega)
        subst haa
        obtain ⟨h1, h2, -⟩ := hk
        rw [h1, h2] at hlt
        exact lt_irrefl _ hlt
      · rw [cfgSite_inr_true, cfgSite_inr_false] at hsx
        exact absurd hsx (by simp)
  · change starKey _ < starKey _
    rw [starKey_lt_starKey]
    omega
  · change starKey _ < starKey _
    rw [starKey_lt_starKey]
    omega
  · rintro ⟨j | a', b⟩ hsx hk
    · rw [cfgSite_inl] at hsx
      exact absurd hsx (by simp)
    · cases b
      · rw [cfgSite_inr_false] at hsx
        exact absurd hsx (by simp)
      · change starKey _ < starKey _ at hk
        change starKey _ < starKey _
        rw [starKey_lt_starKey] at hk ⊢
        omega
  · rintro ⟨j | a', b⟩ hsx hk
    · rw [cfgSite_inl] at hsx
      exact absurd hsx (by simp)
    · cases b
      · rw [cfgSite_inr_false] at hsx
        exact absurd hsx (by simp)
      · change starKey _ < starKey _ at hk
        change starKey _ < starKey _
        rw [starKey_lt_starKey] at hk ⊢
        omega

end StringPicture

end Milnor

end Kontsevich

end
