/-
The crossings of the cores of the standard rectangles of a matching.
-/
import Canon.Lemmas.Links2.Proofs.StandardTangle.Push

/-!
# The crossings of the standard rectangles

Seen from above, the cores of two standard rectangles of a matching cross only where both run in
their slabs, so the core of the larger framed point passes over the other one.  This stays true
after a small push.

## Main result

* `Published2.Links.StandardTangle.eventually_height_lt`: after a small push the core of the larger
  framed point still passes over the other one.
-/

open Set Skein Skein.RelKauffmanCylinder
open scoped Manifold ContDiff Topology

namespace Published2.Links.StandardTangle

variable {n : ℕ} {θ : Fin (2 * n) → ℝ} {w : ℝ} (m : Matching n)

/-- Beyond the radius `21 / 32` the core runs along the ray of one of its two framed points. -/
theorem exists_polar (g : Fin (2 * n)) (γ : ℝ → ℝ) {τ : ℝ} (h : τ < -(1 / 32) ∨ 33 / 32 < τ) :
    ∃ f ρ, (f = g ∨ f = m.1 g) ∧ 21 / 32 < ρ ∧
      canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) 0 = ρ * Real.cos (θ f) ∧
      canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) 1 = ρ * Real.sin (θ f) := by
  rcases h with h | h
  · refine ⟨g, 5 / 8 - τ, .inl rfl, by linarith, ?_, ?_⟩ <;>
      simp [canonBand_core_of_le (by linarith : τ ≤ 1 / 4)]
  · refine ⟨m.1 g, τ - 3 / 8, .inr rfl, by linarith, ?_, ?_⟩ <;>
      simp [canonBand_core_of_ge (by linarith : 3 / 4 ≤ τ)]

/-- In its slab the core stays within the radius `21 / 32`. -/
theorem core_sq_add_sq_le (g : Fin (2 * n)) (γ : ℝ → ℝ) {τ : ℝ}
    (h : τ ∈ Icc (-(1 / 32) : ℝ) (33 / 32)) :
    canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) 0 ^ 2 +
      canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) 1 ^ 2 ≤ (21 / 32) ^ 2 := by
  rw [canonBand_core_sq_add_sq]
  refine pow_le_pow_left₀ (add_nonneg (radLow_nonneg _) (radLow_nonneg _)) ?_ 2
  rcases le_total τ (5 / 8) with h' | h'
  · rw [radLow_of_ge (τ := 1 - τ) (by linarith)]
    linarith [radLow_le h', h.1]
  · rw [radLow_of_ge (τ := τ) (by linarith)]
    linarith [radLow_le (τ := 1 - τ) (by linarith), h.2]

/-- Where the core of a rectangle meets the core of another one, seen from above, it runs in its
slab. -/
theorem mem_of_core_eq (hθ : IsStdAngles θ w) {g g' : Fin (2 * n)} (hg : g < m.1 g)
    (hg' : g' < m.1 g') (hne : g ≠ g') (γ γ' : ℝ → ℝ) {τ τ' : ℝ}
    (h0 : canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) 0 =
      canonBand (θ g') (θ (m.1 g')) w n g' γ' (τ', 0) 0)
    (h1 : canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) 1 =
      canonBand (θ g') (θ (m.1 g')) w n g' γ' (τ', 0) 1) :
    τ ∈ Icc (-(1 / 32) : ℝ) (33 / 32) := by
  by_contra hτ
  have hτ : τ < -(1 / 32) ∨ 33 / 32 < τ := by
    rw [mem_Icc, not_and_or, not_le, not_le] at hτ
    exact hτ
  obtain ⟨f, ρ, hf, hρ, e0, e1⟩ := exists_polar (θ := θ) (w := w) m g γ hτ
  have hτ' : τ' < -(1 / 32) ∨ 33 / 32 < τ' := by
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    have h2 := core_sq_add_sq_le (θ := θ) (w := w) m g' γ' h
    rw [← h0, ← h1, e0, e1] at h2
    have h3 : (ρ * Real.cos (θ f)) ^ 2 + (ρ * Real.sin (θ f)) ^ 2 = ρ ^ 2 := by
      linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq (θ f)
    rw [h3] at h2
    nlinarith
  obtain ⟨f', ρ', hf', hρ', e0', e1'⟩ := exists_polar (θ := θ) (w := w) m g' γ' hτ'
  have hd : |θ f - θ f'| < 2 * Real.pi := by
    have := hθ.pos
    rw [abs_lt]
    constructor <;> linarith [hθ.wrap f f', hθ.wrap f' f]
  have hff : f = f' := by
    have h := (polar_inj (by linarith) (by linarith) hd (e0.symm.trans (h0.trans e0'))
      (e1.symm.trans (h1.trans e1'))).2
    by_contra h'
    rcases lt_or_gt_of_ne h' with h' | h'
    · linarith [hθ.gap _ _ h', hθ.pos]
    · linarith [hθ.gap _ _ h', hθ.pos]
  have hmm (i : Fin (2 * n)) : m.1 (m.1 i) = i := by
    simpa using congrArg (fun e : Equiv.Perm (Fin (2 * n)) => e i) m.2.1
  rcases hf with rfl | rfl <;> rcases hf' with rfl | rfl
  · exact hne hff
  · rw [hff, hmm] at hg
    exact lt_asymm hg hg'
  · rw [← hff, hmm] at hg'
    exact lt_asymm hg hg'
  · exact hne (m.1.injective hff)

/-- For `g' < g` the core of the `g`-th framed point passes over that of the `g'`-th one, also after
a small push. -/
theorem eventually_height_lt (hθ : IsStdAngles θ w) {g g' : Fin (2 * n)} (hg : g < m.1 g)
    (hg' : g' < m.1 g') (h : g' < g) (γ γ' : ℝ → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc (-(3 / 8) : ℝ) (11 / 8), ∀ τ' ∈ Icc (-(3 / 8) : ℝ) (11 / 8),
      (canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) + ε • push θ m (canonHeight n g τ)) 0 =
        (canonBand (θ g') (θ (m.1 g')) w n g' γ' (τ', 0) +
          ε • push θ m (canonHeight n g' τ')) 0 →
      (canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) + ε • push θ m (canonHeight n g τ)) 1 =
        (canonBand (θ g') (θ (m.1 g')) w n g' γ' (τ', 0) +
          ε • push θ m (canonHeight n g' τ')) 1 →
      canonHeight n g' τ' < canonHeight n g τ := by
  let X : Fin (2 * n) → (ℝ → ℝ) → ℝ × ℝ → E3 := fun g γ q =>
    canonBand (θ g) (θ (m.1 g)) w n g γ (q.2, 0) + q.1 • push θ m (canonHeight n g q.2)
  have hX (g γ) : Continuous (X g γ) := by
    have h1 : Continuous fun τ => canonBand (θ g) (θ (m.1 g)) w n g γ (τ, 0) := by
      simp only [canonBand_core]
      have := contDiff_radLow.continuous
      have := (contDiff_canonHeight n g).continuous
      fun_prop
    exact (h1.comp continuous_snd).add (continuous_fst.smul
      ((contDiff_push θ m).continuous.comp
        ((contDiff_canonHeight n g).continuous.comp continuous_snd)))
  let K : Set (ℝ × ℝ) := (Icc (-(3 / 8)) (11 / 8) ×ˢ Icc (-(3 / 8)) (11 / 8)) ∩
    {q | canonHeight n g q.1 ≤ canonHeight n g' q.2}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le ((contDiff_canonHeight n g).continuous.comp continuous_fst)
      ((contDiff_canonHeight n g').continuous.comp continuous_snd))
  have hev : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ K,
      ¬ (X g γ (ε, q.1) 0 = X g' γ' (ε, q.2) 0 ∧ X g γ (ε, q.1) 1 = X g' γ' (ε, q.2) 1) := by
    refine hK.eventually_forall_of_forall_eventually fun q hq => ?_
    have c1 (i : Fin 3) : Continuous fun z : ℝ × ℝ × ℝ => X g γ (z.1, z.2.1) i :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp ((hX g γ).comp (by fun_prop))
    have c2 (i : Fin 3) : Continuous fun z : ℝ × ℝ × ℝ => X g' γ' (z.1, z.2.2) i :=
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous.comp ((hX g' γ').comp (by fun_prop))
    refine ((isClosed_eq (c1 0) (c2 0)).inter (isClosed_eq (c1 1) (c2 1))).isOpen_compl.mem_nhds ?_
    rintro ⟨h0, h1⟩
    simp only [X, mem_ofPred_eq, zero_smul, add_zero] at h0 h1
    exact (canonHeight_lt_canonHeight n h
      (mem_of_core_eq m hθ hg' hg h.ne γ' γ h0.symm h1.symm)
      (mem_of_core_eq m hθ hg hg' h.ne' γ γ' h0 h1)).not_ge hq.2
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with ε hε τ hτ τ' hτ' h0 h1
  by_contra h2
  exact hε (τ, τ') ⟨⟨hτ, hτ'⟩, not_lt.1 h2⟩ ⟨h0, h1⟩

end Published2.Links.StandardTangle
