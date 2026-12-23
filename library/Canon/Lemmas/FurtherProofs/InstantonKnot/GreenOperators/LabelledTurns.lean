/-
Whole turns of labelled paths of limits, and the signs of pairs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPartners
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.WholeTurns

/-!
# Whole turns of labelled paths

Operators over a line stand beside operators like adjoint ones. The paths of their limits belong to
labels, and each label may be turned a number of times. If the turns move the first operators only,
and if they keep the signs of these, then each turn changes the signs of all pairs by the same sign.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_forall_labelled`: **one sign for each whole
  turn** of labelled paths.
-/

open ContinuousLinearMap (adjoint)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H K H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] [NormedAddCommGroup H']
  [InnerProductSpace ℝ H'] [CompleteSpace H'] {X 𝓛 𝓣 𝓜 : Type*} {R₁ : PathOperator H}
  {R₂ : PathOperator K} {R' : PathOperator H'} {β₁ : 𝓛 → H →L[ℝ] H} {β₂ : 𝓣 → K →L[ℝ] K}
  {β' : 𝓜 → H' →L[ℝ] H'}
  {J C : WithLp 2 (WithLp 2 (H × K) × H') →L[ℝ] WithLp 2 (WithLp 2 (H × K) × H')}
  {σ₁ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {σ₂ : 𝓣 → 𝓣 → BorderFunction (SquarePaths K) (SquarePaths K)}
  {τ₀ : 𝓛 × 𝓣 → 𝓛 × 𝓣 → BorderFunction (SquarePaths (WithLp 2 (H × K)))
    (SquarePaths (WithLp 2 (H × K)))}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}
  {τ : (𝓛 × 𝓣) × 𝓜 → (𝓛 × 𝓣) × 𝓜 → BorderFunction
    (SquarePaths (WithLp 2 (WithLp 2 (H × K) × H')))
      (SquarePaths (WithLp 2 (WithLp 2 (H × K) × H')))}
  {E : LimitPath (fun l : 𝓛 × 𝓣 => termSum (β₁ l.1) (adjoint (β₂ l.2))) → LimitPath β' → ℤ}

/-- **One sign for each whole turn** of labelled paths. A path `a` of limits with `p x k a` belongs
to `x`, with `k` turns. -/
theorem ArePairSigns.exists_forall_labelled (h : ArePairSigns (one_mul (1 : ℝ))
      (greenSum R₁ (adjoint R₂)) R' J C (fun l : 𝓛 × 𝓣 => termSum (β₁ l.1) (adjoint (β₂ l.2))) β' τ₀
        τ' τ E)
    (hs : AreAdjointSums (one_mul (1 : ℝ)) R₁ R₂ (fun l : 𝓛 × 𝓣 => β₁ l.1) (fun l => β₂ l.2)
      (fun l m => σ₁ l.1 m.1) (fun l m => σ₂ l.2 m.2) τ₀)
    (hR : Function.Injective (greenSum (greenSum R₁ (adjoint R₂)) R'))
    (hRd : DenseRange (greenSum (greenSum R₁ (adjoint R₂)) R')) {g c : ℤ → H →L[ℝ] H}
    (hg : ∀ j, IsTurn R₁ (.const ℝ (g j)) (.const ℝ (c j)))
    (hgJ : ∀ j, J ∘L termSum (termSum (g j) (.id ℝ K)) (.id ℝ H') =
      termSum (termSum (g j) (.id ℝ K)) (.id ℝ H') ∘L J) {n₀ : ℕ}
    {p : X → ℤ → LimitPath (fun l : 𝓛 × 𝓣 => termSum (β₁ l.1) (adjoint (β₂ l.2))) → Prop}
    (hn : ∀ {x k a}, p x k a → |k| ≤ n₀) (hu : ∀ {x k a b}, p x k a → p x k b → a = b)
    (ht : ∀ {x k a} (j : ℤ), p x k a → |j + k| ≤ n₀ → ∃ b, p x (j + k) b ∧ b.1.1.2 = a.1.1.2 ∧
      g j ∘L β₁ b.1.1.1 = c j + β₁ a.1.1.1 ∘L g j ∧ ∀ z, termSum (g j) (.id ℝ K) ∘L b.1.2 z =
        termSum (c j) 0 + a.1.2 z ∘L termSum (g j) (.id ℝ K))
    (hσ : ∀ {x y k m a a' b b'}, p x k a → p x (1 + k) a' → p y m b → p y (1 + m) b' →
      g 1 ∘L β₁ a'.1.1.1 = c 1 + β₁ a.1.1.1 ∘L g 1 → g 1 ∘L β₁ b'.1.1.1 = c 1 + β₁ b.1.1.1 ∘L g 1 →
      KeepsGreenSigns 1 R₁ (g 1) (c 1) (β₁ a'.1.1.1) (β₁ b'.1.1.1) (σ₁ a'.1.1.1 b'.1.1.1)
        (σ₁ a.1.1.1 b.1.1.1)) :
    ∃ χ : ℤˣ, ∀ {x k a₀ a i}, p x 0 a₀ → p x k a →
      ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C a.1.2 i.1.2 →
        ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C a₀.1.2 i.1.2 ∧
          E a i = (χ ^ k : ℤˣ) * E a₀ i := by
  let ι := {w : X × LimitPath β' // ∃ k a, p w.1 k a ∧
    ArePartnerPaths (greenSum R₁ (adjoint R₂)) R' J C a.1.2 w.2.1.2}
  have h1 (w : ι) (k : ℤ) : ∃ a, |k| ≤ n₀ → p w.1.1 k a := by
    obtain ⟨k₀, a, ha, -⟩ := w.2
    by_cases hk : |k| ≤ n₀
    · obtain ⟨b, hb, -⟩ := ht (k - k₀) ha (by rwa [sub_add_cancel])
      rw [sub_add_cancel] at hb
      exact ⟨b, fun _ => hb⟩
    · exact ⟨a, fun h => (hk h).elim⟩
  choose x hx using h1
  have h2 (w : ι) (j k : ℤ) (hk : |k| ≤ n₀) (hjk : |j + k| ≤ n₀) :
      (x w (j + k)).1.1.2 = (x w k).1.1.2 ∧
        g j ∘L β₁ (x w (j + k)).1.1.1 = c j + β₁ (x w k).1.1.1 ∘L g j ∧
          ∀ z, termSum (g j) (.id ℝ K) ∘L (x w (j + k)).1.2 z =
            termSum (c j) 0 + (x w k).1.2 z ∘L termSum (g j) (.id ℝ K) := by
    obtain ⟨b, hb, h3⟩ := ht j (hx w k hk) hjk
    rwa [hu hb (hx w (j + k) hjk)] at h3
  obtain ⟨χ, hχ⟩ := h.exists_forall_eq_zpow_mul hR hRd (n₀ := n₀)
    (g := fun j => termSum (g j) (.id ℝ K)) (c := fun j => termSum (c j) 0)
    (fun j => (hg j).sum (isTurn_id _)) hgJ (x := x) (i := fun w => w.1.2) (fun w => by
      obtain ⟨k, a, ha, h3⟩ := w.2
      exact ⟨k, hn ha, hu ha (hx w k (hn ha)) ▸ h3⟩) (fun w j k hk hjk => (h2 w j k hk hjk).2.2)
    fun w w' k m hk hk' hm hm' => hs.keepsGreenSigns (hg 1) (h2 w 1 k hk hk').2.1
      (h2 w' 1 m hm hm').2.1 (congrArg β₂ (h2 w 1 k hk hk').1.symm)
      (congrArg β₂ (h2 w' 1 m hm hm').1.symm)
      (hσ (hx w k hk) (hx w _ hk') (hx w' m hm) (hx w' _ hm') (h2 w 1 k hk hk').2.1
        (h2 w' 1 m hm hm').2.1) (by
        dsimp only
        rw [(h2 w 1 k hk hk').1, (h2 w' 1 m hm hm').1])
  refine ⟨χ, fun {y k a₀ a i} h₀ ha hai => ⟨?_, ?_⟩⟩
  · obtain ⟨b, hb, -, -, h3⟩ := ht k h₀ (by rw [add_zero]; exact hn ha)
    rw [add_zero] at hb
    rw [hu hb ha] at h3
    exact hai.turned ((hg k).sum (isTurn_id _)) hR h.isComplexFor (hgJ k) h3
  · have h3 := hχ ⟨(y, i), k, a, ha, hai⟩ k (hn ha)
    rwa [hu (hx _ k (hn ha)) ha, hu (hx _ 0 (hn h₀)) h₀] at h3

end FurtherProofs.InstantonKnot
