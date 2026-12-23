/-
The signs of both ends of a line, compared with those of other ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairSigns

/-!
# The signs of both ends of a line

Coupled operators become complex linear beside a static partner, and then they have signs. Paths of
limits lead to both ends of a line and to the partner. If these paths have the signs of other ones,
then the latter give the sign of the line.

## Main result

* `FurtherProofs.InstantonKnot.ArePairSigns.exists_isRatioBeside`: **the sign of a line** from the
  signs of other paths.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {𝓛 𝓜 : Type*} {σ : ℝ}
  {hσ : σ * σ = 1} {R : PathOperator H} {R' : PathOperator H'}
  {J C : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')} {β : 𝓛 → H →L[ℝ] H} {β' : 𝓜 → H' →L[ℝ] H'}
  {τ₀ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}
  {τ' : 𝓜 → 𝓜 → BorderFunction (SquarePaths H') (SquarePaths H')}

/-- **The sign of a line** from the signs of other paths. The paths `s` and `t` lead to its ends,
and `q₁` to the partner. They have the same signs as `a`, `b` and `q`. -/
theorem ArePairSigns.exists_isRatioBeside {τ E} (h : ArePairSigns hσ R R' J C β β' τ₀ τ' τ E)
    {x x₁ y y₁ : 𝓛} {m : 𝓜} {s a t b : unitInterval → H →L[ℝ] H}
    {q q₁ : unitInterval → H' →L[ℝ] H'} {B : H' →L[ℝ] H'} (hs : s 0 = β x) (ha : a 0 = β x₁)
    (ht : t 0 = β y) (hb : b 0 = β y₁) (hq : q 0 = β' m) (hq₁ : q₁ 0 = β' m) (hB : q₁ 1 = B)
    (h₁ : ∀ (p p₀ : LimitPath β) (r r₀ : LimitPath β'), p.1 = (x, s) → r.1 = (m, q₁) →
      p₀.1 = (x₁, a) → r₀.1 = (m, q) → ArePartnerPaths R R' J C p.1.2 r.1.2 ∧
        ArePartnerPaths R R' J C p₀.1.2 r₀.1.2 ∧ E p r = E p₀ r₀)
    (h₂ : ∀ (p p₀ : LimitPath β) (r r₀ : LimitPath β'), p.1 = (y, t) → r.1 = (m, q₁) →
      p₀.1 = (y₁, b) → r₀.1 = (m, q) → ArePartnerPaths R R' J C p.1.2 r.1.2 ∧
        ArePartnerPaths R R' J C p₀.1.2 r₀.1.2 ∧ E p r = E p₀ r₀) :
    ∃ p p' r, p.1 = (x₁, a) ∧ p'.1 = (y₁, b) ∧ r.1 = (m, q) ∧
      ArePartnerPaths R R' J C p.1.2 r.1.2 ∧ ArePartnerPaths R R' J C p'.1.2 r.1.2 ∧
      IsRatioBeside σ R R' J C s t B (τ₀ x y) (E p r * E p' r) := by
  obtain ⟨m₁, m₂, m₃⟩ := h₁ ⟨(x, s), hs⟩ ⟨(x₁, a), ha⟩ ⟨(m, q₁), hq₁⟩ ⟨(m, q), hq⟩ rfl rfl rfl rfl
  obtain ⟨n₁, n₂, n₃⟩ := h₂ ⟨(y, t), ht⟩ ⟨(y₁, b), hb⟩ ⟨(m, q₁), hq₁⟩ ⟨(m, q), hq⟩ rfl rfl rfl rfl
  exact ⟨_, _, _, rfl, rfl, rfl, m₂, n₂, m₃ ▸ n₃ ▸ hB ▸ h.isRatioBeside m₁ n₁⟩

end FurtherProofs.InstantonKnot
