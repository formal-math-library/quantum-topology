/-
Potentials of cocycles off a set that is looked at from above and from below.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CosetPotential
import Mathlib.Analysis.Complex.Basic

/-!
# Looking at a set from above and from below

Points of space and time have a place in the complex plane, a height and a time.  Off a set whose
heights are bounded, a cocycle has a potential on the points above which there is nothing and one on
the points below which there is nothing.  Over a place with nothing above or below, the quotient of
the two is the value of the vertical line there: the region values of a link diagram.  At a crossing
the four values satisfy the relation of the group of the link.

## Main definitions and results

* `FurtherProofs.HaydenSundberg.freeAbove`, `freeBelow`: points with nothing above, or below.
* `FurtherProofs.HaydenSundberg.exists_isPotentialMod_freeAbove`, `..._freeBelow`.
* `FurtherProofs.HaydenSundberg.lineValue`, `lineValue_eq`: the value of a vertical line.
* `FurtherProofs.HaydenSundberg.lineValue_relation`: the relation at a crossing.
-/

open Set Topology VanKampen Function

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {T : Set (ℂ × ℝ × ℝ)} {H : Type} [Group H]
  {Φ : ∀ a b : ℂ × ℝ × ℝ, Path a b → H} {φ ψ : ℂ × ℝ × ℝ → H}

/-- The points with no point of the set at or above them at the same time. -/
def freeAbove (T : Set (ℂ × ℝ × ℝ)) : Set (ℂ × ℝ × ℝ) :=
  {p | ∀ h, p.2.1 ≤ h → (p.1, h, p.2.2) ∉ T}

/-- The points with no point of the set at or below them at the same time. -/
def freeBelow (T : Set (ℂ × ℝ × ℝ)) : Set (ℂ × ℝ × ℝ) :=
  {p | ∀ h, h ≤ p.2.1 → (p.1, h, p.2.2) ∉ T}

/-- The motion of all points vertically to the heights which a function gives. -/
def vertically (r : ℝ → ℝ) (p : ℂ × ℝ × ℝ) (u : ℝ) : ℂ × ℝ × ℝ :=
  (p.1, p.2.1 + u * (r p.2.1 - p.2.1), p.2.2)

theorem continuous_vertically {r : ℝ → ℝ} (hr : Continuous r) :
    Continuous (uncurry (vertically r)) := by
  simp only [vertically, uncurry_def]
  fun_prop

/-- The points that the vertical motion keeps off the set. -/
theorem mem_keptIn_vertically_iff {r : ℝ → ℝ} {p : ℂ × ℝ × ℝ} :
    p ∈ keptIn (vertically r) Tᶜ ↔ ∀ h ∈ uIcc p.2.1 (r p.2.1), (p.1, h, p.2.2) ∉ T := by
  rw [← segment_eq_uIcc, segment_eq_image', forall_mem_image]
  rfl

/-- The points with nothing above are those that move freely above all heights. -/
theorem freeAbove_eq {M : ℝ} (hM : ∀ p ∈ T, p.2.1 < M) :
    freeAbove T = keptIn (vertically fun h => max h M) Tᶜ := by
  ext p
  rw [mem_keptIn_vertically_iff, uIcc_of_le (le_max_left _ _)]
  exact ⟨fun hp h hh => hp h hh.1, fun hp h hh hm => hp h ⟨hh, le_max_of_le_right (hM _ hm).le⟩ hm⟩

/-- The points with nothing below are those that move freely below all heights. -/
theorem freeBelow_eq {M : ℝ} (hM : ∀ p ∈ T, M < p.2.1) :
    freeBelow T = keptIn (vertically fun h => min h M) Tᶜ := by
  ext p
  rw [mem_keptIn_vertically_iff, uIcc_of_ge (min_le_left _ _)]
  exact ⟨fun hp h hh => hp h hh.2, fun hp h hh hm => hp h ⟨min_le_of_right_le (hM _ hm).le, hh⟩ hm⟩

/-- A cocycle has a potential on the points that move vertically to a convex set of heights which
the set does not have. -/
theorem exists_isPotentialMod_vertically (hΦ : IsCocycleOn Tᶜ Φ) {J : Set ℝ} (hJ : Convex ℝ J)
    (hT : ∀ p ∈ T, p.2.1 ∉ J) {r : ℝ → ℝ} (hr : Continuous r) (hrJ : ∀ h, r h ∈ J) :
    ∃ φ, IsPotentialMod Φ ⊥ (keptIn (vertically r) Tᶜ) φ := by
  obtain ⟨φ, hφ⟩ := hΦ.exists_isPotentialMod_convex (K := {p : ℂ × ℝ × ℝ | p.2.1 ∈ J})
    (hJ.is_linear_preimage (f := fun p : ℂ × ℝ × ℝ => p.2.1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩)
    fun p hp h => hT p h hp
  obtain ⟨ψ, hψ, -⟩ := hφ.exists_push hΦ (W := keptIn (vertically r) Tᶜ)
    (continuous_vertically hr).continuousOn (fun p hp => hp) (fun p _ => by simp [vertically])
    fun p _ => by simpa [vertically] using hrJ p.2.1
  exact ⟨ψ, hψ⟩

/-- The potential of the view from above. -/
theorem exists_isPotentialMod_freeAbove (hΦ : IsCocycleOn Tᶜ Φ) {M : ℝ}
    (hM : ∀ p ∈ T, p.2.1 < M) : ∃ φ, IsPotentialMod Φ ⊥ (freeAbove T) φ :=
  freeAbove_eq hM ▸ exists_isPotentialMod_vertically hΦ (convex_Ici M)
    (fun p hp h => (hM p hp).not_ge h) (by fun_prop) fun h => le_max_right h M

/-- The potential of the view from below. -/
theorem exists_isPotentialMod_freeBelow (hΦ : IsCocycleOn Tᶜ Φ) {M : ℝ}
    (hM : ∀ p ∈ T, M < p.2.1) : ∃ φ, IsPotentialMod Φ ⊥ (freeBelow T) φ :=
  freeBelow_eq hM ▸ exists_isPotentialMod_vertically hΦ (convex_Iic M)
    (fun p hp h => (hM p hp).not_ge h) (by fun_prop) fun h => min_le_right h M

/-- The value of the vertical line over a place at a time: the quotient of the two potentials. -/
def lineValue (φ ψ : ℂ × ℝ × ℝ → H) (q : ℂ × ℝ) : H := φ (q.1, 0, q.2) * (ψ (q.1, 0, q.2))⁻¹

/-- The places and times of the vertical lines that miss the set. -/
def freeLines (T : Set (ℂ × ℝ × ℝ)) : Set (ℂ × ℝ) := {q | ∀ h, (q.1, h, q.2) ∉ T}

/-- The value of a vertical line is read off at every height. -/
theorem lineValue_eq (hφ : IsPotentialMod Φ ⊥ (freeAbove T) φ)
    (hψ : IsPotentialMod Φ ⊥ (freeBelow T) ψ) {q : ℂ × ℝ} (hq : q ∈ freeLines T) (h : ℝ) :
    φ (q.1, h, q.2) * (ψ (q.1, h, q.2))⁻¹ = lineValue φ ψ q := by
  refine (hψ.mono inter_subset_right).mul_inv_eq (hφ.mono inter_subset_left)
    (JoinedIn.ofLine (f := fun u => (q.1, h + u * (0 - h), q.2)) (by fun_prop) (by simp) (by simp)
      ?_)
  rintro _ ⟨u, -, rfl⟩
  exact ⟨fun h' _ => hq h', fun h' _ => hq h'⟩

/-- The value of a vertical line that moves off the set does not change. -/
theorem lineValue_eq_of_joinedIn (hφ : IsPotentialMod Φ ⊥ (freeAbove T) φ)
    (hψ : IsPotentialMod Φ ⊥ (freeBelow T) ψ) {q q' : ℂ × ℝ} (hq : JoinedIn (freeLines T) q q') :
    lineValue φ ψ q = lineValue φ ψ q' := by
  refine (hψ.mono inter_subset_right).mul_inv_eq (hφ.mono inter_subset_left)
    ((hq.map (f := fun q => (q.1, (0 : ℝ), q.2)) (by fun_prop)).mono ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨fun h _ => hq h, fun h _ => hq h⟩

/-- **The relation at a crossing.**  A parallelogram at one height misses the set; above two of its
sides, and below the two others, there is nothing.  Then the values of the lines through its four
corners satisfy the relation of the regions at a crossing. -/
theorem lineValue_relation (hΦ : IsCocycleOn Tᶜ Φ) (hφ : IsPotentialMod Φ ⊥ (freeAbove T) φ)
    (hψ : IsPotentialMod Φ ⊥ (freeBelow T) ψ) {x u v : ℂ} {h t : ℝ}
    (hT : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b ∈ Icc (-1 : ℝ) 1, (x + a * u + b * v, h, t) ∉ T)
    (ha : ∀ a : ℝ, (a = 1 ∨ a = -1) → ∀ b ∈ Icc (-1 : ℝ) 1,
      (x + a * u + b * v, h, t) ∈ freeAbove T)
    (hb : ∀ a ∈ Icc (-1 : ℝ) 1, ∀ b : ℝ, (b = 1 ∨ b = -1) →
      (x + a * u + b * v, h, t) ∈ freeBelow T) :
    lineValue φ ψ (x + u + v, t) * (lineValue φ ψ (x - u + v, t))⁻¹ =
      lineValue φ ψ (x + u - v, t) * (lineValue φ ψ (x - u - v, t))⁻¹ := by
  set P : ℝ × ℝ → ℂ × ℝ × ℝ := fun q => (x + q.1 * u + q.2 * v, h, t) with hP
  have hPc : Continuous P := by fun_prop
  set S : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  have hI : ∀ a : ℝ, (a = 1 ∨ a = -1) → a ∈ Icc (-1 : ℝ) 1 := by
    rintro _ (rfl | rfl) <;> norm_num
  obtain ⟨χ, hχ⟩ := (hΦ.comap hPc).exists_isPotentialMod_convex (K := S)
    ((convex_Icc _ _).prod (convex_Icc _ _)) fun q hq => hT _ hq.1 _ hq.2
  -- along the sides
  have hside : ∀ a : ℝ, (a = 1 ∨ a = -1) →
      φ (P (a, 1)) * (χ (a, 1))⁻¹ = φ (P (a, -1)) * (χ (a, -1))⁻¹ := fun a ha' =>
    (hχ.mono inter_subset_left).mul_inv_eq ((hφ.comap hPc).mono inter_subset_right)
      (JoinedIn.of_segment_subset <|
        (((convex_singleton a).prod (convex_Icc (-1) 1)).segment_subset (x := (a, 1)) (y := (a, -1))
          ⟨rfl, hI 1 (.inl rfl)⟩ ⟨rfl, hI (-1) (.inr rfl)⟩).trans <| by
            rintro ⟨_, b⟩ ⟨rfl, hb'⟩
            exact ⟨⟨hI _ ha', hb'⟩, ha _ ha' b hb'⟩)
  have hside' : ∀ b : ℝ, (b = 1 ∨ b = -1) →
      ψ (P (1, b)) * (χ (1, b))⁻¹ = ψ (P (-1, b)) * (χ (-1, b))⁻¹ := fun b hb' =>
    (hχ.mono inter_subset_left).mul_inv_eq ((hψ.comap hPc).mono inter_subset_right)
      (JoinedIn.of_segment_subset <|
        (((convex_Icc (-1) 1).prod (convex_singleton b)).segment_subset (x := (1, b)) (y := (-1, b))
          ⟨hI 1 (.inl rfl), rfl⟩ ⟨hI (-1) (.inr rfl), rfl⟩).trans <| by
            rintro ⟨a, _⟩ ⟨ha', rfl⟩
            exact ⟨⟨ha', hI _ hb'⟩, hb a ha' _ hb'⟩)
  -- at the corners
  have hcorner : ∀ a b : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) →
      lineValue φ ψ (x + a * u + b * v, t) = φ (P (a, b)) * (ψ (P (a, b)))⁻¹ :=
    fun a b ha' hb' => (lineValue_eq hφ hψ (fun h' => by
      rcases le_total h h' with h1 | h1
      · exact ha a ha' b (hI b hb') h' h1
      · exact hb a (hI a ha') b hb' h' h1) h).symm
  have key : ∀ {p p' q q' c c' : H}, q * c⁻¹ = q' * c'⁻¹ →
      p * q⁻¹ * (p' * q'⁻¹)⁻¹ = p * c⁻¹ * (p' * c'⁻¹)⁻¹ := by
    intro p p' q q' c c' h1
    obtain rfl : q' = q * c⁻¹ * c' := by rw [h1, inv_mul_cancel_right]
    group
  have h11 := hcorner 1 1 (.inl rfl) (.inl rfl)
  have hm1 := hcorner (-1) 1 (.inr rfl) (.inl rfl)
  have h1m := hcorner 1 (-1) (.inl rfl) (.inr rfl)
  have hmm := hcorner (-1) (-1) (.inr rfl) (.inr rfl)
  push_cast at h11 hm1 h1m hmm
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h11 hm1 h1m hmm
  rw [h11, hm1, h1m, hmm, key (hside' 1 (.inl rfl)), key (hside' (-1) (.inr rfl)),
    hside 1 (.inl rfl), hside (-1) (.inr rfl)]

end FurtherProofs.HaydenSundberg

end
