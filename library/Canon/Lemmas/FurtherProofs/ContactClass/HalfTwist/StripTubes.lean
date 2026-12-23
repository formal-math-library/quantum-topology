/-
The tubes of an open book after a half twist, for strips of the old book.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.ScrewTubes

/-!
# The tubes after a half twist and the old strips

## Main definitions

* `HalfTwist.IsTwistTube`: thin tubes about the new binding for which the old strips have straight
  ends, up to the parameter.

## Main results

* `HalfTwist.IsTwistBox.exists_stripTube`: such tubes exist.
-/

open Set Function Filter Topology FarFloer.Contact
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass.HalfTwist

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M}
  {ε θ : ℝ} {χ a : ℝ → ℝ} {n : ℕ} {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {T : Knot.Tube L}

/-- `T` are thin tubes about the zeros of `F₁`.  The screw `Ψ` is a screw box for them, at whose
strands they are round discs of the radius `δ`, and the strips `F` have straight ends in them, up to
the parameter. -/
structure IsTwistTube (o : Manifold.Orientation (𝓡 3) M) (F₁ : M → ℂ) (ε θ : ℝ) (Ψ : ℝ × ℂ → M)
    {κ : Type*} (F : κ → ℝ × ℝ → M) (T : Knot.Tube L) (l δ : ℝ) : Prop where
  /-- The radius is positive. -/
  pos : 0 < δ
  /-- The tubes are about the zeros of the function. -/
  carrier_eq : L.carrier = {x | F₁ x = 0}
  /-- The tubes are oriented. -/
  preservesOrientation : T.PreservesOrientation o
  /-- The function in the tubes. -/
  exists_apply_eq : ∀ i p, ∃ c : ℝ, 0 < c ∧ pageFunction θ F₁ (T i p) = c • p.2
  /-- The tubes about the strands of the screw. -/
  exists_strand : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ (i : Fin n) (t c : ℝ), 0 < c ∧
    ∀ u ∈ Icc (-(Real.pi + θ) - 3 * ε / 4) (Real.pi - θ + 3 * ε / 4), ∀ w,
      T i (t + c * u, w) = Ψ (screwCoord σ (u, OpenPartialHomeomorph.univBall 0 δ w))
  /-- The screw is a screw box. -/
  isScrewBox : IsScrewBox (pageFunction θ fun x => F₁ x / (‖F₁ x‖ : ℂ)) T Ψ l
    (-(Real.pi + θ) - ε / 2) (Real.pi - θ + ε / 2)
  /-- The strips are straight near the end `1`. -/
  exists_end_one : ∀ i, ∃ (j : Fin n) (t c η : ℝ), 0 < c ∧ 0 < η ∧ η ≤ 1 ∧ ∀ x, 0 ≤ x →
    ∀ u ∈ Icc (-1 : ℝ) 1, F i (1 - endRate η x, u) = T j (t + c * u, ((-x : ℝ) : ℂ))
  /-- The strips are straight near the end `0`. -/
  exists_end_zero : ∀ i, ∃ (j : Fin n) (t c η : ℝ), 0 < c ∧ 0 < η ∧ η ≤ 1 ∧ ∀ x, 0 ≤ x →
    ∀ u ∈ Icc (-1 : ℝ) 1, F i (endRate η x, u) = T j (t - c * u, ((-x : ℝ) : ℂ))

/-- **The tubes after a half twist and the old strips.** -/
theorem IsTwistBox.exists_stripTube [CompactSpace M] [T2Space M] (hΦ : IsTwistBox o s Φ ε)
    (h : IsTwist 1 ε χ a) (hs : IsBookFunction L (fun x => -(Complex.exp (θ * Complex.I) * ρ x)) s)
    (hT : T.PreservesOrientation o)
    (hρ : ∀ i t (w : ℂ), w ≠ 0 → ρ (T i (t, w)) = w / (‖w‖ : ℂ)) {Ψ : ℝ × ℂ → M}
    (hΨ : IsPageScrew o (twist χ a s Φ ε) Φ ε θ Ψ) {κ : Type*} [Finite κ] {δ₁ : ℝ}
    {F : κ → ℝ × ℝ → M} (hF : IsStripSystem ρ T δ₁ F)
    (hdisj : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l < 1) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (δ : ℝ), δ < δ₀ ∧
      IsTwistTube o (twist χ a s Φ ε) ε θ Ψ F T' l δ := by
  choose j₁ t₁ c₁ k₁ hc₁ hk₁ hk₁' he₁ using hF.exists_end_one
  choose j₀ t₀ c₀ k₀ hc₀ hk₀ hk₀' he₀ using hF.exists_end_zero
  have hδ₁ := hF.pos
  have hδ₁' := hF.le_quarter
  let j : κ × Bool → Fin n := fun k => cond k.2 (j₁ k.1) (j₀ k.1)
  let t : κ × Bool → ℝ := fun k => cond k.2 (t₁ k.1) (t₀ k.1)
  let c : κ × Bool → ℝ := fun k => cond k.2 (c₁ k.1) (c₀ k.1)
  -- the ends of the strips
  have hend : ∀ k : κ × Bool, ∀ u ∈ Icc (-1 : ℝ) 1, L (j k) (t k + c k * u) =
      F k.1 (cond k.2 (1, u) (0, -u)) := by
    rintro ⟨i, _ | _⟩ u hu
    · have h1 := he₀ i 0 ⟨le_rfl, hδ₁.le⟩ (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
      rw [mul_zero, neg_zero, Complex.ofReal_zero, T.core, mul_neg, sub_neg_eq_add] at h1
      exact h1.symm
    · have h1 := he₁ i 1 ⟨by linarith, le_rfl⟩ u hu
      rw [sub_self, mul_zero, neg_zero, Complex.ofReal_zero, T.core] at h1
      exact h1.symm
  have hbox : ∀ (b : Bool), ∀ u ∈ Icc (-1 : ℝ) 1, (cond b (1, u) (0, -u) : ℝ × ℝ) ∈
      Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    rintro (_ | _) u hu
    · exact ⟨⟨le_rfl, zero_le_one⟩, neg_le_neg hu.2, neg_le.1 hu.1⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, hu⟩
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ i, δ₂ ≤ k₁ i * δ₁ ∧ δ₂ ≤ k₀ i * δ₁ := by
    rcases isEmpty_or_nonempty κ with h1 | h1
    · exact ⟨1, one_pos, fun i => h1.elim i⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => min (k₁ i) (k₀ i)
      exact ⟨min (k₁ i) (k₀ i) * δ₁, mul_pos (lt_min (hk₁ i) (hk₀ i)) hδ₁, fun i' =>
        ⟨mul_le_mul_of_nonneg_right ((hi i').trans (min_le_left _ _)) hδ₁.le,
          mul_le_mul_of_nonneg_right ((hi i').trans (min_le_right _ _)) hδ₁.le⟩⟩
  have hc : ∀ k, 0 < c k := by
    rintro ⟨i, _ | _⟩
    exacts [hc₀ i, hc₁ i]
  have hinj : ∀ k k', ∀ u ∈ Icc (-1 : ℝ) 1, ∀ v ∈ Icc (-1 : ℝ) 1,
      L (j k) (t k + c k * u) = L (j k') (t k' + c k' * v) → k = k' ∧ u = v := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ u hu v hv h1
    rw [hend _ u hu, hend _ v hv] at h1
    obtain ⟨rfl, h2⟩ := hF.eq_of_apply_eq (hbox b u hu) (hbox b' v hv) h1
    cases b <;> cases b' <;> simp at h2 <;> simp [h2]
  obtain ⟨n', L', T', δ, hδ, hδ', hL', hT', hs', hstrand, hold, hbox'⟩ :=
    hΦ.exists_screwTube h hs hT hρ hΨ hc hinj (fun k u hu => by
      rw [hend k u hu]
      exact hdisj _ _ (hbox _ u hu)) hl0 hl (lt_min hδ₀ hδ₂)
  have hrate : ∀ {k x : ℝ}, 0 < k → δ₂ ≤ k * δ₁ → 0 ≤ x → 0 ≤ endRate (δ / k) x ∧
      endRate (δ / k) x ≤ δ₁ ∧ ((-(k * endRate (δ / k) x) : ℝ) : ℂ) =
        OpenPartialHomeomorph.univBall (0 : ℂ) δ ((-x : ℝ) : ℂ) := fun {k x} hk hk' hx => by
    have h1 : δ / k ≤ δ₁ := by
      rw [div_le_iff₀ hk, mul_comm]
      exact (hδ'.le.trans (min_le_right _ _)).trans hk'
    have h2 := abs_lt.1 (abs_endRate_lt (div_pos hδ hk) x)
    refine ⟨mul_nonneg (div_pos hδ hk).le (div_nonneg hx (Real.sqrt_nonneg _)), by linarith, ?_⟩
    rw [univBall_ofReal hδ, endRate_neg, endRate, endRate, ← mul_assoc, mul_div_cancel₀ _ hk.ne']
  have hle : ∀ {k : ℝ}, 0 < k → δ₂ ≤ k * δ₁ → δ / k ≤ 1 := fun {k} hk hk' => by
    rw [div_le_one hk]
    nlinarith [hδ'.le.trans (min_le_right _ _)]
  refine ⟨n', L', T', δ, hδ'.trans_le (min_le_left _ _), hδ, hL', hT', hs', hstrand, hbox',
    fun i => ?_, fun i => ?_⟩
  · obtain ⟨i', t', c', hc', h1⟩ := hold (i, true)
    refine ⟨i', t', c', δ / k₁ i, hc', div_pos hδ (hk₁ i), hle (hk₁ i) (hδ₂' i).1,
      fun x hx u hu => ?_⟩
    obtain ⟨h2, h3, h4⟩ := hrate (hk₁ i) (hδ₂' i).1 hx
    rw [h1 u hu, he₁ i _ ⟨by linarith, by linarith⟩ u hu, sub_sub_cancel, h4]
    rfl
  · obtain ⟨i', t', c', hc', h1⟩ := hold (i, false)
    refine ⟨i', t', c', δ / k₀ i, hc', div_pos hδ (hk₀ i), hle (hk₀ i) (hδ₂' i).2,
      fun x hx u hu => ?_⟩
    obtain ⟨h2, h3, h4⟩ := hrate (hk₀ i) (hδ₂' i).2 hx
    rw [sub_eq_add_neg, ← mul_neg, h1 (-u) ⟨neg_le_neg hu.2, neg_le.1 hu.1⟩, he₀ i _ ⟨h2, h3⟩ u hu,
      h4, sub_eq_add_neg, ← mul_neg]
    rfl

end FurtherProofs.ContactClass.HalfTwist
