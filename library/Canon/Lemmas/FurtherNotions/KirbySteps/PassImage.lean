/-
Standard forms in which a strand passes in front of a foot, or behind it.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.Pass

/-!
# A strand in front of a foot and behind it

Two framed tangles above standing 1-handles differ in one strand, which passes in front of the legs
on a foot in the first one and behind them in the second.  The relative 2-handlebodies built from
them are isotopic.

## Main results

* `FurtherNotions.RelativeHandlebody.Handlebody.IsBuiltFrom.exists_pass`
-/

open Set Function Metric TangleB FurtherNotions.KirbySteps
open FarFloer.HaydenSundberg (hump_nonneg hump_le_one)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

/-- The framing of a strand with the blackboard framing which passes the legs over `x₀`, with the
abscissa `x z` at the height `z` between `a` and `b`: in front of them for `σ = -1`, behind them for
`σ = 1`. -/
def passFrames (x₀ : ℝ) (x : ℝ → ℝ) (a b σ : ℝ) : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ z ∈ Icc a b, q = ((x z, σ * passDepth x₀ (x z), z), (0, -1, 0))}

/-- The isotopy under the foot with the number `N` of a strand at the heights between `a` and `b` in
the box of the framed tangle. -/
def passFoot (N : ℕ) (a b η : ℝ) : ℝ → Space → Space :=
  passUnder (N + 1 / 2) (passHeight (1 + a) (1 + b) η) (a + 15 / 16)

/-- The cut-off of this isotopy: it is zero at the points that do not move. -/
def footCut (N : ℕ) (a b η : ℝ) (p : Space) : ℝ :=
  passDepth (N + 1 / 2) (p 0) *
    passHeight (1 + a) (1 + b) η (p 2 + (a + 15 / 16) * liftRadius (axisDist (N + 1 / 2) p))

variable {s t m a' c' a₁ c₁ : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a' c'} {S' : FramedTangleB a₁ c₁}
  {a b η ε : ℝ} {N : ℕ} {p : Space}

/-- The cut-off is zero at the points far from the foot. -/
theorem footCut_of_far (h : 7 / 16 ≤ |p 0 - (N + 1 / 2)|) : footCut N a b η p = 0 := by
  rw [footCut, passDepth_of_ge _ h, zero_mul]

/-- The cut-off is zero at the points above the passing strand. -/
theorem footCut_of_ge (hη : 0 < η) (ha : 0 ≤ a) (h : 1 + b + η ≤ p 2) : footCut N a b η p = 0 := by
  have h1 : 0 ≤ (a + 15 / 16) * liftRadius (axisDist (N + 1 / 2) p) :=
    mul_nonneg (by linarith) (hump_nonneg _ _ _)
  rw [footCut, passHeight_of_ge hη (by linarith), mul_zero]

/-- The cut-off is zero near the axis of the foot, from the height `1 / 4` on. -/
theorem footCut_of_near (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hab : b ≤ a + 1 / 8)
    (h : axisDist (N + 1 / 2) p ≤ 1 / 16) (hp : 1 / 4 ≤ p 2) : footCut N a b η p = 0 := by
  rw [footCut, passHeight_of_ge hη (by rw [liftRadius_of_le h]; linarith), mul_zero]

/-- The cut-off is zero on the floor and below it. -/
theorem footCut_of_le (ha : 0 ≤ a) (hp : p 2 ≤ 0) : footCut N a b η p = 0 := by
  have h := mul_le_mul_of_nonneg_left (hump_le_one (1 / 16) (25 / 256) (axisDist (N + 1 / 2) p))
    (show 0 ≤ a + 15 / 16 by linarith)
  rw [footCut, passHeight_of_le (by rw [liftRadius]; linarith), mul_zero]

/-- A point at which the cut-off is zero does not move. -/
theorem passFoot_of_footCut_eq_zero (u : ℝ) (h : footCut N a b η p = 0) :
    passFoot N a b η u p = p :=
  passUnder_of_eq_zero _ u h

/-- The isotopy under a standing foot is an isotopy of the front face. -/
theorem isFaceIsotopy_passFoot (hN : 2 * s ≤ N) (ha : 0 ≤ a) (hη : 0 < η) {h : ℝ}
    (hb : 2 + b + η ≤ h) : Handlebody.IsFaceIsotopy s t h h (passFoot N a b η) := by
  refine isFaceIsotopy_passUnder _ (contDiff_passHeight _ _ _)
    (fun p hp => show footCut N a b η p = 0 from ?_) fun p hp => show footCut N a b η p = 0 from ?_
  · obtain hp | ⟨_, ⟨i, hi, rfl⟩, d, v, hv, rfl⟩ := hp
    · exact footCut_of_le ha hp
    · have h1 := one_sub_le_abs (N := N) (by cases d <;> simp <;> omega)
        (abs_standardFoot_sub_le i 0 d hv).1
      exact footCut_of_far (by linarith)
  · obtain hp | ⟨_, ⟨i, hi, rfl⟩, d, v, hv, rfl⟩ := hp
    · have hp : h ≤ p 2 := hp
      exact footCut_of_ge hη ha (by linarith)
    · have h1 := abs_le.1 (abs_standardFoot_sub_le i h d hv).2
      exact footCut_of_ge hη ha (by linarith)

/-- The standing feet do not move. -/
theorem passFoot_standardFoot (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hab : b ≤ a + 1 / 8) (i : ℕ)
    (d : Bool) {v : Space} (hv : v ∈ closedBall (0 : Space) 2) :
    passFoot N a b η 1 (standardFoot i (1 / 2) d v) = standardFoot i (1 / 2) d v := by
  obtain ⟨h0, h2⟩ := abs_standardFoot_sub_le i (1 / 2) d hv
  refine passFoot_of_footCut_eq_zero 1 ?_
  by_cases hN : 2 * i + d.toNat = N
  · have hr : axisDist (N + 1 / 2) (standardFoot i (1 / 2) d v) = (v 0 ^ 2 + v 1 ^ 2) / 64 := by
      rw [axisDist, standardFoot_apply_zero, hN, add_sub_cancel_left]
      cases d <;> simp [standardFoot] <;> ring
    have hv' := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three] at hv'
    rw [mem_closedBall_zero_iff] at hv
    exact footCut_of_near hη hη1 hab (by rw [hr]; nlinarith [norm_nonneg v, sq_nonneg (v 2)])
      (by linarith [(abs_le.1 h2).1])
  · exact footCut_of_far (by linarith [one_sub_le_abs hN h0])

/-- The legs up to the height `1` do not move. -/
theorem passFoot_of_mem_lowerLegs (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hab : b ≤ a + 1 / 8)
    (hN : 2 * s ≤ N) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 16) (hp : p ∈ lowerLegs s m k ε) :
    passFoot N a b η 1 p = p := by
  obtain ⟨h1, h2, M, hM, hp2⟩ := exists_of_mem_lowerLegs hε0 hp
  refine passFoot_of_footCut_eq_zero 1 ?_
  by_cases hMN : M = N
  · subst hMN
    refine footCut_of_near hη hη1 hab ?_ (by linarith [hp2 hN])
    rw [axisDist, ← sq_abs, ← sq_abs (p 1)]
    nlinarith [abs_nonneg (p 1), abs_nonneg (p 0 - (M + 1 / 2))]
  · exact footCut_of_far (by linarith [one_sub_le_abs hMN hM])

/-- **A strand goes from the front of a foot to its back.** -/
theorem Handlebody.IsBuiltFrom.exists_pass {W : Handlebody s t} (hW : W.IsBuiltFrom m k S)
    (hS : IsThin ε S) (hε : ε ≤ 1 / 16)
    (htr : W.trace = (W.region.outside : Set Space) ∩
      (lowerLegs s m k ε ∪ raise 1 '' ribbon ε S ∪ upperLegs t W.height ε))
    (hS' : IsPlaced s t m k S') (hh : S'.height = S.height) (hthin : IsThin ε S')
    (hN : 2 * s ≤ N) (ha : 0 ≤ a) (hab : b ≤ a + 1 / 8) (hη : 0 < η) (hη1 : η ≤ 1 / 16)
    (hb : b + η ≤ S.height) {A : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {x : ℝ → ℝ}
    (hA : ∀ q ∈ A, ∀ r, |r| ≤ ε → 7 / 16 ≤ |(q.1 + r • q.2).1 - (N + 1 / 2)| ∨
      axisDistBox (N + 1 / 2) (q.1 + r • q.2) ≤ 1 / 16 ∨ b + η ≤ (q.1 + r • q.2).2.2)
    (hfr : S.framing = A ∪ passFrames (N + 1 / 2) x a b (-1))
    (hfr' : S'.framing = A ∪ passFrames (N + 1 / 2) x a b 1) :
    ∃ W' : Handlebody s t, W.IsIsotopic W' ∧ W'.IsBuiltFrom m k S' := by
  have hhW : W.height = S.height + 2 := hW.height_eq
  have hup : ∀ p ∈ upperLegs t W.height ε, passFoot N a b η 1 p = p := fun p hp =>
    passFoot_of_footCut_eq_zero 1 (footCut_of_ge hη ha (by linarith [hp.1]))
  have hribbon : passFoot N a b η 1 '' (raise 1 '' ribbon ε S) = raise 1 '' ribbon ε S' := by
    have hfix : ∀ q ∈ A, ∀ r, |r| ≤ ε → ∀ p : Space, (p 0, p 1, p 2) = q.1 + r • q.2 → 0 ≤ p 2 →
        passFoot N a b η 1 (raise 1 p) = raise 1 p := by
      intro q hq r hr p e hp
      refine passFoot_of_footCut_eq_zero 1 ?_
      obtain h | h | h := hA q hq r hr
      · rw [← e] at h
        exact footCut_of_far (by simpa using h)
      · rw [← e] at h
        exact footCut_of_near hη hη1 hab (by rwa [axisDist_raise])
          (by rw [raise_apply_two]; linarith)
      · rw [← e] at h
        have h : b + η ≤ p 2 := h
        exact footCut_of_ge hη ha (by rw [raise_apply_two]; linarith)
    have hstrand : ∀ z ∈ Icc a b, ∀ r, |r| ≤ ε →
        passFoot N a b η 1 (raise 1 !₂[x z, -passDepth (N + 1 / 2) (x z) - r, z]) =
          raise 1 !₂[x z, passDepth (N + 1 / 2) (x z) - r, z] := by
      intro z hz r hr
      have e : ∀ y, raise 1 !₂[x z, y, z] = !₂[x z, y, z + 1] := fun y => by
        ext i
        fin_cases i <;> simp [raise]
      rw [e, e]
      exact passUnder_one_strand _ (hr.trans hε)
        (passHeight_of_mem hη ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    ext p
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp2 := (hS.mem_box p hp).2.2.2.1
      obtain ⟨q, hq, r, hr, e⟩ := hp
      rw [hfr] at hq
      obtain hq | ⟨z, hz, rfl⟩ := hq
      · rw [hfix q hq r hr p e hp2]
        exact mem_image_of_mem _ ⟨q, hfr' ▸ Or.inl hq, r, hr, e⟩
      · have e' : p = !₂[x z, -passDepth (N + 1 / 2) (x z) - r, z] := by
          ext i
          fin_cases i
          · simpa using congrArg Prod.fst e
          · simpa [sub_eq_add_neg] using congrArg (fun q => q.2.1) e
          · simpa using congrArg (fun q => q.2.2) e
        rw [e', hstrand z hz r hr]
        refine mem_image_of_mem _ ⟨_, hfr'.symm.subset (Or.inr ⟨z, hz, rfl⟩), r, hr, ?_⟩
        simp [sub_eq_add_neg]
    · rintro ⟨p, hp, rfl⟩
      have hp2 := (hthin.mem_box p hp).2.2.2.1
      obtain ⟨q, hq, r, hr, e⟩ := hp
      rw [hfr'] at hq
      obtain hq | ⟨z, hz, rfl⟩ := hq
      · exact ⟨_, mem_image_of_mem _ ⟨q, hfr ▸ Or.inl hq, r, hr, e⟩, hfix q hq r hr p e hp2⟩
      · have e' : p = !₂[x z, passDepth (N + 1 / 2) (x z) - r, z] := by
          ext i
          fin_cases i
          · simpa using congrArg Prod.fst e
          · simpa [sub_eq_add_neg] using congrArg (fun q => q.2.1) e
          · simpa using congrArg (fun q => q.2.2) e
        refine ⟨_, mem_image_of_mem _ ⟨_, hfr.symm.subset (Or.inr ⟨z, hz, rfl⟩), r, hr, ?_⟩,
          (hstrand z hz r hr).trans (by rw [e'])⟩
        simp [sub_eq_add_neg]
  obtain ⟨W', h1, h2, -⟩ := hW.exists_isIsotopic htr
    (isFaceIsotopy_passFoot hN ha hη (by linarith))
    (fun φ hφ d v hv => by
      rw [hW.handles_eq] at hφ
      obtain ⟨j, -, rfl⟩ := hφ
      exact passFoot_standardFoot hη hη1 hab _ d hv)
    (fun p hp => passFoot_of_mem_lowerLegs hη hη1 hab hN hS.pos.le hε hp) hup hS' hh hthin hribbon
  exact ⟨W', h1, h2⟩

end FurtherNotions.RelativeHandlebody

end
