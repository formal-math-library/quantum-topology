/-
Isometries carry the resting strands of thin knots to each other.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.AxisTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.CarriedLinks
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts

/-!
# Isometries between steps at rest

Near a step without a letter all strands of a thin knot rest, up to common waves.  So rotations
about the axis carry these steps to each other, also for two knots of a family, and the reflection
in the vertical plane of the last step turns it round.

## Main definitions

* `KnotContact.Thin.KnotFamily.CarriesStep`: an isometry carries the strands near one step to those
  near another one.

## Main results

* `KnotContact.Thin.agreesOver_image`: a thin knot agrees with the image of another one where
  strands are carried to strands.
* `KnotContact.Thin.KnotFamily.carriesStep_turn`, `KnotContact.Thin.KnotFamily.carriesStep_flip`:
  rotations and the reflection.
-/

open Filter Set Topology Braid Braid.ClosedBraid

noncomputable section

namespace KnotContact.Thin

variable {n m q M : ℕ}

private theorem getD_replicate (M j : ℕ) :
    (List.replicate M none : Blocks n).getD j none = none := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-- Without letters all strands rest. -/
private theorem turn_replicate (δ : ℝ) (s : ZMod (2 * m)) (i : Fin n) (θ : ℝ) :
    Blocks.turn δ (List.replicate M none) (Blocks.strandAt (List.replicate M none) q s i) θ =
      i.val := by
  have h (j : ℕ) : Blocks.slot (List.replicate M none : Blocks n) j = 1 := by
    simp [Blocks.slot, List.take_replicate, List.reduceOption_replicate_none]
  rw [Blocks.turn, Blocks.place, getD_replicate]
  simp [h, Blocks.strandAt]

/-- The waves are the same at all wide slices. -/
private theorem cos_wideAngle_add (hm : 0 < m) (s : ZMod (2 * m)) (g : ℝ) :
    Real.cos (2 * m * (wideAngle s + g)) = Real.cos (2 * m * g) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have h : 2 * m * (wideAngle s + g) = 2 * m * g + (s.val + 1 : ℕ) * (2 * Real.pi) := by
    rw [wideAngle]
    push_cast
    field_simp
    ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- The place of the resting strand `i`, at the distance `g` from a wide slice and at the angle
`θ`. -/
def restPlace (m n : ℕ) (b ε g : ℝ) (i : Fin n) (θ : ℝ) : Space :=
  let w := Real.cos (2 * m * g) / m
  cyl (1 + ε * (b ^ 2 * w + (1 + b * w) * (n ^ 2 - i ^ 2)), ε * -((1 + b * w) * i)) θ

/-- **The places of the strands near a step without a letter.** -/
theorem KnotFamily.place_eq_restPlace {δ b ε : ℝ} {β : Blocks n} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (hM : 0 < M) (hβ : β.IsClosed M) (hq : 24 ≤ q) {s : ZMod (2 * (M * q))}
    (hs : β.letter q s = none) {g : ℝ} (hg : |g| ≤ 3 * Real.pi / (M * q : ℕ)) (i : Fin n) :
    place δ b ε β s g i = restPlace (M * q) n b ε g i (wideAngle s + g) := by
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have h1 := Blocks.turn_strandAt_congr hδ hM hβ.length_eq
    (List.length_replicate (n := M) (a := none)) (l := 3) hq (s := s)
    (hs.trans (getD_replicate _ _).symm) (θ := wideAngle s + g) (by simpa using hg) i
  rw [turn_replicate] at h1
  simp only [place, point, ripple, Blocks.radius, Blocks.height, h1, restPlace,
    cos_wideAngle_add hm, Complex.natCast_re, Complex.natCast_im]
  congr 2 <;> ring

/-- Rotations move the resting places. -/
theorem axisTurn_restPlace (m n : ℕ) (b ε g : ℝ) (i : Fin n) (θ a : ℝ) :
    axisTurn a (restPlace m n b ε g i θ) = restPlace m n b ε g i (θ + a) := by
  rw [restPlace, restPlace, cyl, cyl, axisTurn_apply, Real.cos_add, Real.sin_add]
  ext j
  fin_cases j <;> simp <;> ring

/-- The reflection reverses the angle. -/
theorem axisFlip_restPlace (m n : ℕ) (b ε g : ℝ) (i : Fin n) (θ : ℝ) :
    axisFlip (restPlace m n b ε g i θ) = restPlace m n b ε (-g) i (-θ) := by
  have h : Real.cos (2 * m * -g) = Real.cos (2 * m * g) := by rw [mul_neg, Real.cos_neg]
  rw [restPlace, restPlace, h, cyl, cyl, axisFlip_apply, Real.cos_neg, Real.sin_neg]
  ext j
  fin_cases j <;> simp

/-- **A thin knot agrees with the image of another one** where the isometry carries strands to
strands. -/
theorem agreesOver_image {ρ ρ' : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ} {ε : ℝ}
    (h : IsConfLoop ρ r z) (h' : IsConfLoop ρ' r' z') (hρ : ∀ i j, ρ.SameCycle i j)
    (hρ' : ∀ i j, ρ'.SameCycle i j) (hε : 0 < ε) {K K₁ K' : SpaceKnot} (hK : IsKnot r z ε K)
    (hK' : IsKnot r' z' ε K') (σ : KnotIsometry K K₁) {U : Set Space}
    (hU : ∀ x ∈ U, ∃ i i' θ θ', point r' z' ε i' θ' = x ∧ ∀ᶠ a in 𝓝 (0 : ℝ),
      σ.map (point r z ε i (θ + σ.slope * a)) = point r' z' ε i' (θ' + a)) :
    AgreesOver U K₁ K' ∧ AgreesOver U K' K₁ := by
  have hn : Tendsto (fun a : ℝ => n * a) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have key {t t' θ θ' a : ℝ} {i i' : Fin n} (hi : IsAt r z ε K t i θ)
      (hi' : IsAt r' z' ε K' t' i' θ')
      (ha : σ.map (point r z ε i (θ + σ.slope * (n * a))) = point r' z' ε i' (θ' + n * a)) :
      K₁ 0 (σ.slope * t + σ.shift + a) = K' 0 (t' + a) := by
    have h1 : σ.slope * t + σ.shift + a = σ.slope * (t + σ.slope * a) + σ.shift := by
      rw [mul_add, ← mul_assoc, σ.slope_mul_slope]
      ring
    rw [h1, ← σ.map_knot, hi, hi']
    dsimp only
    rw [show n * (t + σ.slope * a) + (θ - n * t) = θ + σ.slope * (n * a) by ring,
      show n * (t' + a) + (θ' - n * t') = θ' + n * a by ring, ha]
  refine ⟨fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨i, i', θ, θ', hx, ha⟩ := hU _ hs
    obtain ⟨t, rfl⟩ := σ.exists_parameter s
    have h1 := ha.self_of_nhds
    rw [mul_zero, add_zero, add_zero, hx, ← σ.map_knot] at h1
    obtain ⟨t', ht'⟩ := hK'.exists_parameter h' hρ' i' θ'
    exact ⟨t', (hn.eventually ha).mono fun a ha =>
      (key (hK.isAt_of_eq h hε (σ.map.injective h1.symm)) ht' ha).symm⟩
  · obtain ⟨i, i', θ, θ', hx, ha⟩ := hU _ hs
    obtain ⟨t, ht⟩ := hK.exists_parameter h hρ i θ
    exact ⟨_, (hn.eventually ha).mono fun a ha => key ht (hK'.isAt_of_eq h' hε hx.symm) ha⟩

namespace KnotFamily

variable {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n} {s s' : ZMod (2 * (M * q))}
  {K K₁ : SpaceKnot}

/-- The isometry `σ` carries the strands near the step `s` of the word `β` to those near the step
`s'` of the word `β'`. -/
def CarriesStep (δ b ε : ℝ) (β β' : Blocks n) (σ : KnotIsometry K K₁)
    (s s' : ZMod (2 * (M * q))) : Prop :=
  ∀ (g : ℝ) (i : Fin n), |g| ≤ 3 * Real.pi / (M * q : ℕ) →
    σ.map (place δ b ε β s g i) = place δ b ε β' s' (σ.slope * g) i

/-- **Rotations carry steps at rest to each other.** -/
theorem carriesStep_turn (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hβ : β.IsClosed M)
    (hβ' : β'.IsClosed M) (hq : 24 ≤ q) (hs : β.letter q s = none) (hs' : β'.letter q s' = none) :
    CarriesStep δ b ε β β' (KnotIsometry.turn K (wideAngle s' - wideAngle s)) s s' := by
  intro g i hg
  rw [place_eq_restPlace hδ hM hβ hq hs hg]
  refine (axisTurn_restPlace _ _ _ _ _ _ _ _).trans ?_
  simp only [KnotIsometry.turn, Units.val_one, one_mul]
  rw [place_eq_restPlace hδ hM hβ' hq hs' hg]
  congr 1
  ring

private theorem val_neg_one (hm : 0 < m) : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk]
  exact ZMod.val_neg_one k

/-- The last step has no letter. -/
theorem letter_neg_one (hM : 0 < M) (hβ : β.IsClosed M) (hq : 0 < q) :
    β.letter q (-1 : ZMod (2 * (M * q))) = none := by
  have hm := Nat.mul_pos hM hq
  rw [Blocks.letter, val_neg_one hm]
  refine List.getD_eq_default _ _ ?_
  rw [hβ.length_eq, Nat.le_div_iff_mul_le hq]
  omega

/-- **The reflection turns the last step round.** -/
theorem carriesStep_flip (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hβ : β.IsClosed M)
    (hq : 24 ≤ q) : CarriesStep (M := M) (q := q) δ b ε β β (KnotIsometry.flip K) (-1) (-1) := by
  have hs := letter_neg_one (q := q) hM hβ (by omega)
  intro g i hg
  rw [place_eq_restPlace hδ hM hβ hq hs hg]
  refine (axisFlip_restPlace _ _ _ _ _ _ _).trans ?_
  simp only [KnotIsometry.flip, Units.val_neg, Units.val_one, neg_mul, one_mul]
  rw [place_eq_restPlace hδ hM hβ hq hs (by rwa [abs_neg])]
  have hm : 0 < M * q := Nat.mul_pos hM (by omega)
  have h1 : wideAngle (-1 : ZMod (2 * (M * q))) = 2 * Real.pi := by
    have h2 : ((M * q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    rw [wideAngle, val_neg_one hm, Nat.cast_sub (by omega)]
    push_cast at h2 ⊢
    field_simp
    ring
  have h2 : 2 * Real.pi + -g = -(2 * Real.pi + g) + (2 : ℕ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [h1, h2, restPlace, restPlace, cyl, cyl, Real.cos_add_nat_mul_two_pi,
    Real.sin_add_nat_mul_two_pi]

end KnotFamily

end KnotContact.Thin

end
