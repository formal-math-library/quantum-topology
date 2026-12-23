/-
The track of a plat: the round closed braid is isotopic to the closed braid on the track of a plat.
-/
import Canon.Lemmas.Braid.ClosedBraid.Swept
import Canon.Lemmas.Kontsevich.Link.Picture
import Canon.Lemmas.Kontsevich.Plat.CapTrack

/-!
# The track of a plat

A closed braid with horizontal axis runs around the circle of radius `2` in the vertical plane:
at the angle `θ` its strands are at the height `-2 cos θ`, at the distance `2 sin θ` in front of
the axis plus their displacement in the braid.  In a plat the strands are vertical between the
heights `-1` and `1`, at the distance `ρ` in front of the axis when they ascend and behind it
when they descend, and they are joined by caps and cups: the horizontal profile of that track,
as a function of the angle, is `ρ` times `Kontsevich.Plat.capTrack`.  Moving the circle to the
track along a straight line is an isotopy of the closed braid.

## Main statements

* `Kontsevich.Plat.hasDerivAt_capTrack_of_sin_eq_zero`: the track crosses the axis at unit speed.
* `Kontsevich.Plat.exists_isotopicB_track`: the closed braid on the circle is isotopic to the
  closed braid on the track.
-/

open scoped ContDiff Topology

open Set Filter

noncomputable section

namespace Kontsevich

namespace Plat

variable {n : ℕ}

/-- Up to `-1` the cap shape is `-1`. -/
private theorem capShape_of_le_neg_one {v : ℝ} (hv : v ≤ -1) : capShape v = -1 := by
  have h := capShape_of_one_le (v := -v) (by linarith)
  rw [capShape_neg] at h
  linarith

/-- The sine and the cosine of an angle in terms of those of the half angle. -/
private theorem sin_cos_eq_half (θ : ℝ) :
    Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) ∧
      Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
  have e : 2 * (θ / 2) = θ := by ring
  have h1 := Real.sin_two_mul (θ / 2)
  have h2 := Real.cos_two_mul (θ / 2)
  rw [e] at h1 h2
  exact ⟨h1, h2⟩

/-- At the tips the track crosses the axis at unit speed: forwards at the bottom, backwards at
the top. -/
theorem hasDerivAt_capTrack_of_sin_eq_zero {θ : ℝ} (h : Real.sin θ = 0) :
    HasDerivAt capTrack (Real.cos θ) θ := by
  obtain ⟨hs, hc⟩ := sin_cos_eq_half θ
  have hsq := Real.sin_sq_add_cos_sq (θ / 2)
  have hd : ∀ v, HasDerivAt capShape (deriv capShape v) v := fun v =>
    (contDiff_capShape.differentiable (by simp) v).hasDerivAt
  have h1 : HasDerivAt (fun θ : ℝ => 2 * Real.sin (θ / 2)) (2 * (Real.cos (θ / 2) * (1 / 2))) θ :=
    ((hasDerivAt_id' θ).div_const 2).sin.const_mul 2
  have h2 : HasDerivAt (fun θ : ℝ => 2 * Real.cos (θ / 2))
      (2 * (-Real.sin (θ / 2) * (1 / 2))) θ :=
    ((hasDerivAt_id' θ).div_const 2).cos.const_mul 2
  have h3 : HasDerivAt capTrack
      (deriv capShape (2 * Real.sin (θ / 2)) * (2 * (Real.cos (θ / 2) * (1 / 2))) *
          capShape (2 * Real.cos (θ / 2)) +
        capShape (2 * Real.sin (θ / 2)) *
          (deriv capShape (2 * Real.cos (θ / 2)) * (2 * (-Real.sin (θ / 2) * (1 / 2))))) θ :=
    ((hd _).comp θ h1).mul ((hd _).comp θ h2)
  have key : deriv capShape (2 * Real.sin (θ / 2)) * (2 * (Real.cos (θ / 2) * (1 / 2))) *
        capShape (2 * Real.cos (θ / 2)) +
      capShape (2 * Real.sin (θ / 2)) *
        (deriv capShape (2 * Real.cos (θ / 2)) * (2 * (-Real.sin (θ / 2) * (1 / 2)))) =
      Real.cos θ := by
    rw [hs] at h
    rcases mul_eq_zero.1 h with h' | h'
    · have ha : Real.sin (θ / 2) = 0 := by linarith
      have hb : Real.cos (θ / 2) * Real.cos (θ / 2) = 1 := by
        rw [ha] at hsq
        nlinarith
      rw [hc, ha]
      rcases mul_self_eq_one_iff.1 hb with hb' | hb'
      · rw [hb', mul_zero, deriv_capShape_zero, capShape_zero,
          capShape_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1)]
        norm_num
      · rw [hb', mul_zero, deriv_capShape_zero, capShape_zero,
          capShape_of_le_neg_one (by norm_num : (2 : ℝ) * -1 ≤ -1)]
        norm_num
    · have ha : Real.sin (θ / 2) * Real.sin (θ / 2) = 1 := by
        rw [h'] at hsq
        nlinarith
      rw [hc, h']
      rcases mul_self_eq_one_iff.1 ha with ha' | ha'
      · rw [ha', mul_zero, deriv_capShape_zero, capShape_zero,
          capShape_of_one_le (by norm_num : (1 : ℝ) ≤ 2 * 1)]
        norm_num
      · rw [ha', mul_zero, deriv_capShape_zero, capShape_zero,
          capShape_of_le_neg_one (by norm_num : (2 : ℝ) * -1 ≤ -1)]
        norm_num
  rw [← key]
  exact h3

/-- **From the round track to the track of the plat.**  Let the strands `s k` of a closed braid
with the permutation `σ` be given by their points `s k θ` in the plane of the braid at the angle
`θ`, with displacements `(s k θ).im` of absolute value at most `1 / 2` that vanish on the
descending side and, on the ascending side, outside the heights between `-1` and `1`.  Then the
closed braid that runs around the circle of radius `2`, at the height `-2 cos θ` and at the
distance `2 sin θ` in front of the axis plus the displacement, is isotopic to the closed braid
on the track of the plat at the distance `ρ` from the axis, for every `ρ > 1 / 2`. -/
theorem exists_isotopicB_track (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ → ℂ)
    (hs : ∀ k, ContDiff ℝ ∞ (s k)) (hσ : ∀ k θ, s k (θ + 2 * Real.pi) = s (σ k) θ)
    (hinj : ∀ θ, Function.Injective fun k => s k θ) (him : ∀ k θ, |(s k θ).im| ≤ 1 / 2)
    (hidle : ∀ k θ, (Real.sin θ ≤ 0 ∨ 1 / 2 ≤ |Real.cos θ|) → (s k θ).im = 0) {ρ : ℝ}
    (hρ : 1 / 2 < ρ) {m : ℕ}
    (f : Fin m → Fin n) (hf : ∀ k : Fin n, ∃! c : Fin m, σ.SameCycle (f c) k) (L : Link3 m)
    (hL : ∀ c t, L c t =
      !₂[(2 + (s (f c) (Function.minimalPeriod σ (f c) * t)).im) *
          Real.sin (Function.minimalPeriod σ (f c) * t),
        (s (f c) (Function.minimalPeriod σ (f c) * t)).re,
        -(2 * Real.cos (Function.minimalPeriod σ (f c) * t))]) :
    ∃ L' : Link3 m, L.IsotopicB L' ∧ ∀ c t, L' c t =
      !₂[ρ * capTrack (Function.minimalPeriod σ (f c) * t) +
          (s (f c) (Function.minimalPeriod σ (f c) * t)).im,
        (s (f c) (Function.minimalPeriod σ (f c) * t)).re,
        -(2 * Real.cos (Function.minimalPeriod σ (f c) * t))] := by
  -- the family: the circle moves to the track along a straight line
  obtain ⟨X, hX⟩ : ∃ X : ℝ → Fin n → ℝ → ℝ, ∀ u k θ, X u k θ =
      (1 - u) * ((2 + (s k θ).im) * Real.sin θ) + u * (ρ * capTrack θ + (s k θ).im) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → Fin n → ℝ → ℝ, ∀ u k θ, Y u k θ = (s k θ).re :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → Fin n → ℝ → ℝ, ∀ u k θ, Z u k θ = -(2 * Real.cos θ) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hper : Function.Periodic capTrack (2 * Real.pi) := capTrack_add_two_pi
  -- smoothness
  have hre : ∀ k, ContDiff ℝ ∞ fun θ => (s k θ).re := fun k =>
    Complex.reCLM.contDiff.comp (hs k)
  have himc : ∀ k, ContDiff ℝ ∞ fun θ => (s k θ).im := fun k =>
    Complex.imCLM.contDiff.comp (hs k)
  have hXs : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => X p.1 k p.2 := by
    intro k
    simp only [hX]
    exact ((contDiff_const.sub contDiff_fst).mul
      ((contDiff_const.add ((himc k).comp contDiff_snd)).mul
        (Real.contDiff_sin.comp contDiff_snd))).add
      (contDiff_fst.mul ((contDiff_const.mul (contDiff_capTrack.comp contDiff_snd)).add
        ((himc k).comp contDiff_snd)))
  have hYs : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Y p.1 k p.2 := by
    intro k
    simp only [hY]
    exact (hre k).comp contDiff_snd
  have hZs : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 k p.2 := by
    intro k
    simp only [hZ]
    exact (contDiff_const.mul (Real.contDiff_cos.comp contDiff_snd)).neg
  -- a full turn
  have hmono : ∀ u k θ, X u k (θ + 2 * Real.pi) = X u (σ k) θ ∧
      Y u k (θ + 2 * Real.pi) = Y u (σ k) θ ∧ Z u k (θ + 2 * Real.pi) = Z u (σ k) θ := by
    intro u k θ
    rw [hX, hX, hY, hY, hZ, hZ, hσ, Real.sin_add_two_pi, capTrack_add_two_pi,
      Real.cos_add_two_pi]
    exact ⟨rfl, rfl, rfl⟩
  have hσn : ∀ (j : ℕ) (k : Fin n) (θ : ℝ), s k (θ + j * (2 * Real.pi)) = s ((σ ^ j) k) θ :=
    Braid.ClosedBraid.swept_add_nat_mul_two_pi σ s hσ
  have hσz : ∀ (j : ℤ) (k : Fin n) (θ : ℝ), s k (θ + j * (2 * Real.pi)) = s ((σ ^ j) k) θ := by
    intro j k θ
    obtain ⟨i, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · simpa using hσn i k θ
    · have h := hσn i ((σ ^ i)⁻¹ k) (θ + ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi))
      have h1 : (σ ^ i) ((σ ^ i)⁻¹ k) = k := by simp
      rw [h1] at h
      rw [zpow_neg, zpow_natCast, ← h]
      congr 1
      push_cast
      ring
  -- two strands at one angle
  have hsame : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k l : Fin n) (θ : ℝ), X u k θ = X u l θ →
      (s k θ).re = (s l θ).re → k = l := by
    intro u hu k l θ hXe hYe
    refine hinj θ (Complex.ext hYe ?_)
    by_cases hidl : Real.sin θ ≤ 0 ∨ 1 / 2 ≤ |Real.cos θ|
    · rw [hidle k θ hidl, hidle l θ hidl]
    · have hSpos : 0 < Real.sin θ := not_le.1 fun h => hidl (Or.inl h)
      have hfac : 0 < (1 - u) * Real.sin θ + u := by
        rcases hu.1.eq_or_lt with h0 | h0
        · rw [← h0]
          simpa using hSpos
        · have := mul_nonneg (sub_nonneg.2 hu.2) hSpos.le
          linarith
      have hprod : ((1 - u) * Real.sin θ + u) * ((s k θ).im - (s l θ).im) = 0 := by
        rw [hX, hX] at hXe
        linear_combination hXe
      rcases mul_eq_zero.1 hprod with h | h
      · exact absurd h hfac.ne'
      · linarith
  -- a strand on the ascending side and a strand on the descending side
  have hopp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k l : Fin n) (θ : ℝ), 0 < Real.sin θ →
      X u k θ ≠ X u l (-θ) := by
    intro u hu k l θ hS hXe
    have hb : (s l (-θ)).im = 0 := hidle l (-θ) (Or.inl (by rw [Real.sin_neg]; linarith))
    have ha := abs_le.1 (him k θ)
    have hC := capTrack_pos hS
    have hA : 0 < (4 + (s k θ).im) * Real.sin θ := mul_pos (by linarith) hS
    have hB : 0 < 2 * (ρ * capTrack θ) + (s k θ).im := by
      by_cases ha0 : (s k θ).im = 0
      · rw [ha0]
        have := mul_pos (by linarith : (0 : ℝ) < ρ) hC
        linarith
      · have hcos : |Real.cos θ| ≤ 1 / 2 := by
          by_contra hcon
          exact ha0 (hidle k θ (Or.inr (not_le.1 hcon).le))
        rw [capTrack_eq_one hS hcos]
        linarith
    have hsum : 0 < (1 - u) * ((4 + (s k θ).im) * Real.sin θ) +
        u * (2 * (ρ * capTrack θ) + (s k θ).im) := by
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · have h1 := mul_pos (by linarith : (0 : ℝ) < 1 - u) hA
        have h2 := mul_nonneg hu.1 hB.le
        linarith
      · have h1 := mul_nonneg (sub_nonneg.2 hu.2) hA.le
        have h2 := mul_pos (by linarith : (0 : ℝ) < u) hB
        linarith
    rw [hX, hX, hb, Real.sin_neg, capTrack_neg] at hXe
    have : (1 - u) * ((4 + (s k θ).im) * Real.sin θ) +
        u * (2 * (ρ * capTrack θ) + (s k θ).im) = 0 := by
      linear_combination hXe
    linarith
  -- the strands meet only as the permutation prescribes
  have hinjF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k l : Fin n) (θ θ' : ℝ), X u k θ = X u l θ' →
      Y u k θ = Y u l θ' → Z u k θ = Z u l θ' →
      ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (σ ^ j) k = l := by
    intro u hu k l θ θ' hXe hYe hZe
    rw [hY, hY] at hYe
    rw [hZ, hZ] at hZe
    have hcos : Real.cos θ = Real.cos θ' := by linarith
    -- the two angles differ by full turns
    have keyA : ∀ j : ℤ, θ' = θ + j * (2 * Real.pi) →
        ∃ j : ℤ, θ = θ' + j * (2 * Real.pi) ∧ (σ ^ j) k = l := by
      intro j hj
      have hXl : X u l θ' = X u ((σ ^ j) l) θ := by
        rw [hX, hX, hj, hσz, (Real.sin_periodic.int_mul j) θ, (hper.int_mul j) θ]
      have hk : k = (σ ^ j) l :=
        hsame u hu k _ θ (hXe.trans hXl) (by rw [hYe, hj, hσz])
      refine ⟨-j, ?_, ?_⟩
      · rw [hj]
        push_cast
        ring
      · rw [hk, ← Equiv.Perm.mul_apply, ← zpow_add]
        simp
    obtain ⟨j, hj | hj⟩ := Real.cos_eq_cos_iff.1 hcos
    · exact keyA j (by rw [hj]; ring)
    · by_cases hS : Real.sin θ = 0
      · obtain ⟨i, hi⟩ := Real.sin_eq_zero_iff.1 hS
        refine keyA (j - i) ?_
        rw [hj, ← hi]
        push_cast
        ring
      · exfalso
        have hj' : θ' = -θ + j * (2 * Real.pi) := by
          rw [hj]
          ring
        have hXl : X u l θ' = X u ((σ ^ j) l) (-θ) := by
          rw [hX, hX, hj', hσz, (Real.sin_periodic.int_mul j) (-θ), (hper.int_mul j) (-θ)]
        rcases lt_or_gt_of_ne hS with hneg | hpos
        · refine hopp u hu ((σ ^ j) l) k (-θ) (by rw [Real.sin_neg]; linarith) ?_
          rw [neg_neg]
          exact (hXe.trans hXl).symm
        · exact hopp u hu k ((σ ^ j) l) θ hpos (hXe.trans hXl)
  -- the strands are immersed
  have himmF : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (k : Fin n) (θ : ℝ),
      deriv (X u k) θ ≠ 0 ∨ deriv (Y u k) θ ≠ 0 ∨ deriv (Z u k) θ ≠ 0 := by
    intro u hu k θ
    by_cases hS : Real.sin θ = 0
    · left
      have hsq := Real.sin_sq_add_cos_sq θ
      rw [hS] at hsq
      have hc1 : (1 / 2 : ℝ) < |Real.cos θ| := by
        have h1 := sq_abs (Real.cos θ)
        have h2 := abs_nonneg (Real.cos θ)
        nlinarith
      have hev : ∀ᶠ θ' in 𝓝 θ, (s k θ').im = 0 := by
        have hc : ContinuousAt (fun θ' => |Real.cos θ'|) θ :=
          Real.continuous_cos.abs.continuousAt
        filter_upwards [hc.eventually (lt_mem_nhds hc1)] with θ' hθ'
        exact hidle k θ' (Or.inr hθ'.le)
      have hXev : X u k =ᶠ[𝓝 θ] fun θ' =>
          (1 - u) * (2 * Real.sin θ') + u * (ρ * capTrack θ') := by
        filter_upwards [hev] with θ' h
        rw [hX, h]
        ring
      have hd : HasDerivAt (fun θ' => (1 - u) * (2 * Real.sin θ') + u * (ρ * capTrack θ'))
          ((1 - u) * (2 * Real.cos θ) + u * (ρ * Real.cos θ)) θ :=
        (((Real.hasDerivAt_sin θ).const_mul 2).const_mul (1 - u)).add
          (((hasDerivAt_capTrack_of_sin_eq_zero hS).const_mul ρ).const_mul u)
      rw [hXev.deriv_eq, hd.deriv]
      have hcos : Real.cos θ ≠ 0 := by
        intro h0
        rw [h0] at hsq
        norm_num at hsq
      have hpos : 0 < 2 * (1 - u) + u * ρ := by
        rcases le_or_gt u (1 / 2) with hu2 | hu2
        · have := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ ρ)
          linarith
        · have := mul_pos (by linarith : (0 : ℝ) < u) (by linarith : (0 : ℝ) < ρ)
          linarith [hu.2]
      have e : (1 - u) * (2 * Real.cos θ) + u * (ρ * Real.cos θ) =
          Real.cos θ * (2 * (1 - u) + u * ρ) := by ring
      rw [e]
      exact mul_ne_zero hcos hpos.ne'
    · right
      right
      have hZf : Z u k = fun θ' => -(2 * Real.cos θ') := funext fun θ' => hZ u k θ'
      have hd : HasDerivAt (fun θ' => -(2 * Real.cos θ')) (-(2 * -Real.sin θ)) θ :=
        ((Real.hasDerivAt_cos θ).const_mul 2).neg
      rw [hZf, hd.deriv]
      intro h0
      exact hS (by linarith)
  -- the link on the track
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨L', hL'⟩ := Braid.ClosedBraid.exists_sweptLink σ f hf (X 1) (Y 1) (Z 1)
    (fun k => (hXs k).comp (contDiff_const.prodMk contDiff_id))
    (fun k => (hYs k).comp (contDiff_const.prodMk contDiff_id))
    (fun k => (hZs k).comp (contDiff_const.prodMk contDiff_id))
    (hmono 1) (hinjF 1 h01) (himmF 1 h01)
  refine ⟨L', Braid.ClosedBraid.isotopic_of_sweptFamily σ f hf X Y Z hXs hYs hZs
    (fun u _ => hmono u) hinjF himmF L L' (fun c t => ?_) hL', fun c t => ?_⟩
  · rw [hL c t, hX, hY, hZ]
    congr 1
    ring_nf
  · rw [hL' c t, hX, hY, hZ]
    congr 1
    ring_nf

end Plat

end Kontsevich

end
