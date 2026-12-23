/-
An annular link as the image of a braided link off a meridian circle.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.StartPolygon
import Canon.Lemmas.PLAlexander.Avoiding

/-!
# A braided link off a meridian circle

An annular link that passes the half-plane of angle zero counterclockwise only is, up to annular
isotopy, the image under `pushMap a ε` of a link off `obstacle a ε` with positive angular velocity
about the vertical axis: the obstacle is a small meridian circle that the braiding moves avoid.

## Main results

* `FloerLinks.GrigsbyNi.Braiding.exists_braided_off`: the braided link.
-/

open Knot PolyLink Set Real
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braiding

variable {n : ℕ} {a ε : ℝ}

/-- The map about a line carries `unsquash a q` back to `q`. -/
theorem squash_unsquash {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ thickenedAnnulus) :
    squash a (unsquash a q) = q ∧
      0 < (unsquash a q 0 - a) ^ 2 + unsquash a q 1 ^ 2 := by
  obtain ⟨⟨hlo, hhi⟩, hz0, hz1⟩ := hq
  set r := √(q 0 ^ 2 + q 1 ^ 2) with hr
  have hr2 : r ^ 2 = q 0 ^ 2 + q 1 ^ 2 := sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := sqrt_nonneg _
  have hr1 : 1 < r := by nlinarith
  have hrhi : r < 2 := by nlinarith
  have hk : (q 0 * ((r - 1) / ((2 - r) * r))) ^ 2 + (q 1 * ((r - 1) / ((2 - r) * r))) ^ 2 =
      ((r - 1) / (2 - r)) ^ 2 := by
    rw [mul_pow, mul_pow, ← add_mul, ← hr2]
    field_simp
  have hpos : 0 < (r - 1) / (2 - r) := div_pos (by linarith) (by linarith)
  refine ⟨?_, by simpa [unsquash, ← hr, hk] using pow_pos hpos 2⟩
  have hρ : √((q 0 * ((r - 1) / ((2 - r) * r))) ^ 2 + (q 1 * ((r - 1) / ((2 - r) * r))) ^ 2) =
      (r - 1) / (2 - r) := by rw [hk, sqrt_sq hpos.le]
  have hg : ((r - 1) / ((2 - r) * r)) * ((1 + 2 * ((r - 1) / (2 - r))) /
      ((1 + (r - 1) / (2 - r)) * ((r - 1) / (2 - r)))) = 1 := by
    have h1 : (2 : ℝ) - r ≠ 0 := by linarith
    have h2 : (r : ℝ) - 1 ≠ 0 := by linarith
    have h3 : r ≠ 0 := by linarith
    rw [show 1 + 2 * ((r - 1) / (2 - r)) = r / (2 - r) by field_simp; ring,
      show 1 + (r - 1) / (2 - r) = 1 / (2 - r) by field_simp; ring]
    field_simp
  have ht : arctan (tan (π * (q 2 - 1 / 2))) = π * (q 2 - 1 / 2) :=
    arctan_tan (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  ext i
  fin_cases i <;> simp only [squash, unsquash, ← hr, add_sub_cancel_left, hρ, ht,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.mk_one, Fin.zero_eta,
    Fin.reduceFinMk]
  · rw [mul_assoc, hg, mul_one]
  · rw [mul_assoc, hg, mul_one]
  · field_simp
    ring

/-- An annular link that passes the half-plane of angle zero counterclockwise only is the image of
a link off the axis that does the same. -/
theorem exists_pull (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsAnnular)
    (hup : ∀ i t, L i t 1 = 0 → 0 < L i t 0 → 0 < deriv (L i) t 1) :
    ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, (∀ i t, M i t ∉ obstacle 0 0) ∧
      (∀ i t, L i t = pushMap 0 0 (M i t)) ∧
      ∀ i t, M i t 1 = 0 → 0 ≤ M i t 0 → 0 < deriv (M i) t 1 := by
  have hsq : ∀ i t, squash 0 (unsquash 0 (L i t)) = L i t := fun i t =>
    (squash_unsquash (hL i t)).1
  have hoff : ∀ i t, unsquash 0 (L i t) ∉ obstacle 0 0 := fun i t =>
    notMem_obstacle_zero.2 (squash_unsquash (hL i t)).2
  have hc : ∀ i (j : Fin 3), ContDiff ℝ ∞ fun t => L i t j := fun i j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp (L.contDiff i)
  set k : Fin n → ℝ → ℝ := fun i t => (√(L i t 0 ^ 2 + L i t 1 ^ 2) - 1) /
    ((2 - √(L i t 0 ^ 2 + L i t 1 ^ 2)) * √(L i t 0 ^ 2 + L i t 1 ^ 2)) with hkdef
  have hk : ∀ i, ContDiff ℝ ∞ (k i) ∧ ∀ t, 0 < k i t := by
    intro i
    have hb : ∀ t, 1 < √(L i t 0 ^ 2 + L i t 1 ^ 2) ∧ √(L i t 0 ^ 2 + L i t 1 ^ 2) < 2 :=
      fun t => ⟨lt_sqrt_of_sq_lt (by simpa using (hL i t).1.1),
        (sqrt_lt' two_pos).2 (by linarith [(hL i t).1.2])⟩
    have hR : ContDiff ℝ ∞ fun t => √(L i t 0 ^ 2 + L i t 1 ^ 2) :=
      (((hc i 0).pow 2).add ((hc i 1).pow 2)).sqrt fun t => by linarith [(hL i t).1.1]
    exact ⟨(hR.sub contDiff_const).div ((contDiff_const.sub hR).mul hR)
      fun t => mul_ne_zero (by linarith [hb t]) (by linarith [hb t]),
      fun t => div_pos (by linarith [hb t]) (mul_pos (by linarith [hb t]) (by linarith [hb t]))⟩
  have hMc : ∀ i, ContDiff ℝ ∞ fun t => unsquash 0 (L i t) := fun i => by
    rw [contDiff_euclidean]
    intro j
    fin_cases j <;> simp only [unsquash, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk]
    · exact contDiff_const.add ((hc i 0).mul (hk i).1)
    · exact (hc i 1).mul (hk i).1
    · refine contDiff_iff_contDiffAt.2 fun t => ContDiffAt.comp (g := tan) t
        (contDiffAt_tan.2 (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne')
        (contDiff_const.mul ((hc i 2).sub contDiff_const)).contDiffAt <;>
        nlinarith [pi_pos, (hL i t).2.1, (hL i t).2.2]
  have hne : ∀ i t, deriv (fun t => unsquash 0 (L i t)) t ≠ 0 := by
    intro i t h0
    have hd : DifferentiableAt ℝ (squash 0) (unsquash 0 (L i t)) := by
      have h1 : DifferentiableAt ℝ (fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
          pushMap v.1.1 v.1.2 v.2) ((0, 0), unsquash 0 (L i t)) :=
        (contDiffAt_pushMap (hoff i t)).differentiableAt (by simp)
      have h2 := h1.comp (f := fun p : EuclideanSpace ℝ (Fin 3) => ((((0 : ℝ), (0 : ℝ))), p))
        (unsquash 0 (L i t)) ((differentiableAt_const _).prodMk differentiableAt_id)
      simpa [Function.comp_def, pushMap_zero] using h2
    have h3 := hd.hasFDerivAt.comp_hasDerivAt t
      ((hMc i).differentiable (by simp) t).hasDerivAt
    rw [h0, map_zero, Function.comp_def] at h3
    simp only [hsq] at h3
    exact L.deriv_ne_zero i t h3.deriv
  refine ⟨Link.ofContDiff (fun i t => unsquash 0 (L i t)) hMc
    (fun i t => congrArg (unsquash 0) (L.periodic i t)) hne
    (fun i j s t h => L.injective (by simpa [hsq] using congrArg (squash 0) h)),
    hoff, fun i t => ((pushMap_zero 0 _).trans (hsq i t)).symm, fun i t h1 h0 => ?_⟩
  change unsquash 0 (L i t) 1 = 0 at h1
  change 0 ≤ unsquash 0 (L i t) 0 at h0
  change 0 < deriv (fun t => unsquash 0 (L i t)) t 1
  have e1 : ∀ s, unsquash 0 (L i s) 1 = L i s 1 * k i s := fun s => by simp [unsquash, hkdef]
  have e0 : unsquash 0 (L i t) 0 = L i t 0 * k i t := by simp [unsquash, hkdef]
  rw [e1] at h1
  rw [e0] at h0
  have hy : L i t 1 = 0 := (mul_eq_zero.1 h1).resolve_right ((hk i).2 t).ne'
  have hx : 0 < L i t 0 := by
    refine (nonneg_of_mul_nonneg_left h0 ((hk i).2 t)).lt_of_ne' fun h => ?_
    have := (hL i t).1.1
    simp [h, hy] at this
    linarith
  have hd2 := ((hasDerivAt_coord L i 1 t).mul
    ((hk i).1.differentiable (by simp) t).hasDerivAt)
  rw [hy, zero_mul, add_zero] at hd2
  have hd1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    ((hMc i).differentiable (by simp) t).hasDerivAt
  have heq : deriv (fun t => unsquash 0 (L i t)) t 1 = deriv (L i) t 1 * k i t := by
    refine hd1.unique (hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
    exact e1 s
  rw [heq]
  exact mul_pos (hup i t hy hx) ((hk i).2 t)

/-- **A braided link off a meridian circle.** -/
theorem exists_braided_off (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hL : L.IsAnnular)
    (hup : ∀ i t, L i t 1 = 0 → 0 < L i t 0 → 0 < deriv (L i) t 1) :
    ∃ (a ε : ℝ) (L₁ K₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), 0 < a ∧ 0 < ε ∧
      (∀ i t, 0 < L₁ i t 0 * deriv (L₁ i) t 1 - L₁ i t 1 * deriv (L₁ i) t 0) ∧
      (∀ i t, L₁ i t ∉ obstacle a ε) ∧ (∀ i t, K₁ i t = pushMap a ε (L₁ i t)) ∧
      K₁.IsAnnular ∧ K₁.AnnularIsotopic L := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 1, L, L, one_pos, one_pos, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, hL,
      Equiv.refl _, fun _ => L, fun i => i.elim0, by ext i; exact i.elim0, rfl, fun _ => hL⟩
  obtain ⟨M, hM0, hLM, hMup⟩ := exists_pull L hL hup
  -- the distance from the axis where the half-plane is met, and a bound
  obtain ⟨c₀, hc₀, hc₀le⟩ : ∃ c, 0 < c ∧ ∀ i t, c ≤ max |M i t 1| |M i t 0| := by
    have h : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ t, c ≤ max |M i t 1| |M i t 0| := fun i => by
      have := (M.contDiff i).continuous
      obtain ⟨c, hc, H⟩ := Perturbation.exists_pos_le_of_periodic Real.two_pi_pos
        (f := fun t => max |M i t 1| |M i t 0|) (by fun_prop)
        (fun t => by simp [M.periodic i t]) (fun t => by
          by_contra hcon
          simp only [lt_max_iff, not_or, abs_pos, not_not] at hcon
          simpa [hcon] using notMem_obstacle_zero.1 (hM0 i t))
      exact ⟨c, hc, H⟩
    choose c hc hcle using h
    obtain ⟨c', hc', hle⟩ := exists_pos_forall_le_of_finite c hc
    exact ⟨c', hc', fun i t => (hle i).trans (hcle i t)⟩
  obtain ⟨R, hR⟩ : ∃ R, ∀ i t, ‖M i t‖ ≤ R := by
    have hcpt : IsCompact (⋃ i, M i '' Icc 0 (2 * π)) :=
      isCompact_iUnion fun i => isCompact_Icc.image (M.contDiff i).continuous
    obtain ⟨R, hR⟩ := hcpt.exists_bound_of_continuousOn (f := id) continuousOn_id
    refine ⟨R, fun i t => ?_⟩
    rw [← periodic_toIcoMod (M.periodic i) t]
    refine hR _ (mem_iUnion.2 ⟨i, toIcoMod two_pi_pos 0 t, ?_, rfl⟩)
    have := toIcoMod_mem_Ico two_pi_pos 0 t
    exact ⟨this.1, this.2.le.trans (zero_add _).le⟩
  set a := c₀ / 2 with hadef
  set B := (|R| + a) ^ 2 + (|R| + 1 / 2) ^ 2 with hBdef
  set ε := c₀ / (4 * (B + 1)) with hεdef
  have ha : 0 < a := half_pos hc₀
  have hB : 0 ≤ B := by positivity
  have hε : 0 < ε := by positivity
  have hεB : ε * B < a := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), hadef]
    nlinarith
  -- the shrunk meridian circles
  have havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, M i t ∉ obstacle (u * a) (u * ε) := by
    rintro u hu i t ⟨h1, h0⟩
    have hx := hc₀le i t
    rw [h1, abs_zero, max_eq_right (abs_nonneg _)] at hx
    have hx' : |M i t 0| ≤ |R| := (Knot.RegularProjection.abs_coord_le_norm _ 0).trans ((hR i t).trans (le_abs_self R))
    have hz' : |M i t 2| ≤ |R| := (Knot.RegularProjection.abs_coord_le_norm _ 2).trans ((hR i t).trans (le_abs_self R))
    have hua : 0 ≤ u * a ∧ u * a ≤ a := ⟨mul_nonneg hu.1 ha.le, mul_le_of_le_one_left ha.le hu.2⟩
    set S := (M i t 0 - u * a) ^ 2 + (M i t 2 - 1 / 2) ^ 2 with hS
    have hS0 : 0 ≤ S := by positivity
    have hSB : S ≤ B := by
      have e0 := abs_le.1 hx'
      have e2 := abs_le.1 hz'
      refine add_le_add (sq_le_sq' ?_ ?_) (sq_le_sq' ?_ ?_) <;>
        linarith [e0.1, e0.2, e2.1, e2.2, hua.1, hua.2]
    have hrhs : 0 ≤ u * ε * S ∧ u * ε * S ≤ ε * B :=
      ⟨by have := hu.1; positivity,
        mul_le_mul (mul_le_of_le_one_left hε.le hu.2) hSB hS0 hε.le⟩
    rcases le_abs.1 hx with h | h <;> linarith
  obtain ⟨K₀, hK₀, -⟩ := exists_push (a := a) (ε := ε) M fun i t => by
    simpa using havoid 1 (right_mem_Icc.2 zero_le_one) i t
  have hiso₀ : L.AnnularIsotopic K₀ :=
    annularIsotopic_of_pushFamily (fun _ i t => M i t) (a := fun u => u * a) (ε := fun u => u * ε)
      (fun i => (M.contDiff i).comp contDiff_snd) (fun u _ i => M.periodic i)
      (fun u _ i t => M.deriv_ne_zero i t) (fun u _ i j s t h => M.injective h)
      (by fun_prop) (by fun_prop) havoid (fun i t => by simpa using hLM i t)
      (fun i t => by simpa using hK₀ i t)
  -- the polygon and its braiding away from the half-disc
  obtain ⟨P, Bs, γ, q, hRq, hE, hG, hPoff, hneg, hq⟩ := exists_start_polygon M hMup
    (fun i t => by simpa using havoid 1 (right_mem_Icc.2 zero_le_one) i t) hK₀
  set Q : Set R3 := {x | x 1 = 0 ∧ ε * ((x 0 - a) ^ 2 + (x 2 - 1 / 2) ^ 2) ≤ x 0 - a} with hQdef
  have hQsub : obstacle a ε ⊆ Q := fun x hx => ⟨hx.1, hx.2.ge⟩
  have hQcl : IsClosed {x : R3 | x 1 = 0 ∧
      ε * ((x 0 - a) ^ 2 + (x 2 - 1 / 2) ^ 2) ≤ x 0 - a} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le
      (f := fun x : R3 => ε * ((x 0 - a) ^ 2 + (x 2 - 1 / 2) ^ 2)) (g := fun x : R3 => x 0 - a)
      (by fun_prop) (by fun_prop))
  have hQc : IsCompact Q := by
    refine Metric.isCompact_of_isClosed_isBounded hQcl ((Metric.isBounded_closedBall
      (x := (0 : R3)) (r := a + 1 / ε + (1 / 2 + 1 / ε))).subset fun x hx => ?_)
    obtain ⟨h1, h2⟩ := hx
    set d := x 0 - a with hd
    set e := x 2 - 1 / 2 with he
    have hd0 : 0 ≤ d := le_trans (by positivity) h2
    have hεinv : ε * (1 / ε) = 1 := by field_simp
    have hd1 : d ≤ 1 / ε := by
      by_contra hcon
      have h4 : 1 < ε * d := hεinv ▸ mul_lt_mul_of_pos_left (not_le.1 hcon) hε
      have h5 : 0 < d := lt_trans (by positivity) (not_le.1 hcon)
      nlinarith [mul_nonneg hε.le (sq_nonneg e), mul_lt_mul_of_pos_right h4 h5]
    have he1 : |e| ≤ 1 / ε := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      by_contra hcon
      have h3 : ε * (1 / ε) ^ 2 = 1 / ε := by field_simp
      linarith [mul_nonneg hε.le (sq_nonneg d), mul_lt_mul_of_pos_left (not_le.1 hcon) hε]
    have he2 := abs_le.1 he1
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_three, h1, norm_zero]
    simp only [Real.norm_eq_abs, sq_abs]
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [zero_pow two_ne_zero, add_zero]
    have hx0 : x 0 ^ 2 ≤ (a + 1 / ε) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have hx2 : x 2 ^ 2 ≤ (1 / 2 + 1 / ε) ^ 2 :=
      sq_le_sq' (by linarith [he2.1]) (by linarith [he2.2])
    nlinarith [mul_nonneg (show (0:ℝ) ≤ a + 1 / ε by positivity)
      (show (0:ℝ) ≤ 1 / 2 + 1 / ε by positivity)]
  obtain ⟨P', hmoves, -, -, hpos, -, -, -⟩ := exists_braided_avoiding P hE hG hQc
    fun e he hcw x hx p hp hs => by
      have h1 := hneg e he hcw x hx (hs.2.trans hp.1)
      have h2 : 0 ≤ p 0 - a := le_trans (by positivity) hp.2
      linarith [hs.1]
  obtain ⟨hE', B', γ', q', hR', ρ₁, hρ₁, δ₁, hδ₁, hclass⟩ :=
    hq.negMoves hQsub hRq hE hPoff hmoves
  obtain ⟨ρ₂, hρ₂, δ₂, hδ₂, hang⟩ := hR'.exists_pos_angular hpos
  have hinj := hR'.injective hE'
  have hγ' : 0 < γ' := hR'.pos ⟨0, hn⟩
  obtain ⟨L₁, hL₁⟩ := Link.exists_isNear (fun i => hR'.continuous i) hR'.periodic (half_pos hγ')
    hinj (fun i => (hR'.pl i).locDir hγ' hR'.lt_pi fun s t hst => (hinj i i s t hst).2)
    (lt_min hρ₁ hρ₂) (lt_min hδ₁ hδ₂)
  obtain ⟨hoff₁, hcl⟩ := hclass L₁ (hL₁.mono (min_le_left _ _) (min_le_left _ _))
  obtain ⟨K₁, hK₁, hK₁a⟩ := exists_push (a := a) (ε := ε) L₁ hoff₁
  exact ⟨a, ε, L₁, K₁, ha, hε, hang L₁ (hL₁.mono (min_le_right _ _) (min_le_right _ _)), hoff₁,
    hK₁, hK₁a, (hcl K₁ hK₁).trans hiso₀.symm⟩

end FloerLinks.GrigsbyNi.Braiding

end
