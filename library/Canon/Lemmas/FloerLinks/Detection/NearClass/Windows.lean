/-
Lemmas only: a polygon that runs weakly monotone in the windows of a link is in its class.
-/
import Canon.Lemmas.FloerLinks.Detection.NearClass.Polygon

/-!
# Polygons monotone in the windows of a link

A window of a link is a ball round one of its points with a direction in which the link advances
all over the ball.  When points of the link closer than `c` share a window, simple closed polygons
within `c / 8` of the link at weakly growing parameters that never go backwards in a window are
in the class of the link.  The bounds are in space, so they can be uniform in a family of links
that converges to a curve with corners.

## Main results

* `Knot.exists_strictMono_near`: weakly growing parameters made strictly growing.
* `Knot.Link.nearIso_of_windows`: the criterion.
-/

open scoped Manifold ContDiff InnerProductSpace

open Set

namespace Knot

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}

/-- Weakly growing parameters of a period have strictly growing ones near them. -/
theorem exists_strictMono_near {N : ℕ} (hN : 0 < N) {θ : ℤ → ℝ}
    (hθ : ∀ k, θ (k + N) = θ k + 2 * Real.pi) (hle : ∀ k, θ k ≤ θ (k + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ θ' : ℤ → ℝ, (∀ k, θ' (k + N) = θ' k + 2 * Real.pi) ∧ (∀ k, θ' k < θ' (k + 1)) ∧
      ∀ k, |θ' k - θ k| ≤ ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hper : Function.Periodic (fun k : ℤ => θ k - 2 * Real.pi * k / N) (N : ℤ) := fun k => by
    show θ (k + N) - 2 * Real.pi * ((k + (N : ℤ) : ℤ) : ℝ) / N = θ k - 2 * Real.pi * k / N
    rw [hθ]
    push_cast
    field_simp
    ring
  obtain ⟨B, hB⟩ := ((Set.finite_Ico (0 : ℤ) N).image
    fun k : ℤ => |θ 0 - (θ k - 2 * Real.pi * k / N)|).bddAbove
  have hbound : ∀ k : ℤ, |θ 0 - (θ k - 2 * Real.pi * k / N)| ≤ |B| := fun k => by
    have e := hper.sub_zsmul_eq (x := k) (k / (N : ℤ))
    have h := hB ⟨k % N, ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩
    rw [Int.emod_def, mul_comm (N : ℤ)] at h
    simp only [smul_eq_mul] at e
    beta_reduce at e h
    rw [e] at h
    exact h.trans (le_abs_self B)
  set t₀ : ℝ := min (1 / 2) (ε / (|B| + 1))
  have ht₀ : 0 < t₀ := lt_min (by norm_num) (div_pos hε (by positivity))
  refine ⟨fun k => θ k + t₀ * (θ 0 - (θ k - 2 * Real.pi * k / N)), fun k => ?_, fun k => ?_,
    fun k => ?_⟩
  · show θ (k + N) + _ = θ k + _ + 2 * Real.pi
    have e := hper k
    beta_reduce at e
    rw [e, hθ]
    ring
  · have h1 : 0 ≤ (1 - t₀) * (θ (k + 1) - θ k) :=
      mul_nonneg (by linarith [min_le_left (1 / 2 : ℝ) (ε / (|B| + 1))]) (sub_nonneg.2 (hle k))
    have h2 : 0 < t₀ * (2 * Real.pi / N) := mul_pos ht₀ (div_pos Real.two_pi_pos hN')
    push_cast
    rw [show 2 * Real.pi * ((k : ℝ) + 1) / N = 2 * Real.pi * k / N + 2 * Real.pi / N by ring]
    linarith
  · rw [add_sub_cancel_left, abs_mul, abs_of_pos ht₀]
    calc t₀ * _ ≤ ε / (|B| + 1) * (|B| + 1) :=
          mul_le_mul (min_le_right _ _) ((hbound k).trans (by linarith)) (abs_nonneg _)
            (div_nonneg hε.le (by positivity))
      _ = ε := div_mul_cancel₀ _ (by positivity)

namespace Link

/-- **Polygons monotone in the windows of a link are in its class.**  Points of `L` closer than
`c` are joined along it inside the ball of radius `R` round the first.  Each point has a direction
in which `L` advances in this ball and the polygons do not go backwards in twice this ball.  The
polygons have their vertices within `c / 8` of the link on the parameter intervals of their
edges. -/
theorem nearIso_of_windows [CompleteSpace F] (L : Link 𝓘(ℝ, F) F n) {c R : ℝ} (hc : 0 < c)
    (hcR : c ≤ R)
    (hsep : ∀ i j s t, ‖L i s - L j t‖ < c → i = j ∧
      ∃ z : ℤ, ∀ τ ∈ uIcc s (t + z * (2 * Real.pi)), ‖L i τ - L i s‖ ≤ R)
    (N : Fin n → ℕ) (v : Fin n → ℤ → F) (θ : Fin n → ℤ → ℝ) (hN : ∀ i, 3 ≤ N i)
    (hv : ∀ i k, v i (k + N i) = v i k) (hθ : ∀ i k, θ i (k + N i) = θ i k + 2 * Real.pi)
    (hle : ∀ i k, θ i k ≤ θ i (k + 1))
    (hclose : ∀ i k, ∀ τ ∈ Icc (θ i k) (θ i (k + 1)),
      ‖v i k - L i τ‖ ≤ c / 8 ∧ ‖v i (k + 1) - L i τ‖ ≤ c / 8)
    (hwin : ∀ i s, ∃ w : F, (∀ τ, ‖L i τ - L i s‖ ≤ R → 0 < ⟪deriv (L i) τ, w⟫_ℝ) ∧
      ∀ k, ‖v i k - L i s‖ ≤ 2 * R → 0 ≤ ⟪v i (k + 1) - v i k, w⟫_ℝ)
    (hinj : ∀ i j s t, polyPath (N i) (v i) s = polyPath (N j) (v j) t →
      i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    NearIso (fun i => polyPath (N i) (v i)) L := by
  obtain ⟨η, hη, hηle⟩ : ∃ η, 0 < η ∧ ∀ i x y, |y - x| < η → ‖L i y - L i x‖ ≤ c / 8 := by
    choose η hη Hη using fun i => exists_forall_norm_sub_le_of_periodic
      (L.contDiff i).continuous (L.periodic i) (show 0 < c / 8 by linarith)
    obtain ⟨η₀, hη₀, hle⟩ := exists_pos_forall_le_of_finite η hη
    exact ⟨η₀, hη₀, fun i x y hxy => Hη i x y (hxy.trans_le (hle i))⟩
  have hN' : ∀ i, (0 : ℝ) < N i := fun i => by exact_mod_cast (by linarith [hN i] : 0 < N i)
  choose θ' hθ'per hθ'lt hθ'near using fun i =>
    exists_strictMono_near (by linarith [hN i] : 0 < N i) (hθ i) (hle i) (half_pos hη)
  have hclose' : ∀ i k, ∀ τ ∈ Icc (θ' i k) (θ' i (k + 1)),
      ‖v i k - L i τ‖ ≤ c / 4 ∧ ‖v i (k + 1) - L i τ‖ ≤ c / 4 := fun i k τ hτ => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hθ'near i k)
    obtain ⟨h₃, h₄⟩ := abs_le.1 (hθ'near i (k + 1))
    obtain ⟨τ₀, hτ₀, hd⟩ : ∃ τ₀ ∈ Icc (θ i k) (θ i (k + 1)), |τ - τ₀| < η := by
      refine ⟨max (θ i k) (min τ (θ i (k + 1))), ⟨le_max_left _ _,
        max_le (hle i k) (min_le_right _ _)⟩, abs_lt.2 ?_⟩
      rcases le_total τ (θ i (k + 1)) with h | h
      · rw [min_eq_left h]
        rcases le_total (θ i k) τ with h' | h'
        · rw [max_eq_right h']
          constructor <;> linarith
        · rw [max_eq_left h']
          constructor <;> linarith [hτ.1]
      · rw [min_eq_right h, max_eq_right (hle i k)]
        constructor <;> linarith [hτ.2]
    have h := hηle i τ₀ τ hd
    rw [norm_sub_rev] at h
    obtain ⟨ha, hb⟩ := hclose i k τ₀ hτ₀
    have e₁ := norm_sub_le_norm_sub_add_norm_sub (v i k) (L i τ₀) (L i τ)
    have e₂ := norm_sub_le_norm_sub_add_norm_sub (v i (k + 1)) (L i τ₀) (L i τ)
    constructor <;> linarith
  choose φ lc uc hlc huc hlo hhi hφ hvert using fun i =>
    exists_polygonParam (by linarith [hN i] : 0 < N i) (hθ'per i) (hθ'lt i)
  obtain ⟨cc, hcc, hccle⟩ := exists_pos_forall_le_of_finite lc hlc
  obtain ⟨ic, hic, hicle⟩ :=
    exists_pos_forall_le_of_finite (fun i => 1 / uc i) fun i => one_div_pos.2 (huc i)
  have huc' : ∀ i, uc i ≤ 1 / ic := fun i => (le_div_iff₀ hic).2 <| by
    have := (le_div_iff₀ (huc i)).1 (hicle i)
    linarith
  have hlo' : ∀ i x y, x ≤ y → cc * (y - x) ≤ φ i y - φ i x := fun i x y hxy =>
    (mul_le_mul_of_nonneg_right (hccle i) (sub_nonneg.2 hxy)).trans (hlo i x y hxy)
  have hhi' : ∀ i x y, x ≤ y → φ i y - φ i x ≤ 1 / ic * (y - x) := fun i x y hxy =>
    (hhi i x y hxy).trans (mul_le_mul_of_nonneg_right (huc' i) (sub_nonneg.2 hxy))
  have hφmono : ∀ i, Monotone (φ i) := fun i x y hxy => by
    nlinarith [hlo' i x y hxy, mul_nonneg hcc.le (sub_nonneg.2 hxy)]
  have hφlt : ∀ i x y, x < y → φ i x < φ i y := fun i x y hxy => by
    nlinarith [hlo' i x y hxy.le, mul_pos hcc (sub_pos.2 hxy)]
  have hp : ∀ i, Continuous (polyPath (N i) (v i)) := fun i =>
    (isPLPath_polyPath (by linarith [hN i]) (v i)).continuous
      (div_pos Real.two_pi_pos (hN' i))
  have hφc : ∀ i, Continuous (φ i) := fun i =>
    (LipschitzWith.of_dist_le_mul (K := (1 / ic).toNNReal) fun a b => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (one_div_pos.2 hic).le]
      rcases le_total a b with hab | hab
      · rw [abs_of_nonpos (sub_nonpos.2 (hφmono i hab)), abs_of_nonpos (sub_nonpos.2 hab)]
        linarith [hhi' i a b hab]
      · rw [abs_of_nonneg (sub_nonneg.2 (hφmono i hab)), abs_of_nonneg (sub_nonneg.2 hab)]
        exact hhi' i b a hab).continuous
  have hφk : ∀ i (k : ℤ), φ i (2 * Real.pi * ((k : ℝ) + 1) / N i) = θ' i (k + 1) := fun i k => by
    rw [← hvert i (k + 1)]
    push_cast
    rfl
  -- the polygons stay near the link
  have hpnear : ∀ i x, ‖polyPath (N i) (v i) x - L i (φ i x)‖ ≤ c / 4 := by
    intro i x
    obtain ⟨k, hk, hk'⟩ := exists_vertex_le_lt (by linarith [hN i] : 0 < N i) x
    obtain ⟨hl₁, hl₂⟩ := hclose' i k (φ i x)
      ⟨hvert i k ▸ hφmono i hk, hφk i k ▸ hφmono i hk'.le⟩
    rw [polyPath_of_mem_Icc (by linarith [hN i]) (v i) k hk hk'.le]
    set r := (x - 2 * Real.pi * k / N i) / (2 * Real.pi / N i) with hr
    have hγ : (0 : ℝ) < 2 * Real.pi / N i := div_pos Real.two_pi_pos (hN' i)
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.2 hk) hγ.le
    have hr1 : r ≤ 1 := by
      rw [hr, div_le_one hγ]
      have e : 2 * Real.pi * ((k : ℝ) + 1) / N i - 2 * Real.pi * k / N i = 2 * Real.pi / N i := by
        ring
      linarith
    rw [show v i k + r • (v i (k + 1) - v i k) - L i (φ i x) =
      (1 - r) • (v i k - L i (φ i x)) + r • (v i (k + 1) - L i (φ i x)) by module]
    exact (convex_closedBall (0 : F) (c / 4))
      (x := v i k - L i (φ i x)) (by simpa using hl₁)
      (y := v i (k + 1) - L i (φ i x)) (by simpa using hl₂)
      (sub_nonneg.2 hr1) hr0 (by ring) |> (by simpa using ·)
  -- the rates of the homotopy
  have hrate : ∀ i s₀ x y, x ≤ y → (∀ τ ∈ Icc (φ i x) (φ i y), ‖L i τ - L i s₀‖ ≤ R) →
      ∀ a ∈ Ico (0 : ℝ) 1, ∃ w m, 0 < m ∧
        MonoRate (fun t => (1 - a) • L i (φ i t) + a • polyPath (N i) (v i) t) w m x y := by
    intro i s₀ x y hxy hball a ha
    obtain ⟨w, hw, hedge⟩ := hwin i s₀
    have hLd : Differentiable ℝ (L i) := (L.contDiff i).differentiable (by simp)
    have hdc : Continuous fun τ => ⟪deriv (L i) τ, w⟫_ℝ :=
      ((L.contDiff i).continuous_deriv (by simp)).inner continuous_const
    obtain ⟨τ₀, hτ₀, hmin⟩ := (isCompact_Icc (a := φ i x) (b := φ i y)).exists_isMinOn
      (nonempty_Icc.2 (hφmono i hxy)) hdc.continuousOn
    have hm : 0 < ⟪deriv (L i) τ₀, w⟫_ℝ := hw τ₀ (hball τ₀ hτ₀)
    have hL : MonoRate (L i) w ⟪deriv (L i) τ₀, w⟫_ℝ (φ i x) (φ i y) :=
      monoRate_of_le_inner_deriv hLd fun τ hτ => hmin hτ
    have hP : MonoRate (polyPath (N i) (v i)) w 0 x y := by
      refine monoRate_polyPath (by linarith [hN i]) (v i) fun k hk hk' => ?_
      rw [zero_mul]
      have h1 := hφmono i hk.le
      have h2 := hφmono i hk'.le
      rw [hvert] at h1
      rw [hφk] at h2
      have hτ : max (φ i x) (θ' i k) ∈ Icc (θ' i k) (θ' i (k + 1)) :=
        ⟨le_max_right _ _, max_le h2 (hθ'lt i k).le⟩
      have h3 := (hclose' i k _ hτ).1
      have h4 := hball _ ⟨le_max_left _ _, max_le (hφmono i hxy) h1⟩
      exact hedge k (by
        have := norm_sub_le_norm_sub_add_norm_sub (v i k) (L i (max (φ i x) (θ' i k))) (L i s₀)
        linarith)
    refine ⟨w, (1 - a) * (⟪deriv (L i) τ₀, w⟫_ℝ * cc),
      mul_pos (sub_pos.2 ha.2) (mul_pos hm hcc), fun p q hp' hpq hq => ?_⟩
    have h1 := hL (φ i p) (φ i q) (hφmono i hp') (hφmono i hpq) (hφmono i hq)
    have h2 := hP p q hp' hpq hq
    rw [zero_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hlo' i p q hpq) hm.le
    rw [show (1 - a) • L i (φ i q) + a • polyPath (N i) (v i) q -
        ((1 - a) • L i (φ i p) + a • polyPath (N i) (v i) p) =
      (1 - a) • (L i (φ i q) - L i (φ i p)) +
        a • (polyPath (N i) (v i) q - polyPath (N i) (v i) p) by module,
      inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_nonneg ha.1 h2, mul_le_mul_of_nonneg_left (h3.trans h1) (sub_pos.2 ha.2).le]
  -- the homotopy
  obtain ⟨γ₀, hγ₀, hγ₀le⟩ := exists_pos_forall_le_of_finite
    (fun i => 2 * Real.pi / (N i : ℝ) / 2) fun i => half_pos (div_pos Real.two_pi_pos (hN' i))
  refine NearIso.of_segment (p₀ := fun i x => L i (φ i x)) (δ' := min γ₀ (η * ic / 2))
    (fun i => (L.contDiff i).continuous.comp (hφc i)) hp
    (fun i x => by simp only [hφ]; exact L.periodic i _) (fun i => periodic_polyPath _ (hv i))
    (lt_min hγ₀ (half_pos (mul_pos hη hic))) (fun a ha i j s t he => ?_) (fun a ha i s => ?_)
    (L.nearIso_comp hcc (one_div_pos.2 hic) hlo' hhi' hφ)
  · rcases ha.2.lt_or_eq with hlt | rfl
    swap
    · exact hinj i j s t (by simpa using he)
    have hnear : ∀ k x, ‖(1 - a) • L k (φ k x) + a • polyPath (N k) (v k) x - L k (φ k x)‖ ≤
        c / 4 := fun k x => by
      rw [show (1 - a) • L k (φ k x) + a • polyPath (N k) (v k) x - L k (φ k x) =
        a • (polyPath (N k) (v k) x - L k (φ k x)) by module, norm_smul,
        Real.norm_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (hpnear k x)
    have hclose2 : ‖L i (φ i s) - L j (φ j t)‖ < c := by
      have h1 := hnear i s
      have h2 := hnear j t
      rw [he] at h1
      rw [norm_sub_rev] at h1
      have := norm_sub_le_norm_sub_add_norm_sub (L i (φ i s))
        ((1 - a) • L j (φ j t) + a • polyPath (N j) (v j) t) (L j (φ j t))
      linarith
    obtain ⟨rfl, k, hk⟩ := hsep i j _ _ hclose2
    refine ⟨rfl, k, ?_⟩
    set q := fun x => (1 - a) • L i (φ i x) + a • polyPath (N i) (v i) x with hqdef
    have hφt : φ i (t + k * (2 * Real.pi)) = φ i t + k * (2 * Real.pi) := by
      have hper : Function.Periodic (fun x => φ i x - x) (2 * Real.pi) := fun x => by
        show φ i (x + 2 * Real.pi) - (x + 2 * Real.pi) = φ i x - x
        rw [hφ]
        ring
      have := hper.int_mul k t
      linarith
    have hqk : q (t + k * (2 * Real.pi)) = q t := by
      simp only [hqdef, hφt]
      rw [((periodic_polyPath (v i) (hv i)).int_mul k t),
        show L i (φ i t + k * (2 * Real.pi)) = L i (φ i t) from (L.periodic i).int_mul k _]
    have hq : q s = q (t + k * (2 * Real.pi)) := he.trans hqk.symm
    by_contra hne
    rcases lt_or_gt_of_ne (show s ≠ t + k * (2 * Real.pi) from fun h => hne (by linarith)) with
      h | h
    · obtain ⟨w, m, hm, hmr⟩ := hrate i (φ i s) _ _ h.le (fun τ hτ => hk τ
        (hφt ▸ Icc_subset_uIcc hτ)) a ⟨ha.1, hlt⟩
      exact hmr.ne hm le_rfl h le_rfl hq
    · obtain ⟨w, m, hm, hmr⟩ := hrate i (φ i s) _ _ h.le (fun τ hτ => hk τ
        (hφt ▸ Icc_subset_uIcc' hτ)) a ⟨ha.1, hlt⟩
      exact hmr.ne hm le_rfl h le_rfl hq.symm
  · rcases ha.2.lt_or_eq with hlt | rfl
    · have hpos := lt_min hγ₀ (half_pos (mul_pos hη hic))
      refine hrate i (φ i s) s _ (by linarith) (fun τ hτ => ?_) a ⟨ha.1, hlt⟩
      have h1 := hhi' i s (s + min γ₀ (η * ic / 2)) (by linarith)
      have h2 : 1 / ic * min γ₀ (η * ic / 2) ≤ η / 2 := by
        calc 1 / ic * min γ₀ (η * ic / 2) ≤ 1 / ic * (η * ic / 2) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (one_div_pos.2 hic).le
          _ = η / 2 := by field_simp
      rw [add_sub_cancel_left] at h1
      exact (hηle i _ τ (abs_lt.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)).trans (by linarith)
    · obtain ⟨w, m, hm, hmr⟩ := (isPLPath_polyPath (by linarith [hN i]) (v i)).locDir
        (div_pos Real.two_pi_pos (hN' i)) (by
          rw [div_lt_iff₀ (hN' i)]
          have : (3 : ℝ) ≤ N i := by exact_mod_cast hN i
          nlinarith [Real.pi_pos])
        (fun x y h => (hinj i i x y h).2) s
      refine ⟨w, m, hm, ?_⟩
      simpa using hmr.mono le_rfl (by linarith [min_le_left γ₀ (η * ic / 2), hγ₀le i])

end Link

end Knot
