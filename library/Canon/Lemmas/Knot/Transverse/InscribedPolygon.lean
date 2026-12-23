/-
Transverse polygons inscribed in a transverse link.
-/
import Canon.Lemmas.Knot.Transverse.NearClass
import Canon.Lemmas.Knot.Transverse.ContactBounds
import Canon.Lemmas.Knot.Braided

/-!
# Transverse polygons inscribed in a transverse link

`Knot.Link.IsTransverse.exists_polygon`: a transverse link has an injective transverse polygon
without radial edges such that the links near it are transversely isotopic to the given link;
`Knot.Link.IsTransverse.exists_polygon_near`: with fixed bounds, it may be as near to the link as
wanted, also in the directions of its edges.
Its vertices are points of the link at equally spaced parameters, moved slightly and
horizontally around small circles.
-/

open scoped InnerProductSpace Manifold ContDiff

open PolyLink

noncomputable section

namespace Knot

/-- A quadratic polynomial with nonzero leading coefficient has finitely many roots. -/
theorem finite_setOf_quadratic_eq_zero {a b c : ℝ} (ha : a ≠ 0) :
    {x : ℝ | a * x ^ 2 + b * x + c = 0}.Finite := by
  rcases {x : ℝ | a * x ^ 2 + b * x + c = 0}.eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]
    exact Set.finite_empty
  · refine (Set.toFinite {x₀, -b / a - x₀}).subset fun x hx => ?_
    simp only [Set.mem_ofPred_eq] at hx hx₀
    rcases mul_eq_zero.1 (show (x - x₀) * (a * (x + x₀) + b) = 0 by linarith) with h | h
    · exact Or.inl (sub_eq_zero.1 h)
    · refine Or.inr (?_ : x = -b / a - x₀)
      field_simp
      linarith

namespace Link

variable {n : ℕ}

/-- A transverse link has a positive lower bound for the contact form on its velocities and a
bound for its speed. -/
theorem IsTransverse.exists_bounds {L : Link (𝓡 3) R3 n} (hL : L.IsTransverse) :
    ∃ m D, 0 < m ∧ 1 ≤ D ∧ (∀ i t, m ≤ ⟪deriv (L i) t, contactDir (L i t)⟫_ℝ) ∧
      (∀ i t, ‖deriv (L i) t‖ ≤ D) ∧ ∀ i s t, ‖L i t - L i s‖ ≤ D * |t - s| := by
  have hdc : ∀ i, Continuous (deriv (L i)) := fun i => (L.contDiff i).continuous_deriv (by simp)
  have hdper : ∀ i, Function.Periodic (deriv (L i)) (2 * Real.pi) := fun i =>
    Perturbation.periodic_deriv (L.periodic i)
  have hwc : ∀ i, Continuous fun t => contactDir (L i t) := fun i => by
    have := (L.contDiff i).continuous
    unfold contactDir quarterTurn
    fun_prop
  have hm : ∀ i, ∃ m, 0 < m ∧ ∀ t, m ≤ ⟪deriv (L i) t, contactDir (L i t)⟫_ℝ := fun i => by
    obtain ⟨m, hm, H⟩ := Perturbation.exists_pos_le_of_periodic Real.two_pi_pos
      ((hdc i).inner (hwc i)) (fun t => by simp only [hdper i t, L.periodic i t])
      (fun t => standardContactForm_eq_inner (L i t) (deriv (L i) t) ▸ hL i t)
    exact ⟨m, hm, H⟩
  have hD : ∀ i, ∃ D, ∀ t, ‖deriv (L i) t‖ ≤ D := fun i => by
    obtain ⟨D, hD⟩ := ((hdper i).comp (fun v : R3 => ‖v‖)).compact_of_continuous
      Real.two_pi_pos.ne' (hdc i).norm |>.bddAbove
    exact ⟨D, fun t => hD ⟨t, rfl⟩⟩
  choose m hm0 hm using hm
  choose D hD using hD
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_forall_le_of_finite m hm0
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range D).bddAbove
  have hDle : ∀ i t, ‖deriv (L i) t‖ ≤ max D₀ 1 := fun i t =>
    ((hD i t).trans (hD₀ ⟨i, rfl⟩)).trans (le_max_left _ _)
  refine ⟨m₀, max D₀ 1, hm₀, le_max_right _ _, fun i t => (hm₀le i).trans (hm i t), hDle,
    fun i s t => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x (_ : x ∈ Set.univ) => ((L.contDiff i).differentiable (by simp)) x)
    (fun x _ => hDle i x) convex_univ (Set.mem_univ s) (Set.mem_univ t)
  rwa [Real.norm_eq_abs] at h

/-- **Inscribed transverse polygons.**  A transverse link has, for some bounds, injective
transverse polygons without radial edges as near as wanted, with short edges along its velocity,
such that the links near them are transversely isotopic to the link. -/
theorem IsTransverse.exists_polygon_near {L : Link (𝓡 3) R3 n} (hL : L.IsTransverse) :
    ∃ μ C : ℝ, ∀ tol, 0 < tol → ∃ (B : Fin n → Set ℝ) (γ : ℝ) (q : Fin n → ℝ → R3),
      IsTransPath B γ μ C q ∧
      (∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) ∧ NearTransverseIso q L ∧
      (∀ i t, ‖q i t - L i t‖ ≤ tol) ∧ ∀ i a b, IsGap (B i) a b → b - a ≤ tol ∧
        ∀ τ ∈ Set.Icc a b, ‖q i b - q i a - (b - a) • deriv (L i) τ‖ ≤ tol * (b - a) := by
  obtain ⟨m, D, hm, hD, hrate, hspeed, hlip⟩ := hL.exists_bounds
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD
  -- near the link the velocities pair well with the contact directions
  have hpair : ∀ i τ Y, ‖Y - L i τ‖ ≤ m / (2 * D) →
      m / 2 ≤ ⟪deriv (L i) τ, contactDir Y⟫_ℝ := by
    intro i τ Y hY
    have e : ⟪deriv (L i) τ, contactDir Y⟫_ℝ = ⟪deriv (L i) τ, contactDir (L i τ)⟫_ℝ +
        ((Y - L i τ) 0 * deriv (L i) τ 1 - (Y - L i τ) 1 * deriv (L i) τ 0) := by
      simp only [inner_contactDir, PiLp.sub_apply]
      ring
    have herr := neg_le_of_abs_le (abs_angular_le (Y - L i τ) (deriv (L i) τ))
    have h1 := mul_le_mul hY (hspeed i τ) (norm_nonneg _) (by positivity)
    have e2 : m / (2 * D) * D = m / 2 := by field_simp
    linarith [hrate i τ]
  set μ := m / 4
  set C := D + 1
  have hC0 : 0 < C := by positivity
  set r := μ / (8 * C ^ 2) with hr
  have hrpos : 0 < r := by positivity
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => L i t)
    (fun i => ((L.contDiff i).continuous).comp continuous_snd) (fun _ i => L.periodic i)
    (fun _ i j s t h => L.injective h) hrpos
  refine ⟨μ, C, fun tol htol => ?_⟩
  set T := min (m / (2 * D)) (min (μ / (4 * C)) (min (c / 4) tol)) with hT
  have hTpos : 0 < T :=
    lt_min (by positivity) (lt_min (by positivity) (lt_min (by linarith) htol))
  -- a scale at which the velocities are nearly constant
  have hmod : ∀ i, ∃ δ, 0 < δ ∧ ∀ ⦃x y⦄, dist x y < δ →
      dist (deriv (L i) x) (deriv (L i) y) < tol / 2 := fun i =>
    Metric.uniformContinuous_iff.1 (Perturbation.uniformContinuous_of_periodic Real.two_pi_pos
      ((L.contDiff i).continuous_deriv (by simp)) (Perturbation.periodic_deriv (L.periodic i)))
      _ (half_pos htol)
  choose δ hδ0 hδ using hmod
  obtain ⟨δ₀, hδ₀, hδle⟩ := exists_pos_forall_le_of_finite δ hδ0
  have hT1 : T ≤ m / (2 * D) := min_le_left _ _
  have hT2 : T ≤ μ / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hT3 : T ≤ c / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hT4 : T ≤ tol := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the number of edges
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * Real.pi / min (T / (32 * C)) (min (δ₀ / 2) tol)) 3)
  have hN3 : 3 < N := by exact_mod_cast (le_max_right _ _).trans_lt hN
  have hN0 : 0 < N := by omega
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  set h := 2 * Real.pi / N with hh
  have hπ := Real.pi_pos
  have hhpos : 0 < h := by positivity
  have hhmin : h ≤ min (T / (32 * C)) (min (δ₀ / 2) tol) := by
    have h1 := ((le_max_left _ _).trans_lt hN).le
    rw [div_le_iff₀ (lt_min (by positivity) (lt_min (by positivity) htol))] at h1
    rw [hh, div_le_iff₀ hN']
    linarith
  have hhT : h ≤ T / (32 * C) := hhmin.trans (min_le_left _ _)
  have hhδ : h ≤ δ₀ / 2 := hhmin.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hhtol : h ≤ tol := hhmin.trans ((min_le_right _ _).trans (min_le_right _ _))
  set Bk : Set ℝ := {x | ∃ k : ℤ, x = 2 * Real.pi * k / N} with hBk
  have hBS : IsBreakSet Bk h := isBreakSet_vertices hN0
  -- the inscribed polygon
  set v₀ : Fin n → ℤ → R3 := fun i k => L i (2 * Real.pi * k / N)
  have hv₀ : ∀ i k, v₀ i (k + N) = v₀ i k := fun i k => by
    simp only [v₀]
    rw [show 2 * Real.pi * ((k + N : ℤ) : ℝ) / N = 2 * Real.pi * k / N + 2 * Real.pi by
      push_cast; field_simp]
    exact L.periodic i _
  have h₀ : IsTransPath (fun _ => Bk) h (m / 2) D fun i => polyPath N (v₀ i) := by
    refine ⟨half_pos hm, hD0, fun _ => hBS, fun i => isPLPath_polyPath hN0 _,
      fun i => periodic_polyPath _ (hv₀ i), fun i a b hg => ?_, fun i a b hg => ?_⟩
    all_goals
      obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
      have e : (2 * Real.pi * (k + 1) / N : ℝ) = 2 * Real.pi * ((k + 1 : ℤ) : ℝ) / N := by simp
      rw [e, polyPath_vertex hN0, polyPath_vertex hN0, ← e]
    · rw [← inner_sub_contactDir]
      set a := 2 * Real.pi * (k : ℝ) / N with ha
      set b := 2 * Real.pi * ((k : ℝ) + 1) / N with hb
      have hab : b - a = h := by rw [ha, hb, hh]; ring
      have hd : ∀ τ, HasDerivAt (fun x => ⟪L i x, contactDir (L i a)⟫_ℝ)
          ⟪deriv (L i) τ, contactDir (L i a)⟫_ℝ τ := fun τ => by
        simpa using (((L.contDiff i).differentiable (by simp)) τ).hasDerivAt.inner ℝ
          (hasDerivAt_const τ (contactDir (L i a)))
      have key := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc a b)
        (f := fun x => ⟪L i x, contactDir (L i a)⟫_ℝ) (C := m / 2)
        (fun x _ => (hd x).continuousAt.continuousWithinAt)
        (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hd x).deriv]
          refine hpair i x _ ?_
          rw [norm_sub_rev]
          refine (hlip i a x).trans ?_
          rw [abs_of_pos (sub_pos.2 hx.1)]
          calc D * (x - a) ≤ C * (T / (32 * C)) :=
                mul_le_mul (by simp [C]) (by linarith [hx.2]) (by linarith [hx.1]) (by positivity)
            _ = T / 32 := by field_simp
            _ ≤ m / (2 * D) := by linarith)
        a ⟨le_rfl, by linarith⟩ b ⟨by linarith, le_rfl⟩ (by linarith)
      rw [inner_sub_left]
      simpa [v₀, hb] using key
    · refine le_of_le_of_eq (hlip i _ _) ?_
      push_cast
      rw [abs_of_pos]
      rw [← sub_div]
      have : 2 * Real.pi * ((k : ℝ) + 1) - 2 * Real.pi * k = 2 * Real.pi := by ring
      rw [this]
      positivity
  obtain ⟨η, hη, hpert⟩ := h₀.exists_bounds_of_close
  -- a small circular displacement makes no edge radial
  set p : ℤ → R3 := fun k => !₂[Real.cos (2 * Real.pi * k / N), Real.sin (2 * Real.pi * k / N), 0]
    with hp
  have hpN : ∀ k, p (k + N) = p k := fun k => by
    simp only [hp]
    rw [show 2 * Real.pi * ((k + N : ℤ) : ℝ) / N = 2 * Real.pi * k / N + 2 * Real.pi by
      push_cast; field_simp, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hsin : 0 < Real.sin h := Real.sin_pos_of_pos_of_lt_pi hhpos (by
    have : (3 : ℝ) < N := by exact_mod_cast hN3
    rw [hh, div_lt_iff₀ hN']
    nlinarith)
  have hpcross : ∀ k, cross2 (p k) (p (k + 1)) = Real.sin h := fun k => by
    rw [show h = 2 * Real.pi * ((k + 1 : ℤ) : ℝ) / N - 2 * Real.pi * k / N by
      rw [hh]; push_cast; ring, Real.sin_sub]
    simp [cross2, hp]
    ring
  set bad : Set ℝ := ⋃ i : Fin n, ⋃ r : Fin N,
    {x | Real.sin h * x ^ 2 +
      (cross2 (v₀ i r) (p ((r : ℤ) + 1)) + cross2 (p r) (v₀ i ((r : ℤ) + 1))) * x +
        cross2 (v₀ i r) (v₀ i ((r : ℤ) + 1)) = 0}
  have hbad : bad.Finite := Set.finite_iUnion fun i => Set.finite_iUnion fun r =>
    finite_setOf_quadratic_eq_zero hsin.ne'
  obtain ⟨ε, ⟨hε0, hεle⟩, hεbad⟩ :=
    ((Set.Ioo_infinite (lt_min hη (lt_min (by positivity : (0 : ℝ) < T / 64)
      (by positivity : (0 : ℝ) < tol * h / 4)))).sdiff hbad).nonempty
  set v : Fin n → ℤ → R3 := fun i k => v₀ i k + ε • p k
  have hv : ∀ i k, v i (k + N) = v i k := fun i k => by simp only [v, hv₀, hpN]
  set q := fun i => polyPath N (v i) with hq
  have hpnorm : ∀ k, ‖p k‖ = 1 := fun k => by
    rw [EuclideanSpace.norm_eq]
    simp [hp, Fin.sum_univ_three]
  have hclose₀ : ∀ i k, ‖v i k - v₀ i k‖ = ε := fun i k => by
    simp [v, norm_smul, hpnorm, abs_of_pos hε0]
  obtain ⟨h₁, -⟩ := hpert q (fun i => periodic_polyPath _ (hv i))
    (fun i => isPLPath_polyPath hN0 _) fun i x hx => by
      obtain ⟨k, rfl⟩ := hx
      rw [hq]
      simp only [polyPath_vertex hN0]
      rw [hclose₀]
      linarith [min_le_left η (min (T / 64) (tol * h / 4))]
  rw [show m / 2 / 2 = μ by simp only [μ]; ring] at h₁
  -- the polygon is close to the link
  have hqL : ∀ i t, ‖q i t - L i t‖ ≤ T / 8 := by
    intro i t
    obtain ⟨a, b, hg, hat, htb⟩ := hBS.exists_gap t
    obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
    set a := 2 * Real.pi * (k : ℝ) / N with ha
    have hta : |t - a| ≤ h := by
      rw [abs_of_nonneg (sub_nonneg.2 hat), hh]
      rw [show 2 * Real.pi * ((k : ℝ) + 1) / N = a + 2 * Real.pi / N by rw [ha]; ring] at htb
      linarith
    have h2 : ‖q i t - q i a‖ ≤ C * h :=
      (h₁.norm_sub_le_mul i).trans (mul_le_mul_of_nonneg_left hta (by positivity))
    have h3 : ‖q i a - L i a‖ = ε := by
      rw [ha, hq]
      simp only [polyPath_vertex hN0]
      exact hclose₀ i k
    have h4 : ‖L i t - L i a‖ ≤ D * h :=
      (hlip i a t).trans (mul_le_mul_of_nonneg_left hta hD0.le)
    have h5 : C * h ≤ T / 32 := by
      refine (mul_le_mul_of_nonneg_left hhT (by positivity)).trans_eq ?_
      field_simp
    have h6 : D * h ≤ C * h := mul_le_mul_of_nonneg_right (by simp [C]) hhpos.le
    have e : q i t - L i t = (q i t - q i a) + (q i a - L i a) - (L i t - L i a) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_add_le (q i t - q i a) (q i a - L i a), min_le_right η (min (T / 64) (tol * h / 4)),
      min_le_left (T / 64) (tol * h / 4)]
  have e4 : μ / (4 * C ^ 2) = r + r := by rw [hr]; ring_nf
  refine ⟨fun _ => Bk, h, q, h₁, ?_, fun i a b hg => ?_,
    ⟨r, hrpos, T / 8, by positivity, fun M hM => ?_⟩, fun i t => (hqL i t).trans (by linarith),
    fun i a b hg => ?_⟩
  · refine eq_of_farSep_of_close (hfar ()) h₁.periodic
      (fun i t => (hqL i t).trans_lt (by linarith)) fun i s t hst ht => ?_
    exact (h₁.monoRate i (x := s) (X := q i s) (by rw [sub_self, norm_zero]; positivity)).ne
      (by positivity) (by linarith) hst (by linarith)
  · obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
    have e : (2 * Real.pi * (k + 1) / N : ℝ) = 2 * Real.pi * ((k + 1 : ℤ) : ℝ) / N := by simp
    rw [e, hq]
    simp only [polyPath_vertex hN0]
    obtain ⟨r, hr⟩ : ∃ r : Fin N, ∃ j : ℤ, k = (r : ℤ) + j * N := by
      have h1 := Int.emod_lt_of_pos k (show (0 : ℤ) < N by exact_mod_cast hN0)
      have h2 := Int.emod_nonneg k (show (N : ℤ) ≠ 0 by exact_mod_cast hN0.ne')
      exact ⟨⟨(k % N).toNat, by omega⟩, k / N, by
        rw [Int.toNat_of_nonneg h2]
        linarith [Int.emod_add_mul_ediv k N]⟩
    obtain ⟨j, rfl⟩ := hr
    have hperv : ∀ l, v i (l + j * N) = v i l := fun l =>
      (Function.Periodic.int_mul (f := v i) (c := (N : ℤ)) (hv i) j) l
    rw [hperv, show (r : ℤ) + j * N + 1 = (r : ℤ) + 1 + j * N by ring, hperv]
    intro h0
    refine hεbad (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨r, ?_⟩⟩)
    simp only [Set.mem_ofPred_eq]
    rw [← hpcross r, ← h0]
    simp [v, cross2]
    ring
  · have hML : ∀ i t, ‖M i t - L i t‖ ≤ T / 4 := fun i t => by
      linarith [norm_sub_le_norm_sub_add_norm_sub (M i t) (q i t) (L i t), hM.1 i t, hqL i t]
    have hdirM : ∀ i x Y τ, x - r ≤ τ → τ ≤ x + r → ‖Y - L i x‖ ≤ T / 4 →
        0 < ⟪deriv (M i) τ, contactDir Y⟫_ℝ := fun i x Y τ h1 h2 hY => by
      refine hM.2 i τ _ (μ / 2) (by positivity) ((h₁.monoRate i ?_).mono (lo := x - μ / (4 * C ^ 2))
        (hi := x + μ / (4 * C ^ 2)) (by linarith) (by linarith))
      have h4 := norm_sub_le_norm_sub_add_norm_sub Y (L i x) (q i x)
      rw [norm_sub_rev (L i x) (q i x)] at h4
      linarith [hqL i x]
    refine Link.transverselyIsotopic_of_contactDir L M (hfar ()) (e := T / 4) (by linarith)
      (fun i t => by rw [sub_self, norm_zero]; positivity) hML (fun a ha i t => ?_)
      fun i s τ h1 h2 => ?_
    · have hY : ‖(1 - a) • L i t + a • M i t - L i t‖ ≤ T / 4 := by
        rw [show (1 - a) • L i t + a • M i t - L i t = a • (M i t - L i t) by module, norm_smul,
          Real.norm_of_nonneg ha.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans (hML i t)
      exact ⟨lt_of_lt_of_le (half_pos hm) (hpair i t _ (hY.trans (by linarith))),
        hdirM i t _ t (by linarith) (by linarith) hY⟩
    · refine ⟨lt_of_lt_of_le (half_pos hm) (hpair i τ _ ?_),
        hdirM i s _ τ (by linarith) h2 (by rw [sub_self, norm_zero]; positivity)⟩
      rw [norm_sub_rev]
      refine (hlip i s τ).trans ?_
      rw [abs_of_nonneg (sub_nonneg.2 h1)]
      calc D * (τ - s) ≤ C * r := mul_le_mul (by simp [C]) (by linarith) (by linarith) (by positivity)
        _ = m / (32 * C) := by rw [hr]; simp only [μ]; field_simp; ring
        _ ≤ m / (2 * D) :=
            div_le_div_of_nonneg_left hm.le (by positivity) (by simp only [C]; linarith)
  · obtain ⟨k, rfl, rfl⟩ := exists_of_isGap_vertices hN0 hg
    set a := 2 * Real.pi * (k : ℝ) / N with ha
    set b := 2 * Real.pi * ((k : ℝ) + 1) / N with hb
    have hab : b - a = h := by rw [ha, hb, hh]; ring
    refine ⟨hab.trans_le hhtol, fun τ hτ => ?_⟩
    have hder : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun y => L i y - y • deriv (L i) τ)
        (deriv (L i) x - deriv (L i) τ) (Set.Icc a b) x := fun x _ =>
      ((((L.contDiff i).differentiable (by simp)) x).hasDerivAt.sub
        (by simpa using (hasDerivAt_id x).smul_const (deriv (L i) τ))).hasDerivWithinAt
    have hsmall : ∀ x ∈ Set.Icc a b, ‖deriv (L i) x - deriv (L i) τ‖ ≤ tol / 2 := fun x hx => by
      rw [← dist_eq_norm]
      refine (hδ i (lt_of_le_of_lt (Real.dist_le_of_mem_Icc hx hτ) ?_)).le
      linarith [hδle i]
    have key := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hder hsmall
      (Set.left_mem_Icc.2 (by linarith)) (Set.right_mem_Icc.2 (by linarith))
    rw [Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ b - a)] at key
    have ea : ‖q i a - L i a‖ = ε := by
      rw [ha, hq]
      simp only [polyPath_vertex hN0]
      exact hclose₀ i k
    have eb : ‖q i b - L i b‖ = ε := by
      rw [hb, show 2 * Real.pi * ((k : ℝ) + 1) / N = 2 * Real.pi * ((k + 1 : ℤ) : ℝ) / N by simp, hq]
      simp only [polyPath_vertex hN0]
      exact hclose₀ i (k + 1)
    have e : q i b - q i a - (b - a) • deriv (L i) τ =
        (L i b - b • deriv (L i) τ - (L i a - a • deriv (L i) τ)) +
          ((q i b - L i b) - (q i a - L i a)) := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    linarith [norm_sub_le (q i b - L i b) (q i a - L i a),
      min_le_right η (min (T / 64) (tol * h / 4)), min_le_right (T / 64) (tol * h / 4),
      show tol * (b - a) = tol * h by rw [hab]]

/-- **An inscribed transverse polygon.**  A transverse link has an injective transverse polygon,
none of whose edges is radial, such that the links near it are transversely isotopic to the
link. -/
theorem IsTransverse.exists_polygon {L : Link (𝓡 3) R3 n} (hL : L.IsTransverse) :
    ∃ (B : Fin n → Set ℝ) (γ μ C : ℝ) (q : Fin n → ℝ → R3), IsTransPath B γ μ C q ∧
      (∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      (∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) ≠ 0) ∧ NearTransverseIso q L := by
  obtain ⟨μ, C, H⟩ := hL.exists_polygon_near
  obtain ⟨B, γ, q, h, hinj, hne, hiso, -, -⟩ := H 1 one_pos
  exact ⟨B, γ, μ, C, q, h, hinj, hne, hiso⟩

end Link

end Knot
