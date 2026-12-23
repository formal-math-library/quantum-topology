/-
Cocycles along closed curves, and their extension over flat pieces of codimension two.
-/
import Canon.Lemmas.FundamentalGroup.CocycleLocalExtension
import Canon.Lemmas.FurtherProofs.HaydenSundberg.LinePotentials

/-!
# Extension of a cocycle over a connected piece of codimension two

A cocycle on the paths that avoid a connected flat piece of codimension two extends over the piece
as soon as it is trivial along one small circle about it.  Closed curves are parametrized by the
boundary of the square, the points of norm `1` of `ℝ × ℝ`.

## Main definitions and results

* `VanKampen.IsTrivialAlong`: a cocycle is trivial along a closed curve.
* `VanKampen.IsTrivialAlong.of_homotopy`: invariance under homotopies.
* `VanKampen.IsCocycleOn.exists_extension_of_meridian`: the extension.
-/

open Set Topology Function Metric

noncomputable section

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {U : Set X}
  {Φ : ∀ a b : X, Path a b → H}

/-- The cocycle `Φ` is trivial along the closed curve `f x`, `‖x‖ = 1`: it has a potential there. -/
def IsTrivialAlong (Φ : ∀ a b : X, Path a b → H) (f : ℝ × ℝ → X) : Prop :=
  ∃ φ : ℝ × ℝ → H, ∀ ⦃a b : ℝ × ℝ⦄ (p : Path a b) ⦃a' b' : X⦄ (q : Path a' b'),
    (∀ t, ‖p t‖ = 1) → (∀ t, q t = f (p t)) → φ a * Φ _ _ q * (φ b)⁻¹ = 1

namespace IsTrivialAlong

/-- A cocycle is trivial along the curves in a set on which it has a potential. -/
theorem of_isPotentialMod {K : Set X} {φ : X → H} (h : IsPotentialMod Φ ⊥ K φ) {f : ℝ × ℝ → X}
    (hf : ∀ x, ‖x‖ = 1 → f x ∈ K) : IsTrivialAlong Φ f := by
  refine ⟨fun x => φ (f x), fun a b p a' b' q hp hq => ?_⟩
  have h1 := Subgroup.mem_bot.1 (h q fun t => hq t ▸ hf _ (hp t))
  have ha : a' = f a := by simpa using hq 0
  have hb : b' = f b := by simpa using hq 1
  subst ha hb
  exact h1

/-- **Invariance under homotopies.** -/
theorem of_homotopy (hΦ : IsCocycleOn U Φ) {F : ℝ → ℝ × ℝ → X} (hF : Continuous (uncurry F))
    (hU : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ‖x‖ = 1 → F s x ∈ U) (h : IsTrivialAlong Φ (F 1)) :
    IsTrivialAlong Φ (F 0) := by
  obtain ⟨φ, hφ⟩ := h
  have hA : IsPotentialMod (fun _ _ p => Φ _ _ (p.map hF)) ⊥ {y : ℝ × ℝ × ℝ | y.1 = 1 ∧ ‖y.2‖ = 1}
      fun y => φ y.2 := fun a b p hp => Subgroup.mem_bot.2 <|
    hφ (p.map continuous_snd) (p.map hF) (fun t => (hp t).2) fun t => by
      change F (p t).1 (p t).2 = F 1 (p t).2
      rw [(hp t).1]
  have hG : Continuous (uncurry fun (y : ℝ × ℝ × ℝ) (u : ℝ) => (u, y.2)) := by fun_prop
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsPotentialMod (fun _ _ p => Φ _ _ (p.map hF)) ⊥
      {y : ℝ × ℝ × ℝ | y.1 = 0 ∧ ‖y.2‖ = 1} ψ :=
    ⟨_, hA.push (hΦ.comap hF) hG.continuousOn (fun y hy u hu => hU u hu _ hy.2)
      (fun y hy => Prod.ext hy.1.symm rfl) fun y hy => ⟨rfl, hy.2⟩⟩
  have h0 : Continuous fun x : ℝ × ℝ => ((0 : ℝ), x) := by fun_prop
  refine ⟨fun x => ψ (0, x), fun a b p a' b' q hp hq => ?_⟩
  rw [congr_of_forall_eq Φ q ((p.map h0).map hF) hq]
  exact Subgroup.mem_bot.1 (hψ (p.map h0) fun t => ⟨rfl, hp t⟩)

end IsTrivialAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The greater of the sizes of the two parts of a complex number. -/
private def size (u : ℂ) : ℝ := max |u.re| |u.im|

private theorem size_pos {u : ℂ} (h : u ≠ 0) : 0 < size u := by
  rw [size, lt_max_iff, abs_pos, abs_pos]
  by_contra! h'
  exact h (Complex.ext h'.1 h'.2)

private theorem size_smul {c : ℝ} (hc : 0 ≤ c) (u : ℂ) : size (c • u) = c * size u := by
  simp only [size, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg hc,
    mul_max_of_nonneg _ _ hc]

private theorem continuous_size : Continuous size := by
  unfold size
  fun_prop

/-- **Extension over a connected piece of codimension two.**  A cocycle on the paths inside an open
set that avoid a relatively closed piece `{0} × A`, with `A` open and connected, extends over the
piece if it is trivial along one circle about it. -/
theorem IsCocycleOn.exists_extension_of_meridian {O : Set (ℂ × E)} {A : Set E}
    {Φ : ∀ a b : ℂ × E, Path a b → H} (hO : IsOpen O) (hA : IsOpen A) (hAc : IsPreconnected A)
    (hAO : ∀ v ∈ A, ((0 : ℂ), v) ∈ O) (hD : IsOpen (O \ {0} ×ˢ A))
    (hΦ : IsCocycleOn (O \ {0} ×ˢ A) Φ) {v₀ : E} (hv₀ : v₀ ∈ A) {r : ℝ} (hr : 0 < r)
    (hrO : ∀ u : ℂ, |u.re| ≤ r → |u.im| ≤ r → (u, v₀) ∈ O)
    (hm : IsTrivialAlong Φ fun x => ((⟨r * x.1, r * x.2⟩ : ℂ), v₀)) :
    ∃ Ψ : ∀ a b : ℂ × E, Path a b → H, IsCocycleOn O Ψ ∧
      ∀ {a b : ℂ × E} (p : Path a b), (∀ t, p t ∈ O \ {0} ×ˢ A) → Ψ _ _ p = Φ _ _ p := by
  set D := O \ {(0 : ℂ)} ×ˢ A with hDdef
  -- a box about a point of the piece
  have hbox : ∀ v ∈ A, ∀ N ∈ 𝓝 ((0 : ℂ), v), ∃ ρ > 0, ball (0 : ℂ) ρ ×ˢ ball v ρ ⊆ O ∩ N ∧
      ball v ρ ⊆ A := by
    intro v hv N hN
    obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hO.mem_nhds (hAO v hv)) hN)
    obtain ⟨ρ', hρ', h'⟩ := Metric.isOpen_iff.1 hA v hv
    refine ⟨min ρ ρ', lt_min hρ hρ', fun y hy => h ?_,
      (ball_subset_ball (min_le_right _ _)).trans h'⟩
    exact mem_ball.2 (max_lt ((mem_ball.1 hy.1).trans_le (min_le_left _ _))
      ((mem_ball.1 hy.2).trans_le (min_le_left _ _)))
  have hboxD : ∀ {v : E} {ρ : ℝ}, ball v ρ ⊆ A → ∀ {y : ℂ × E}, y.2 ∈ ball v ρ → y ∈ O →
      (y ∈ D ↔ y.1 ≠ 0) := fun hv y hy hyO =>
    ⟨fun h h0 => h.2 ⟨h0, hv hy⟩, fun h => ⟨hyO, fun h' => h h'.1⟩⟩
  -- the points of the piece near which there is a potential
  let G : Set E := {v | ∃ U ∈ 𝓝 ((0 : ℂ), v), ∃ φ, IsPotentialMod Φ ⊥ (U ∩ D) φ}
  have hGo : IsOpen G := by
    refine isOpen_iff_mem_nhds.2 fun v ⟨U, hU, φ, hφ⟩ => ?_
    have h1 : ∀ᶠ v' in 𝓝 v, ((0 : ℂ), v') ∈ interior U :=
      (Continuous.prodMk_right (0 : ℂ)).continuousAt.eventually
        (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU))
    filter_upwards [h1] with v' hv'
    exact ⟨U, mem_interior_iff_mem_nhds.1 hv', φ, hφ⟩
  have hGc : closure G ∩ A ⊆ G := by
    rintro v ⟨hvG, hvA⟩
    obtain ⟨ρ, hρ, hρO, hρA⟩ := hbox v hvA univ Filter.univ_mem
    obtain ⟨v', hv', hv'v⟩ := Metric.mem_closure_iff.1 hvG ρ hρ
    rw [dist_comm] at hv'v
    obtain ⟨U, hU, φ, hφ⟩ := hv'
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨ball (0 : ℂ) ρ ×ˢ ball v ρ, prod_mem_nhds (ball_mem_nhds _ hρ) (ball_mem_nhds _ hρ), ?_⟩
    -- shrink the box to a small disc over `v'`
    set c : ℝ := min (ε / ρ) 1 with hc
    have hc0 : 0 < c := lt_min (div_pos hε hρ) one_pos
    have hc1 : c ≤ 1 := min_le_right _ _
    have hmov : ∀ y ∈ ball (0 : ℂ) ρ ×ˢ ball v ρ ∩ D, ∀ u ∈ Icc (0 : ℝ) 1,
        (((1 - u + u * c) • y.1, (1 - u) • y.2 + u • v') : ℂ × E) ∈
          ball (0 : ℂ) ρ ×ˢ ball v ρ ∩ D := by
      rintro y ⟨⟨hy1, hy2⟩, hyD⟩ u ⟨hu0, hu1⟩
      have hk : 0 < 1 - u + u * c := by nlinarith
      have hk1 : 1 - u + u * c ≤ 1 := by nlinarith
      have h2 : (1 - u) • y.2 + u • v' ∈ ball v ρ :=
        convex_ball v ρ hy2 hv'v (by linarith) hu0 (by ring)
      have h1 : (1 - u + u * c) • y.1 ∈ ball (0 : ℂ) ρ := by
        rw [mem_ball_zero_iff] at hy1 ⊢
        rw [norm_smul, Real.norm_of_nonneg hk.le]
        nlinarith [norm_nonneg y.1]
      refine ⟨⟨h1, h2⟩, (hboxD hρA h2 (hρO ⟨h1, h2⟩).1).2 ?_⟩
      exact smul_ne_zero hk.ne' ((hboxD hρA hy2 hyD.1).1 hyD)
    refine ⟨_, hφ.push hΦ (G := fun y u => ((1 - u + u * c) • y.1, (1 - u) • y.2 + u • v'))
      (by fun_prop) (fun y hy u hu => (hmov y hy u hu).2) (fun y hy => by simp) fun y hy => ?_⟩
    refine ⟨hεU (mem_ball.2 ?_), (hmov y hy 1 (right_mem_Icc.2 zero_le_one)).2⟩
    have hy1 := mem_ball_zero_iff.1 hy.1.1
    have h3 : ‖(1 - 1 + 1 * c) • y.1‖ < ε := by
      rw [norm_smul, sub_self, zero_add, one_mul, Real.norm_of_nonneg hc0.le]
      calc c * ‖y.1‖ < c * ρ := by gcongr
        _ ≤ ε / ρ * ρ := by gcongr; exact min_le_left _ _
        _ = ε := div_mul_cancel₀ ε hρ.ne'
    refine max_lt (by rwa [dist_zero_right]) ?_
    simpa using hε
  have hG0 : v₀ ∈ G := by
    obtain ⟨φ, hφ⟩ := hm
    obtain ⟨ρ, hρ, hρO, hρA⟩ := hbox v₀ hv₀ (ball 0 r ×ˢ univ)
      (prod_mem_nhds (ball_mem_nhds _ hr) Filter.univ_mem)
    -- the potential on the circle
    have h1 : IsPotentialMod Φ ⊥ {y : ℂ × E | size y.1 = r ∧ y.2 = v₀}
        fun y => φ (y.1.re / r, y.1.im / r) := by
      intro a b p hp
      have hc : Continuous fun y : ℂ × E => (y.1.re / r, y.1.im / r) := by fun_prop
      refine Subgroup.mem_bot.2 (hφ (p.map hc) p (fun t => ?_) fun t => ?_)
      · change max |(p t).1.re / r| |(p t).1.im / r| = 1
        rw [abs_div, abs_div, max_div_div_right (abs_nonneg r), abs_of_pos hr, div_eq_one_iff_eq hr.ne']
        exact (hp t).1
      · refine Prod.ext (Complex.ext ?_ ?_) (hp t).2
        · exact (mul_div_cancel₀ _ hr.ne').symm
        · exact (mul_div_cancel₀ _ hr.ne').symm
    -- the punctured disc over the same point, then the box
    have hs : ∀ {y : ℂ × E} {u : ℝ}, y.1 ≠ 0 → u ∈ Icc (0 : ℝ) 1 →
        0 < 1 - u + u * (r / size y.1) := fun {y u} hy hu => by
      rcases eq_or_lt_of_le hu.2 with rfl | h
      · simpa using div_pos hr (size_pos hy)
      · have := mul_nonneg hu.1 (div_pos hr (size_pos hy)).le
        linarith
    obtain ⟨ψ, hψ⟩ : ∃ ψ, IsPotentialMod Φ ⊥ {y : ℂ × E | (y.1 ≠ 0 ∧ size y.1 ≤ r) ∧ y.2 = v₀} ψ := by
      refine ⟨_, h1.push hΦ (G := fun y u => ((1 - u + u * (r / size y.1)) • y.1, y.2)) ?_
        (fun y hy u hu => ?_) (fun y hy => by simp) fun y hy => ⟨?_, hy.2⟩⟩
      · have : ContinuousOn (fun z : (ℂ × E) × ℝ => r / size z.1.1)
            ({y : ℂ × E | (y.1 ≠ 0 ∧ size y.1 ≤ r) ∧ y.2 = v₀} ×ˢ Icc 0 1) :=
          continuousOn_const.div (continuous_size.comp (by fun_prop)).continuousOn
            fun z hz => (size_pos hz.1.1.1).ne'
        exact ((continuousOn_const.sub continuousOn_snd).add (continuousOn_snd.mul this)).smul
          (by fun_prop) |>.prodMk (by fun_prop)
      · have h3 := hs hy.1.1 hu
        have h4 : size ((1 - u + u * (r / size y.1)) • y.1) ≤ r := by
          rw [size_smul h3.le, add_mul, mul_assoc, div_mul_cancel₀ r (size_pos hy.1.1).ne']
          nlinarith [hy.1.2, hu.1, hu.2]
        rw [hy.2]
        exact ⟨hrO _ ((le_max_left _ _).trans h4) ((le_max_right _ _).trans h4),
          fun h => smul_ne_zero h3.ne' hy.1.1 h.1⟩
      · have h3 := hs hy.1.1 (right_mem_Icc.2 zero_le_one)
        rw [size_smul h3.le, sub_self, zero_add, one_mul, div_mul_cancel₀ r (size_pos hy.1.1).ne']
    refine ⟨_, prod_mem_nhds (ball_mem_nhds _ hρ) (ball_mem_nhds _ hρ), _,
      hψ.push hΦ (G := fun y u => (y.1, (1 - u) • y.2 + u • v₀)) (by fun_prop)
      (fun y hy u hu => ?_) (fun y hy => by simp) fun y hy => ⟨⟨?_, ?_⟩, by simp⟩⟩
    · have h2 : (1 - u) • y.2 + u • v₀ ∈ ball v₀ ρ :=
        convex_ball v₀ ρ hy.1.2 (mem_ball_self hρ) (sub_nonneg.2 hu.2) hu.1 (by ring)
      have h3 : (y.1, (1 - u) • y.2 + u • v₀) ∈ ball (0 : ℂ) ρ ×ˢ ball v₀ ρ := ⟨hy.1.1, h2⟩
      exact (hboxD hρA h3.2 (hρO h3).1).2 ((hboxD hρA hy.1.2 hy.2.1).1 hy.2)
    · exact (hboxD hρA hy.1.2 hy.2.1).1 hy.2
    · have h2 := (mem_ball_zero_iff.1 (hρO hy.1).2.1).le
      exact max_le ((Complex.abs_re_le_norm _).trans h2) ((Complex.abs_im_le_norm _).trans h2)
  have hAG := hAc.subset_of_closure_inter_subset hGo ⟨v₀, hv₀, hG0⟩ hGc
  refine hΦ.exists_extension_of_local sdiff_subset (fun x hx => ?_) fun x hx N hN => ?_
  · by_cases hxD : x ∈ D
    · obtain ⟨ρ, hρ, h⟩ := Metric.isOpen_iff.1 hD x hxD
      obtain ⟨φ, hφ⟩ := hΦ.exists_isPotentialMod_convex (convex_ball x ρ) h
      refine ⟨ball x ρ, ball_mem_nhds x hρ, fun p hp => ?_⟩
      have := Subgroup.mem_bot.1 (hφ p fun t => (hp t).1)
      rwa [mul_inv_eq_one, mul_eq_left] at this
    · obtain ⟨⟨h0, hA⟩⟩ : Nonempty (x.1 = 0 ∧ x.2 ∈ A) := by
        by_contra h
        exact hxD ⟨hx, fun h' => h ⟨h'⟩⟩
      obtain ⟨U, hU, φ, hφ⟩ := hAG hA
      refine ⟨U, by rwa [← h0] at hU, fun p hp => ?_⟩
      have := Subgroup.mem_bot.1 (hφ p hp)
      rwa [mul_inv_eq_one, mul_eq_left] at this
  · by_cases hxD : x ∈ D
    · obtain ⟨ρ, hρ, h⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hD.mem_nhds hxD) hN)
      refine ⟨ball x ρ, ball_mem_nhds x hρ, fun y hy => (h hy).2, ?_⟩
      rw [inter_eq_left.2 fun y hy => (h hy).1]
      exact (convex_ball x ρ).isPathConnected ⟨x, mem_ball_self hρ⟩
    · obtain ⟨⟨h0, hA⟩⟩ : Nonempty (x.1 = 0 ∧ x.2 ∈ A) := by
        by_contra h
        exact hxD ⟨hx, fun h' => h ⟨h'⟩⟩
      obtain ⟨ρ, hρ, hρO, hρA⟩ := hbox x.2 hA N (by rwa [← h0])
      refine ⟨ball (0 : ℂ) ρ ×ˢ ball x.2 ρ, ?_, fun y hy => (hρO hy).2, ?_⟩
      · rw [← Prod.mk.eta (p := x), h0]
        exact prod_mem_nhds (ball_mem_nhds _ hρ) (ball_mem_nhds _ hρ)
      · convert (FurtherProofs.HaydenSundberg.isPathConnected_ball_diff_singleton 0 hρ).prod
          ((convex_ball x.2 ρ).isPathConnected ⟨x.2, mem_ball_self hρ⟩) using 1
        ext y
        constructor
        · rintro ⟨⟨h1, h2⟩, hy⟩
          exact ⟨⟨h1, (hboxD hρA h2 hy.1).1 hy⟩, h2⟩
        · rintro ⟨⟨h1, h1'⟩, h2⟩
          exact ⟨⟨h1, h2⟩, (hboxD hρA h2 (hρO ⟨h1, h2⟩).1).2 h1'⟩

end VanKampen

end
