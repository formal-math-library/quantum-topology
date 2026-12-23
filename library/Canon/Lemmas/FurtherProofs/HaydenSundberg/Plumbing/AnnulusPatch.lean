/-
Cocycles along the boundary of a patch of an annulus.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Plumbing.MeridianExtension

/-!
# A family of closed curves with one bad patch

Let a family of closed curves run inside the domain of a cocycle, but for a small patch of the
annulus of its parameters.  If the cocycle is trivial along the first and along the last curve,
then it is trivial along the boundary of the patch.  So the meridian of a surface that the family
crosses in one point is trivial.

## Main results

* `VanKampen.IsTrivialAlong.of_disc`: curves that bound a square.
* `VanKampen.IsTrivialAlong.of_annulus`: the boundary of the patch.
-/

open Set Metric

namespace VanKampen

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {U : Set X}
  {Φ : ∀ a b : X, Path a b → H}

namespace IsTrivialAlong

/-- Only the points of norm `1` matter. -/
theorem congr {f g : ℝ × ℝ → X} (h : IsTrivialAlong Φ f) (hfg : ∀ x, ‖x‖ = 1 → g x = f x) :
    IsTrivialAlong Φ g :=
  h.imp fun _ hφ _ _ p _ _ q hp hq => hφ p q hp fun t => (hq t).trans (hfg _ (hp t))

/-- A cocycle is trivial along a curve that bounds a square in its domain. -/
theorem of_disc (hΦ : IsCocycleOn U Φ) {f : ℝ × ℝ → X} (hf : Continuous f)
    (hU : ∀ x, ‖x‖ ≤ 1 → f x ∈ U) : IsTrivialAlong Φ f := by
  obtain ⟨φ, hφ⟩ := (hΦ.comap hf).exists_isPotentialMod_convex (convex_closedBall (0 : ℝ × ℝ) 1)
    fun x hx => hU x (mem_closedBall_zero_iff.1 hx)
  refine ⟨φ, fun a b p a' b' q hp hq => ?_⟩
  rw [congr_of_forall_eq Φ q (p.map hf) hq]
  exact Subgroup.mem_bot.1 (hφ p fun t => mem_closedBall_zero_iff.2 (hp t).le)

/-- The curve around the square without the open piece `|x| < a` of its lower side is connected. -/
private theorem joinedIn_arc {a : ℝ} (ha : a ≤ 1) {x : ℝ × ℝ} (hx : ‖x‖ = 1)
    (hxa : x.2 = -1 → a ≤ |x.1|) (ha0 : 0 < a) :
    JoinedIn {y : ℝ × ℝ | ‖y‖ = 1 ∧ (y.2 = -1 → a ≤ |y.1|)} x (0, 1) := by
  set g : ℝ → ℝ × ℝ := fun u => (1 - u) • x + u • (0, 1) with hg
  have hg1 : ∀ u, (g u).1 = (1 - u) * x.1 := fun u => by simp [hg]
  have hg2 : ∀ u, (g u).2 = (1 - u) * x.2 + u := fun u => by simp [hg]
  have hx1 := abs_le.1 ((norm_fst_le x).trans_eq hx)
  have hx2 := abs_le.1 ((norm_snd_le x).trans_eq hx)
  -- the moving point looks down through the open piece only if it starts there
  have key : ∀ u ∈ Icc (0 : ℝ) 1, (g u).2 ≤ 0 → a * |(g u).2| ≤ |(g u).1| := by
    rintro u ⟨hu0, hu1⟩ h
    rw [hg2] at h
    have h1 : u < 1 := hu1.lt_of_ne fun h1 => by rw [h1] at h; norm_num at h
    have h2 : x.2 ≤ 0 := by
      by_contra! h2
      nlinarith
    rw [hg1, hg2, abs_of_nonpos h, abs_mul, abs_of_pos (sub_pos.2 h1)]
    have h3 : a * -x.2 ≤ |x.1| := by
      rcases eq_or_ne x.2 (-1) with h4 | h4
      · rw [h4, neg_neg, mul_one]
        exact hxa h4
      · have h5 : |x.1| = 1 := by
          rcases max_choice |x.1| |x.2| with h6 | h6
          · exact h6.symm.trans hx
          · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, h6, abs_of_nonpos h2] at hx
            exact absurd (by linarith) h4
        rw [h5]
        nlinarith
    nlinarith
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 < ‖g u‖ := by
    intro u hu
    refine norm_pos_iff.2 fun h => ?_
    have h1 : (1 - u) * x.1 = 0 := (hg1 u).symm.trans (congrArg Prod.fst h)
    have h2 : (1 - u) * x.2 + u = 0 := (hg2 u).symm.trans (congrArg Prod.snd h)
    have h3 : u ≠ 1 := fun h3 => by rw [h3] at h2; norm_num at h2
    have h4 : x.1 = 0 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h3.symm)
    have h5 : |x.2| = 1 := by
      rw [← hx, Prod.norm_def, h4, norm_zero, Real.norm_eq_abs, max_eq_right (abs_nonneg _)]
    rcases abs_eq zero_le_one |>.1 h5 with h6 | h6
    · rw [h6] at h2
      norm_num at h2
    · have := hxa h6
      rw [h4, abs_zero] at this
      linarith
  refine JoinedIn.ofLine (f := fun u => ‖g u‖⁻¹ • g u) ?_ (by simp [hg, hx, ← Prod.zero_eq_mk])
    (by simp [hg, Prod.norm_def]) ?_
  · exact (ContinuousOn.inv₀ (by fun_prop) fun u hu => (hpos u hu).ne').smul (by fun_prop)
  · rintro _ ⟨u, hu, rfl⟩
    have h0 := hpos u hu
    refine ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'], fun h => ?_⟩
    simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul] at h ⊢
    have h1 : (g u).2 = -‖g u‖ := by
      field_simp at h
      linarith
    have h2 := key u hu (by rw [h1]; linarith)
    rw [h1, abs_neg, abs_norm] at h2
    rw [abs_mul, abs_inv, abs_norm, ← div_eq_inv_mul, le_div_iff₀ h0]
    exact h2

/-- **The boundary of a patch of an annulus.**  Let a family of closed curves run in the domain of a
cocycle but for the patch `|x| < a`, `|s| < b` at the lower side of the square.  If the cocycle is
trivial along the first and the last curve, then it is trivial along the boundary of the patch. -/
theorem of_annulus (hΦ : IsCocycleOn U Φ) {G : (ℝ × ℝ) × ℝ → X} (hG : Continuous G) {a b : ℝ}
    (ha0 : 0 < a) (ha : a ≤ 1) (hb0 : 0 < b) (hb : b ≤ 1)
    (hU : ∀ x s, ‖x‖ = 1 → s ∈ Icc (-1 : ℝ) 1 → (x.2 = -1 → |x.1| < a → b ≤ |s|) → G (x, s) ∈ U)
    (h0 : IsTrivialAlong Φ fun x => G (x, -1)) (h1 : IsTrivialAlong Φ fun x => G (x, 1)) :
    IsTrivialAlong Φ fun x => G ((a * x.1, -1), b * x.2) := by
  set N : Set ((ℝ × ℝ) × ℝ) :=
    {y | ‖y.1‖ = 1 ∧ y.2 ∈ Icc (-1 : ℝ) 1 ∧ (y.1.2 = -1 → |y.1.1| < a → b ≤ |y.2|)} with hN
  have hΦ' := (hΦ.comap hG).mono (s := N) fun y hy => hU y.1 y.2 hy.1 hy.2.1 hy.2.2
  -- the potentials on the two ends
  have hend : ∀ c : ℝ, IsTrivialAlong Φ (fun x => G (x, c)) →
      ∃ φ, IsPotentialMod (fun _ _ p => Φ _ _ (p.map hG)) ⊥
        {y : (ℝ × ℝ) × ℝ | ‖y.1‖ = 1 ∧ y.2 = c} φ := by
    rintro c ⟨φ, hφ⟩
    refine ⟨fun y => φ y.1, fun a b p hp => Subgroup.mem_bot.2 <|
      hφ (p.map continuous_fst) (p.map hG) (fun t => (hp t).1) fun t => ?_⟩
    change G (p t) = G ((p t).1, c)
    rw [← (hp t).2]
  obtain ⟨φ₀, hφ₀⟩ := hend _ h0
  obtain ⟨φ₁, hφ₁⟩ := hend _ h1
  -- pushed to the end, on either side of the patch
  have hpush : ∀ {c : ℝ} {φ : (ℝ × ℝ) × ℝ → H}, (c = 1 ∨ c = -1) →
      IsPotentialMod (fun _ _ p => Φ _ _ (p.map hG)) ⊥ {y : (ℝ × ℝ) × ℝ | ‖y.1‖ = 1 ∧ y.2 = c} φ →
      ∃ ψ, IsPotentialMod (fun _ _ p => Φ _ _ (p.map hG)) ⊥ (N ∩ {y | -b < c * y.2}) ψ := by
    intro c φ hc hφ
    refine ⟨_, hφ.push hΦ' (G := fun y u => (y.1, (1 - u) * y.2 + u * c)) (by fun_prop)
      (fun y hy u hu => ⟨hy.1.1, ?_, fun h2 h3 => ?_⟩) (fun y _ => by simp)
      fun y hy => ⟨hy.1.1, by simp⟩⟩
    · refine convex_Icc (-1 : ℝ) 1 hy.1.2.1 ?_ (sub_nonneg.2 hu.2) hu.1 (by ring)
      rcases hc with rfl | rfl <;> norm_num
    · have h4 := hy.1.2.2 h2 h3
      have h5 : -b < c * y.2 := hy.2
      have hu0 := hu.1
      have hu1 := hu.2
      have hy2 := hy.1.2.1
      rcases hc with rfl | rfl
      · have h6 : b ≤ y.2 := (le_abs.1 h4).resolve_right (by linarith)
        exact le_abs.2 (Or.inl (by nlinarith))
      · have h6 : b ≤ -y.2 := (le_abs.1 h4).resolve_left (by linarith)
        exact le_abs.2 (Or.inr (by nlinarith))
  obtain ⟨ψ₀, hψ₀⟩ := hpush (.inr rfl) hφ₀
  obtain ⟨ψ₁, hψ₁⟩ := hpush (.inl rfl) hφ₁
  -- glued along the arc off the patch
  obtain ⟨χ, hχ⟩ : ∃ χ, IsPotentialMod (fun _ _ p => Φ _ _ (p.map hG)) ⊥ N χ := by
    refine hψ₁.exists_union hψ₀ hΦ' (b := ((0, 1), 0)) (fun y hy => ?_) fun y hy => ?_
    · rcases lt_or_ge y.2 b with h | h
      · refine .inl (mem_nhdsWithin.2 ⟨{z | z.2 < b}, isOpen_lt (by fun_prop) (by fun_prop), h,
          fun z hz => ⟨hz.2, ?_⟩⟩)
        have hz1 : z.2 < b := hz.1
        change -b < -1 * z.2
        linarith
      · refine .inr (mem_nhdsWithin.2 ⟨{z | -b < z.2}, isOpen_lt (by fun_prop) (by fun_prop),
          (by linarith : -b < y.2), fun z hz => ⟨hz.2, ?_⟩⟩)
        have hz1 : -b < z.2 := hz.1
        change -b < 1 * z.2
        linarith
    · have h1 : -b < -1 * y.2 := hy.1.2
      have h2 : -b < 1 * y.2 := hy.2.2
      have h3 : |y.2| < b := abs_lt.2 ⟨by linarith, by linarith⟩
      have h4 := (joinedIn_arc ha hy.1.1.1 (fun h => by
        by_contra! h5
        exact absurd (hy.1.1.2.2 h h5) h3.not_ge) ha0).prod
          (JoinedIn.of_segment_subset ((convex_Ioo (-b) b).segment_subset (x := y.2) (y := 0)
            (abs_lt.1 h3) ⟨by linarith, hb0⟩))
      refine h4.mono ?_
      rintro z ⟨⟨h5, h6⟩, h7⟩
      have h8 : z ∈ N := ⟨h5, ⟨by linarith [h7.1], by linarith [h7.2]⟩, fun h h' =>
        absurd h' (h6 h).not_gt⟩
      refine ⟨⟨h8, ?_⟩, h8, ?_⟩
      · change -b < -1 * z.2
        linarith [h7.2]
      · change -b < 1 * z.2
        linarith [h7.1]
  have hc : Continuous fun x : ℝ × ℝ => (((a * x.1, -1), b * x.2) : (ℝ × ℝ) × ℝ) := by fun_prop
  obtain ⟨κ, hκ⟩ := of_isPotentialMod hχ (f := fun x : ℝ × ℝ => ((a * x.1, -1), b * x.2))
    fun x hx => by
      have hx1 := (norm_fst_le x).trans_eq hx
      have hx2 := (norm_snd_le x).trans_eq hx
      rw [Real.norm_eq_abs] at hx1 hx2
      refine ⟨?_, abs_le.1 ?_, fun _ h => ?_⟩
      · rw [Prod.norm_def, norm_neg, norm_one, Real.norm_eq_abs, abs_mul, abs_of_pos ha0]
        exact max_eq_right (by nlinarith [abs_nonneg x.1])
      · change |b * x.2| ≤ 1
        rw [abs_mul, abs_of_pos hb0]
        nlinarith [abs_nonneg x.2]
      · change |a * x.1| < a at h
        change b ≤ |b * x.2|
        rw [abs_mul, abs_of_pos ha0] at h
        have h5 : |x.2| = 1 := by
          rcases max_choice |x.1| |x.2| with h6 | h6
          · rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, h6] at hx
            rw [hx, mul_one] at h
            exact absurd h (lt_irrefl a)
          · exact h6.symm.trans hx
        rw [abs_mul, abs_of_pos hb0, h5, mul_one]
  refine ⟨κ, fun u v p u' v' q hp hq => ?_⟩
  rw [congr_of_forall_eq Φ q ((p.map hc).map hG) hq]
  exact hκ p (p.map hc) hp fun t => rfl

end IsTrivialAlong

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Extension over a connected piece of codimension two**, in coordinates of the space. -/
theorem IsCocycleOn.exists_extension_of_coords (e : ℂ × E ≃ₜ X) {O D : Set X} {A : Set E}
    (hO : IsOpen O) (hDo : IsOpen D) (hA : IsOpen A) (hAc : IsPreconnected A)
    (hAO : ∀ v ∈ A, e (0, v) ∈ O) (hD : ∀ y, e y ∈ D ↔ e y ∈ O ∧ ¬ (y.1 = 0 ∧ y.2 ∈ A))
    (hΦ : IsCocycleOn D Φ) {v₀ : E} (hv₀ : v₀ ∈ A) {r : ℝ} (hr : 0 < r)
    (hrO : ∀ u : ℂ, |u.re| ≤ r → |u.im| ≤ r → e (u, v₀) ∈ O)
    (hm : IsTrivialAlong Φ fun x => e ((⟨r * x.1, r * x.2⟩ : ℂ), v₀)) :
    ∃ Ψ : ∀ a b : X, Path a b → H, IsCocycleOn O Ψ ∧
      ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ D) → Ψ _ _ p = Φ _ _ p := by
  have hDe : e ⁻¹' D = e ⁻¹' O \ {0} ×ˢ A := ext hD
  obtain ⟨Ψ, hΨ, h⟩ := IsCocycleOn.exists_extension_of_meridian (hO.preimage e.continuous) hA hAc
    hAO (hDe ▸ hDo.preimage e.continuous) (hDe ▸ hΦ.comap e.continuous) hv₀ hr hrO
    (hm.imp fun _ hφ _ _ p _ _ q hp hq => hφ p (q.map e.continuous) hp fun t => congrArg e (hq t))
  refine ⟨fun _ _ p => Ψ _ _ (p.map e.symm.continuous), ?_, fun p hp => ?_⟩
  · convert hΨ.comap e.symm.continuous using 1
    ext x
    simp
  · refine (h _ fun t => hDe ▸ ?_).trans (congr_of_forall_eq Φ _ _ fun t => e.apply_symm_apply _)
    change e (e.symm (p t)) ∈ D
    rw [e.apply_symm_apply]
    exact hp t

end VanKampen
