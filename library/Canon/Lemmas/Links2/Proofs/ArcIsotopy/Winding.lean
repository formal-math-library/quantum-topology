/-
The two ends of a simple arc at one marked point during an isotopy.
-/
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Track

/-!
# Simple arcs with both ends at one marked point

During an isotopy of a simple arc with both ends at one marked point the differences of the points
near the two ends do not vanish in the coordinates of an end chart.  So the two ends run around the
marked point together, and at a boundary point they keep their order.

## Main results

* `Published2.Links.ArcIsotopy.ArcHomotopy.exists_log`: logarithms of the differences.
* `Published2.Links.ArcIsotopy.ArcHomotopy.hasClosedLog_end`: inner marked points.
* `Published2.Links.ArcIsotopy.ArcHomotopy.eq_of_wall`: marked boundary points.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff Real

namespace Published2.Links.ArcIsotopy

open Canon
open Skein.RelFibred (halfPoint)

/-- Two continuous logarithms of one function differ by a constant. -/
theorem sub_eq_of_exp_eq {f g : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1))
    (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, Complex.exp (f u) = Complex.exp (g u)) : f 1 - g 1 = f 0 - g 0 := by
  let F : unitInterval → ℂ := fun u => f u
  let G : unitInterval → ℂ := fun u => g u + (f 0 - g 0)
  have hF : Continuous F := hf.comp_continuous continuous_subtype_val fun u => u.2
  have hG : Continuous G := (hg.comp_continuous continuous_subtype_val fun u => u.2).add
    continuous_const
  have e := Complex.isCoveringMap_exp.eq_of_comp_eq hF hG (funext fun u => Subtype.ext (by
    show Complex.exp (f u) = Complex.exp (g u + (f 0 - g 0))
    rw [Complex.exp_add, Complex.exp_sub, h 0 (left_mem_Icc.2 zero_le_one), div_self
      (Complex.exp_ne_zero _), mul_one, h u u.2])) 0 (by simp [F, G])
  have e1 : f 1 = g 1 + (f 0 - g 0) := congrFun e 1
  rw [e1]
  ring

/-- A continuous angle in the upper half-plane grows from the right to the left. -/
theorem lt_of_cos_pos_of_cos_neg {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, 0 < Real.sin (f t)) (h0 : 0 < Real.cos (f 0))
    (h1 : Real.cos (f 1) < 0) : f 0 < f 1 := by
  by_contra h
  have hle := not_lt.1 h
  have hanti : StrictAntiOn Real.cos (Icc (f 1) (f 0)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) Real.continuous_cos.continuousOn fun x hx => by
      obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc' zero_le_one hf (interior_subset hx)
      simpa using hs t ht
  linarith [hanti.antitoneOn (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle]

variable {S : Canon.MarkedSurface} {A B : SimpleArc S} (K : ArcHomotopy A B)
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {U : Set S.carrier}

/-- **Logarithms of the differences of the points near the two ends.** -/
theorem ArcHomotopy.exists_log {q : N → S.carrier} {o : N} (hq : IsEndChart S J q o U) {j : N → ℂ}
    (hj : Continuous j) (hji : Injective j) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d ∪ Icc (1 - d) 1, K.toFun u t ∈ range q) :
    ∃ θ : ℝ × ℝ → ℂ, Continuous θ ∧ ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ x y,
      q x = K.toFun u ((1 - τ) * d) → q y = K.toFun u (1 - τ * d) →
        Complex.exp (θ (u, τ)) = j x - j y := by
  have : Nonempty N := ⟨o⟩
  let e := hq.isOpenEmbedding.toOpenPartialHomeomorph q
  have he : ∀ z, e.symm (q z) = z := fun z => e.left_inv (mem_univ z)
  let c : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  have hcI : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u => Subtype.prop _
  have hc : ∀ u ∈ Icc (0 : ℝ) 1, c u = u := fun u hu => by simp [c, projIcc_of_mem _ hu]
  have hcc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hs : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) * d ∈ Icc 0 d := fun τ hτ =>
    ⟨mul_nonneg (by linarith [hτ.2]) hd.le, by nlinarith [hτ.1]⟩
  have ht : ∀ τ ∈ Icc (0 : ℝ) 1, 1 - τ * d ∈ Icc (1 - d) 1 := fun τ hτ =>
    ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
  let P : (ℝ → ℝ) → ℝ × ℝ → ℂ := fun s p => j (e.symm (K.toFun (c p.1) (s (c p.2))))
  have hP : ∀ s : ℝ → ℝ, Continuous s → (∀ τ ∈ Icc (0 : ℝ) 1, s τ ∈ Icc 0 d ∪ Icc (1 - d) 1) →
      Continuous (P s) := fun s hs hsI => hj.comp (e.continuousOn_symm.comp_continuous
    (K.continuous.comp ((hcc.comp continuous_fst).prodMk (hs.comp (hcc.comp continuous_snd))))
      fun p => by
        rw [hq.isOpenEmbedding.toOpenPartialHomeomorph_target]
        exact hK _ (hcI _) _ (hsI _ (hcI _)))
  have hPe : ∀ (s : ℝ → ℝ) (u τ : ℝ), u ∈ Icc (0 : ℝ) 1 → τ ∈ Icc (0 : ℝ) 1 → ∀ x,
      q x = K.toFun u (s τ) → P s (u, τ) = j x := fun s u τ hu hτ x hx => by
    simp only [P, hc u hu, hc τ hτ, ← hx, he]
  let W : ℝ × ℝ → ℂ := fun p => P (fun τ => (1 - τ) * d) p - P (fun τ => 1 - τ * d) p
  have hW : Continuous W := (hP _ (by fun_prop) fun τ hτ => .inl (hs τ hτ)).sub
    (hP _ (by fun_prop) fun τ hτ => .inr (ht τ hτ))
  have hW0 : ∀ p, W p ≠ 0 := fun p h => by
    have h1 := hji (sub_eq_zero.1 h)
    set u := c p.1
    set τ := c p.2
    have hτ : τ ∈ Icc (0 : ℝ) 1 := hcI _
    have hu : u ∈ Icc (0 : ℝ) 1 := hcI _
    have h2 : K.toFun u ((1 - τ) * d) = K.toFun u (1 - τ * d) := by
      obtain ⟨x, hx⟩ := hK u hu _ (.inl (hs τ hτ))
      obtain ⟨y, hy⟩ := hK u hu _ (.inr (ht τ hτ))
      rw [← hx, ← hy, he, he] at h1
      rw [← hx, ← hy, h1]
    have h3 := hs τ hτ
    have h4 := ht τ hτ
    have hm0 : K.toFun u 0 ∈ S.marked := K.start u ▸ A.curve_zero_mem
    have hm1 : K.toFun u 1 ∈ S.marked := K.finish u ▸ A.curve_one_mem
    rcases h3.1.eq_or_lt with h5 | h5
    · refine (K.mem_freePoints u (1 - τ * d) ⟨by linarith [h4.1], ?_⟩).2 (h2 ▸ h5 ▸ hm0)
      have : τ = 1 := by nlinarith
      rw [this]
      linarith
    · rcases h4.2.eq_or_lt with h6 | h6
      · exact (K.mem_freePoints u _ ⟨h5, by linarith [h3.2]⟩).2 (h2.symm ▸ h6.symm ▸ hm1)
      · have := K.injOn u ⟨h5, by linarith [h3.2]⟩ ⟨by linarith [h4.1], h6⟩ h2
        linarith [h3.2, h4.1]
  obtain ⟨θ, hθ, hθW⟩ := exists_continuous_log hW hW0
  exact ⟨θ, hθ, fun u hu τ hτ x y hx hy => by
    rw [hθW, ← hPe (fun τ => (1 - τ) * d) u τ hu hτ x hx,
      ← hPe (fun τ => 1 - τ * d) u τ hu hτ y hy]⟩

/-- **The two ends at an inner marked point run around it together.** -/
theorem ArcHomotopy.hasClosedLog_end {q : ℂ → S.carrier} (hq : IsEndChart S 𝓘(ℝ, ℂ) q 0 U)
    (h0 : A.curve 0 = q 0) (h1 : A.curve 1 = q 0) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d ∪ Icc (1 - d) 1, K.toFun u t ∈ range q)
    (hAB : EqOn B.curve A.curve (Icc 0 d ∪ Icc (1 - d) 1))
    (h : HasClosedLog q fun u => K.toFun u d) : HasClosedLog q fun u => K.toFun u (1 - d) := by
  obtain ⟨θ, hθ, hexp⟩ := K.exists_log hq continuous_id injective_id hd hd' hK
  obtain ⟨l, hl, hl01, hlK⟩ := h
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the points near the first end
  have e0 : θ (1, 0) = θ (0, 0) := by
    have e := sub_eq_of_exp_eq (f := fun u => θ (u, 0)) (by fun_prop) hl fun u hu => by
      rw [hexp u hu 0 z0 (Complex.exp (l u)) 0 (by rw [sub_zero, one_mul]; exact (hlK hu).symm)
        (by rw [zero_mul, sub_zero, K.finish, h1])]
      exact sub_zero _
    rw [hl01] at e
    exact sub_left_inj.1 e
  -- the beginning and the end of the isotopy
  have e1 : θ (1, 1) = θ (0, 1) := by
    have e := sub_eq_of_exp_eq (f := fun τ => θ (1, τ)) (g := fun τ => θ (0, τ)) (by fun_prop)
      (by fun_prop) fun τ hτ => by
      have hs : (1 - τ) * d ∈ Icc 0 d :=
        ⟨mul_nonneg (by linarith [hτ.2]) hd.le, by nlinarith [hτ.1]⟩
      have ht : 1 - τ * d ∈ Icc (1 - d) 1 := ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
      have hs' : (1 - τ) * d ∈ Icc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      have ht' : 1 - τ * d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      obtain ⟨x, hx⟩ := hK 0 z0 _ (.inl hs)
      obtain ⟨y, hy⟩ := hK 0 z0 _ (.inr ht)
      rw [hexp 0 z0 τ hτ x y hx hy, hexp 1 z1 τ hτ x y (by
        rw [hx, K.zero hs', K.one hs', hAB (.inl hs)]) (by
        rw [hy, K.zero ht', K.one ht', hAB (.inr ht)])]
    rw [e0, sub_self] at e
    exact sub_eq_zero.1 e
  refine ⟨fun u => θ (u, 1) + π * Complex.I, by fun_prop, by simp only [e1], fun u hu => ?_⟩
  obtain ⟨y, hy⟩ := hK u hu (1 - d) (.inr ⟨le_rfl, by linarith⟩)
  beta_reduce
  rw [Complex.exp_add, Complex.exp_pi_mul_I, hexp u hu 1 z1 0 y (by
    rw [sub_self, zero_mul, K.start, h0]) (by rw [one_mul, hy]), ← hy]
  simp

/-- **The two ends at a marked boundary point keep their order.** -/
theorem ArcHomotopy.eq_of_wall {q : EuclideanHalfSpace 2 → S.carrier}
    (hq : IsEndChart S (𝓡∂ 2) q (halfPoint 0 0) U) {ε ε' : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hε' : ε' = 1 ∨ ε' = -1) {d : ℝ} (hd : 0 < d) (hd' : d < 1 / 2)
    (hK : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc 0 d ∪ Icc (1 - d) 1, K.toFun u t ∈ range q)
    (hA : ∀ t ∈ Icc 0 d, A.curve t = q (halfPoint t (ε * t)) ∧
      A.curve (1 - t) = q (halfPoint t (-(ε * t))))
    (hB : ∀ t ∈ Icc 0 d, B.curve t = q (halfPoint t (ε' * t)) ∧
      B.curve (1 - t) = q (halfPoint t (-(ε' * t)))) : ε = ε' := by
  by_contra hne
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεε' : ε * ε' = -1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> simp at hne ⊢
  let j : EuclideanHalfSpace 2 → ℂ := fun z => ⟨z.1 0, ε * z.1 1⟩
  have hj : Continuous j := by
    have h1 : Continuous fun z : EuclideanHalfSpace 2 => z.1 0 := by fun_prop
    have h2 : Continuous fun z : EuclideanHalfSpace 2 => ε * z.1 1 := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)
  have hji : Injective j := fun z w h => Subtype.ext (PiLp.ext fun i => by
    have h1 := congrArg (fun z => ε * z.im) h
    simp only [j, ← mul_assoc, hεε, one_mul] at h1
    fin_cases i
    exacts [congrArg Complex.re h, h1])
  obtain ⟨θ, hθ, hexp⟩ := K.exists_log hq hj hji hd hd' hK
  have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let a : ℝ → ℝ → ℝ := fun u τ => (θ (u, τ)).im
  have hc : ∀ u τ, (0 < (Complex.exp (θ (u, τ))).re → 0 < Real.cos (a u τ)) ∧
      ((Complex.exp (θ (u, τ))).re < 0 → Real.cos (a u τ) < 0) := fun u τ => by
    rw [Complex.exp_re]
    exact ⟨fun h => pos_of_mul_pos_right h (Real.exp_pos _).le,
      fun h => neg_of_mul_neg_right h (Real.exp_pos _).le⟩
  have hs : ∀ u τ, (0 < (Complex.exp (θ (u, τ))).im → 0 < Real.sin (a u τ)) ∧
      ((Complex.exp (θ (u, τ))).im < 0 → Real.sin (a u τ) < 0) := fun u τ => by
    rw [Complex.exp_im]
    exact ⟨fun h => pos_of_mul_pos_right h (Real.exp_pos _).le,
      fun h => neg_of_mul_neg_right h (Real.exp_pos _).le⟩
  -- the differences at the beginning and at the end of the isotopy
  have hcorner : ∀ (C : SimpleArc S) (η : ℝ), (∀ t ∈ Icc 0 d, C.curve t = q (halfPoint t (η * t)) ∧
      C.curve (1 - t) = q (halfPoint t (-(η * t)))) → ∀ u ∈ Icc (0 : ℝ) 1,
      EqOn (K.toFun u) C.curve (Icc 0 1) → ∀ τ ∈ Icc (0 : ℝ) 1,
        Complex.exp (θ (u, τ)) = ⟨(1 - 2 * τ) * d, ε * η * d⟩ := fun C η hC u hu hKC τ hτ => by
    have h1 : (1 - τ) * d ∈ Icc 0 d := ⟨mul_nonneg (by linarith [hτ.2]) hd.le, by nlinarith [hτ.1]⟩
    have h2 : τ * d ∈ Icc 0 d := ⟨mul_nonneg hτ.1 hd.le, by nlinarith [hτ.2]⟩
    rw [hexp u hu τ hτ _ _ ((hC _ h1).1.symm.trans (hKC ⟨h1.1, by linarith [h1.2]⟩).symm)
      ((hC _ h2).2.symm.trans (hKC ⟨by linarith [h2.2], by linarith [h2.1]⟩).symm)]
    apply Complex.ext
    · show max ((1 - τ) * d) 0 - max (τ * d) 0 = (1 - 2 * τ) * d
      rw [max_eq_left h1.1, max_eq_left h2.1]
      ring
    · show ε * (η * ((1 - τ) * d)) - ε * (-(η * (τ * d))) = ε * η * d
      ring
  have h0 := hcorner A ε hA 0 z0 K.zero
  have h1 := hcorner B ε' hB 1 z1 K.one
  rw [hεε] at h0
  rw [hεε'] at h1
  -- one of the two points is the marked point
  have hdd : d ∈ Ioo (0 : ℝ) 1 := ⟨hd, by linarith⟩
  have hA0 := hA 0 ⟨le_rfl, hd.le⟩
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, 0 < (Complex.exp (θ (u, 0))).re := fun u hu => by
    obtain ⟨x, hx⟩ := hK u hu d (.inl ⟨hd.le, le_rfl⟩)
    rw [hexp u hu 0 z0 x _ (by rw [hx, sub_zero, one_mul]) (by
      rw [zero_mul, sub_zero, K.finish, ← hA0.2, sub_zero])]
    have h2 := (hq.isInteriorPoint_iff x).1 (hx ▸ (K.mem_freePoints u d hdd).1)
    show 0 < x.1 0 - max 0 0
    rwa [max_self, sub_zero]
  have ht : ∀ u ∈ Icc (0 : ℝ) 1, (Complex.exp (θ (u, 1))).re < 0 := fun u hu => by
    obtain ⟨y, hy⟩ := hK u hu (1 - d) (.inr ⟨le_rfl, by linarith⟩)
    rw [hexp u hu 1 z1 _ y (by rw [sub_self, zero_mul, K.start, ← hA0.1]) (by rw [hy, one_mul])]
    have h2 := (hq.isInteriorPoint_iff y).1 (hy ▸ (K.mem_freePoints u (1 - d)
      ⟨by linarith, by linarith⟩).1)
    show max 0 0 - y.1 0 < 0
    rwa [max_self, zero_sub, neg_lt_zero]
  -- the angle grows around the square
  have k1 : a 0 0 < a 0 1 := lt_of_cos_pos_of_cos_neg (f := fun τ => a 0 τ) (by fun_prop)
    (fun τ hτ => (hs 0 τ).1 (by rw [h0 τ hτ]; simpa using hd)) ((hc 0 0).1 (hb 0 z0))
    ((hc 0 1).2 (ht 0 z0))
  have k2 : a 0 1 - π / 2 < a 1 1 - π / 2 :=
    lt_of_cos_pos_of_cos_neg (f := fun u => a u 1 - π / 2) (by fun_prop)
      (fun u hu => by rw [Real.sin_sub_pi_div_two]; linarith [(hc u 1).2 (ht u hu)])
      (by rw [Real.cos_sub_pi_div_two]; exact (hs 0 1).1 (by rw [h0 1 z1]; simpa using hd))
      (by rw [Real.cos_sub_pi_div_two]; exact (hs 1 1).2 (by rw [h1 1 z1]; simpa using hd))
  have k3 : a 1 (1 - 0) - π < a 1 (1 - 1) - π :=
    lt_of_cos_pos_of_cos_neg (f := fun τ => a 1 (1 - τ) - π) (by fun_prop)
      (fun τ hτ => by
        have h2 := (hs 1 (1 - τ)).2 (by
          rw [h1 _ ⟨by linarith [hτ.2], by linarith [hτ.1]⟩]
          simpa using hd)
        rw [Real.sin_sub_pi]
        linarith)
      (by rw [Real.cos_sub_pi, sub_zero]; linarith [(hc 1 1).2 (ht 1 z1)])
      (by rw [Real.cos_sub_pi, sub_self]; linarith [(hc 1 0).1 (hb 1 z1)])
  have k4 : a (1 - 0) 0 + π / 2 < a (1 - 1) 0 + π / 2 :=
    lt_of_cos_pos_of_cos_neg (f := fun u => a (1 - u) 0 + π / 2) (by fun_prop)
      (fun u hu => by
        rw [Real.sin_add_pi_div_two]
        exact (hc _ 0).1 (hb _ ⟨by linarith [hu.2], by linarith [hu.1]⟩))
      (by
        rw [Real.cos_add_pi_div_two, sub_zero]
        linarith [(hs 1 0).2 (by rw [h1 0 z0]; simpa using hd)])
      (by
        rw [Real.cos_add_pi_div_two, sub_self]
        linarith [(hs 0 0).1 (by rw [h0 0 z0]; simpa using hd)])
  rw [sub_zero, sub_self] at k3 k4
  linarith

end Published2.Links.ArcIsotopy

end
