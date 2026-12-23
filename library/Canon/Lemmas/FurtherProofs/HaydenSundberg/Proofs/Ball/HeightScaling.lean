/-
Maps of a slab that fix its bottom are ends of isotopies with compact support.
-/
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Manifold.GermExtension

/-!
# Scaling the heights

Let `f` be an embedding of the slab `V × [0, 1)` in the half-space of nonnegative heights which
fixes the points of height `0`.  Scaling the heights, `f` is deformed to its differential along the
bottom, and so to the identity.  Hence near a compact part of the slab `f`, with its heights made
small, is the end of an isotopy with compact support.

## Main result

* `FurtherProofs.HaydenSundberg.exists_supportedFamily_of_slab`.
-/

open Set Function Filter Manifold
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V × ℝ → V × ℝ}

/-- The differential of a map that fixes the bottom fixes the horizontal vectors there. -/
theorem fderiv_bottom (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f (x, 0) = (x, 0)) (x v : V) :
    fderiv ℝ f (x, 0) (v, 0) = (v, 0) := by
  have h1 : HasFDerivAt (fun y : V => (y, (0 : ℝ))) (ContinuousLinearMap.inl ℝ V ℝ) x :=
    (ContinuousLinearMap.inl ℝ V ℝ).hasFDerivAt
  have h2 := (hf.differentiable (by simp) (x, 0)).hasFDerivAt.comp x h1
  have h3 : f ∘ (fun y : V => (y, (0 : ℝ))) = fun y => (y, 0) := funext h0
  rw [h3] at h2
  exact DFunLike.congr_fun (h2.unique h1) v

/-- The differential of an immersion that fixes the bottom and moves no point near it below it
keeps the vectors that point upwards. -/
theorem snd_fderiv_pos (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f (x, 0) = (x, 0))
    (hup : ∀ p : V × ℝ, p.2 ∈ Ico 0 1 → 0 ≤ (f p).2) {x : V} (hder : Injective (fderiv ℝ f (x, 0)))
    {w : V × ℝ} (hw : 0 < w.2) : 0 < (fderiv ℝ f (x, 0) w).2 := by
  refine lt_of_le_of_ne ?_ fun h => ?_
  · have h1 : IsLocalMinOn (fun p => (f p).2) {p : V × ℝ | p.2 ∈ Ico 0 1} (x, 0) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      rw [h0]
      exact hup p hp
    refine h1.hasFDerivWithinAt_nonneg
      (hf.differentiable (by simp) (x, 0)).hasFDerivAt.snd.hasFDerivWithinAt
      (mem_posTangentConeAt_of_frequently_mem (Eventually.frequently ?_))
    filter_upwards [Ioo_mem_nhdsGT (inv_pos.2 hw)] with t ht
    have h2 := mul_lt_mul_of_pos_right ht.2 hw
    rw [inv_mul_cancel₀ hw.ne'] at h2
    simpa using ⟨(mul_pos ht.1 hw).le, h2⟩
  · have h1 : fderiv ℝ f (x, 0) w = ((fderiv ℝ f (x, 0) w).1, 0) := Prod.ext rfl h.symm
    exact hw.ne' (congrArg Prod.snd (hder (h1.trans (fderiv_bottom hf h0 x _).symm)))

/-- A smooth function that vanishes at height `0` is the height times a smooth function. -/
theorem exists_heightQuotient {g : V × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (h0 : ∀ x, g (x, 0) = 0) :
    ∃ q : V × ℝ → ℝ, ContDiff ℝ ∞ q ∧ (∀ p, g p = p.2 * q p) ∧
      ∀ x, q (x, 0) = fderiv ℝ g (x, 0) (0, 1) := by
  have hd : ContDiff ℝ ∞ fun r : (V × ℝ) × ℝ => fderiv ℝ g (r.1.1, r.2 * r.1.2) (0, 1) :=
    ((hg.fderiv_right (by simp)).comp ((contDiff_fst.comp contDiff_fst).prodMk
      (contDiff_snd.mul (contDiff_snd.comp contDiff_fst)))).clm_apply contDiff_const
  refine ⟨fun p => ∫ s in (0 : ℝ)..1, fderiv ℝ g (p.1, s * p.2) (0, 1),
    contDiff_intervalIntegral_of_contDiff hd, fun p => ?_, fun x => by simp⟩
  have hc : Continuous fun s : ℝ => fderiv ℝ g (p.1, s * p.2) (0, 1) :=
    hd.continuous.comp (continuous_const.prodMk continuous_id)
  have h1 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => g (p.1, s * p.2))
      (p.2 * fderiv ℝ g (p.1, s * p.2) (0, 1)) s := fun s _ => by
    have h2 : HasDerivAt (fun s : ℝ => (p.1, s * p.2)) ((0 : V), 1 * p.2) s :=
      (hasDerivAt_const s p.1).prodMk ((hasDerivAt_id s).mul_const p.2)
    have h3 := (hg.differentiable (by simp) (p.1, s * p.2)).hasFDerivAt.comp_hasDerivAt s h2
    have e : ((0 : V), 1 * p.2) = p.2 • ((0 : V), (1 : ℝ)) := by simp
    rw [e, map_smul, smul_eq_mul] at h3
    exact h3
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt h1
    ((continuous_const.mul hc).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul, one_mul, zero_mul, h0, sub_zero] at h
  exact h.symm

/-- **Scaling the heights.**  An embedding of the slab in the half-space that fixes the bottom is
near a compact set, with its heights multiplied by any small number, the end of an isotopy with
compact support below the height `1`. -/
theorem exists_supportedFamily_of_slab [FiniteDimensional ℝ V] (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x, f (x, 0) = (x, 0)) (hinj : InjOn f {p | p.2 ∈ Ico 0 1})
    (hder : ∀ p : V × ℝ, p.2 ∈ Ico 0 1 → Injective (fderiv ℝ f p))
    (hup : ∀ p : V × ℝ, p.2 ∈ Ico 0 1 → 0 ≤ (f p).2) {K : Set (V × ℝ)} (hK : IsCompact K)
    (hK1 : ∀ p ∈ K, p.2 ∈ Ico 0 1) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∃ Θ : ℝ → V × ℝ → V × ℝ,
      IsSupportedFamily {p | p.2 < 1} Θ ∧ (∀ t x, Θ t (x, 0) = (x, 0)) ∧
      (∀ t p, 0 ≤ (Θ t p).2 ↔ 0 ≤ p.2) ∧ ∀ p ∈ K, Θ 1 p = ((f p).1, c * (f p).2) := by
  obtain ⟨q, hq, hfq, hq0⟩ := exists_heightQuotient (hf.snd) fun x => by rw [h0]
  have hpos : ∀ p : V × ℝ, p.2 ∈ Ico 0 1 → 0 < q p := by
    rintro ⟨x, t⟩ ht
    rcases eq_or_lt_of_le (show 0 ≤ t from ht.1) with rfl | h
    · rw [hq0, (hf.differentiable (by simp) (x, 0)).hasFDerivAt.snd.fderiv]
      exact snd_fderiv_pos hf h0 hup (hder _ ht) one_pos
    · refine lt_of_le_of_ne (nonneg_of_mul_nonneg_right (hfq (x, t) ▸ hup _ ht) h)
        fun h1 => h.ne' ?_
      have h2 : f (x, t) = f ((f (x, t)).1, 0) := by
        rw [h0]
        exact Prod.ext rfl ((hfq _).trans (by rw [← h1, mul_zero]))
      exact congrArg Prod.snd (hinj ht (show (0 : ℝ) ∈ Ico 0 1 by simp) h2)
  -- the time scales the height, after a deformation of the scale along the bottom
  let l : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1)
  let m : ℝ → ℝ := fun s => Real.smoothTransition (2 * s)
  have hl : ContDiff ℝ ∞ l := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hm : ContDiff ℝ ∞ m := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hlm : ∀ s, l s = 0 ∨ 0 < l s ∧ m s = 1 := fun s => by
    rcases le_or_gt (2 * s - 1) 0 with h | h
    · exact Or.inl (Real.smoothTransition.zero_of_nonpos h)
    · exact Or.inr ⟨Real.smoothTransition.pos_of_pos h,
        Real.smoothTransition.one_of_one_le (by linarith)⟩
  have hl01 : ∀ s, 0 ≤ l s ∧ l s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hm01 : ∀ s, 0 ≤ m s ∧ m s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hmem : ∀ s, ∀ p : V × ℝ, p.2 ∈ Ico 0 1 → l s * p.2 ∈ Ico 0 1 := fun s p hp =>
    ⟨mul_nonneg (hl01 s).1 hp.1,
      (mul_le_of_le_one_left hp.1 (hl01 s).2).trans_lt hp.2⟩
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    (f := fun r : ℝ × (V × ℝ) => q (r.2.1, r.1 * r.2.2))
    (hq.continuous.comp (by fun_prop)).continuousOn
  refine ⟨(|M| + 1)⁻¹, by positivity, fun c hc hcM => ?_⟩
  let w : ℝ → V × ℝ → ℝ := fun s p => 1 - m s + m s * (c * q (p.1, l s * p.2))
  let F : ℝ → V × ℝ → V × ℝ := fun s p => ((f (p.1, l s * p.2)).1, p.2 * w s p)
  have hscale : ContDiff ℝ ∞ fun r : ℝ × (V × ℝ) => (r.2.1, l r.1 * r.2.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((hl.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  have hw : ContDiff ℝ ∞ (uncurry w) := (contDiff_const.sub (hm.comp contDiff_fst)).add
    ((hm.comp contDiff_fst).mul (contDiff_const.mul (hq.comp hscale)))
  have hF : ContDiff ℝ ∞ (uncurry F) :=
    (contDiff_fst.comp (hf.comp hscale)).prodMk ((contDiff_snd.comp contDiff_snd).mul hw)
  have hwpos : ∀ s, ∀ p : V × ℝ, p.2 ∈ Ico 0 1 → 0 < w s p := fun s p hp => by
    have h1 := mul_pos hc (hpos (p.1, l s * p.2) (hmem s p hp))
    simp only [w]
    rcases (hm01 s).2.eq_or_lt with h | h
    · rwa [h, sub_self, zero_add, one_mul]
    · linarith [mul_nonneg (hm01 s).1 h1.le]
  have hw1 : ∀ s, ∀ p ∈ K, w s p ≤ 1 := fun s p hp => by
    have h1 : q (p.1, l s * p.2) ≤ |M| + 1 := by
      linarith [le_abs_self M, (le_abs_self _).trans (hM (l s, p) ⟨hl01 s, hp⟩)]
    have h2 : c * q (p.1, l s * p.2) ≤ 1 := by
      have h3 := mul_le_mul hcM h1 (hpos _ (hmem s p (hK1 p hp))).le (by positivity)
      rwa [inv_mul_cancel₀ (by positivity)] at h3
    simp only [w]
    linarith [mul_le_mul_of_nonneg_left h2 (hm01 s).1]
  have hF0 : ∀ y, F 0 y = y := fun y => by
    have h1 : l 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h2 : m 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp [F, w, h1, h2, h0]
  -- the two kinds of stages
  have hstart : ∀ s, l s = 0 → F s = fun p => (p.1, p.2 * w s (p.1, 0)) := fun s h => by
    funext p
    simp [F, w, h, h0]
  have hlater : ∀ s, 0 < l s → m s = 1 →
      F s = fun p => ((f (p.1, l s * p.2)).1, c / l s * (f (p.1, l s * p.2)).2) := fun s h h' => by
    funext p
    simp only [F, w, h', hfq]
    congr 1
    field_simp
    ring
  have hinjF : ∀ s, InjOn (F s) K := fun s p hp p' hp' h => by
    rcases hlm s with hs | ⟨hs, hs'⟩
    · rw [hstart s hs] at h
      obtain ⟨h1, h2⟩ : p.1 = p'.1 ∧ p.2 * w s (p.1, 0) = p'.2 * w s (p'.1, 0) := Prod.ext_iff.1 h
      rw [← h1] at h2
      exact Prod.ext h1 (mul_right_cancel₀ (hwpos s (p.1, 0) (by simp)).ne' h2)
    · rw [hlater s hs hs'] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 (hinj (hmem s p (hK1 p hp)) (hmem s p' (hK1 p' hp'))
        (Prod.ext h1 (mul_left_cancel₀ (div_pos hc hs).ne' h2)))
      exact Prod.ext h3 (mul_left_cancel₀ hs.ne' h4)
  have hderF : ∀ s, ∀ p ∈ K, Bijective (fderiv ℝ (F s) p) := fun s p hp => by
    suffices h : ∀ v, fderiv ℝ (F s) p v = 0 → v = 0 by
      have h1 : Injective (fderiv ℝ (F s) p : V × ℝ →ₗ[ℝ] V × ℝ) :=
        (injective_iff_map_eq_zero _).2 h
      exact ⟨h1, LinearMap.injective_iff_surjective.1 h1⟩
    intro v hv
    rcases hlm s with hs | ⟨hs, hs'⟩
    · have h1 : ContDiff ℝ ∞ fun x : V => w s (x, 0) :=
        hw.comp (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
      have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).mul
        ((h1.differentiable (by simp) p.1).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ))))
      rw [hstart s hs] at hv
      obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((DFunLike.congr_fun h2.fderiv v).symm.trans hv)
      have h3 : v.1 = 0 := h3
      refine Prod.ext h3 ?_
      simpa [h3, (hwpos s (p.1, 0) (by simp)).ne'] using h4
    · have h1 : HasFDerivAt (fun p : V × ℝ => (p.1, l s * p.2)) _ p :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_mul (l s))
      have h2 := (hf.differentiable (by simp) (p.1, l s * p.2)).hasFDerivAt.comp p h1
      have h3 := h2.fst.prodMk (h2.snd.const_mul (c / l s))
      rw [hlater s hs hs'] at hv
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 ((DFunLike.congr_fun h3.fderiv v).symm.trans hv)
      have h6 : fderiv ℝ f (p.1, l s * p.2) (v.1, l s * v.2) = 0 := Prod.ext_iff.2
        ⟨h4, (mul_eq_zero_iff_left (div_pos hc hs).ne').1 h5⟩
      obtain ⟨h7, h8⟩ := Prod.ext_iff.1 (hder _ (hmem s p (hK1 p hp)) (h6.trans (map_zero _).symm))
      exact Prod.ext h7 ((mul_eq_zero_iff_left hs.ne').1 h8)
  obtain ⟨U, W, hU, hW, hIU, hKW, hUW⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hK
    (hw.continuous.isOpen_preimage _ isOpen_Ioi) (fun r hr => hwpos r.1 r.2 (hK1 _ hr.2))
  have hF2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, (F s y).2 = 0 ↔ y.2 = 0 := fun s hs y hy =>
    mul_eq_zero_iff_right (hUW (mk_mem_prod (hIU hs) hy) : 0 < w s y).ne'
  obtain ⟨Θ, τ, hΘ, hs, -, hfix, -, -, hτ, -, hΘF⟩ := exists_supportedFamily_extending_fixing hK hW
    hKW (f := F) hF.contDiffOn (fun y _ => hF0 y) (O := {p : V × ℝ | p.2 < 1})
    (isOpen_lt continuous_snd continuous_const) isOpen_empty (fun _ _ h => h.1.elim)
    (fun s _ => hinjF s) (fun s _ => hderF s)
    (fun s _ y hy => Or.inl
      ((mul_le_of_le_one_right (hK1 y hy).1 (hw1 s y hy)).trans_lt (hK1 y hy).2))
    (A₀ := {p | p.2 = 0}) (isClosed_eq continuous_snd continuous_const)
    (fun s hs y hy => by
      obtain ⟨x, t⟩ := y
      obtain rfl : t = 0 := hy.1
      simp [F, h0])
    (fun s hs y hy h => (hF2 s hs y (hKW hy)).1 h)
  refine ⟨Θ, hΘ, fun t x => hfix t _ rfl, fun t p => ?_, fun p hp => ?_⟩
  · have h := hs (ContinuousLinearMap.snd ℝ V ℝ) 0 (0, 1) rfl (by simp) hF2 t p
    simp only [ContinuousLinearMap.coe_snd', sub_zero] at h
    rw [← sign_nonneg_iff, h, sign_nonneg_iff]
  · rw [hΘF.self_of_nhdsSet p hp 1, hτ]
    have h1 : l 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    have h2 : m 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [F, w, h1, h2, one_mul, sub_self, zero_add, hfq]
    exact Prod.ext rfl (by ring)

end FurtherProofs.HaydenSundberg

end
