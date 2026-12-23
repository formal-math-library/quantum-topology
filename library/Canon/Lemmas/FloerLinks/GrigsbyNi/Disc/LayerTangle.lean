/-
A height on each layer of a stack along which the lines rise.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Disc.LineHeights
import Canon.Lemmas.FloerLinks.GrigsbyNi.ProductSquares

/-!
# The height of a layer

In flat coordinates a layer of a stack is the cylinder and its segments of lines are upward arcs,
each joined to the side by a product square.  After the isotopy that makes them rise, the height
is a function without critical points that takes the two levels on the two discs, is the height on
the side and grows along the lines.

## Main results

* `FloerLinks.GrigsbyNi.IsLayerStack.exists_layer_height`
-/

open Set Metric Topology Filter Function
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks

namespace GrigsbyNi

open Knot IsotopyExtension

/-- The affine change of height taking `0` to `a` and `1` to `b`. -/
def heightMap (a b : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (p.1, a + (b - a) * p.2)

/-- Its inverse. -/
def heightMapInv (a b : ℝ) (p : ℂ × ℝ) : ℂ × ℝ := (p.1, (p.2 - a) / (b - a))

/-- The change of height is invertible. -/
theorem heightMapInv_heightMap {a b : ℝ} (hab : a < b) (p : ℂ × ℝ) :
    heightMapInv a b (heightMap a b p) = p ∧ heightMap a b (heightMapInv a b p) = p := by
  constructor <;> refine Prod.ext rfl ?_ <;> simp only [heightMap, heightMapInv]
  · rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hab).ne']
  · rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne']
    ring

/-- The change of height as a diffeomorphism. -/
def heightDiffeo {a b : ℝ} (hab : a < b) : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ) where
  toFun := heightMap a b
  invFun := heightMapInv a b
  left_inv p := (heightMapInv_heightMap hab p).1
  right_inv p := (heightMapInv_heightMap hab p).2
  contMDiff_toFun :=
    (contDiff_fst.prodMk (contDiff_const.add (contDiff_const.mul contDiff_snd))).contMDiff
  contMDiff_invFun :=
    (contDiff_fst.prodMk ((contDiff_snd.sub contDiff_const).div_const _)).contMDiff

namespace IsLayerStack

variable {ι : Type*} [Fintype ι] {γ : ι → ℝ → ℂ × ℝ} {τ : ℕ → ℝ} {D : ℕ → ℂ → ℂ × ℝ} {N : ℕ}

/-- **The height of a layer**: a function without critical points that takes the levels on the
discs of the layer and values between them within, is the height on the side, and grows along the
lines in the layer. -/
theorem exists_layer_height (h : IsLayerStack γ τ D N) {j : ℕ} (hj : j < N)
    {G₀ G₁ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)} (hG₀ : IsFlattening (τ j) (D j) G₀)
    (hG₁ : IsFlattening (τ (j + 1)) (D (j + 1)) G₁) :
    ∃ F : ℂ × ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ p, ∃ v, 0 < fderiv ℝ F p v) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, F (D j z) = τ j ∧ F (D (j + 1) z) = τ (j + 1)) ∧
      (∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → τ j ≤ flatHeight G₀ p → flatHeight G₁ p ≤ τ (j + 1) →
        F p ∈ Icc (τ j) (τ (j + 1))) ∧
      (∀ p : ℂ × ℝ, ‖p.1‖ = 1 → p.2 ∈ Icc (τ j) (τ (j + 1)) →
        F p = p.2 ∧ fderiv ℝ F p (0, 1) = 1) ∧
      ∀ i u, τ j ≤ flatHeight G₀ (γ i u) → flatHeight G₁ (γ i u) ≤ τ (j + 1) →
        0 < fderiv ℝ F (γ i u) (deriv (γ i) u) := by
  have hN : 0 < N := j.zero_le.trans_lt hj
  set a := τ j
  set b := τ (j + 1)
  have hab : a < b := h.lt j hj
  have hd₀ := h.disc j hj.le
  have hd₁ := h.disc (j + 1) hj
  obtain ⟨G, hL₀, hL₁⟩ := exists_layer_flattening hab hd₀ hd₁
    (h.disjoint j (j + 1) (Nat.lt_succ_self j) hj)
  set C := (heightDiffeo hab).trans G
  have hCi : ∀ p, C.symm p = heightMapInv a b (G.symm p) := fun p => rfl
  have hCh : ∀ p, flatHeight G p = a + (b - a) * (C.symm p).2 := fun p => by
    rw [hCi]
    show _ = (heightMap a b (heightMapInv a b (G.symm p))).2
    rw [(heightMapInv_heightMap hab _).2]
    rfl
  have hC1 : ∀ p : ℂ × ℝ, ‖(C.symm p).1‖ < 1 ↔ ‖p.1‖ < 1 := fun p => by
    refine ⟨fun h1 => ?_, fun h1 => (hL₀.norm_fst_lt h1).2⟩
    have := (hL₀.norm_fst_lt (p := G.symm p) h1).1
    rwa [G.apply_symm_apply] at this
  have hCle : ∀ p : ℂ × ℝ, ‖p.1‖ ≤ 1 → ‖(C.symm p).1‖ ≤ 1 := fun p hp => by
    rcases hp.lt_or_eq with h1 | h1
    · exact ((hC1 p).2 h1).le
    · rw [hCi, (hL₀.apply_of_le h1.ge).2]
      exact h1.le
  -- the squares of the layer in the coordinates
  choose E hE using h.square j hj
  set a' : ι → ℝ → ℂ × ℝ := fun i t => C.symm (E i 1 t) with ha'
  have h1I : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 one_pos
  have harc : ∀ i, ∀ s ∈ Ioc (0 : ℝ) 1, IsUpArc fun t => C.symm (E i s t) := by
    intro i s hs
    obtain ⟨he0, he1⟩ := (hE i).flatHeight_ends hd₀ hd₁ hL₀ hL₁ hs
    have hd : ∀ t, deriv (fun t => C.symm (E i s t)) t =
        fderiv ℝ C.symm (E i s t) (deriv (E i s) t) := fun t =>
      ((C.symm.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (((hE i).contDiff_arc s).differentiable (by simp) t).hasDerivAt).deriv
    have hinj := fun p => injective_fderiv_of_leftInverse C.symm.contDiff C.contDiff
      C.apply_symm_apply p
    have hflat : ∀ t, fderiv ℝ (flatHeight G) (E i s t) (deriv (E i s) t) =
        (b - a) * (deriv (fun t => C.symm (E i s t)) t).2 := fun t => by
      have h1 : HasDerivAt (fun t => flatHeight G (E i s t))
          (fderiv ℝ (flatHeight G) (E i s t) (deriv (E i s) t)) t :=
        ((contDiff_flatHeight G).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
          (((hE i).contDiff_arc s).differentiable (by simp) t).hasDerivAt
      simp only [hCh] at h1
      exact h1.unique (((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((C.symm.contDiff.comp ((hE i).contDiff_arc s)).differentiable (by simp) t).hasDerivAt
          |>.const_mul (b - a)).const_add a)
    have hne := (sub_pos.2 hab).ne'
    refine ⟨C.symm.contDiff.comp ((hE i).contDiff_arc s), fun t ht h0 => ?_,
      C.symm.injective.comp_injOn ((hE i).injOn s hs), fun t ht => ?_, ?_, ?_, ?_⟩
    · rw [hd] at h0
      exact (hE i).deriv_ne_zero s hs t ht (hinj _ (h0.trans (map_zero _).symm))
    · have hm := (hE i).mem_Ioo hab hd₀ hd₁ hL₀ hL₁ hs ht
      rw [hCh] at hm
      refine ⟨mem_ball_zero_iff.2 ((hC1 _).2 ((hE i).interior s hs t ht).1), ?_, ?_⟩
      · exact pos_of_mul_pos_right (by linarith [hm.1]) (sub_pos.2 hab).le
      · nlinarith [hm.2, sub_pos.2 hab]
    · obtain ⟨z, hz, he, -⟩ := (hE i).start s hs
      rw [hCh] at he0
      exact ⟨(hC1 _).2 (he ▸ hd₀.mapsTo z hz), by
        simpa [hne] using (show (b - a) * (C.symm (E i s 0)).2 = 0 by linarith)⟩
    · obtain ⟨z, hz, he, -⟩ := (hE i).finish s hs
      rw [hCh] at he1
      refine ⟨(hC1 _).2 (he ▸ hd₁.mapsTo z hz), ?_⟩
      exact mul_left_cancel₀ hne (by linarith)
    · obtain ⟨hp0, hp1⟩ := (hE i).deriv_ends hab hd₀ hd₁ hL₀ hL₁ hs
      rw [hflat] at hp0 hp1
      rintro t (rfl | rfl) h0 <;> simp [h0] at hp0 hp1
  have hline : ∀ i, ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv φ t) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, E i 1 t = γ i (φ t) := fun i => (hE i).line
  choose φ hφs hφ' hφ using hline
  have hsys : IsUpSystem a' := ⟨fun i => harc i 1 h1I, fun i k t ht t' ht' he => by
    have h1 := C.symm.injective he
    rw [hφ i t ht, hφ k t' ht'] at h1
    exact congrArg Prod.fst (h.injective (a₁ := (i, φ i t)) (a₂ := (k, φ k t')) h1)⟩
  have hsq : ∀ k, ∃ F, IsProductSquare a' (fun i => (Fintype.equivFin ι i : ℕ)) k F := fun k => by
    refine ⟨fun s t => C.symm (E k s t), C.symm.contDiff.comp (hE k).contDiff, fun s hs => harc k s hs,
      fun s hs i hi t ht t' ht' he => ?_, fun t _ => rfl, Or.inl ?_⟩
    · have h1 := C.symm.injective he
      rw [hφ i t' ht'] at h1
      rcases hs.2.lt_or_eq with hs1 | rfl
      · exact (hE k).avoid s ⟨hs.1, hs1⟩ t ht i ⟨_, h1.symm⟩
      · rw [hφ k t ht] at h1
        have hki : k = i :=
          congrArg Prod.fst (h.injective (a₁ := (k, φ k t)) (a₂ := (i, φ i t')) h1)
        exact absurd hi (by rw [hki]; exact lt_irrefl _)
    have hside := (hE k).side
    have hfix : ∀ t ∈ Icc (0 : ℝ) 1, C.symm (E k 0 t) = heightMapInv a b (E k 0 t) := fun t ht => by
      rw [hCi, (hL₀.apply_of_le (hside t ht).1.ge).2]
    -- the heights of the ends of the path on the side
    have hlim : flatHeight G (E k 0 0) = a ∧ flatHeight G (E k 0 1) = b := by
      have hc : ∀ t, Tendsto (fun s => flatHeight G (E k s t)) (𝓝[>] 0)
          (𝓝 (flatHeight G (E k 0 t))) := fun t =>
        (((contDiff_flatHeight G).continuous.comp ((hE k).contDiff.continuous.comp
          (continuous_id.prodMk continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
      have hev := fun t (P : ℝ → Prop) (hP : ∀ s ∈ Ioc (0 : ℝ) 1, P (flatHeight G (E k s t))) =>
        Filter.eventually_of_mem (Ioc_mem_nhdsGT one_pos) hP
      exact ⟨tendsto_nhds_unique (hc 0) (tendsto_const_nhds.congr' (hev 0 (fun r => a = r)
          fun s hs => ((hE k).flatHeight_ends hd₀ hd₁ hL₀ hL₁ hs).1.symm)),
        tendsto_nhds_unique (hc 1) (tendsto_const_nhds.congr' (hev 1 (fun r => b = r)
          fun s hs => ((hE k).flatHeight_ends hd₀ hd₁ hL₀ hL₁ hs).2.symm))⟩
    rw [hL₀.flatHeight_of_le (hside 0 (left_mem_Icc.2 zero_le_one)).1.ge,
      hL₀.flatHeight_of_le (hside 1 (right_mem_Icc.2 zero_le_one)).1.ge] at hlim
    have hs0 : ContDiff ℝ ∞ (E k 0) := (hE k).contDiff_arc 0
    have hd0 : ∀ t, HasDerivAt (fun t => (E k 0 t).2) (deriv (E k 0) t).2 t := fun t =>
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hs0.differentiable (by simp) t).hasDerivAt
    have hmono : StrictMonoOn (fun t => (E k 0 t).2) (Icc 0 1) :=
      IsRising.strictMonoOn hs0 fun t ht => (hside t ht).2
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [hfix t ht, frontier_cylinder]
      have h0 := hmono.monotoneOn (left_mem_Icc.2 zero_le_one) ht ht.1
      have h1 := hmono.monotoneOn ht (right_mem_Icc.2 zero_le_one) ht.2
      simp only [hlim.1, hlim.2] at h0 h1
      refine ⟨⟨mem_closedBall_zero_iff.2 (hside t ht).1.le, ?_, ?_⟩, fun ho =>
        (mem_ball_zero_iff.1 ho.1).ne (hside t ht).1⟩
      · exact div_nonneg (sub_nonneg.2 h0) (sub_pos.2 hab).le
      · exact (div_le_one (sub_pos.2 hab)).2 (by linarith)
    · have hz : ContDiff ℝ ∞ fun t => heightMapInv a b (E k 0 t) :=
        (heightDiffeo hab).symm.contDiff.comp hs0
      show 0 < (deriv (⇑C.symm ∘ E k 0) t).2
      rw [deriv_eq_of_eqOn (C.symm.contDiff.comp hs0) hz hfix ht]
      have : HasDerivAt (fun t => (heightMapInv a b (E k 0 t)).2)
          ((deriv (E k 0) t).2 / (b - a)) t := ((hd0 t).sub_const a).div_const _
      show 0 < (ContinuousLinearMap.snd ℝ ℂ ℝ) (deriv (fun t => heightMapInv a b (E k 0 t)) t)
      rw [← this.unique ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        (hz.differentiable (by simp) t).hasDerivAt)]
      exact div_pos (hside t ht).2 (sub_pos.2 hab)
  obtain ⟨H, hH, hrise⟩ := exists_isotopy_rising_of_squares hsys _
    (fun i k hik => (Fintype.equivFin ι).injective (Fin.ext hik)) hsq
  have hHs := contDiff_stage hH 1
  obtain ⟨⟨K, hK, hKl, -⟩, hHfix, hHB, -⟩ := hH.2.2 1
  set W : ℂ × ℝ → ℂ × ℝ := fun p => H 1 (C.symm p)
  have hW : ContDiff ℝ ∞ W := hHs.comp C.symm.contDiff
  set F : ℂ × ℝ → ℝ := fun p => a + (b - a) * (W p).2
  have hFd : ∀ p, HasFDerivAt F ((b - a) • (ContinuousLinearMap.snd ℝ ℂ ℝ).comp (fderiv ℝ W p)) p :=
    fun p => (((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp p
      (hW.differentiable (by simp) p).hasFDerivAt).const_mul (b - a)).const_add a
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_const.add (contDiff_const.mul (contDiff_snd.comp hW))
  refine ⟨F, hFs, fun p => ?_, fun z hz => ?_, fun p hp h₀ h₁ => ?_, fun p hp hp2 => ?_,
    fun i u h₀ h₁ => ?_⟩
  · have hinj := injective_fderiv_of_leftInverse hW (C.contDiff.comp hK)
      (fun q => by simp [W, hKl (C.symm q)]) p
    obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective
      (f := (fderiv ℝ W p).toLinearMap)).1 hinj (0, 1)
    refine ⟨v, ?_⟩
    rw [(hFd p).fderiv]
    show 0 < (b - a) * (fderiv ℝ W p v).2
    rw [show fderiv ℝ W p v = (0, 1) from hv, mul_one]
    exact sub_pos.2 hab
  · have key : ∀ (c : ℝ) (Dc : ℂ → ℂ × ℝ) (hc : c = a ∨ c = b), IsLevelDisc c Dc →
        IsFlattening c Dc G → F (Dc z) = c := fun c Dc hc hdc hLc => by
      have hn : ‖(Dc z).1‖ ≤ 1 := by
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h1 | h1
        · exact (hdc.mapsTo z (mem_ball_zero_iff.2 h1)).le
        · obtain ⟨r, hr, hwall⟩ := hdc.wall
          rw [hwall z (hr.le.trans h1.ge), h1]
      have hflat : flatHeight G (Dc z) = c := (hLc.flatHeight_eq_iff hn).2 ⟨z, hz, rfl⟩
      have hheight : (C.symm (Dc z)).2 = (c - a) / (b - a) := by
        rw [← hflat, hCh, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hab).ne']
      have hend : (C.symm (Dc z)).2 = 0 ∨ (C.symm (Dc z)).2 = 1 := by
        rcases hc with rfl | rfl
        · exact Or.inl (by rw [hheight]; simp)
        · exact Or.inr (by rw [hheight, div_self (sub_pos.2 hab).ne'])
      simp only [F, W, hHfix _ (mem_frontier_of_end (hCle _ hn) hend)]
      rw [← hCh, hflat]
    exact ⟨key a _ (Or.inl rfl) hd₀ hL₀, key b _ (Or.inr rfl) hd₁ hL₁⟩
  · have hmem : C.symm p ∈ cylinder := by
      have hh := hCh p
      have hlo : a ≤ flatHeight G p := (hG₀.le_flatHeight_iff hL₀ p).1 h₀
      have hhi : flatHeight G p ≤ b := not_lt.1 fun hlt =>
        h₁.not_gt ((hL₁.lt_flatHeight_iff hG₁ p).1 hlt)
      exact ⟨mem_closedBall_zero_iff.2 (hCle p hp),
        nonneg_of_mul_nonneg_right (by linarith) (sub_pos.2 hab), by nlinarith [sub_pos.2 hab]⟩
    have := (hHB hmem).2
    simp only [F, W, mem_Icc]
    constructor <;> nlinarith [this.1, this.2, sub_pos.2 hab]
  · have hfix : ∀ q : ℂ × ℝ, ‖q.1‖ = 1 → q.2 ∈ Icc a b → F q = q.2 := fun q hq hq2 => by
      have he : C.symm q = heightMapInv a b q := by rw [hCi, (hL₀.apply_of_le hq.ge).2]
      have hfr : C.symm q ∈ frontier cylinder := by
        rw [he, frontier_cylinder]
        refine ⟨⟨mem_closedBall_zero_iff.2 hq.le, ?_, ?_⟩, fun ho =>
          (mem_ball_zero_iff.1 ho.1).ne hq⟩
        · exact div_nonneg (sub_nonneg.2 hq2.1) (sub_pos.2 hab).le
        · exact (div_le_one (sub_pos.2 hab)).2 (by linarith [hq2.2])
      show a + (b - a) * (H 1 (C.symm q)).2 = q.2
      rw [hHfix _ hfr, he]
      exact congrArg Prod.snd (heightMapInv_heightMap hab q).2
    refine ⟨hfix p hp hp2, ?_⟩
    have hcurve : HasDerivAt (fun s : ℝ => ((p.1, s) : ℂ × ℝ)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have h1 := (hFs.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.2 hcurve rfl
    exact (uniqueDiffOn_Icc hab p.2 hp2).eq_deriv _ h1.hasDerivWithinAt
      (((hasDerivAt_id p.2).hasDerivWithinAt).congr (fun s hs => hfix (p.1, s) hp hs)
        (hfix p hp hp2))
  · obtain ⟨z, hz, he, -⟩ := (hE i).start 1 h1I
    obtain ⟨w, hw, he', -⟩ := (hE i).finish 1 h1I
    have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
    have hu0 : φ i 0 ≤ u := (h.le_flatHeight_iff hN hj.le hG₀
      ⟨z, hz, (hφ i 0 hI0 ▸ he).symm⟩ u).1 h₀
    have hu1 : u ≤ φ i 1 := by
      rcases h₁.lt_or_eq with h1 | h1
      · exact (not_le.1 fun hle => h1.not_ge ((h.le_flatHeight_iff hN hj hG₁
          ⟨w, hw, (hφ i 1 hI1 ▸ he').symm⟩ u).2 hle)).le
      · exact ((h.crossing i (j + 1) hj).unique (hG₁.mem_image_ball hd₁ (h.mapsTo i u) h1)
          ⟨w, hw, (hφ i 1 hI1 ▸ he').symm⟩).le
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one (hφs i).continuous.continuousOn
      (show u ∈ Icc (φ i 0) (φ i 1) from ⟨hu0, hu1⟩)
    have hr : 0 < (deriv (fun t => W (E i 1 t)) t).2 := hrise i t ht
    have hγ : HasDerivAt (fun t => γ i (φ i t)) (deriv (φ i) t • deriv (γ i) (φ i t)) t :=
      ((h.contDiff i).differentiable (by simp) (φ i t)).hasDerivAt.scomp t
        ((hφs i).differentiable (by simp) t).hasDerivAt
    change 0 < (deriv (W ∘ E i 1) t).2 at hr
    rw [deriv_eq_of_eqOn (hW.comp ((hE i).contDiff_arc 1)) (hW.comp ((h.contDiff i).comp (hφs i)))
      (fun x hx => congrArg W (hφ i x hx)) ht] at hr
    rw [show (deriv (W ∘ γ i ∘ φ i) t) =
      fderiv ℝ W (γ i (φ i t)) (deriv (φ i) t • deriv (γ i) (φ i t)) from
      ((hW.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hγ).deriv,
      map_smul, Prod.smul_snd, smul_eq_mul] at hr
    rw [(hFd _).fderiv]
    exact mul_pos (sub_pos.2 hab) (pos_of_mul_pos_right hr (hφ' i t ht).le)

end IsLayerStack

end GrigsbyNi

end FloerLinks
