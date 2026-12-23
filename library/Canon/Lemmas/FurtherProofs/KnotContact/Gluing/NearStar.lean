/-
Discs near a building of framed discs as pairs along the maps that are glued from its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MatchedStar
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Pairs
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.StarParameters

/-!
# Discs near a building are near the glued maps

Let discs converge to a building of framed discs.  After small motions they are near the maps that
are glued from the discs of the building, at all points and with rates at the ends.  So they are
pairs of a small section along these maps and of the motion.

## Main results

* `KnotContact.Gluing.IsStar.eventually_relDist_le`: nearness at all points.
* `KnotContact.Gluing.IsStar.eventually_isNearby`: the pairs.
-/

open Set Filter Topology Metric Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (Cylinders IsEndDisc IsSetting Target TendstoStar relDist relDist_scaleFibre
  scaleFibre_inv_scaleFibre)
open ScaledHalfPlane (mul_sub_div_add)

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k n : ℕ} {k' n' : ι → ℕ} {D : MarkedDisc k n}
  {E : ∀ i, MarkedDisc (k' i) (n' i)} {p : ι → Fin k} {𝒯 : Set Target} {L : Set Phase} {R : ℝ}
  {V : Cylinders ν} {N : Phase → Phase} {δ δ₀ : ℝ} {c : ν} {e : Fin k → ν}
  {e' : ∀ i, Fin (k' i) → ν} {T : ℝ → Target} {s : ℕ → ℝ} {a : ℕ → StarIndex p k' → ℝ}
  {u : ℕ → ℂ → Phase} {q t r : ℕ → Fin k → ℝ} {θ : ℕ → Fin k × Fin 2 ⊕ Unit → ℝ}
  {θ' : ∀ i, ℕ → Fin (k' i) × Fin 2 → ℝ}

/-- The rate at which two maps come near each other at a puncture, in affine coordinates and with
scaled covectors. -/
theorem isBigO_jetDist_affine {v u w W : ℂ → Phase} {x b β l c ε : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hb : x + l * β = b) (hv : ∀ᶠ z in 𝓝 (b : ℂ), v z = scaleFibre c (w ((z - x) / l)))
    (hu : ∀ᶠ z in 𝓝 (b : ℂ), u z = scaleFibre c (W ((z - x) / l)))
    (hw : ∀ᶠ z in 𝓝[upperHalf \ {(β : ℂ)}] (β : ℂ), DifferentiableWithinAt ℝ w upperHalf z)
    (hW : ∀ᶠ z in 𝓝[upperHalf \ {(β : ℂ)}] (β : ℂ), DifferentiableWithinAt ℝ W upperHalf z)
    (h : (fun z : ℂ => jetDist ‖z - β‖ w W z) =O[𝓝[upperHalf \ {(β : ℂ)}] (β : ℂ)]
      fun z => ‖z - β‖ ^ ε) :
    (fun z : ℂ => jetDist ‖z - b‖ v u z) =O[𝓝[upperHalf \ {(b : ℂ)}] (b : ℂ)]
      fun z => ‖z - b‖ ^ ε := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  have h1 (z : ℂ) : (z - x) / l - β = (z - b) / l := by
    rw [← hb]
    push_cast
    field_simp
    ring
  have h2 (z : ℂ) : ‖(z - x) / l - β‖ = ‖z - b‖ / l := by
    rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have h3 : Tendsto (fun z : ℂ => (z - x) / l) (𝓝[upperHalf \ {(b : ℂ)}] (b : ℂ))
      (𝓝[upperHalf \ {(β : ℂ)}] (β : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h4 : ((b : ℂ) - x) / l = β := by
        have := h1 b
        rwa [sub_self, zero_div, sub_eq_zero] at this
      have h5 : Continuous fun z : ℂ => (z - x) / l := by fun_prop
      rw [← h4]
      exact h5.continuousAt.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      refine ⟨mapsTo_upperHalf_div hl hz.1, fun h4 => hz.2 ?_⟩
      have h5 := h1 z
      rw [mem_singleton_iff.1 h4, sub_self] at h5
      exact sub_eq_zero.1 ((div_eq_zero_iff.1 h5.symm).resolve_right hl')
  refine ((h.comp_tendsto h3).congr' ?_ (.rfl : _)).trans ?_
  · filter_upwards [self_mem_nhdsWithin, h3.eventually hw, h3.eventually hW,
      nhdsWithin_le_nhds hv.eventually_nhds, nhdsWithin_le_nhds hu.eventually_nhds]
      with z hz hzw hzW hzv hzu
    refine Eq.trans ?_ (jetDist_congr hz.1 (nhdsWithin_le_nhds hzu) (nhdsWithin_le_nhds hzv)).symm
    rw [jetDist_comp_affine hc hl x hz.1 hzw hzW, ← h2]
    rfl
  · refine IsBigO.of_bound (l ^ (-ε)) (.of_forall fun z => ?_)
    simp only [Function.comp_apply, h2]
    rw [Real.div_rpow (norm_nonneg _) hl.le, Real.rpow_neg hl.le, div_eq_inv_mul, norm_mul,
      Real.norm_of_nonneg (inv_nonneg.2 (Real.rpow_nonneg hl.le ε))]


/-- Curves that tend to a cylinder are differentiable near the puncture. -/
theorem HasCylinderAt.eventually_differentiableWithinAt {κ : Type*} {V : Cylinders κ} {i : κ}
    {x : ℝ} {f : ℂ → Phase} (h : HasCylinderAt 𝒯 L R V i x f) :
    ∀ᶠ z in 𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ), DifferentiableWithinAt ℝ f upperHalf z := by
  obtain ⟨T, -, r, hr, hf, -⟩ := h
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds _ hr)] with z hz hzr
  have h1 := hf.contDiffOn.differentiableOn (by simp) z ⟨⟨hzr, hz.2⟩, hz.1⟩
  exact h1.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds
    (hf.isOpen.mem_nhds ⟨hzr, hz.2⟩)) self_mem_nhdsWithin)

/-- The motions of a disc with small parameters are injective, with a bound. -/
theorem norm_sub_le_two_mul {φ : ℂ → ℂ} {l : ℝ} (hl : l ≤ 1 / 2)
    (h : ∀ z w, ‖φ z - φ w - (z - w)‖ ≤ l * ‖z - w‖) (z w : ℂ) : ‖z - w‖ ≤ 2 * ‖φ z - φ w‖ := by
  have h1 := norm_sub_norm_le (z - w) (φ z - φ w)
  rw [norm_sub_rev (z - w)] at h1
  have h2 := mul_le_mul_of_nonneg_right hl (norm_nonneg (z - w))
  linarith [h z w]

/-- **Discs near a building are near the maps that are glued from its discs**, after the motions. -/
theorem IsStar.eventually_relDist_le (h : IsStar 𝒯 L R V N δ D E p c e e' T)
    (M : StarMap 𝒯 L N V δ δ₀ D E p e T) (hδ₀ : 0 < δ₀) (hs : Tendsto s atTop atTop)
    (hu : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q t
      (fun m _ => Real.exp (s m)) r)
    (hθ : IsStarMotion D E p (fun m => M.scale (s m)) a q t θ θ') {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, ∀ z ∈
      upperHalf \ (starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))).marks,
      relDist (u m ((starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))).motion.map
        (starParameters δ (M.scale (s m)) (θ m) fun i => θ' i m) z)) (M.map (s m) z) ≤ η := by
  obtain ⟨_, C, _, hF⟩ := h.isFramed
  choose _ C' _ hF' using h.isFramed_lower
  obtain ⟨hDs, hDm⟩ := h.isSpread
  have hb : Function.Injective D.point := hDm.injective
  obtain ⟨η₁, hη₁, hη₁', hη₁''⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 16 ∧ 16 * η₁ ≤ η :=
    ⟨min (1 / 16) (η / 16), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 16) (η / 16)]⟩
  choose K τ hK hτ hneck using fun i => M.exists_relDist_neck_le hδ₀ i hη₁
  have hsize (i : ι) : 0 ≤ M.size := (abs_nonneg _).trans (M.isNest.abs_le i)
  -- nearness to the discs
  have hup := MarkedDisc.eventually_relDist_closedPiece hDs hb hF.isBoundedMap hu.top
    (fun m z hz => hz.1) hθ.tendsto hθ.shift hη₁
  have hlow := eventually_all.2 fun i => MarkedDisc.eventually_relDist_openPiece
    (h.isSpread_lower i).1 (h.isSpread_lower i).2.injective (hF' i).isBoundedMap
      (tendstoDisc_lower h.injective hu i) (fun m z hz => hz.1) (hθ.tendsto_lower i)
        (hθ.shift_lower i) hη₁
  -- the motions
  obtain ⟨l, hl, hφ⟩ := exists_norm_discMotion_le (x := D.point) hDs.radius_pos
    (inv_pos.2 hDs.radius_pos)
  choose l' hl' hψ using fun i => exists_norm_endMotion_le (x := (E i).point)
    (h.isSpread_lower i).1.radius_pos
  -- what holds for large indices
  have hev {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) (b : ℝ) {c : ℝ} (hc : 0 < c) :
      ∀ᶠ m in atTop, b * f m ≤ c := Tendsto.eventually_le_const hc (by simpa using hf.const_mul b)
  have hsqrt (i : ι) : Tendsto (fun m => √(M.scale (s m) i)) atTop (𝓝 0) := by
    simpa using ((M.tendsto_scale i).comp hs).sqrt
  have hr (i : ι) := hu.tendsto_radius (p i) (mem_range_self i)
  have hθ0 := tendsto_zero_iff_norm_tendsto_zero.1 hθ.tendsto
  have hθ1 (i : ι) := tendsto_zero_iff_norm_tendsto_zero.1 (hθ.tendsto_lower i)
  have hθ2 (i : ι) : Tendsto (fun m => ∑ j, |θ' i m j|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ =>
      (tendsto_pi_nhds.1 (hθ.tendsto_lower i) j).abs
  have e2 := eventually_all.2 fun i => (hev (hθ1 i) (l' i) one_half_pos).and
    (hev (hθ2 i) (2 * (E i).radius) one_pos)
  have e3 := eventually_all.2 fun i => (hev (hsqrt i) (K i + M.size) one_pos).and
    ((hsqrt i).eventually_le_const (lt_min (hτ i) M.radius_pos.1))
  have e4 := eventually_all.2 fun i => (hev (hr i).1 2 (lt_min (hτ i) M.radius_pos.1)).and
    ((hr i).2.eventually_ge_atTop (K i + M.size + 1))
  filter_upwards [hup, hlow, h.eventually_isSmallStar M hs hθ, hs.eventually (M.isGluedMap η₁ hη₁),
    hev hθ0 l one_half_pos, hev hθ0 C (by norm_num : (0 : ℝ) < 1 / 4), e2, e3, e4]
    with m hup hlow hm hM e1 e1' e2 e3 e4 z hz
  set lam := M.scale (s m) with hlam
  set P := starPiece D E p δ lam (T (s m)) (M.map (s m)) with hP
  set Θ := starParameters δ lam (θ m) fun i => θ' i m with hΘ
  have hl0 (i : ι) := (hm.scale_pos i).1
  have hl1 (i : ι) : (lam i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hl0 i).ne'
  have hφ' := norm_sub_le_two_mul e1 (hφ (θ m))
  have hψ' (i : ι) := norm_sub_le_two_mul (e2 i).1 (hψ i (θ' i m))
  have hφu : MapsTo (D.closedPiece.motion.map (θ m)) upperHalf upperHalf :=
    (hF.isMotion.bijOn _ fun z =>
      (ContinuousLinearMap.le_of_opNorm_le _ (hF.norm_part_le z) _).trans e1').mapsTo
  have hψu (i : ι) : MapsTo ((E i).openPiece.motion.map (θ' i m)) upperHalf upperHalf :=
    ((hF' i).isMotion.bijOn _ (hm.isSmall i)).mapsTo
  have hφq (j : Fin k) : D.closedPiece.motion.map (θ m) (D.point j) = q m j := by
    rw [MarkedDisc.closedPiece_map_eq (j := j) hDs _ (by
      rw [sub_self, norm_zero]
      exact hDs.radius_pos.le), sub_self, mul_zero, add_zero, ← Complex.ofReal_mul, hθ.shift,
      Complex.ofReal_sub, add_sub_cancel]
  -- where the disc is near the upper disc
  have hU (hz' : z ∉ D.marks) (h1 : ∀ i, M.size * lam i ≤ ‖z - D.point (p i)‖)
      (h2 : ∀ j, r m j ≤ ‖D.closedPiece.motion.map (θ m) z - q m j‖) :
      relDist (u m (P.motion.map Θ z)) (D.map z) ≤ η₁ := by
    rw [hm.map_of_le h1]
    refine hup z ⟨hz.1, hz'⟩ ⟨hφu hz.1, fun j => ⟨fun h3 => hz' ?_, h2 j⟩⟩
    have h4 := hφ' z (D.point j)
    rw [show (discMotion D.point D.radius D.radius⁻¹).map (θ m) z = q m j from h3,
      show (discMotion D.point D.radius D.radius⁻¹).map (θ m) (D.point j) = q m j from hφq j,
      sub_self, norm_zero, mul_zero] at h4
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h4)]
    exact MarkedDisc.point_mem_marks j
  -- where it is near a lower one
  have hζ (i : ι) : (z - D.point (p i)) / lam i ∈ upperHalf \ (E i).marks :=
    ⟨mapsTo_upperHalf_div (hl0 i) hz.1, fun h3 => hz.2 (Piece.mem_marks_glue.2
      (.inr ⟨i, Finset.mem_image.2 ⟨_, h3, mul_sub_div_add (hl0 i) _ z⟩⟩))⟩
  have hv (i : ι) :
      (scaleFibre (Real.exp (-s m)) ((E i).map ((z - D.point (p i)) / lam i))).2 ≠ 0 :=
    smul_ne_zero (Real.exp_pos _).ne' ((hF' i).isBoundedMap.fibre_ne_zero _ (hζ i))
  have hL (i : ι) (h1 : ‖z - D.point (p i)‖ ≤ M.radius) (h2 : t m (p i) *
      ‖(E i).openPiece.motion.map (θ' i m) ((z - D.point (p i)) / lam i)‖ ≤ r m (p i)) :
      relDist (u m (P.motion.map Θ z))
        (scaleFibre (Real.exp (-s m)) ((E i).map ((z - D.point (p i)) / lam i))) ≤ η₁ := by
    have ht := (hu.pos m (p i) (mem_range_self i)).1
    have h3 := hlow i _ (hζ i) ⟨hψu i (hζ i).1, h2, fun l hl => (hζ i).2 ?_⟩
    · rwa [hθ.map_of_norm_le hm h1, ← relDist_scaleFibre (Real.exp_pos (s m)), Real.exp_neg,
        scaleFibre_scaleFibre_inv (Real.exp_pos _).ne']
    · have h4 := hψ' i ((z - D.point (p i)) / lam i) ((E i).point l)
      have h5 : (endMotion (E i).point (E i).radius).map (θ' i m) ((z - D.point (p i)) / lam i) =
          (a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) := by
        rw [eq_div_iff (Complex.ofReal_ne_zero.2 ht.ne'), ← hl, add_sub_cancel_left, mul_comm]
        rfl
      have h6 : (endMotion (E i).point (E i).radius).map (θ' i m) ((E i).point l) =
          (a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) := by
        refine (MarkedDisc.openPiece_map_eq (j := l) (h.isSpread_lower i).1 _ (by
          rw [sub_self, norm_zero]
          exact (h.isSpread_lower i).1.radius_pos.le)).trans ?_
        rw [sub_self, mul_zero, add_zero, ← Complex.ofReal_mul, hθ.shift_lower]
        push_cast
        ring
      rw [h5, h6, sub_self, norm_zero, mul_zero] at h4
      rw [sub_eq_zero.1 (norm_le_zero_iff.1 h4)]
      exact MarkedDisc.point_mem_marks l
  have hKl (i : ι) : (K i + M.size) * lam i ≤ √(lam i) := by
    have h1 := mul_le_mul_of_nonneg_right (e3 i).1 (Real.sqrt_nonneg (lam i))
    rwa [mul_assoc, Real.mul_self_sqrt (hl0 i).le, one_mul] at h1
  have hKl' (i : ι) := (hK i).le
  have h4 : 4 * η₁ ≤ 1 / 4 := by linarith
  have hr' (j : Fin k) : r m j ≤ M.radius := by
    by_cases hj : j ∈ range p
    · obtain ⟨i, rfl⟩ := hj
      linarith [(e4 i).1.trans (min_le_right _ _), (hu.pos m _ (mem_range_self i)).2.2]
    · exact (hu.free (.inl ⟨j, hj⟩) hj m).2.trans_le M.radius_pos.1.le
  have hΛ : 0 < M.margin := one_pos.trans M.one_lt_margin
  by_cases hz1 : ∀ i, √(lam i) ≤ ‖z - D.point (p i)‖
  · have hzD : z ∉ D.marks := fun h1 => hz.2 (Piece.mem_marks_glue.2 (.inl ⟨h1, fun i h2 => by
      have h3 := hz1 i
      rw [h2, sub_self, norm_zero] at h3
      exact h3.not_gt (Real.sqrt_pos.2 (hl0 i))⟩))
    have hD0 := hF.isBoundedMap.fibre_ne_zero z ⟨hz.1, hzD⟩
    have h1 : relDist (M.map (s m) z) (D.map z) ≤ η₁ :=
      (relDist_le_jetDist (ScaledHalfPlane.scale_pos MarkedDisc.nonempty_marks hzD).le).trans
        (hM.outer z ⟨hz.1, hzD⟩ fun i => (mul_lt_of_lt_one_left (Real.sqrt_pos.2 (hl0 i))
          (Real.exp_lt_one_iff.2 (neg_neg_of_pos hΛ))).trans_le (hz1 i))
    have h2 (i : ι) : M.size * lam i ≤ ‖z - D.point (p i)‖ :=
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hK i).le) (hl0 i).le).trans
        (hKl i)).trans (hz1 i)
    by_cases h3 : ∀ j, r m j ≤ ‖D.closedPiece.motion.map (θ m) z - q m j‖
    · exact (relDist_le_four_mul hD0 (by linarith) (hU hzD h2 h3) h1).trans (by linarith)
    · push Not at h3
      obtain ⟨j, hj⟩ := h3
      have hjp : j ∈ range p := by
        by_contra h5
        exact hj.not_ge ((hu.free (.inl ⟨j, h5⟩) h5 m).2.trans_le (norm_nonneg _))
      obtain ⟨i, rfl⟩ := hjp
      have h5 := hφ' z (D.point (p i))
      rw [show (discMotion D.point D.radius D.radius⁻¹).map (θ m) (D.point (p i)) = q m (p i) from
        hφq (p i)] at h5
      have h6 : ‖z - D.point (p i)‖ ≤ min (τ i) M.radius :=
        (h5.trans (mul_le_mul_of_nonneg_left hj.le zero_le_two)).trans (e4 i).1
      have h7 := (hm.map_of_le (δ := δ) (T := T (s m)) (u := M.map (s m)) (θ := θ m) h2).symm.trans
        (hθ.map_of_norm_le hm (h6.trans (min_le_right _ _)))
      have h8 := hL i (h6.trans (min_le_right _ _)) (by
        rw [h7, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hu.pos m _ (mem_range_self i)).1.le] at hj
        exact hj.le)
      have h9 := hneck i (s m) z hz.1 (((mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (hsize i)) (hl0 i).le).trans (hKl i)).trans (hz1 i))
          (h6.trans (min_le_left _ _))
      exact (relDist_le_four_mul hD0 h4 (relDist_le_four_mul (hv i) (by linarith) h8 h9.1)
        (h1.trans (by linarith))).trans (by linarith)
  · push Not at hz1
    obtain ⟨i, hi⟩ := hz1
    have hir : ‖z - D.point (p i)‖ ≤ min (τ i) M.radius := hi.le.trans (e3 i).2
    have hir' := hir.trans (min_le_right _ _)
    have hn : lam i * ‖(z - D.point (p i)) / lam i‖ = ‖z - D.point (p i)‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hl0 i).le,
        mul_div_cancel₀ _ (hl0 i).ne']
    have h1 : relDist (M.map (s m) z)
        (scaleFibre (Real.exp (-s m)) ((E i).map ((z - D.point (p i)) / lam i))) ≤ η₁ := by
      have h2 := (relDist_le_jetDist (ScaledHalfPlane.scale_pos MarkedDisc.nonempty_marks
        (hζ i).2).le).trans (hM.inner i _ (hζ i) ?_)
      · rwa [add_comm, mul_sub_div_add (hl0 i), ← relDist_scaleFibre (Real.exp_pos (-s m)),
          scaleFibre_scaleFibre_inv (Real.exp_pos _).ne'] at h2
      · refine lt_of_lt_of_le ?_ (Real.one_le_exp hΛ.le)
        refine lt_of_mul_lt_mul_left ?_ (Real.sqrt_nonneg (lam i))
        rwa [← mul_assoc, Real.mul_self_sqrt (hl0 i).le, hn, mul_one]
    by_cases h2 : t m (p i) *
        ‖(E i).openPiece.motion.map (θ' i m) ((z - D.point (p i)) / lam i)‖ ≤ r m (p i)
    · exact (relDist_le_four_mul (hv i) (by linarith) (hL i hir' h2) h1).trans (by linarith)
    have ht := (hu.pos m (p i) (mem_range_self i)).1
    have h3 : K i + M.size ≤ ‖(z - D.point (p i)) / lam i‖ := by
      have h5 := norm_le_norm_sub_add ((E i).openPiece.motion.map (θ' i m)
        ((z - D.point (p i)) / lam i)) ((z - D.point (p i)) / lam i)
      have h6 := (norm_endMotion_map_sub_le (x := (E i).point) (h.isSpread_lower i).1.radius_pos
        (θ' i m) ((z - D.point (p i)) / lam i)).trans (e2 i).2
      have h7 := (div_lt_iff₀' ht).2 (not_le.1 h2)
      change ‖(E i).openPiece.motion.map (θ' i m) _ - _‖ ≤ 1 at h6
      linarith [(e4 i).2]
    have h5 : (K i + M.size) * lam i ≤ ‖z - D.point (p i)‖ := by
      rw [← hn, mul_comm]
      exact mul_le_mul_of_nonneg_left h3 (hl0 i).le
    have hzx : 0 < ‖z - D.point (p i)‖ :=
      (mul_pos (add_pos_of_pos_of_nonneg (hK i) (hsize i)) (hl0 i)).trans_le h5
    have hzD : z ∉ D.marks := fun h6 => by
      have h7 := M.isNest.apart i z h6 (sub_ne_zero.1 (norm_pos_iff.1 hzx))
      linarith [M.radius_pos.1]
    have h6 (i' : ι) : M.size * lam i' ≤ ‖z - D.point (p i')‖ := by
      by_cases hi' : i' = i
      · rw [hi']
        exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hK i).le) (hl0 i).le).trans h5
      · linarith [M.isNest.two_mul_le_norm_sub hir' hi', hm.size_mul_le i', M.radius_pos.1]
    have h7 := (hm.map_of_le (δ := δ) (T := T (s m)) (u := M.map (s m)) (θ := θ m) h6).symm.trans
      (hθ.map_of_norm_le hm hir')
    have h8 := hU hzD h6 fun j => by
      by_cases hj : j = p i
      · rw [hj, h7, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
        exact (not_le.1 h2).le
      · have h9 := hφ' z (D.point j)
        rw [show (discMotion D.point D.radius D.radius⁻¹).map (θ m) (D.point j) = q m j from
          hφq j] at h9
        have h10 := M.isNest.apart i (D.point j) (MarkedDisc.point_mem_marks j) fun h11 =>
          hj (hb (Complex.ofReal_injective h11))
        have h11 := _root_.norm_sub_le (z - D.point (p i) : ℂ) (z - D.point j)
        rw [sub_sub_sub_cancel_left] at h11
        change _ ≤ 2 * ‖D.closedPiece.motion.map (θ m) z - _‖ at h9
        linarith [hr' j]
    have h9 := hneck i (s m) z hz.1 ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hsize i))
      (hl0 i).le).trans h5) (hir.trans (min_le_left _ _))
    exact (relDist_le_four_mul (hv i) h4 (relDist_le_four_mul
      (hF.isBoundedMap.fibre_ne_zero z ⟨hz.1, hzD⟩) (by linarith) h8 h9.2)
        (h1.trans (by linarith))).trans (by linarith)

/-- **Discs near a building are pairs** along the maps that are glued from its discs. -/
theorem IsStar.eventually_isNearby (h : IsStar 𝒯 L R V N δ D E p c e e' T) (hV : IsSetting 𝒯 L R V)
    (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀) (hr : HasRate 𝒯 L R V δ₀)
    (M : StarMap 𝒯 L N V δ δ₀ D E p e T) (hs : Tendsto s atTop atTop)
    (hu : ∀ m, IsEndDisc (T (s m)) L R V (a m) c (starEnds p e e') (u m))
    (hstar : TendstoStar (source p k') (range p) a u D.point D.map (starPoint p E) (lowerMap p E) q
      t (fun m _ => Real.exp (s m)) r) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ m in atTop, ∃ (v : ℂ → Vec)
      (Θ : (Fin k × Fin 2 ⊕ Unit) ⊕ (Σ i, Fin (k' i) × Fin 2) → ℝ),
      let P := starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m))
      IsNearby N (T (s m)).acs P.marks (endWeight P.marks δ δ) (M.map (s m)) P.motion ρ v Θ ∧
        (∀ z ∈ upperHalf \ P.marks,
          nearby N (T (s m)).acs (M.map (s m) z) (v z) = u m (P.motion.map Θ z)) ∧
        (∀ j, ∀ z ∈ (D.form j).support, P.motion.map Θ z = z) ∧
        ∀ i j, ∀ z ∈ ((E i).form j).support,
          P.motion.map Θ (D.point (p i) + M.scale (s m) i * z) = q m (p i) + t m (p i) * z := by
  have hδ0 : 0 < δ₀ := hδ.trans hδ₀
  have hb : Function.Injective D.point := h.isSpread.2.injective
  obtain ⟨θ, hθ0, hθq, hθt, hθr, hθr'⟩ := h.exists_upper_parameters hV hr hδ0 M hu hstar
  choose θ' hθ'0 hθ'a hθ'r using fun i => h.exists_lower_parameters hV hr hu hstar i
  have hθ : IsStarMotion D E p (fun m => M.scale (s m)) a q t θ θ' :=
    ⟨hθ0, hθ'0, hθq, hθt, hθ'a⟩
  have hpos : ∀ᶠ m in atTop, ∀ i l, 0 < 1 + θ' i m (l, 1) := eventually_all.2 fun i =>
    eventually_all.2 fun l => by
      have h1 := (tendsto_pi_nhds.1 (hθ'0 i) (l, 1)).const_add 1
      exact h1.eventually_const_lt (by simp)
  obtain ⟨n₁, C, M₁, hF⟩ := M.exists_isFramed
  obtain ⟨η, hη, hnear⟩ := exists_isNearby hV.isFamily hV.isLagrangianCone hN C hρ
  filter_upwards [hs.eventually hF, hs.eventually (M.isGluedMap 1 one_pos),
    h.eventually_isSmallStar M hs hθ, h.eventually_norm_part_le M hθ hη,
    h.eventually_relDist_le M hδ0 hs hstar hθ hη, hpos] with m hF hM hm hpart hrel hpos
  set P := starPiece D E p δ (M.scale (s m)) (T (s m)) (M.map (s m)) with hP
  set Θ := starParameters δ (M.scale (s m)) (θ m) fun i => θ' i m with hΘ
  have hmark {b : ℝ} : (b : ℂ) ∈ P.marks ↔ ∃ j, starMark D E p (M.scale (s m)) j = b :=
    ofReal_mem_marks_starPiece hb (M.scale_pos (s m))
  have ht (i : ι) := (hstar.pos m (p i) (mem_range_self i)).1
  have hmap (j : StarIndex p k') : P.motion.map Θ (starMark D E p (M.scale (s m)) j) = a m j :=
    hθ.map_starMark hm hb ht (fun j => (hstar.free (.inl j) j.2 m).1) j
  have hset : {z | ∀ b : ℝ, (b : ℂ) ∈ P.marks → z ≠ P.motion.map Θ b} =
      {z : ℂ | ∀ j, z ≠ a m j} := by
    ext z
    refine ⟨fun h1 j => ?_, fun h1 b hb => ?_⟩
    · exact hmap j ▸ h1 _ (hmark.2 ⟨j, rfl⟩)
    · obtain ⟨j, rfl⟩ := hmark.1 hb
      exact hmap j ▸ h1 j
  have hrate (b : ℝ) (hbm : (b : ℂ) ∈ P.marks) :
      (fun z : ℂ => jetDist ‖z - b‖ (M.map (s m)) (fun y => u m (P.motion.map Θ y)) z)
        =O[𝓝[upperHalf \ P.marks] (b : ℂ)] fun z => ‖z - b‖ ^ δ₀ := by
    refine IsBigO.mono ?_
      (nhdsWithin_mono _ (sdiff_subset_sdiff_right (singleton_subset_iff.2 hbm)))
    obtain ⟨j | ⟨i, l⟩, rfl⟩ := hmark.1 hbm
    · refine hm.isBigO_jetDist hM hb j.2 (fun y hy => ?_) (hθr m j j.2)
      rw [MarkedDisc.closedPiece_map_eq h.isSpread.1 _ hy, ← Complex.ofReal_mul, hθq,
        Complex.ofReal_sub, add_sub_cancel]
      push_cast
      rfl
    · have hE := (h.isEndDisc_lower i).2.hasCylinderAt (h.isEndDisc_lower i).1 l
      have hl := (hm.scale_pos i).1
      have hl' : (M.scale (s m) i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
      have hcont : Continuous fun z : ℂ => (z - D.point (p i)) / M.scale (s m) i := by fun_prop
      have hval : ((starMark D E p (M.scale (s m)) (.inr ⟨i, l⟩) : ℂ) - D.point (p i)) /
          M.scale (s m) i = (E i).point l := by
        simp [starMark, hl']
      have hlt := h.norm_point_lt M.isNest i l
      have h1 : ∀ᶠ z : ℂ in 𝓝 (starMark D E p (M.scale (s m)) (.inr ⟨i, l⟩) : ℂ),
          ‖(z - D.point (p i)) / M.scale (s m) i‖ < M.size := by
        refine hcont.norm.continuousAt.eventually_lt_const ?_
        simpa only [hval] using hlt
      have h2 : ∀ᶠ z : ℂ in 𝓝 (starMark D E p (M.scale (s m)) (.inr ⟨i, l⟩) : ℂ),
          ‖(z - D.point (p i)) / M.scale (s m) i - (E i).point l‖ < (E i).radius := by
        refine (hcont.sub continuous_const).norm.continuousAt.eventually_lt_const ?_
        simpa only [Pi.sub_apply, hval, sub_self, norm_zero] using (h.isSpread_lower i).1.radius_pos
      refine isBigO_jetDist_affine hl (Real.exp_pos (-s m)) rfl ?_ ?_
        hE.eventually_differentiableWithinAt ?_ (hθ'r i m l)
      · filter_upwards [h1] with z hz
        have h3 := hM.eq_inner i _ hz.le
        rwa [mul_div_cancel₀ _ hl', add_sub_cancel] at h3
      · filter_upwards [h1, h2] with z hz hz'
        rw [hθ.map_of_norm_sub_le hm hz'.le ?_, Real.exp_neg,
          scaleFibre_inv_scaleFibre (Real.exp_pos _).ne']
        have h3 := mul_le_mul_of_nonneg_right hz.le hl.le
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hl.le, div_mul_cancel₀ _ hl.ne'] at h3
        exact h3.trans (hm.size_mul_le i)
      · have h3 := (((hu m).hasCylinderAt (h.mem (s m)) (.inr ⟨i, l⟩)).comp_affine hV
          (Real.exp_pos (s m)) (mul_pos (ht i) (hpos i l))
            ((E i).point l)).eventually_differentiableWithinAt
        have h4 (y : ℂ) : (a m (.inr ⟨i, l⟩) + (t m (p i) * (1 + θ' i m (l, 1)) : ℝ) *
            (y - (E i).point l) : ℂ) = q m (p i) + t m (p i) *
              (((a m (.inr ⟨i, l⟩) - q m (p i)) / t m (p i) : ℝ) +
                (1 + θ' i m (l, 1) : ℝ) * (y - (E i).point l)) := by
          have := Complex.ofReal_ne_zero.2 (ht i).ne'
          push_cast
          field_simp
          ring
        simpa only [h4] using h3
  have htop : (fun z : ℂ => jetDist ‖z‖ (M.map (s m)) (fun y => u m (P.motion.map Θ y)) z)
      =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ₀) := by
    refine hm.isBigO_jetDist_top hM (fun y hy => ?_) (hθr' m)
    rw [MarkedDisc.closedPiece_map_of_le h.isSpread.1 _ hy]
    push_cast
    rfl
  obtain ⟨v, hv, hvu⟩ := hnear (T (s m)) (h.mem _) P.marks P.punctures δ (M.map (s m)) (u m)
    P.motion Θ hF.isAdmissible.isMarking hF.isBoundedMap hF.isMotion hpart.2
    (hset ▸ (hu m).isBoundedCurve.toIsCurve) hrel (fun b hb => ⟨δ₀, hδ₀, hrate b hb⟩)
    ⟨δ₀, hδ₀, htop⟩
  refine ⟨v, Θ, hv, hvu, fun j z hz => ?_, fun i j z hz => ?_⟩
  · obtain ⟨-, hz', hz''⟩ := h.isSpread.1.form_mem j z hz
    rw [hm.map_of_le fun i => (hm.size_mul_le i).trans (hm.isNest.le_form i j z hz),
      MarkedDisc.closedPiece_map_of_mem h.isSpread.1 _ hz'.le fun i => (hz'' i).le]
  · obtain ⟨-, -, hz'⟩ := (h.isSpread_lower i).1.form_mem j z hz
    have hl := (hm.scale_pos i).1
    rw [hθ.map_of_norm_le hm (i := i), add_sub_cancel_left,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl.ne'),
      MarkedDisc.openPiece_map_of_le (h.isSpread_lower i).1 _ fun l => (hz' l).le]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hm.isNest.form_le i j z hz) hl.le).trans (hm.size_mul_le i)

end KnotContact.Gluing
