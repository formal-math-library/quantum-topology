/-
Discs that converge to a building with a middle disc are pairs along the maps joined from its discs.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.BranchParameters
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.NearStar

/-!
# Discs near a branch as pairs

Discs that converge to a branch are, after small motions, near the maps that are joined from its
discs, at all points and with a rate at the ends.  So they are pairs of small sections along these
maps and of small motions.

## Main results

* `KnotContact.Gluing.IsBranch.eventually_isNearby`: the pairs.
-/

open Set Filter Topology Metric Bornology Asymptotics

noncomputable section

namespace KnotContact.Gluing

open Compactness (Cylinders IsEndDisc IsSetting Target TendstoDisc relDist relDist_scaleFibre
  scaleFibre_inv_scaleFibre)

attribute [local instance] decidableEqMiddleParameter

section

variable {𝒯 : Set Target} {L : Set Phase} {R δ : ℝ} {ι ν : Type*} {V : Cylinders ν} {i : ν}
  {k n : ℕ} {D : MarkedDisc k n}

/-- Matching motions carry the punctures to the given points. -/
theorem MarkedDisc.IsMatched.map_point {p : ι → Fin k} {a : Fin k → ℝ} {w : ℂ → Phase}
    {θ : Fin k × Fin 2 → ℝ} (h : D.IsMatched p δ a w θ) (hD : D.IsSpread) (j : Fin k) :
    D.openPiece.motion.map θ (D.point j) = a j := by
  rw [openPiece_map_eq (j := j) hD _ (by simpa using hD.radius_pos.le), sub_self, mul_zero,
    add_zero, ← Complex.ofReal_mul, h.shift, Complex.ofReal_sub, add_sub_cancel]

/-- So do those that also dilate near infinity. -/
theorem MarkedDisc.IsMatched.map_point_closed {p : ι → Fin k} {a : Fin k → ℝ} {w : ℂ → Phase}
    {θ : Fin k × Fin 2 ⊕ Unit → ℝ} (h : D.IsMatched p δ a w fun j => θ (.inl j)) (hD : D.IsSpread)
    (j : Fin k) : D.closedPiece.motion.map θ (D.point j) = a j := by
  rw [closedPiece_map_eq (j := j) hD _ (by simpa using hD.radius_pos.le), sub_self, mul_zero,
    add_zero, ← Complex.ofReal_mul, h.shift, Complex.ofReal_sub, add_sub_cancel]

/-- The rate at a puncture of a map that contains the disc at a place `X` and a scale `l`. -/
theorem MarkedDisc.IsMatched.isBigO_jetDist {p : ι → Fin k} {a : Fin k → ℝ} {w : ℂ → Phase}
    {θ : Fin k × Fin 2 → ℝ} (h : D.IsMatched p δ a w θ) (hD : D.IsSpread) {j : Fin k}
    (hj : j ∉ range p) (hV : IsSetting 𝒯 L R V) (hDw : HasCylinderAt 𝒯 L R V i (D.point j) D.map)
    (hw : HasCylinderAt 𝒯 L R V i (a j) w) {v g : ℂ → Phase} {X l c b : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hb : X + l * D.point j = b)
    (hv : ∀ᶠ z in 𝓝 (D.point j : ℂ), v (X + l * z) = scaleFibre c (D.map z))
    (hg : ∀ᶠ z in 𝓝[upperHalf] (D.point j : ℂ),
      g (X + l * z) = scaleFibre c (w (D.openPiece.motion.map θ z))) :
    (fun z : ℂ => jetDist ‖z - b‖ v g z) =O[𝓝[upperHalf \ {(b : ℂ)}] (b : ℂ)]
      fun z => ‖z - b‖ ^ δ := by
  have hl' := Complex.ofReal_ne_zero.2 hl.ne'
  have h1 := (hw.comp_affine hV one_pos (h.pos j hj) (D.point j)).eventually_differentiableWithinAt
  simp only [scaleFibre, one_smul] at h1
  have h2 : Tendsto (fun z : ℂ => (z - X) / l) (𝓝 (b : ℂ)) (𝓝 (D.point j : ℂ)) := by
    refine Continuous.tendsto' (by fun_prop) _ _ ?_
    rw [← hb, Complex.ofReal_add, add_sub_cancel_left, Complex.ofReal_mul,
      mul_div_cancel_left₀ _ hl']
  have h3 : Tendsto (fun z : ℂ => (z - X) / l) (𝓝[upperHalf] (b : ℂ))
      (𝓝[upperHalf] (D.point j : ℂ)) :=
    tendsto_nhdsWithin_iff.2 ⟨h2.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun z hz => mapsTo_upperHalf_div hl hz⟩
  have h4 (z : ℂ) : (X : ℂ) + l * ((z - X) / l) = z := by rw [mul_div_cancel₀ _ hl', add_sub_cancel]
  replace hv := h2.eventually hv
  replace hg := h3.eventually hg
  simp only [h4] at hv hg
  refine (isBigO_jetDist_affine hl hc hb hv (.of_forall fun _ => rfl)
    hDw.eventually_differentiableWithinAt h1 (h.rate j hj)).congr' ?_ .rfl
  have h5 := h2.eventually (Metric.closedBall_mem_nhds _ hD.radius_pos)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ sdiff_subset
    (eventually_eventually_nhdsWithin.2 hg), nhdsWithin_le_nhds h5.eventually_nhds] with z hz h3 h4
  refine jetDist_congr hz.1 ?_ .rfl
  filter_upwards [h3, nhdsWithin_le_nhds h4] with y hy hy'
  rw [hy, MarkedDisc.openPiece_map_eq hD _ (mem_closedBall_iff_norm.1 hy'), ← Complex.ofReal_mul,
    h.shift, Complex.ofReal_sub, add_sub_cancel]
  push_cast
  rfl

end

variable {ι ν : Type} [Fintype ι] [DecidableEq ι] {k₀ k₁ n₀ n₁ : ℕ} {k' n' : ι → ℕ} {𝒯 : Set Target}
  {L : Set Phase} {R δ δ₀ : ℝ} {V : Cylinders ν} {N : Phase → Phase} {D₀ : MarkedDisc k₀ n₀}
  {D₁ : MarkedDisc k₁ n₁} {E : ∀ i, MarkedDisc (k' i) (n' i)} {p₀ : Fin k₀} {p : ι → Fin k₁} {c : ν}
  {e₀ : Fin k₀ → ν} {e₁ : Fin k₁ → ν} {e' : ∀ i, Fin (k' i) → ν} {σ : ℝ} {T : Target} {s : ℕ → ℝ}
  {y : ℕ → BranchIndex p₀ p k' → ℝ} {u : ℕ → ℂ → Phase} {x t : ℕ → ℝ} {x' t' : ℕ → ι → ℝ}
  {q₀ : ℕ → Fin k₀ → ℝ} {q₁ : ℕ → Fin k₁ → ℝ} {q' : ∀ i, ℕ → Fin (k' i) → ℝ}
  {θ₀ : ℕ → Fin k₀ × Fin 2 ⊕ Unit → ℝ} {θ₁ : ℕ → Fin k₁ × Fin 2 → ℝ}
  {θ' : ∀ i, ℕ → Fin (k' i) × Fin 2 → ℝ}

section Motions

variable (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
  (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T) (hs : Tendsto s atTop atTop)
  (hθ : Tendsto θ₀ atTop (𝓝 0) ∧ Tendsto θ₁ atTop (𝓝 0) ∧ ∀ i, Tendsto (θ' i) atTop (𝓝 0))
include h M hs hθ

/-- The motions tend to the identity. -/
theorem IsBranch.eventually_norm_part_le {η : ℝ} (hη : 0 < η) : ∀ᶠ m in atTop, ∀ z,
    ‖(M.piece (s m)).motion.part z (branchParameters δ (M.scale (s m)) (M.scale' (s m)) (θ₀ m)
      (θ₁ m) fun i => θ' i m)‖ ≤ η := by
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  obtain ⟨B₀, -, hB₀⟩ := hD₀.1.isMotion_closedPiece.exists_norm_part_le
  obtain ⟨B₁, -, hB₁⟩ := hD₁.1.isMotion_openPiece.exists_norm_part_le
  choose B' _ hB' using fun i => (hE i).1.isMotion_openPiece.exists_norm_part_le
  have h1 : Tendsto (fun m => B₀ * ‖θ₀ m‖ + (B₁ * ‖θ₁ m‖ + ∑ i, B' i * ‖θ' i m‖)) atTop (𝓝 0) := by
    simpa using (hθ.1.norm.const_mul B₀).add ((hθ.2.1.norm.const_mul B₁).add
      (tendsto_finsetSum Finset.univ fun i _ => (hθ.2.2 i).norm.const_mul (B' i)))
  filter_upwards [h1.eventually_le_const hη, hs.eventually M.eventually_isSmall] with m hm hm' z
  refine (norm_part_branchPiece_le hm'.1 hm'.2 z).trans (le_trans ?_ hm)
  exact add_le_add (ContinuousLinearMap.le_of_opNorm_le _ (hB₀ _) _) (add_le_add
    (ContinuousLinearMap.le_of_opNorm_le _ (hB₁ _) _) (Finset.sum_le_sum fun i _ =>
      ContinuousLinearMap.le_of_opNorm_le _ (hB' i _) _))

variable (hl : TendstoLevels D₀ D₁ E p₀ p σ s y u x t x' t' q₀ q₁ q')
  (hm : ∀ m, IsMatchedBranch D₀ D₁ E p₀ p δ₀ (Real.exp (σ * s m)) (M.scale (s m)) (M.scale' (s m))
    (u m) (x m) (t m) (x' m) (t' m) (q₀ m) (q₁ m) (fun i => q' i m) (θ₀ m) (θ₁ m) fun i => θ' i m)
include hl hm

/-- In the end they are those of the discs, at the places and scales at which the converging discs
see them. -/
theorem IsBranch.eventually_isBranchMotion : ∀ᶠ m in atTop, IsBranchMotion D₀ D₁ E p₀ p M.radius
    M.size (M.scale (s m)) (M.scale' (s m)) ((M.piece (s m)).motion.map (branchParameters δ
      (M.scale (s m)) (M.scale' (s m)) (θ₀ m) (θ₁ m) fun i => θ' i m)) (θ₀ m) (θ₁ m)
        (fun i => θ' i m) (x m) (t m) (x' m) (t' m) := by
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  filter_upwards [h.eventually_norm_part_le M hs hθ (by norm_num : (0 : ℝ) < 1 / 4),
    hs.eventually M.eventually_isSmall] with m h1 h2
  have hr := M.radius_pos
  refine isBranchMotion M.isNest M.isNest_middle hr.1 h2.1 h2.2 hD₀.1 hD₁.1 (fun i => (hE i).1)
    (by linarith) (by linarith) ?_ ?_ (fun i => ?_) (fun i => ?_) h1
  · rw [(hm m).first.shift, (hl.joint m).1, add_sub_cancel]
  · rw [(hm m).dilation.1, div_mul_cancel₀ _ h2.1.1.ne']
  · rw [(hm m).middle.shift, add_sub_cancel, (hl.joint m).2]
  · rw [(hm m).dilation.2, div_mul_cancel₀ _ (h2.2 i).1.ne', mul_div_cancel₀ _ (hl.pos m).1.ne']

/-- They carry the punctures of the joined maps to those of the converging discs. -/
theorem IsBranch.eventually_map_branchMark : ∀ᶠ m in atTop, ∀ j, (M.piece (s m)).motion.map
    (branchParameters δ (M.scale (s m)) (M.scale' (s m)) (θ₀ m) (θ₁ m) fun i => θ' i m)
      (branchMark D₀ D₁ E p₀ p (M.scale (s m)) (M.scale' (s m)) j) = y m j := by
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  filter_upwards [h.eventually_isBranchMotion M hs hθ hl hm, hs.eventually M.eventually_isSmall]
    with m h1 ⟨h2, h3⟩
  have hr := M.radius_pos.1
  have hreal (a : ℝ) : (a : ℂ) ∈ upperHalf := (Complex.ofReal_im a).ge
  have hC : 0 ≤ M.size := (abs_nonneg _).trans (M.isNest.abs_le ())
  rintro (j | j | ⟨i, j⟩)
  · have h4 := M.isNest.apart () _ (D₀.point_mem_marks j) fun h4 =>
      j.2 (h.strictMono.1.injective (Complex.ofReal_injective h4))
    have h5 : branchMark D₀ D₁ E p₀ p (M.scale (s m)) (M.scale' (s m)) (.inl j) = D₀.point j := rfl
    rw [h5, h1.map_first _ (by linarith), (hm m).first.map_point_closed hD₀.1, (hl.point m).1]
  · have h4 i := M.isNest_middle.apart i _ (D₁.point_mem_marks j) fun h4 =>
      j.2 ⟨i, (h.strictMono.2.1.injective (Complex.ofReal_injective h4)).symm⟩
    have h5 : (branchMark D₀ D₁ E p₀ p (M.scale (s m)) (M.scale' (s m)) (.inr (.inl j)) : ℂ) =
        D₀.point p₀ + M.scale (s m) * D₁.point j := by
      simp [branchMark]
    have h6 := M.isNest.norm_le_marks () _ (D₁.point_mem_marks j)
    rw [h5, h1.map_middle _ (hreal _) (by nlinarith [h2.1, h2.2]) fun i => by linarith [h4 i, h3 i],
      (hm m).middle.map_point hD₁.1, ← (hl.point m).2.1]
    simp
  · have h5 : (branchMark D₀ D₁ E p₀ p (M.scale (s m)) (M.scale' (s m)) (.inr (.inr ⟨i, j⟩)) : ℂ) =
        D₀.point p₀ + M.scale (s m) * (D₁.point (p i) + M.scale' (s m) i * (E i).point j) := by
      simp [branchMark]
    have h6 := M.isNest_middle.norm_le_marks i _ ((E i).point_mem_marks j)
    have h7 := M.isNest_middle.abs_le i
    obtain ⟨h8, h9, h10⟩ := h3 i
    have h11 : M.scale' (s m) i * ‖((E i).point j : ℂ)‖ ≤ M.size * M.scale' (s m) i := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h6 h8.le
    have h12 : ‖(D₁.point (p i) + M.scale' (s m) i * (E i).point j : ℂ)‖ ≤ 2 * M.size := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_of_nonneg h8.le, Complex.norm_real, Real.norm_eq_abs]
      nlinarith
    rw [h5, h1.map_last i _ (hreal _) (by linarith) (by nlinarith [h2.1, h2.2]),
      ((hm m).last i).map_point (hE i).1, ← (hl.point m).2.2]
    simp

/-- **Discs that converge to a branch are near the joined maps**, after the motions. -/
theorem IsBranch.eventually_relDist_motion (hV : IsSetting 𝒯 L R V) (hδ₀ : 0 < δ₀) {η : ℝ}
    (hη : 0 < η) : ∀ᶠ m in atTop, ∀ z ∈ upperHalf \ (M.piece (s m)).marks,
      relDist (u m ((M.piece (s m)).motion.map (branchParameters δ (M.scale (s m)) (M.scale' (s m))
        (θ₀ m) (θ₁ m) fun i => θ' i m) z)) (M.map (s m) z) ≤ η := by
  have := h.subsingleton
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  obtain ⟨C₀, hC₀⟩ := h.isEndDisc.exists_isBoundedMap hV h.mem.2.1
  obtain ⟨C₁, hC₁⟩ := h.isEndDisc_middle.exists_isBoundedMap hV h.mem.2.2.1
  choose C' hC' using fun i => (h.isEndDisc_last i).exists_isBoundedMap hV (h.mem.2.2.2 i)
  obtain ⟨_, _, _, hF⟩ := M.exists_isFramed
  obtain ⟨η₁, hη₁, hη₁', hη₁''⟩ : ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 / 4 ∧ 4 * η₁ ≤ η :=
    ⟨min (1 / 4) (η / 4), by positivity, min_le_left _ _, by
      linarith [min_le_right (1 / 4) (η / 4)]⟩
  have hΛ : 1 ≤ Real.exp M.margin := Real.one_le_exp (one_pos.trans M.one_lt_margin).le
  have hΛ4 : 1 ≤ 4 * Real.exp M.margin := by linarith
  have hup := MarkedDisc.eventually_relDist_closedPiece hD₀.1 h.strictMono.1.injective hC₀
    (hl.first _ hΛ4) (fun m z hz => hz.1) hθ.1 (fun m => (hm m).first.shift) hη₁
  have hmid := MarkedDisc.eventually_relDist_openPiece hD₁.1 h.strictMono.2.1.injective hC₁
    (hl.middle _ hΛ4) (fun m z hz => hz.1) hθ.2.1 (fun m => (hm m).middle.shift) hη₁
  have hlast := eventually_all.2 fun i => MarkedDisc.eventually_relDist_openPiece (hE i).1
    (h.strictMono.2.2 i).injective (hC' i) (hl.last _ hΛ4 i) (fun m z hz => hz.1) (hθ.2.2 i)
      (fun m => ((hm m).last i).shift) hη₁
  -- the motions of the discs
  have hopen {k n : ℕ} {D : MarkedDisc k n} (hD : D.IsSpread) {θ : ℕ → Fin k × Fin 2 → ℝ}
      (hθ : Tendsto θ atTop (𝓝 0)) : ∀ᶠ m in atTop, (∀ z w, ‖z - w‖ ≤
        2 * ‖D.openPiece.motion.map (θ m) z - D.openPiece.motion.map (θ m) w‖) ∧
          ∀ z, ‖D.openPiece.motion.map (θ m) z‖ ≤ ‖z‖ + 1 := by
    obtain ⟨l, -, h1⟩ := exists_norm_endMotion_le (x := D.point) hD.radius_pos
    have h2 : Tendsto (fun m => l * ‖θ m‖) atTop (𝓝 0) := by simpa using hθ.norm.const_mul l
    have h3 : Tendsto (fun m => 2 * D.radius * ∑ j, |θ m j|) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ =>
        (tendsto_pi_nhds.1 hθ j).abs).const_mul (2 * D.radius)
    filter_upwards [h2.eventually_le_const one_half_pos, h3.eventually_le_const one_pos]
      with m h2 h3
    refine ⟨norm_sub_le_two_mul h2 (h1 (θ m)), fun z => ?_⟩
    exact (norm_le_insert' _ z).trans (add_le_add_right ((norm_endMotion_map_sub_le hD.radius_pos
      (θ m) z).trans h3) _)
  have hclosed : ∀ᶠ m in atTop, ∀ z w, ‖z - w‖ ≤
      2 * ‖D₀.closedPiece.motion.map (θ₀ m) z - D₀.closedPiece.motion.map (θ₀ m) w‖ := by
    obtain ⟨l, -, h1⟩ := exists_norm_discMotion_le (x := D₀.point) hD₀.1.radius_pos
      (inv_pos.2 hD₀.1.radius_pos)
    have h2 : Tendsto (fun m => l * ‖θ₀ m‖) atTop (𝓝 0) := by simpa using hθ.1.norm.const_mul l
    exact (h2.eventually_le_const one_half_pos).mono fun m h2 => norm_sub_le_two_mul h2 (h1 (θ₀ m))
  obtain ⟨hd₀, hd₁⟩ := hl.tendsto_div_scale M hδ₀
  have hexp := Real.exp_pos (-M.margin)
  have hexp1 : Real.exp (-M.margin) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (one_pos.trans M.one_lt_margin).le)
  have hexp' : Real.exp (-M.margin) < Real.exp M.margin :=
    Real.exp_lt_exp.2 (neg_lt_self (one_pos.trans M.one_lt_margin))
  have hC : 0 ≤ M.size := (abs_nonneg _).trans (M.isNest.abs_le ())
  filter_upwards [hup, hmid, hlast, hs.eventually (M.eventually_relDist_le h hV hη₁),
    hs.eventually M.eventually_isSmall, hs.eventually hF, h.eventually_isBranchMotion M hs hθ hl hm,
    h.eventually_map_branchMark M hs hθ hl hm, h.eventually_norm_part_le M hs hθ
      (by norm_num : (0 : ℝ) < 1 / 4), hclosed, hopen hD₁.1 hθ.2.1,
    eventually_all.2 fun i => hopen (hE i).1 (hθ.2.2 i),
    hd₀.eventually_le_const (by norm_num : (1 : ℝ) < 4), eventually_all.2 fun i =>
      (hd₁ i).eventually_le_const (by norm_num : (1 : ℝ) < 4),
    hs.eventually (M.eventually_scale_le hexp (2 * M.size)),
    hs.eventually (M.eventually_scale_le (lt_min (half_pos M.radius_pos.1) one_pos) 1)]
    with m hup hmid hlast hM hsm hF hmot hmark hsmall e₀ e₁ e' hd₀ hd₁ hsc hsc1 z hz
  obtain ⟨hp₀, hp₁, hp'⟩ := norm_part_le_of_branchPiece M.isNest M.isNest_middle M.radius_pos.1
    hsm.1 hsm.2 (by norm_num) hsmall
  obtain ⟨hl0, hl0'⟩ := M.scale_pos (s m)
  have hbij := hF.isMotion.bijOn _ hsmall
  have hne (j) : (M.piece (s m)).motion.map (branchParameters δ (M.scale (s m)) (M.scale' (s m))
      (θ₀ m) (θ₁ m) fun i => θ' i m) z ≠ y m j := fun h1 => by
    rw [← hmark j] at h1
    rw [hbij.injOn hz.1 (Complex.ofReal_im _).ge h1] at hz
    exact hz.2 (Piece.mem_punctures.1 ((mem_punctures_branchPiece h.strictMono.1.injective
      h.strictMono.2.1.injective hl0 hl0').2 ⟨j, rfl⟩))
  have hsq {a b : ℝ} (hb : 0 < b) (h1 : a / b ≤ 4) : √a ≤ 2 * √b := by
    rw [div_le_iff₀ hb] at h1
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hinv {a b d : ℝ} (h1 : Real.exp (-M.margin) * a < b) (h2 : b ≤ 2 * d) :
      2 * a ≤ 4 * Real.exp M.margin * d := by
    rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.exp_pos M.margin).le]
  have hfar {a b d : ℝ} (ha : 0 < a) (h1 : d * √a ≤ Real.exp (-M.margin))
      (h2 : Real.exp (-M.margin) * √a < b) : d * a ≤ b := by
    refine le_trans ?_ h2.le
    nth_rw 1 [← Real.mul_self_sqrt ha.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg a)
  have hbd {a b : ℝ} {z w : ℂ} (h1 : √a ≤ 2 * √b) (h2 : √b * ‖w‖ ≤ Real.exp (-M.margin))
      (h3 : 1 * √b ≤ min (M.radius / 2) 1) (h4 : ‖z‖ ≤ ‖w‖ + 1) :
      √a * ‖z‖ ≤ 4 * Real.exp M.margin := by
    have h5 := mul_le_mul h1 h4 (norm_nonneg z) (by positivity)
    nlinarith [min_le_right (M.radius / 2) 1]
  have hle {a : ℝ} {w : ℂ} (h1 : 0 < a) (h3 : 1 * √a ≤ min (M.radius / 2) 1)
      (h2 : √a * ‖w‖ ≤ Real.exp (-M.margin)) : a * ‖w‖ ≤ min (M.radius / 2) 1 := by
    nth_rw 1 [← Real.mul_self_sqrt h1.le, mul_assoc]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg a) (h2.trans hexp1)).trans
      (by rwa [one_mul] at h3)
  have hlr {a : ℝ} (h1 : a ≤ min (M.radius / 2) 1) : a ≤ M.radius := by
    linarith [min_le_left (M.radius / 2) 1, M.radius_pos.1]
  have hsc' {a : ℝ} (h1 : 2 * M.size * √a ≤ Real.exp (-M.margin)) :
      M.size * √a ≤ Real.exp (-M.margin) := by
    nlinarith [mul_nonneg hC (Real.sqrt_nonneg a)]
  obtain ⟨h1, h2⟩ | ⟨w, hw, rfl, h1, h2⟩ | ⟨i, w, hw, rfl, h1⟩ := M.exists_level h (s m) hz
  · have h3 := hup z h1
    have h4 := e₀ z (D₀.point p₀)
    rw [(hm m).first.map_point_closed hD₀.1, (hl.joint m).1] at h4
    rw [← hmot.map_first z (hfar hl0 hsc.1 h2)] at h3 h4
    exact (relDist_le_four_mul (hC₀.fibre_ne_zero z h1) hη₁' (h3 ⟨hbij.mapsTo hz.1, hne,
      (hsq hl0 hd₀).trans (hinv h2 h4)⟩) (hM.1 z hz.1 h2)).trans hη₁''
  · have h3 := hmid w hw ⟨(hD₁.1.isMotion_openPiece.bijOn _ hp₁).mapsTo hw.1, ?_,
      hbd (hsq hl0 hd₀) h1 hsc1.1 (e₁.2 w), fun i => (hsq (hl0' i) (hd₁ i)).trans (hinv (h2 i) ?_)⟩
    · rw [hmot.map_middle w hw.1 (hlr (hle hl0 hsc1.1 h1)) fun i =>
        hfar (hl0' i) (hsc' (hsc.2 i)) (h2 i)]
      refine (relDist_le_four_mul (smul_ne_zero (Real.exp_pos _).ne' (hC₁.fibre_ne_zero w hw)) hη₁'
        ?_ (hM.2.1 w hw (h1.trans_lt hexp') h2)).trans hη₁''
      rwa [← relDist_scaleFibre (Real.exp_pos (σ * s m)), Real.exp_neg,
        scaleFibre_scaleFibre_inv (Real.exp_pos _).ne']
    · rwa [hmot.map_middle w hw.1 (hlr (hle hl0 hsc1.1 h1)) fun i =>
        hfar (hl0' i) (hsc' (hsc.2 i)) (h2 i)] at hne
    · have h4 := e₁.1 w (D₁.point (p i))
      rwa [(hm m).middle.map_point hD₁.1] at h4
  · have h2 := hle (hl0' i) (hsc1.2 i) h1
    have h3 : M.scale (s m) * ‖(D₁.point (p i) + M.scale' (s m) i * w : ℂ)‖ ≤ M.radius := by
      have h4 : ‖(D₁.point (p i) + M.scale' (s m) i * w : ℂ)‖ ≤ M.size + 1 := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real]
          exact M.isNest_middle.abs_le i
        · rw [norm_mul, Complex.norm_of_nonneg (hl0' i).le]
          exact h2.trans (min_le_right _ _)
      have h5 : M.scale (s m) ≤ M.radius / 2 := by
        have h6 := hsc1.1
        rw [one_mul] at h6
        refine le_trans ?_ (h6.trans (min_le_left _ _))
        nth_rw 1 [← Real.mul_self_sqrt hl0.le]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (h6.trans (min_le_right _ _))
      nlinarith [hsm.1.2]
    have h4 := hlast i w hw ⟨((hE i).1.isMotion_openPiece.bijOn _ (hp' i)).mapsTo hw.1, ?_,
      hbd (hsq (hl0' i) (hd₁ i)) h1 (hsc1.2 i) ((e' i).2 w)⟩
    · rw [hmot.map_last i w hw.1 (hlr h2) h3]
      exact (relDist_le_four_mul ((hC' i).fibre_ne_zero w hw) hη₁' h4
        (hM.2.2 i w hw (h1.trans_lt hexp'))).trans hη₁''
    · rwa [hmot.map_last i w hw.1 (hlr h2) h3] at hne

/-- They come near them at the ends, with a rate. -/
theorem IsBranch.eventually_isBigO_jetDist (hV : IsSetting 𝒯 L R V)
    (hu : ∀ m, IsEndDisc T L R V (y m) c (branchEnds p₀ p e₀ e₁ e') (u m)) : ∀ᶠ m in atTop,
    let φ := (M.piece (s m)).motion.map (branchParameters δ (M.scale (s m)) (M.scale' (s m))
      (θ₀ m) (θ₁ m) fun i => θ' i m)
    (∀ b ∈ range (branchMark D₀ D₁ E p₀ p (M.scale (s m)) (M.scale' (s m)) (k' := k')),
      (fun z : ℂ => jetDist ‖z - b‖ (M.map (s m)) (fun y => u m (φ y)) z)
        =O[𝓝[upperHalf \ {(b : ℂ)}] (b : ℂ)] fun z => ‖z - b‖ ^ δ₀) ∧
    (fun z : ℂ => jetDist ‖z‖ (M.map (s m)) (fun y => u m (φ y)) z)
      =O[cobounded ℂ ⊓ 𝓟 upperHalf] fun z => ‖z‖ ^ (-δ₀) := by
  obtain ⟨hD₀, hD₁, hE⟩ := h.isRegular
  obtain ⟨hT, hT₀, hT₁, hT'⟩ := h.mem
  have hr := M.radius_pos.1
  have hC : 0 ≤ M.size := (abs_nonneg _).trans (M.isNest.abs_le ())
  have hone (y : Phase) : scaleFibre 1 y = y := by simp [scaleFibre]
  filter_upwards [hs.eventually (M.eventually_eq (M.size + 1)), hs.eventually M.eventually_isSmall,
    h.eventually_isBranchMotion M hs hθ hl hm,
    hs.eventually (M.eventually_scale_le (lt_min hr one_pos) (M.size + 1))]
    with m hM ⟨hsm, hsm'⟩ hmot ⟨hsc, hsc'⟩
  have hle {a b : ℝ} (ha : 0 < a) (h1 : (M.size + 1) * √a ≤ min M.radius 1) (hb : b ≤ M.size + 1) :
      a * b ≤ min M.radius 1 := by
    have h2 : √a ≤ 1 := by nlinarith [min_le_right M.radius 1, Real.sqrt_nonneg a]
    nth_rw 1 [← Real.mul_self_sqrt ha.le]
    nlinarith [mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg a), Real.sqrt_nonneg a,
      mul_nonneg (by linarith : 0 ≤ M.size + 1) (Real.sqrt_nonneg a)]
  -- points near a puncture
  have hball (a : ℂ) : ∀ᶠ z in 𝓝 a, (∀ b, 3 * M.radius ≤ ‖a - b‖ → M.radius ≤ ‖z - b‖) ∧
      ∀ C, ‖a‖ ≤ C → ‖z‖ ≤ C + 1 := by
    filter_upwards [ball_mem_nhds a (lt_min hr one_pos)] with z hz
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (mem_ball_iff_norm.1 hz)
    refine ⟨fun b hb => ?_, fun C hC => by linarith [norm_le_insert' z a]⟩
    have h3 := _root_.norm_sub_le (z - b) (z - a)
    rw [sub_sub_sub_cancel_left] at h3
    linarith
  have hapart₀ (j : {j // j ≠ p₀}) : 3 * M.radius ≤ ‖(D₀.point j - D₀.point p₀ : ℂ)‖ :=
    M.isNest.apart () _ (D₀.point_mem_marks j) fun h1 =>
      j.2 (h.strictMono.1.injective (Complex.ofReal_injective h1))
  have hapart₁ (j : {j // j ∉ range p}) i : 3 * M.radius ≤ ‖(D₁.point j - D₁.point (p i) : ℂ)‖ :=
    M.isNest_middle.apart i _ (D₁.point_mem_marks j) fun h1 =>
      j.2 ⟨i, (h.strictMono.2.1.injective (Complex.ofReal_injective h1)).symm⟩
  obtain ⟨hc₀, hc₁, hc'⟩ := hl.hasCylinderAt hV hT (hu m)
  refine ⟨?_, ?_⟩
  · rintro b ⟨j | j | ⟨i, j⟩, rfl⟩
    · refine (hm m).first.isBigO_jetDist hD₀.1 (fun ⟨_, h1⟩ => j.2 h1.symm) hV
        (h.isEndDisc.hasCylinderAt hT₀ j) (hc₀ j j.2) (X := 0) one_pos one_pos
          (by simp [branchMark]) ?_ ?_
      · filter_upwards [hball (D₀.point j)] with z hz
        rw [hone, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul,
          hM.1 z (hz.1 _ (hapart₀ j))]
      · filter_upwards [nhdsWithin_le_nhds (hball (D₀.point j)),
          nhdsWithin_le_nhds (closedBall_mem_nhds (D₀.point j : ℂ) hD₀.1.radius_pos)] with z hz hz'
        rw [mem_closedBall_iff_norm] at hz'
        rw [hone, Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul,
          hmot.map_first z (by linarith [hz.1 _ (hapart₀ j), hsm.2]),
          MarkedDisc.closedPiece_map_eq hD₀.1 _ hz', MarkedDisc.openPiece_map_eq hD₀.1 _ hz']
    · refine (hm m).middle.isBigO_jetDist hD₁.1 j.2 hV (h.isEndDisc_middle.hasCylinderAt hT₁ j)
        (hc₁ j j.2) (X := D₀.point p₀) hsm.1 (Real.exp_pos (-(σ * s m))) rfl ?_ ?_
      · filter_upwards [hball (D₁.point j)] with z hz
        exact hM.2.1 z (hz.2 _ (M.isNest.norm_le_marks () _ (D₁.point_mem_marks j))) fun i =>
          hz.1 _ (hapart₁ j i)
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hball (D₁.point j))] with z hz hz'
        have h1 := hz'.2 _ (M.isNest.norm_le_marks () _ (D₁.point_mem_marks j))
        rw [hmot.map_middle z hz ((hle hsm.1 hsc h1).trans (min_le_left _ _)) fun i => by
          linarith [hz'.1 _ (hapart₁ j i), (hsm' i).2.2], Real.exp_neg,
          scaleFibre_inv_scaleFibre (Real.exp_pos _).ne']
    · refine ((hm m).last i).isBigO_jetDist (hE i).1 (fun ⟨i, _⟩ => i.elim) hV
        ((h.isEndDisc_last i).hasCylinderAt (hT' i) j) (hc' i j)
          (X := D₀.point p₀ + M.scale (s m) * D₁.point (p i)) (mul_pos hsm.1 (hsm' i).1) one_pos
            (by simp only [branchMark, Sum.elim_inr]; ring) ?_ ?_
      · filter_upwards [hball ((E i).point j)] with z hz
        have h1 := hM.2.2 i z (hz.2 _ (M.isNest_middle.norm_le_marks i _ ((E i).point_mem_marks j)))
        rw [hone, ← h1]
        push_cast
        ring_nf
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hball ((E i).point j))]
          with z hz hz'
        have h1 := hle (hsm' i).1 (hsc' i)
          (hz'.2 _ (M.isNest_middle.norm_le_marks i _ ((E i).point_mem_marks j)))
        have h2 := hmot.map_last i z hz (h1.trans (min_le_left _ _)) ((hle hsm.1 hsc ?_).trans
          (min_le_left _ _))
        · rw [hone, ← h2]
          push_cast
          ring_nf
        · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [Complex.norm_real]
            exact M.isNest_middle.abs_le i
          · rw [norm_mul, Complex.norm_of_nonneg (hsm' i).1.le]
            exact h1.trans (min_le_right _ _)
  · refine (hm m).top.congr' ?_ .rfl
    have h1 : ∀ᶠ z : ℂ in cobounded ℂ, M.radius < ‖z - D₀.point p₀‖ :=
      (tendsto_norm_cobounded_atTop.comp
        (tendsto_sub_const_cobounded (D₀.point p₀ : ℂ))).eventually_gt_atTop _
    filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
      Eventually.filter_mono inf_le_left (h1.and
        (tendsto_norm_cobounded_atTop.eventually_gt_atTop (2 * D₀.radius⁻¹)))] with z hz hzr
    have h2 : ∀ᶠ y : ℂ in 𝓝 z, M.radius < ‖y - D₀.point p₀‖ ∧ 2 * D₀.radius⁻¹ < ‖y‖ :=
      ((by fun_prop : Continuous fun y : ℂ => ‖y - D₀.point p₀‖).continuousAt.eventually_const_lt
        hzr.1).and (continuous_norm.continuousAt.eventually_const_lt hzr.2)
    refine jetDist_congr hz ?_ ?_ <;> filter_upwards [nhdsWithin_le_nhds h2] with y hy
    · rw [hmot.map_first y (by linarith [hy.1, hsm.2]),
        MarkedDisc.closedPiece_map_of_le hD₀.1 _ hy.2.le]
      push_cast
      rfl
    · exact (hM.1 y hy.1.le).symm

end Motions

/-- **Discs that converge to a branch are pairs** along the maps that are joined from its discs. -/
theorem IsBranch.eventually_isNearby (h : IsBranch 𝒯 L R V N D₀ D₁ E p₀ p c e₀ e₁ e' σ T)
    (hV : IsSetting 𝒯 L R V) (hN : IsRetraction L N) (hδ : 0 < δ) (hδ₀ : δ < δ₀)
    (hr : HasRate 𝒯 L R V δ₀) (M : BranchMap 𝒯 L N V δ δ₀ D₀ D₁ E p₀ p e₀ e₁ σ T)
    (hs : Tendsto s atTop atTop)
    (hu : ∀ m, IsEndDisc T L R V (y m) c (branchEnds p₀ p e₀ e₁ e') (u m))
    (hl : TendstoLevels D₀ D₁ E p₀ p σ s y u x t x' t' q₀ q₁ q') {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ m in atTop, ∃ v θ₀ θ₁ θ',
      let P := M.piece (s m)
      let Θ := branchParameters δ (M.scale (s m)) (M.scale' (s m)) θ₀ θ₁ θ'
      IsNearby N T.acs P.marks (endWeight P.marks δ δ) (M.map (s m)) P.motion ρ v Θ ∧
        (∀ z ∈ upperHalf \ P.marks,
          nearby N T.acs (M.map (s m) z) (v z) = u m (P.motion.map Θ z)) ∧
        IsBranchMotion D₀ D₁ E p₀ p M.radius M.size (M.scale (s m)) (M.scale' (s m))
          (P.motion.map Θ) θ₀ θ₁ θ' (x m) (t m) (x' m) (t' m) := by
  have hδ0 : 0 < δ₀ := hδ.trans hδ₀
  obtain ⟨θ₀, θ₁, θ', hθ, hm⟩ := h.exists_parameters hV hr hδ0 M hu hl
  obtain ⟨n₁, C, M₁, hF⟩ := M.exists_isFramed
  obtain ⟨η, hη, hnear⟩ := exists_isNearby hV.isFamily hV.isLagrangianCone hN C hρ
  filter_upwards [hs.eventually hF, h.eventually_isBranchMotion M hs hθ hl hm,
    h.eventually_map_branchMark M hs hθ hl hm, h.eventually_norm_part_le M hs hθ hη,
    h.eventually_relDist_motion M hs hθ hl hm hV hδ0 hη,
    h.eventually_isBigO_jetDist M hs hθ hl hm hV hu] with m hF hmot hmark hpart hrel hrate
  obtain ⟨hl0, hl0'⟩ := M.scale_pos (s m)
  have hmem {b : ℝ} : (b : ℂ) ∈ (M.piece (s m)).marks ↔ ∃ j, branchMark D₀ D₁ E p₀ p (M.scale (s m))
      (M.scale' (s m)) j = b := Piece.mem_punctures.symm.trans (mem_punctures_branchPiece
        h.strictMono.1.injective h.strictMono.2.1.injective hl0 hl0')
  have hset : {z | ∀ b : ℝ, (b : ℂ) ∈ (M.piece (s m)).marks → z ≠ (M.piece (s m)).motion.map
      (branchParameters δ (M.scale (s m)) (M.scale' (s m)) (θ₀ m) (θ₁ m) fun i => θ' i m) b} =
      {z : ℂ | ∀ j, z ≠ y m j} := by
    ext z
    refine ⟨fun h1 j => hmark j ▸ h1 _ (hmem.2 ⟨j, rfl⟩), fun h1 b hb => ?_⟩
    obtain ⟨j, rfl⟩ := hmem.1 hb
    exact hmark j ▸ h1 j
  obtain ⟨v, hv, hvu⟩ := hnear T h.mem.1 (M.piece (s m)).marks (M.piece (s m)).punctures δ
    (M.map (s m)) (u m) (M.piece (s m)).motion _ hF.isAdmissible.isMarking hF.isBoundedMap
    hF.isMotion hpart (hset ▸ (hu m).isBoundedCurve.toIsCurve) hrel
    (fun b hb => ⟨δ₀, hδ₀, (hrate.1 b (hmem.1 hb)).mono (nhdsWithin_mono _
      (sdiff_subset_sdiff_right (singleton_subset_iff.2 hb)))⟩) ⟨δ₀, hδ₀, hrate.2⟩
  exact ⟨v, θ₀ m, θ₁ m, fun i => θ' i m, hv, hvu, hmot⟩

end KnotContact.Gluing

end
