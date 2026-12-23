/-
The smoothed piece of a sector tube differs from the piece only near the surface.
-/
import Canon.Lemmas.HandleCalculus.Corner.SoftSector
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.Opening

/-!
# The smoothed piece

The smoothed maximum of the two forms of a sector is at most zero on the whole sector outside the
disc of radius `5 ε`, is positive at zero and grows at unit rate against the bisector.

* `HandleCalculus.softForm_outward`: the rate.
* `HandleCalculus.IsSectorTube.mem_softenedPiece_iff_of_far`,
  `HandleCalculus.IsSectorTube.softenedPiece_subset`,
  `HandleCalculus.IsSectorTube.isClosed_softenedPiece`,
  `HandleCalculus.IsSectorTube.notMem_softenedPiece`.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {ε : ℝ} {c : Fin 3}

/-- The smooth maximum of the forms of the sector `c`. -/
def softForm (ε : ℝ) (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  softMax ε (sectorForm c w).1 (sectorForm c w).2

/-- The smoothed form is smooth. -/
theorem contDiff_softForm (ε : ℝ) (c : Fin 3) : ContDiff ℝ ∞ (softForm ε c) := by
  have hu : ∀ i, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => upright c v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
      (planeEquiv.toContinuousLinearEquiv.contDiff.comp
        (contDiff_const.mul planeEquiv.symm.toContinuousLinearEquiv.contDiff))
  exact (contDiff_softMax ε).comp
    (((hu 1).neg.add ((hu 0).div_const _)).prodMk ((hu 1).neg.sub ((hu 0).div_const _)))

/-- Against the bisector the smoothed form grows at unit rate. -/
theorem softForm_outward (ε : ℝ) (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    softForm ε c (w + t • outward c) = softForm ε c w + t := by
  rw [softForm, softForm, sectorForm_add_smul, sectorForm_outward]
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.fst_add, Prod.snd_add, softMax]
  ring_nf

/-- The derivative against the bisector is one. -/
theorem fderiv_softForm_outward (ε : ℝ) (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (softForm ε c) w (outward c) = 1 := by
  have hl : HasDerivAt (fun t : ℝ => w + t • outward c) (outward c) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (outward c)).const_add w
  refine (((contDiff_softForm ε c).differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hl (by simp)).unique ?_
  exact ((hasDerivAt_id (0 : ℝ)).const_add (softForm ε c w)).congr_of_eventuallyEq
    (.of_forall fun t => softForm_outward ε c w t)

/-- The smoothed form is nonpositive only in the sector. -/
theorem mem_sector_of_softForm_nonpos (hε : 0 < ε) {w : EuclideanSpace ℝ (Fin 2)}
    (h : softForm ε c w ≤ 0) : w ∈ Trisection.sector c :=
  (mem_sector_iff c w).2 (max_le_iff.1 ((max_le_softMax hε _ _).trans h))

/-- At zero the smoothed form is positive. -/
theorem softForm_zero_pos (hε : 0 < ε) : 0 < softForm ε c 0 := by
  have h0 : softForm ε c 0 = softAbs ε 0 := by simp [softForm, softMax, sectorForm, upright]
  obtain ⟨x, ⟨hx1, hx2⟩, he⟩ := exists_hasDerivAt_eq_slope (softAbs ε) (softSign ε)
    (neg_neg_of_pos hε) (contDiff_softAbs ε).continuous.continuousOn
    fun x _ => hasDerivAt_softAbs ε x
  rw [h0]
  rw [softAbs_neg_self, zero_sub, neg_neg, eq_div_iff hε.ne'] at he
  have h1 : 0 < Real.smoothTransition ((x + ε) / (2 * ε)) :=
    Real.smoothTransition.pos_of_pos (div_pos (by linarith) (by linarith))
  have h2 : -1 < softSign ε x := by
    rw [softSign]; linarith [Real.smoothTransition.le_one ((-x + ε) / (2 * ε))]
  nlinarith

/-- Outside the disc of radius `5 ε` the sector is where the smoothed form is nonpositive. -/
theorem softForm_nonpos_iff_of_le (hε : 0 < ε) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : 5 * ε ≤ ‖w‖) : softForm ε c w ≤ 0 ↔ w ∈ Trisection.sector c := by
  refine ⟨mem_sector_of_softForm_nonpos hε, fun hs => ?_⟩
  obtain ⟨h1, h2⟩ := (mem_sector_iff c w).1 hs
  rcases le_or_gt (2 * ε) |(sectorForm c w).1 - (sectorForm c w).2| with h | h
  · rw [softForm, softMax_eq_max hε h]
    exact max_le h1 h2
  have hd : |((sectorForm c w).1 - (sectorForm c w).2) / 2| ≤ ε := by
    rw [abs_div, abs_two]; linarith
  have habs : ∀ u, |u| ≤ ε → softAbs ε u ≤ 3 * ε := fun u hu => by
    rcases (abs_le.1 hu).1.eq_or_lt with rfl | hlt
    · rw [softAbs_neg_self]; linarith
    obtain ⟨y, -, he⟩ := exists_hasDerivAt_eq_slope (softAbs ε) (softSign ε) hlt
      (contDiff_softAbs ε).continuous.continuousOn fun x _ => hasDerivAt_softAbs ε x
    rw [softAbs_neg_self, eq_div_iff (by linarith)] at he
    nlinarith [(abs_le.1 (abs_softSign_le_one ε y)).2, (abs_le.1 hu).2]
  have h3 : (0 : ℝ) < √3 := by positivity
  have h32 : √3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hu0 : |upright c w 0| ≤ 2 * ε := by
    rw [sectorForm] at hd
    simp only at hd
    rw [show ((-upright c w 1 + upright c w 0 / √3) - (-upright c w 1 - upright c w 0 / √3)) / 2 =
      upright c w 0 / √3 by ring, abs_div, abs_of_pos h3, div_le_iff₀ h3] at hd
    nlinarith
  have hv : 0 ≤ upright c w 1 := by simp only [sectorForm] at h1 h2; linarith
  have hn : ‖w‖ ≤ |upright c w 0| + |upright c w 1| := by
    rw [← norm_upright c w]
    have h2 : ‖upright c w‖ ^ 2 = upright c w 0 ^ 2 + upright c w 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
    nlinarith [norm_nonneg (upright c w), abs_nonneg (upright c w 0),
      abs_nonneg (upright c w 1), sq_abs (upright c w 0), sq_abs (upright c w 1)]
  rw [abs_of_nonneg hv] at hn
  have := habs _ hd
  rw [softForm, softMax]
  simp only [sectorForm] at this ⊢
  ring_nf at this ⊢
  linarith

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {T : Fin 3 → Set M} {Φ : S × EuclideanSpace ℝ (Fin 2) → M}

/-- In the tube the smoothed piece is where the smoothed form is nonpositive. -/
theorem IsSectorTube.mem_softenedPiece_tube_iff (h : IsSectorTube T Φ)
    (z : S × EuclideanSpace ℝ (Fin 2)) :
    Φ z ∈ softenedPiece Φ T c ε ↔ softForm ε c z.2 ≤ 0 :=
  ⟨fun hm => hm.elim (fun h' => absurd (mem_range_self z) h'.2)
      fun ⟨_, hz', e⟩ => h.isOpenEmbedding.injective e ▸ hz',
    fun hz => Or.inr ⟨z, hz, rfl⟩⟩

/-- The smoothed piece lies in the piece. -/
theorem IsSectorTube.softenedPiece_subset (h : IsSectorTube T Φ) (hε : 0 < ε) :
    softenedPiece Φ T c ε ⊆ T c := by
  rintro x (hx | ⟨z, hz, rfl⟩)
  · exact hx.1
  · rw [← mem_preimage (f := Φ), h.preimage_eq]
    exact ⟨mem_univ _, mem_sector_of_softForm_nonpos hε hz⟩

/-- It misses the surface. -/
theorem IsSectorTube.notMem_softenedPiece (h : IsSectorTube T Φ) (hε : 0 < ε) {x : M}
    (hx : x ∈ ⋂ c', T c') : x ∉ softenedPiece Φ T c ε := by
  rw [h.iInter_eq] at hx
  obtain ⟨⟨y, w⟩, ⟨-, rfl : w = 0⟩, rfl⟩ := hx
  rw [h.mem_softenedPiece_tube_iff]
  exact not_le.2 (softForm_zero_pos hε)

/-- Outside the tube of radius `5 ε` it is the piece. -/
theorem IsSectorTube.mem_softenedPiece_iff_of_far (h : IsSectorTube T Φ) (hε : 0 < ε) {x : M}
    (hx : x ∉ Φ '' (univ ×ˢ ball 0 (5 * ε))) : x ∈ softenedPiece Φ T c ε ↔ x ∈ T c := by
  by_cases hr : x ∈ range Φ
  · obtain ⟨z, rfl⟩ := hr
    have hz : 5 * ε ≤ ‖z.2‖ := not_lt.1 fun hlt => hx ⟨z, ⟨mem_univ _, by simpa using hlt⟩, rfl⟩
    rw [h.mem_softenedPiece_tube_iff, softForm_nonpos_iff_of_le hε hz, ← mem_preimage (f := Φ),
      h.preimage_eq]
    simp
  · exact ⟨fun hm => hm.elim (fun h' => h'.1) fun ⟨z, _, e⟩ => absurd ⟨z, e⟩ hr,
      fun hm => Or.inl ⟨hm, hr⟩⟩

/-- The smoothed piece is closed. -/
theorem IsSectorTube.isClosed_softenedPiece [CompactSpace S] [T2Space M] (h : IsSectorTube T Φ)
    (hε : 0 < ε) (hc : IsClosed (T c)) : IsClosed (softenedPiece Φ T c ε) := by
  have e : softenedPiece Φ T c ε = T c \ Φ '' (univ ×ˢ ball 0 (5 * ε)) ∪
      Φ '' (univ ×ˢ (closedBall 0 (5 * ε) ∩ {w | softForm ε c w ≤ 0})) := by
    ext x
    by_cases hx : x ∈ Φ '' (univ ×ˢ ball 0 (5 * ε))
    · obtain ⟨z, ⟨-, hz⟩, rfl⟩ := hx
      rw [h.mem_softenedPiece_tube_iff]
      refine ⟨fun h' => Or.inr ⟨z, ⟨mem_univ _, ball_subset_closedBall hz, h'⟩, rfl⟩, ?_⟩
      rintro (h' | ⟨z', ⟨-, -, h'⟩, e⟩)
      · exact absurd ⟨z, ⟨mem_univ _, hz⟩, rfl⟩ h'.2
      · rwa [← h.isOpenEmbedding.injective e]
    · rw [h.mem_softenedPiece_iff_of_far hε hx]
      refine ⟨fun h' => Or.inl ⟨h', hx⟩, ?_⟩
      rintro (h' | ⟨z', ⟨-, -, h'⟩, rfl⟩)
      · exact h'.1
      · exact h.softenedPiece_subset hε ((h.mem_softenedPiece_tube_iff z').2 h')
  rw [e]
  refine (hc.sdiff (h.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball))).union ?_
  exact ((isCompact_univ.prod ((isCompact_closedBall _ _).inter_right
    (isClosed_le (contDiff_softForm ε c).continuous continuous_const))).image
      h.isOpenEmbedding.continuous).isClosed

end HandleCalculus
