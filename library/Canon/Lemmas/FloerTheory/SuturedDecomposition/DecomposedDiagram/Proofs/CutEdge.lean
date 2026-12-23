/-
The cut map on the collars of the model.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.CollarTwist
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CutImage
import Canon.Lemmas.FloerTheory.SuturedDecomposition.DecomposedDiagram.Proofs.CutParts

/-!
# The collars of the model in the cut

On a collar of the model the level is proportional to the coordinate across it, and at each level
the lines through the points of the collars are all the lines, each once.  With the collars twisted
so that the line is constant across them, the cut map carries a star-shaped part of each collar onto
the segments at the ends, the core of the band, and the rest, with `R±`, into the parts of either
sign.

## Main results

* `FarFloer.Sutured.CutData.IsCutMap.exists_collarData`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Sutured

open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.SuturedManifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C : SurfaceCut D.Surface}
  {S : DecomposingSurface γ}

namespace CutData

variable {K : CutData D C S} {MN : Type} [TopologicalSpace MN]
  [ChartedSpace (EuclideanHalfSpace 3) MN] [IsManifold (𝓡∂ 3) ∞ MN] [CompactSpace MN]
  [T2Space MN] {oN : Manifold.Orientation (𝓡∂ 3) MN} {γN : SuturedManifold oN} {e : MN → M}
  {a : ℝ}

/-- The line through a point of a collar. -/
def collarLine (K : CutData D C S) (γN : SuturedManifold oN) (e : MN → M) (i : Fin γN.numAnnuli)
    (p : Circle × ℝ) : C.Decomposed :=
  K.lineEnd (e (γN.collar i p))

namespace IsModelCopy

variable (hK : K.IsModelCopy γN e a)
include hK

theorem apply_mem (x : MN) : e x ∈ K.region := hK.range_eq.subset (mem_range_self x)

theorem width_lt_steep : K.width < steepProfile K.width K.profile a ∧
    steepProfile K.width K.profile a ≤ 1 / 4 := by
  have hδ := K.isCutModel.delta_mem
  obtain ⟨ha0, ha4⟩ := hK.width_mem
  rw [K.isBandProfile.steepProfile_of_abs_le (by rw [abs_of_pos ha0]; linarith)]
  have ha1 : a ^ 2 ≤ 1 := pow_le_one₀ ha0.le (by linarith)
  constructor
  · linarith [mul_pos hδ.1 (pow_pos ha0 2)]
  · linarith [mul_le_of_le_one_right hδ.1.le ha1, hδ.2]

/-- On the boundary the level is at the edge. -/
theorem abs_level_boundary {x : MN} (hx : x ∈ (𝓡∂ 3).boundary MN) :
    |K.level (e x)| = K.edgeLevel (e x) :=
  (K.isBandProfile.steepProfile_eq_iff (K.radius_mem (hK.apply_mem x)) _).1
    ((hK.mem_boundary_iff x).1 hx)

/-- The radius on a collar. -/
theorem radius_collar (i : Fin γN.numAnnuli) {p : Circle × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    K.radius (e (γN.collar i p)) = K.width + K.width * (a * p.2) ^ 2 ∧
      e (γN.collar i p) ∈ K.innerSet := by
  obtain ⟨ha0, ha4⟩ := hK.width_mem
  have hl : K.level (e (γN.collar i p)) = a * p.2 := hK.level_collar i p.1 p.2 hp
  have hle : |a * p.2| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos ha0]
    exact (mul_le_of_le_one_right ha0.le (abs_le.2 hp)).trans ha4
  have hR := ((hK.mem_boundary_iff _).1 (γN.collar_subset i (mem_range_self p))).symm
  rw [hl, K.isBandProfile.steepProfile_of_abs_le (by linarith)] at hR
  refine ⟨hR, (hK.apply_mem _).1, ?_⟩
  have hsq : (a * p.2) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (by linarith)
  rw [hR]
  linarith [mul_le_of_le_one_right K.isCutModel.delta_mem.1.le hsq, K.isCutModel.delta_mem.2]

theorem radius_collar_le (i : Fin γN.numAnnuli) {p : Circle × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    K.radius (e (γN.collar i p)) ≤ steepProfile K.width K.profile a := by
  obtain ⟨ha0, ha4⟩ := hK.width_mem
  rw [(hK.radius_collar i hp).1, K.isBandProfile.steepProfile_of_abs_le
    (by rw [abs_of_pos ha0]; linarith)]
  have : (a * p.2) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg a) (by nlinarith [hp.1, hp.2])
  linarith [mul_le_mul_of_nonneg_left this K.isCutModel.delta_mem.1.le]

theorem continuousOn_collarLine (i : Fin γN.numAnnuli) :
    ContinuousOn (collarLine K γN e i) (univ ×ˢ Icc (-1 : ℝ) 1) :=
  K.continuousOn_lineEnd.comp
    (hK.contMDiff.continuous.comp (γN.collar i).contMDiff.continuous).continuousOn
    fun _ hp => (hK.radius_collar i hp.2).2

/-- At each level every line passes through one point of the collars at most. -/
theorem collarLine_injective {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    Injective fun p : Fin γN.numAnnuli × Circle => collarLine K γN e p.1 (p.2, t) := by
  rintro ⟨i, z⟩ ⟨j, w⟩ he
  obtain ⟨hR, hI⟩ := hK.radius_collar i (p := (z, t)) ht
  obtain ⟨hR', hI'⟩ := hK.radius_collar j (p := (w, t)) ht
  have hl := (hK.level_collar i z t ht).trans (hK.level_collar j w t ht).symm
  have heq : e (γN.collar i (z, t)) = e (γN.collar j (w, t)) := by
    rcases K.eq_or_lt_of_pieceParam_eq hI hI' (K.radius_mem (hK.apply_mem _)).1
      (Prod.ext he (hR.trans hR'.symm)) with h | h | h
    · exact h
    · exact absurd hl h.2.ne
    · exact absurd hl h.2.ne'
  have heq' := hK.isEmbedding.injective heq
  obtain rfl : i = j := by_contra fun hne =>
    Set.disjoint_left.1 (γN.collar_disjoint hne) (mem_range_self (z, t))
      (show γN.collar i (z, t) ∈ range (γN.collar j) from heq' ▸ mem_range_self (w, t))
  exact Prod.ext rfl (congrArg Prod.fst ((γN.collar_isEmbedding i).injective heq') :)

/-- **At each level every line passes through a point of the collars.** -/
theorem range_collarLine {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (range fun p : Fin γN.numAnnuli × Circle => collarLine K γN e p.1 (p.2, t)) =
      {l | K.rho l = 1} := by
  refine subset_antisymm (range_subset_iff.2 fun p => K.rho_lineEnd
    (hK.radius_collar p.1 (p := (p.2, t)) ht).2) fun l (hl : K.rho l = 1) => ?_
  obtain ⟨ha0, ha4⟩ := hK.width_mem
  -- the levels strictly between the sides
  have hopen : ∀ u ∈ Ioo (-1 : ℝ) 1, ∃ i z, collarLine K γN e i (z, u) = l := by
    intro u hu
    have hau : |a * u| < a := by
      rw [abs_mul, abs_of_pos ha0]
      exact mul_lt_of_lt_one_right ha0 (abs_lt.2 hu)
    have hδ := K.isCutModel.delta_mem
    set R := K.width + K.width * (a * u) ^ 2
    have hRe : steepProfile K.width K.profile (a * u) = R :=
      K.isBandProfile.steepProfile_of_abs_le (by linarith)
    have hsq : (a * u) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (by linarith)
    have hR : R ∈ Icc K.width (1 / 4) :=
      ⟨by linarith [mul_nonneg hδ.1.le (sq_nonneg (a * u))],
        by linarith [mul_le_of_le_one_right hδ.1.le hsq, hδ.2]⟩
    have hRI : R ∈ Icc K.width 1 := ⟨hR.1, by linarith [hR.2]⟩
    obtain ⟨x, hx, -, hxb, hxl⟩ := K.exists_level_point (b := (l, R))
      ⟨hl, by linarith [hR.1, hδ.1], by linarith [hR.2]⟩ hR.1 (v := a * u)
      ((K.isBandProfile.steepProfile_eq_iff hRI _).1 hRe).le
    obtain ⟨q, rfl⟩ := hK.range_eq.superset hx
    have hq : q ∈ (𝓡∂ 3).boundary MN := (hK.mem_boundary_iff q).2 (by
      rw [hxl, hRe]
      exact (congrArg Prod.snd hxb).symm)
    rw [γN.boundary_eq, hK.tori_eq, union_empty] at hq
    obtain ((h | h) | h) := hq
    · linarith [hK.le_level q h, (abs_lt.1 hau).2]
    · linarith [hK.level_le q h, (abs_lt.1 hau).1]
    obtain ⟨i, ⟨z, s⟩, hs, rfl⟩ := mem_iUnion.1 h
    obtain rfl : s = u := mul_left_cancel₀ ha0.ne'
      ((hK.level_collar i z s (Ioo_subset_Icc_self hs)).symm.trans hxl)
    exact ⟨i, z, congrArg Prod.fst hxb⟩
  -- the sides by compactness
  have hcl : t ∈ closure (Ioo (-1 : ℝ) 1) := by rwa [closure_Ioo (by norm_num)]
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hcl
  choose i z hiz using fun n => hopen _ (hu n)
  obtain ⟨⟨j, w⟩, -, hcl⟩ := (isCompact_univ (X := Fin γN.numAnnuli × Circle)).exists_mapClusterPt
    (f := atTop) (u := fun n => (i n, z n)) (by simp)
  obtain ⟨g, hgf, hgt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hi : ∀ᶠ n in (g : Filter ℕ), i n = j :=
    (((continuous_fst.tendsto _).comp hgt).eventually (isOpen_discrete {j} |>.mem_nhds rfl) :)
  have hz : Tendsto (fun n => (z n, u n)) (g : Filter ℕ) (𝓝[univ ×ˢ Icc (-1) 1] (w, t)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_snd.tendsto _).comp hgt).prodMk_nhds
        (hlim.mono_left hgf),
      Eventually.of_forall fun n => ⟨mem_univ _, Ioo_subset_Icc_self (hu n)⟩⟩
  refine ⟨(j, w), tendsto_nhds_unique
    ((hK.continuousOn_collarLine j (w, t) ⟨mem_univ _, ht⟩).tendsto.comp hz)
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [hi] with n hn
  show l = collarLine K γN e j (z n, u n)
  rw [← hiz n, hn]

/-- On a collar the corner coordinates are those of the coordinate across it. -/
theorem innerParam_collar_eq_zero_iff (i : Fin γN.numAnnuli) {p : Circle × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    (K.innerParam (steepProfile K.width K.profile a) (e (γN.collar i p))).2 = 0 ↔
      p.2 ^ 2 ≤ K.segmentLength (collarLine K γN e i p, 0) /
        (steepProfile K.width K.profile a + K.segmentLength (collarLine K γN e i p, 0)) := by
  obtain ⟨hc, hc4⟩ := hK.width_lt_steep
  obtain ⟨ha0, ha4⟩ := hK.width_mem
  set c := steepProfile K.width K.profile a with hcdef
  have hce : c = K.width + K.width * a ^ 2 :=
    K.isBandProfile.steepProfile_of_abs_le (by rw [abs_of_pos ha0]; linarith)
  have hδ := K.isCutModel.delta_mem.1
  have hc0 : 0 < c := hδ.trans hc
  set x := e (γN.collar i p)
  have hx : x ∈ K.region := hK.apply_mem _
  obtain ⟨hR, hI⟩ := hK.radius_collar i hp
  have hRc : K.radius x ≤ c := hK.radius_collar_le i hp
  have hl := K.endLength_nonneg hI
  have hq : K.cornerDepth c x = 1 - p.2 ^ 2 := by
    rw [cornerDepth, hR, hce, div_eq_iff (by nlinarith [mul_pos hδ (pow_pos ha0 2)])]
    ring
  have hX : |K.cornerLevel c x| = p.2 ^ 2 := by
    rw [cornerLevel, hq, sub_sub_cancel, abs_mul, abs_of_nonneg (sq_nonneg p.2)]
    rcases eq_or_ne p.2 0 with h0 | h0
    · rw [h0]
      norm_num
    · have hE := hK.abs_level_boundary (γN.collar_subset i (mem_range_self p))
      have hne : |K.level x| ≠ 0 := by
        rw [show K.level x = a * p.2 from hK.level_collar i p.1 p.2 hp]
        exact abs_ne_zero.2 (mul_ne_zero ha0.ne' h0)
      rw [abs_div, ← hE, abs_abs, div_self hne, mul_one]
  rw [innerParam, if_pos hRc]
  show cornerRadius c _ _ _ = 0 ↔ _
  rw [cornerRadius_eq_zero_iff hc0 hl (K.corner_le hc hx hRc), hX, hq,
    max_le_iff, and_iff_right le_rfl]
  have hs : 0 < c + K.endLength x := by linarith
  have e1 : c / (c + K.endLength x) = 1 - K.endLength x / (c + K.endLength x) := by
    field_simp
    ring
  rw [e1, sub_le_sub_iff_left]
  exact Iff.rfl

end IsModelCopy

namespace IsCutMap

/-- **The collars of the model in the cut.** -/
theorem exists_collarData (hK : K.IsModelCopy γN e a) {G f : M → M} (hG : IsCutStretch S G)
    (hf : K.IsCutMap (steepProfile K.width K.profile a) G f) :
    ∃ (k : Fin γN.numAnnuli → Circle → ℝ) (φ : Fin γN.numAnnuli → Circle × ℝ ≃ₜ Circle × ℝ),
      (∀ i, Continuous (k i)) ∧ (∀ i z, k i z ∈ Ico (0 : ℝ) 1) ∧ (∀ i p, (φ i p).2 = p.2) ∧
      (∀ i z, ∀ t, |t| ≤ k i z → f (e (γN.collar i (φ i (z, t)))) ∈ S.bandCore) ∧
      (∀ i z, ∀ t ∈ Ioc (k i z) 1, f (e (γN.collar i (φ i (z, t)))) ∈ S.part 1 \ S.bandCore) ∧
      (∀ i z, ∀ t ∈ Ico (-1) (-k i z),
        f (e (γN.collar i (φ i (z, t)))) ∈ S.part (-1) \ S.bandCore) ∧
      ∀ σ, ∀ x ∈ γN.sideR σ, f (e x) ∈ S.part σ \ S.bandCore := by
  obtain ⟨hc, hc4⟩ := hK.width_lt_steep
  obtain ⟨ha0, ha4⟩ := hK.width_mem
  set c := steepProfile K.width K.profile a with hcdef
  have hc0 : 0 < c := K.isCutModel.delta_mem.1.trans hc
  obtain ⟨φ, hφ, hline⟩ := exists_collarTwist (collarLine K γN e) hK.continuousOn_collarLine
    (fun t ht => hK.collarLine_injective ht)
    fun t ht => (hK.range_collarLine ht).trans (hK.range_collarLine (by norm_num)).symm
  set L : Fin γN.numAnnuli → Circle → ℝ := fun i z =>
    K.segmentLength (collarLine K γN e i (z, 0), 0)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hmem : ∀ i z, ((collarLine K γN e i (z, 0), 0) : C.Decomposed × ℝ) ∈ K.endParams :=
    fun i z => ⟨K.rho_lineEnd (hK.radius_collar i (p := (z, 0)) h0).2, le_rfl, by norm_num⟩
  have hL : ∀ i z, 0 ≤ L i z := fun i z => K.segmentLength_nonneg (hmem i z)
  have hLc : ∀ i, Continuous (L i) := fun i =>
    K.continuousOn_segmentLength.comp_continuous
      (((hK.continuousOn_collarLine i).comp_continuous (by fun_prop)
        fun z => ⟨mem_univ _, h0⟩).prodMk continuous_const) (hmem i)
  -- off the bottom a point of the edge goes to the part of the sign of its level
  have hedge : ∀ (σ : ℤˣ) (x : MN), x ∈ (𝓡∂ 3).boundary MN →
      0 < ((σ : ℤ) : ℝ) * K.level (e x) →
      ¬ (K.radius (e x) ≤ c ∧ (K.innerParam c (e x)).2 = 0) →
      f (e x) ∈ S.part σ \ S.bandCore := by
    intro σ x hx hs hnb
    obtain ⟨τ, hτ, hτl, w, t, y, hE, he⟩ :=
      hf.apply_edge hc hc4 (hK.apply_mem x) (hK.abs_level_boundary hx) hnb
    obtain rfl : τ = ((σ : ℤ) : ℝ) := by
      rcases hτ with rfl | rfl <;> rcases cast_unit_eq_or σ with h | h <;> rw [h] at hs ⊢ <;>
        linarith
    rw [he]
    exact extendAcross_exit_mem_part hG hE
  have hpt : ∀ i z t, t ∈ Icc (-1 : ℝ) 1 → (φ i (z, t)).2 ∈ Icc (-1 : ℝ) 1 ∧
      K.level (e (γN.collar i (φ i (z, t)))) = a * t ∧
      ((K.innerParam c (e (γN.collar i (φ i (z, t))))).2 = 0 ↔ t ^ 2 ≤ L i z / (c + L i z)) := by
    intro i z t ht
    have h2 : (φ i (z, t)).2 = t := hφ i (z, t)
    refine ⟨by rwa [h2], ?_, ?_⟩
    · have := hK.level_collar i (φ i (z, t)).1 t ht
      rwa [show ((φ i (z, t)).1, t) = φ i (z, t) from Prod.ext rfl h2.symm] at this
    · rw [hK.innerParam_collar_eq_zero_iff i (by rwa [h2]), h2, hline i z t ht]
  refine ⟨fun i z => Real.sqrt (L i z / (c + L i z)), φ, fun i => ?_, fun i z => ?_, hφ, ?_, ?_, ?_,
    ?_⟩
  · exact ((hLc i).div (continuous_const.add (hLc i))
      fun z => (show 0 < c + L i z by linarith [hL i z]).ne').sqrt
  · refine ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' one_pos).2 ?_⟩
    rw [one_pow, div_lt_one (by linarith [hL i z])]
    linarith
  · intro i z t ht
    have hw : 0 ≤ L i z / (c + L i z) := div_nonneg (hL i z) (by linarith [hL i z])
    have ht2 : t ^ 2 ≤ L i z / (c + L i z) := by
      rw [← sq_abs, ← Real.sq_sqrt hw]
      exact pow_le_pow_left₀ (abs_nonneg t) ht 2
    have htI : t ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 (ht.trans (Real.sqrt_le_one.2 ?_))
      exact div_le_one_of_le₀ (by linarith) (by linarith [hL i z])
    obtain ⟨h2, -, h3⟩ := hpt i z t htI
    obtain ⟨u, hu, p, hp, he⟩ := hf.apply_bottom hc hc4 (hK.apply_mem _)
      (hK.radius_collar_le i h2) (h3.2 ht2)
    rw [he]
    exact K.segmentPoint_mem_bandCore hG (K.rho_lineEnd (hK.radius_collar i h2).2) hu hp
  · intro i z t ht
    have ht0 : 0 < t := (Real.sqrt_nonneg _).trans_lt ht.1
    obtain ⟨h2, hl, h3⟩ := hpt i z t ⟨by linarith, ht.2⟩
    refine hedge 1 _ (γN.collar_subset i (mem_range_self _)) ?_ fun hb => ?_
    · rw [hl]
      simpa using mul_pos ha0 ht0
    · linarith [ht.1, (Real.le_sqrt ht0.le (div_nonneg (hL i z) (by linarith [hL i z]))).2
        (h3.1 hb.2)]
  · intro i z t ht
    have ht0 : t < 0 := by linarith [ht.2, Real.sqrt_nonneg (L i z / (c + L i z))]
    obtain ⟨h2, hl, h3⟩ := hpt i z t ⟨ht.1, by linarith⟩
    refine hedge (-1) _ (γN.collar_subset i (mem_range_self _)) ?_ fun hb => ?_
    · rw [hl]
      simpa using mul_neg_of_pos_of_neg ha0 ht0
    · have h4 := h3.1 hb.2
      rw [← neg_sq] at h4
      linarith [ht.2, (Real.le_sqrt (by linarith : (0 : ℝ) ≤ -t)
        (div_nonneg (hL i z) (by linarith [hL i z]))).2 h4]
  · intro σ x hx
    have hbd : x ∈ (𝓡∂ 3).boundary MN ∧ a ≤ ((σ : ℤ) : ℝ) * K.level (e x) := by
      rw [γN.boundary_eq]
      rcases Int.units_eq_one_or σ with rfl | rfl
      · rw [sideR_one] at hx
        exact ⟨Or.inl (Or.inl (Or.inl hx)), by simpa using hK.le_level x hx⟩
      · rw [sideR_neg_one] at hx
        refine ⟨Or.inl (Or.inl (Or.inr hx)), ?_⟩
        push_cast
        linarith [hK.level_le x hx]
    refine hedge σ x hbd.1 (by linarith [hbd.2]) fun ⟨hRc, hb⟩ => ?_
    have hxr := hK.apply_mem x
    have hI : e x ∈ K.innerSet := ⟨hxr.1, by linarith⟩
    have hEc : a ≤ |K.level (e x)| := by
      rcases cast_unit_eq_or σ with h | h <;> rw [h] at hbd
      · linarith [le_abs_self (K.level (e x)), hbd.2]
      · linarith [neg_le_abs (K.level (e x)), hbd.2]
    have hce : profileHeight K.width K.profile c = a := by
      rw [hcdef, ← (K.isBandProfile.steepProfile_eq_iff
        (⟨hc.le, by linarith⟩ : c ∈ Icc K.width 1) a).1 rfl, abs_of_pos ha0]
    have hRe : K.radius (e x) = c := by
      refine hRc.eq_or_lt.resolve_right fun hlt => ?_
      have := K.isBandProfile.strictMonoOn_profileHeight (K.radius_mem hxr)
        (⟨hc.le, by linarith⟩ : c ∈ Icc K.width 1) hlt
      rw [hce, show profileHeight K.width K.profile (K.radius (e x)) = K.edgeLevel (e x) from rfl,
        ← hK.abs_level_boundary hbd.1] at this
      linarith
    rw [innerParam, if_pos hRc] at hb
    rw [(corner_of_zero hc0 (K.endLength_nonneg hI)
      (show K.cornerDepth c (e x) = 0 by rw [cornerDepth, hRe, sub_self, zero_div])).1] at hb
    linarith

end IsCutMap

end CutData

end FarFloer.Sutured

end
