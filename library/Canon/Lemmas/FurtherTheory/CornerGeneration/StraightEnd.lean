/-
Straightening an edge near an end on a wall.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.VerticalEnd
import Canon.Lemmas.Skein.SLnCut.EdgeUpdate

/-!
# Straightening an edge near an end on a wall

An edge of a web in a strip whose framing points upwards near an end on a wall is isotopic to one
that runs near this end along a line perpendicular to the wall, at a height that avoids a finite
set.

## Main definitions

* `FurtherTheory.CornerGeneration.IsStraightEnd`: edges which are straight near an end.

## Main results

* `FurtherTheory.CornerGeneration.exists_straight_of_vertical`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ} {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A surface with the coordinates of a strip is Hausdorff. -/
theorem IsStrip.t2Space (h : IsStrip M X Y P) : T2Space S :=
  T2Space.of_injective_continuous (f := fun z => (X z, Y z))
    (fun z w hzw => by rw [← h.point_coord z, ← h.point_coord w]; exact congrArg P hzw)
    (h.contMDiff_fst.continuous.prodMk h.contMDiff_snd.continuous)

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The interior of a surface with the coordinates of a strip. -/
theorem IsStrip.interior_iff (h : IsStrip M X Y P) (z : S) :
    z ∈ (𝓡∂ 2).interior S ↔ X z ∈ Ioo 0 1 := by
  have h1 : z ∈ (𝓡∂ 2).interior S ↔ z ∉ (𝓡∂ 2).boundary S := by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, not_not]
  obtain ⟨h2, h3⟩ := (h.mem_region z).1
  rw [h1, h.boundary_iff, not_or]
  exact ⟨fun h4 => ⟨lt_of_le_of_ne h2 (Ne.symm h4.1), lt_of_le_of_ne h3 h4.2⟩,
    fun h4 => ⟨h4.1.ne', h4.2.ne⟩⟩

/-- Near its end `b` the edge `F` runs along the line with the second coordinate `y` and the height
`k`, with upward framing. -/
def IsStraightEnd (X Y : S → ℝ) (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (b : Bool)
    (y k ε : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime b| < ε →
    (edgeCoord X Y F t).2 = (y, k) ∧ coordVector X Y (F t) = (0, 0, 1) ∧
      0 < endSign b * (1 - 2 * X (F (endTime b)).proj.1) *
        (derivWithin (edgeCoord X Y F) (Icc 0 1) t).1

/-- The derivative of a linear combination of coordinates. -/
theorem hasDerivWithinAt_slope {Γ : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Γ v s t) (a β : ℝ) :
    HasDerivWithinAt (fun t => a * (Γ t).1 + β * (Γ t).2.1) (a * v.1 + β * v.2.1) s t :=
  (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt _ h).const_mul a).add
    ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivWithinAt
      _ h).const_mul β)

/-- **Straightening an edge near an end on a wall**, if its framing is upward there. -/
theorem exists_straight_of_vertical (h : IsStrip M X Y P) (hM : _root_.IsClosed M)
    {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hW : IsDrawing W c e s) (j₀ : Fin nE)
    (bb : Bool) (hx : (endFrame e (j₀, bb)).proj.1 ∈ (𝓡∂ 2).boundary S) {β η : ℝ} (hη : 0 < η)
    (hη2 : η ≤ 1 / 2)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, |t - endTime bb| ≤ η →
      e j₀ t = frameAt M P (edgeCoord X Y (e j₀) t) (0, 0, 1) ∧
      0 < endSign bb * (1 - 2 * X (endFrame e (j₀, bb)).proj.1) *
          (derivWithin (edgeCoord X Y (e j₀)) (Icc 0 1) t).1 +
        β * (derivWithin (edgeCoord X Y (e j₀)) (Icc 0 1) t).2.1)
    {K : Set ℝ} (hK : K.Finite) :
    ∃ (g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (W' : FramedWeb (𝓡∂ 2) S n)
      (y k ε : ℝ), IsDrawing W' c (update e j₀ g) s ∧ W.Isotopic W' ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ |t - endTime bb| → g t = e j₀ t) ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧
        k ∉ K ∧ (g (endTime bb)).proj.1 = (endFrame e (j₀, bb)).proj.1 ∧
        IsStraightEnd X Y g bb y k ε := by
  have hp := hW.1
  have hb := endTime_mem_Icc bb
  have hF := (hp.2.1 j₀).1
  have : T2Space S := h.t2Space
  have hx₀ : X (endFrame e (j₀, bb)).proj.1 = 0 ∨ X (endFrame e (j₀, bb)).proj.1 = 1 :=
    (h.boundary_iff _).1 hx
  set γ := edgeCoord X Y (e j₀) with hγ
  set b := endTime bb with hbdef
  set q₀ := γ b with hq₀
  have hq₀1 : q₀.1 = 0 ∨ q₀.1 = 1 := hx₀
  set a := endSign bb * (1 - 2 * q₀.1) with ha
  have haa : a * a = 1 := by
    rw [ha]
    have h1 := endSign_mul_self bb
    rcases hq₀1 with h2 | h2 <;> rw [h2] <;> linear_combination h1
  have hγc : ContDiffOn ℝ ∞ γ (Icc 0 1) := h.contDiffOn_edgeCoord hF
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (derivWithin γ (Icc 0 1) t) (Icc 0 1) t :=
    fun t ht => (hγc.differentiableOn (by simp) t ht).hasDerivWithinAt
  set L : ℝ → ℝ := fun t => a * (γ t).1 + β * (γ t).2.1 with hL
  have hLd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt L (a * (derivWithin γ (Icc 0 1) t).1 +
      β * (derivWithin γ (Icc 0 1) t).2.1) (Icc 0 1) t :=
    fun t ht => hasDerivWithinAt_slope (hγd t ht) a β
  have hLc : ContDiffOn ℝ ∞ L (Icc 0 1) :=
    (contDiffOn_const.mul hγc.fst).add (contDiffOn_const.mul hγc.snd.fst)
  have hmono : StrictMonoOn L (Icc 0 1 ∩ Metric.closedBall b η) := by
    refine strictMonoOn_of_deriv_pos ((convex_Icc 0 1).inter (convex_closedBall b η))
      (hLc.continuousOn.mono inter_subset_left) fun t ht => ?_
    have h1 : t ∈ interior (Icc (0 : ℝ) 1) := interior_mono inter_subset_left ht
    have h2 := interior_subset ht
    rw [((hLd t h2.1).hasDerivAt (mem_interior_iff_mem_nhds.1 h1)).deriv]
    exact (hv t h2.1 (by simpa [Real.dist_eq] using h2.2)).2
  have hσ : ∀ t ∈ Icc (0 : ℝ) 1, |t - b| ≤ η → t ≠ b → 0 < endSign bb * (L t - L b) := by
    intro t ht htη htb
    have hbD : b ∈ Icc (0 : ℝ) 1 ∩ Metric.closedBall b η := ⟨hb, Metric.mem_closedBall_self hη.le⟩
    have htD : t ∈ Icc (0 : ℝ) 1 ∩ Metric.closedBall b η := ⟨ht, by simpa [Real.dist_eq] using htη⟩
    cases bb
    · have h1 : b < t := lt_of_le_of_ne ht.1 (Ne.symm htb)
      simpa [endSign] using hmono hbD htD h1
    · have h1 : t < b := lt_of_le_of_ne ht.2 htb
      simpa [endSign] using hmono htD hbD h1
  -- a neighbourhood of the end
  obtain ⟨N, hNo, hpN, hNc, hNe⟩ := hp.exists_nhds_ends (j₀, bb) hη
  have hq₀m : q₀ ∈ spaceRegion M := h.coord_mem _
  obtain ⟨ε₁, hε₁, hNε⟩ : ∃ ε₁ > 0, ∀ q ∈ spaceRegion M, dist q q₀ < ε₁ → spacePoint P q ∈ N := by
    have h1 : spacePoint P q₀ ∈ N := by
      rw [hq₀, hγ]
      exact (h.spacePoint_coord _).symm ▸ hpN
    obtain ⟨ε₁, hε₁, h2⟩ := Metric.mem_nhdsWithin_iff.1
      ((h.contMDiffOn_spacePoint.continuousOn q₀ hq₀m) (hNo.mem_nhds h1))
    exact ⟨ε₁, hε₁, fun q hq hqε => h2 ⟨hqε, hq⟩⟩
  -- the height
  obtain ⟨ε₂, hε₂, hheight⟩ : ∃ ε₂ > 0, ∀ y, (endFrame e y).proj.2 ≠ q₀.2.2 →
      ε₂ ≤ |(endFrame e y).proj.2 - q₀.2.2| := by
    have h1 : ((range fun y => (endFrame e y).proj.2) \ {q₀.2.2})ᶜ ∈ 𝓝 q₀.2.2 :=
      ((finite_range _).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h2 => h2.2 rfl
    obtain ⟨ε₂, hε₂, h2⟩ := Metric.mem_nhds_iff.1 h1
    refine ⟨ε₂, hε₂, fun y hy => not_lt.1 fun h3 => h2 (?_ : (endFrame e y).proj.2 ∈ _)
      ⟨⟨y, rfl⟩, hy⟩⟩
    rwa [Metric.mem_ball, Real.dist_eq]
  set ε₃ := min ε₁ (min ε₂ 1) with hε₃def
  have hε₃ : 0 < ε₃ := lt_min hε₁ (lt_min hε₂ one_pos)
  obtain ⟨k, hk, hkK⟩ := (Ioo_infinite (lt_add_of_pos_right q₀.2.2 hε₃)).exists_notMem_finite hK
  set γn : ℝ → ℝ × ℝ × ℝ := fun t => (q₀.1 + a * (L t - L b), q₀.2.1, k) with hγn
  have hγnc : ContDiffOn ℝ ∞ γn (Icc 0 1) :=
    (contDiffOn_const.add (contDiffOn_const.mul (hLc.sub contDiffOn_const))).prodMk
      contDiffOn_const
  obtain ⟨η', hη', hball⟩ : ∃ η' > 0, ∀ t ∈ Icc (0 : ℝ) 1, |t - b| < η' →
      dist (γ t) q₀ < ε₃ ∧ dist (γn t) q₀ < ε₃ := by
    have h1 := hγc.continuousOn b hb (Metric.ball_mem_nhds q₀ hε₃)
    have h2 : dist (γn b) q₀ < ε₃ := by
      have h3 : γn b = (q₀.1, q₀.2.1, k) := by simp [hγn]
      rw [h3, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, Real.dist_eq,
        abs_of_pos (sub_pos.2 hk.1)]
      exact max_lt hε₃ (max_lt hε₃ (by linarith [hk.2]))
    have h3 := hγnc.continuousOn b hb (Metric.isOpen_ball.mem_nhds h2)
    obtain ⟨η', hη', h4⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem h1 h3)
    exact ⟨η', hη', fun t ht htη => h4 ⟨by rwa [Metric.mem_ball, Real.dist_eq], ht⟩⟩
  set η₁ := min η' η with hη₁def
  have hη₁ : 0 < η₁ := lt_min hη' hη
  have hη₁η : η₁ ≤ η := min_le_right _ _
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, |t - b| < η₁ → ∀ w ∈ Icc (0 : ℝ) 1,
      dist (γ t + w • (γn t - γ t)) q₀ < ε₃ := fun t ht htη w hw => by
    obtain ⟨h1, h2⟩ := hball t ht (htη.trans_le (min_le_left _ _))
    exact (convex_ball q₀ ε₃).add_smul_sub_mem h1 h2 hw
  have hIoo : ∀ t ∈ Icc (0 : ℝ) 1, |t - b| < η₁ → t ≠ b → ∀ w ∈ Icc (0 : ℝ) 1,
      (γ t + w • (γn t - γ t)).1 ∈ Ioo (0 : ℝ) 1 := fun t ht htη htb w hw => by
    have h1 : (γ t).1 ∈ Ioo (0 : ℝ) 1 := by
      refine (h.interior_iff _).1 ((hp.2.1 j₀).2 t ⟨lt_of_le_of_ne ht.1 fun h0 => htb ?_,
        lt_of_le_of_ne ht.2 fun h0 => htb ?_⟩)
      · exact eq_endTime_of_lt (.inl h0.symm) (by linarith)
      · exact eq_endTime_of_lt (.inr h0) (by linarith)
    have h2 : (γn t).1 ∈ Ioo (0 : ℝ) 1 := by
      have h3 := hσ t ht (htη.le.trans hη₁η) htb
      have h4 : |(γn t).1 - q₀.1| < 1 := by
        rw [← Real.dist_eq]
        refine ((le_max_left _ _).trans_eq (Prod.dist_eq (x := γn t) (y := q₀)).symm).trans_lt ?_
        exact (hball t ht (htη.trans_le (min_le_left _ _))).2.trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      have h5 : (γn t).1 = q₀.1 + (1 - 2 * q₀.1) * (endSign bb * (L t - L b)) := by
        simp only [hγn, ha]; ring
      rw [h5] at h4 ⊢
      rcases hq₀1 with h6 | h6 <;> rw [h6] at h4 ⊢ <;> rw [abs_lt] at h4 <;>
        constructor <;> linarith
    have h3 := (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem h1 h2 hw
    simpa using h3
  -- the family
  set l := endCutoff bb η₁ with hl
  set w : ℝ → ℝ → ℝ := fun u t => Real.smoothTransition u * l t with hw
  have hw01 : ∀ u t, w u t ∈ Icc (0 : ℝ) 1 := fun u t => by
    obtain ⟨h1, h2⟩ := endCutoff_mem bb η₁ t
    exact ⟨mul_nonneg (Real.smoothTransition.nonneg u) h1,
      mul_le_one₀ (Real.smoothTransition.le_one u) h1 h2⟩
  have hw0 : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, η₁ ≤ |t - b| → w u t = 0 := fun u t ht h1 => by
    simp only [hw, hl, endCutoff_eq_zero hη₁ ht h1, mul_zero]
  set Γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun u t => γ t + w u t • (γn t - γ t) with hΓ
  have hΓb : ∀ u, Γ u b = (q₀.1, q₀.2.1, q₀.2.2 + w u b * (k - q₀.2.2)) := fun u => by
    have h3 : γn b = (q₀.1, q₀.2.1, k) := by simp [hγn]
    simp only [hΓ, h3, ← hq₀]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have hΓ0 : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, η₁ ≤ |t - b| → Γ u t = γ t := fun u t ht h1 => by
    simp only [hΓ, hw0 u t ht h1, zero_smul, add_zero]
  have hm : ∀ u, MapsTo (Γ u) (Icc 0 1) (spaceRegion M) := fun u t ht => by
    rcases le_or_gt η₁ |t - b| with h1 | h1
    · rw [hΓ0 u t ht h1]
      exact h.coord_mem _
    rcases eq_or_ne t b with rfl | htb
    · rw [hΓb]
      exact hq₀m
    · have h2 := hIoo t ht h1 htb _ (hw01 u t)
      exact ⟨Ioo_subset_Icc_self h2, fun h3 => absurd h3 h2.2.ne⟩
  have hslope : ∀ u t, a * (Γ u t).1 + β * (Γ u t).2.1 = L t := fun u t => by
    simp only [hΓ, hγn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_sub, Prod.snd_sub]
    have h1 : L t = a * (γ t).1 + β * (γ t).2.1 := rfl
    have h2 : L b = a * q₀.1 + β * q₀.2.1 := rfl
    linear_combination (w u t - 1) * h1 - w u t * h2 + w u t * (L t - L b) * haa
  have hΓc : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => Γ q.1 q.2) (univ ×ˢ Icc 0 1) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γ q.2) (univ ×ˢ Icc 0 1) :=
      hγc.comp contDiff_snd.contDiffOn fun q hq => hq.2
    have h2 : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => γn q.2) (univ ×ˢ Icc 0 1) :=
      hγnc.comp contDiff_snd.contDiffOn fun q hq => hq.2
    have h3 : ContDiff ℝ ∞ fun q : ℝ × ℝ => w q.1 q.2 :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((contDiff_endCutoff bb η₁).comp contDiff_snd)
    exact h1.add (h3.contDiffOn.smul (h2.sub h1))
  set φ : ℝ → ℝ × ℝ × ℝ := fun t => coordVector X Y (e j₀ t) with hφ
  have hφc : ContinuousOn φ (Icc 0 1) := h.continuousOn_coordVector hF
  have hφup : ∀ t ∈ Icc (0 : ℝ) 1, |t - b| ≤ η → φ t = (0, 0, 1) := fun t ht htη => by
    simp only [hφ]
    rw [(hv t ht htη).1]
    exact h.coordVector_frameAt hM (h.coord_mem _) _
  set G : ℝ → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u t =>
    frameAt M P (Γ u t) (φ t) with hG
  have hG0 : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, w u t = 0 → G u t = e j₀ t := fun u t ht h1 => by
    show frameAt M P (γ t + w u t • (γn t - γ t)) (φ t) = _
    rw [h1, zero_smul, add_zero]
    exact h.frameAt_coordVector _
  have hGN : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, |t - b| < η₁ → (G u t).proj ∈ N := fun u t ht h1 =>
    hNε _ (hm u ht) ((hsmall t ht h1 _ (hw01 u t)).trans_le (min_le_left _ _))
  have hGx : ∀ u, ∀ t ∈ Icc (0 : ℝ) 1, coord X Y (G u t).proj = Γ u t := fun u t ht =>
    h.coord_spacePoint (hm u ht)
  have hGb : ∀ u, (G u b).proj.1 = (endFrame e (j₀, bb)).proj.1 := fun u => by
    have h1 := hGx u b hb
    rw [hΓb] at h1
    have h2 : X (G u b).proj.1 = q₀.1 := congrArg (fun q : ℝ × ℝ × ℝ => q.1) h1
    have h3 : Y (G u b).proj.1 = q₀.2.1 := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h1
    rw [← h.point_coord (G u b).proj.1, ← h.point_coord (endFrame e (j₀, bb)).proj.1, h2, h3]
    rfl
  have hpar : ∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n c (update e j₀ (G u)) := fun u hu => by
    refine isWebParam_update_wall hp j₀ bb (η := η₁) (by linarith) hx
      (h.isFramedCurve_frameAt hM (uniqueDiffOn_Icc zero_lt_one)
        (hΓc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨trivial, ht⟩)
        hφc (hm u) fun t ht => ?_)
      (fun t ht h1 => hG0 u t ht (hw0 u t ht h1)) ?_ ?_
      (fun t ht htη => ?_) (fun i t t' ht' htη' heq => ?_) (fun t ht htη j hj t' ht' heq => ?_)
      (fun t ht htη t' ht' heq => ?_) fun y hy hyb hc hh => ?_
    · have hd : HasDerivWithinAt (Γ u) (derivWithin (Γ u) (Icc 0 1) t) (Icc 0 1) t :=
        (((hΓc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun t ht => ⟨trivial, ht⟩ :
          ContDiffOn ℝ ∞ (Γ u) (Icc 0 1)).differentiableOn (by simp)) t ht).hasDerivWithinAt
      rcases le_or_gt |t - b| η with h1 | h1
      · rw [hφup t ht h1]
        refine linearIndependent_of_det (a := a) (b := β) (ne_of_gt ?_)
        have h2 := (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
          ((hasDerivWithinAt_slope hd a β).congr (fun r _ => (hslope u r).symm) (hslope u t).symm)
          (hLd t ht)
        rw [h2]
        simp only [mul_one, mul_zero, add_zero, zero_mul, sub_zero]
        exact (hv t ht h1).2
      · have h2 : Γ u =ᶠ[𝓝[Icc 0 1] t] γ := by
          filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt
            continuous_const (continuous_id.sub continuous_const).abs).mem_nhds
              (hη₁η.trans_lt h1))] with r hr hr'
          exact hΓ0 u r hr (le_of_lt hr')
        have h3 : derivWithin (Γ u) (Icc 0 1) t = derivWithin γ (Icc 0 1) t :=
          h2.derivWithin_eq (h2.self_of_nhdsWithin ht)
        show LinearIndependent ℝ ![derivWithin (Γ u) (Icc 0 1) t, φ t]
        rw [h3]
        exact h.linearIndependent_edgeCoord hF ht
    · rw [hGb]
      exact hx
    · refine ⟨1, one_pos, ?_⟩
      show @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (frameAt M P (Γ u b) (φ b)).2 _
      rw [hφup b hb (by simpa using hη.le), h.frameAt_vertical (hm u hb)]
    · rw [h.interior_iff]
      have h1 : X (G u t).proj.1 = (Γ u t).1 :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.1) (hGx u t (Ioo_subset_Icc_self ht))
      rw [h1]
      refine hIoo t (Ioo_subset_Icc_self ht) htη (fun h2 => ?_) _ (hw01 u t)
      rw [h2] at ht
      cases bb <;> simp [hbdef, endTime] at ht
    · exact hNc i t (heq ▸ hGN u t' ht' htη')
    · obtain ⟨y, hy1, hy2, -⟩ := hNe j t' ht' (heq ▸ hGN u t ht htη)
      rw [eq_of_endFrame_proj_eq hp hx hy2] at hy1
      exact hj hy1.symm
    · rcases le_or_gt |t' - b| η with h1 | h1
      · refine hmono.injOn ⟨ht, ?_⟩ ⟨ht', ?_⟩ ?_
        · simpa [Real.dist_eq] using htη.le.trans hη₁η
        · simpa [Real.dist_eq] using h1
        · have h2 : Γ u t = Γ u t' := by rw [← hGx u t ht, ← hGx u t' ht', heq]
          rw [← hslope u t, ← hslope u t', h2]
      · have h2 := hGN u t ht htη
        rw [heq, hG0 u t' ht' (hw0 u t' ht' (hη₁η.trans h1.le))] at h2
        obtain ⟨y, hy1, hy2, hy3⟩ := hNe j₀ t' ht' h2
        rw [eq_of_endFrame_proj_eq hp hx hy2] at hy3
        exact absurd hy3 h1.le.not_gt
    · have h1 : (G u b).proj.2 = q₀.2.2 + w u b * (k - q₀.2.2) :=
        congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) ((hGx u b hb).trans (hΓb u))
      rw [hGb] at hc
      rw [h1] at hh
      have h2 : (endFrame e y).proj.2 ≠ q₀.2.2 := fun h3 =>
        hy (hp.2.2.2.2.2.2.1 y (j₀, bb) hyb hx hc h3)
      have h3 := hheight y h2
      rw [hh, add_sub_cancel_left, abs_mul, abs_of_nonneg (hw01 u b).1,
        abs_of_pos (sub_pos.2 hk.1)] at h3
      have h4 : k - q₀.2.2 < ε₂ := by
        have h5 : ε₃ ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
        linarith [hk.2]
      nlinarith [(hw01 u b).2, (hw01 u b).1, hk.1]
  obtain ⟨W', hW', hiso⟩ := exists_isotopic_update hW j₀ (G := G)
    (h.contMDiffOn_spacePoint.comp hΓc.contMDiffOn fun q hq => hm q.1 hq.2)
    (h.continuousOn_frameAt hM hΓc.continuousOn
      (hφc.comp continuous_snd.continuousOn fun q hq => hq.2) fun q hq => hm q.1 hq.2)
    (fun t ht => hG0 0 t ht (by simp only [hw, Real.smoothTransition.zero, zero_mul])) hpar
  have hΓ1 : ∀ t ∈ Icc (0 : ℝ) 1, |t - b| < η₁ / 2 → Γ 1 t = γn t := fun t ht h1 => by
    have h2 : w 1 t = 1 := by
      simp only [hw, hl, endCutoff_eq_one hη₁ ht h1.le, Real.smoothTransition.one, mul_one]
    simp only [hΓ, h2, one_smul, add_sub_cancel]
  refine ⟨G 1, W', q₀.2.1, k, η₁ / 2, hW', hiso, fun t ht h1 =>
    hG0 1 t ht (hw0 1 t ht (hη₁η.trans (hη2.trans h1))), by positivity, by linarith, hkK, hGb 1,
    fun t ht h1 => ⟨?_, ?_, ?_⟩⟩
  · exact congrArg Prod.snd ((hGx 1 t ht).trans (hΓ1 t ht h1))
  · exact (h.coordVector_frameAt hM (hm 1 ht) _).trans (hφup t ht (by linarith))
  · have h2 : edgeCoord X Y (G 1) =ᶠ[𝓝[Icc 0 1] t] γn := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_lt
        (continuous_id.sub continuous_const).abs continuous_const).mem_nhds h1)] with r hr hr'
      exact (hGx 1 r hr).trans (hΓ1 r hr hr')
    have h3 : HasDerivWithinAt (fun t => (γn t).1) (a * (a * (derivWithin γ (Icc 0 1) t).1 +
        β * (derivWithin γ (Icc 0 1) t).2.1)) (Icc 0 1) t :=
      (((hLd t ht).sub_const (L b)).const_mul a).const_add q₀.1
    have h4 : (derivWithin γn (Icc 0 1) t).1 = a * (a * (derivWithin γ (Icc 0 1) t).1 +
        β * (derivWithin γ (Icc 0 1) t).2.1) :=
      (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivWithinAt _
          (hγnc.differentiableOn (by simp) t ht).hasDerivWithinAt) h3
    rw [h2.derivWithin_eq (h2.self_of_nhdsWithin ht), hGb 1, h4]
    show 0 < a * (a * _)
    rw [← mul_assoc, haa, one_mul]
    exact (hv t ht (by linarith)).2

end FurtherTheory.CornerGeneration
