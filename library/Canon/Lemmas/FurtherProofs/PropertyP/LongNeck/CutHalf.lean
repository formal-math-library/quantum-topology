/-
The halves of a twisted space with a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductCylinder
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Stretch
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe

/-!
# Halves of twisted spaces

A neck, a cylinder `|σ| < 1` over a closed three-manifold, cuts a twisted space.  The part before
the middle of the neck gets an infinite end if its frame is stretched near there.

## Main definitions

* `FurtherProofs.PropertyP.TwistedHalf.IsSide`: a half is one side of a twisted space.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_half`
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold Filter TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P]
  {ι : Type*} {G : Type*} [Group G] [MulAction G M]
  {r : P → P → Prop} {a : G → P → P} {w : ι → P → ℝ × F}
  {e : ι → (x : M) → TangentSpace I x} {σ : M → ℝ} {Φ : ℝ × P → M} {S : Set ℝ}

/-- An infinite cylinder with a later start of the time. -/
theorem IsCylinder.late {b : ℝ} (h : IsCylinder J r a w e σ Φ (Ioi b)) (hb : b ≤ 2) :
    IsCylinder J r a w e (fun x => lateTime (σ x)) (fun q => Φ (q.1 + 2, q.2)) (Ioi 0) := by
  have h0 : ∀ t : ℝ, 0 < t → t + 2 ∈ Ioi b := fun t ht => hb.trans_lt (by linarith)
  refine ⟨fun t y ht => ?_, fun t y ht => ?_, fun x hx => ?_,
    fun t y y' ht => h.eq_iff _ y y' (h0 t ht), fun g t y ht => h.smul g _ y (h0 t ht),
    fun i t y ht => ?_⟩
  · exact (isLocalDiffeomorphAt_time J (b := (Homeomorph.addRight (2 : ℝ)).toOpenPartialHomeomorph)
      (contDiff_id.add contDiff_const).contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
      (mem_univ t) y).comp I M (h.isLocalDiffeomorphAt _ y (h0 t ht))
  · have ht' : 0 < t := ht
    rw [h.height _ y (h0 t ht), lateTime_of_ge (by linarith), add_sub_cancel_right]
  · have h1 : 2 < σ x := by
      by_contra! h2
      exact (lateTime_nonpos h2).not_gt hx
    obtain ⟨y, hy⟩ := h.exists_eq x (hb.trans_lt h1)
    refine ⟨y, ?_⟩
    show Φ (lateTime (σ x) + 2, y) = x
    rw [lateTime_of_ge h1.le, sub_add_cancel, hy]
  · refine (mfderiv_comp_time ((hasDerivAt_id t).add_const 2)
      ((h.isLocalDiffeomorphAt _ y (h0 t ht)).mdifferentiableAt (by simp)) (w i y)).trans ?_
    rw [mul_one]
    exact h.mfderiv_eq i _ y (h0 t ht)

/-- Stretching a cylinder does not change the derivatives of a function which does not depend on
the time. -/
theorem IsCylinder.frameDeriv_stretchFrame_eq [Fintype ι] (h : IsCylinder J r a w e σ Φ S)
    (hS : IsOpen S) (hσ : ContMDiff I 𝓘(ℝ) ∞ σ) (hw : ∀ y, ∑ i, (w i y).1 • w i y = (1, 0))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {v : M → V} {c : P → V}
    (hv : MDifferentiable I 𝓘(ℝ, V) v) (hc : ∀ t ∈ S, ∀ y, v (Φ (t, y)) = c y) {x : M}
    (hx : σ x ∈ S) (ρ : ℝ → ℝ) (i : ι) :
    frameDeriv (stretchFrame e σ ρ) i v x = frameDeriv e i v x := by
  obtain ⟨t, ht, y, rfl⟩ : ∃ t ∈ S, ∃ y, Φ (t, y) = x := ⟨σ x, hx, h.exists_eq x hx⟩
  have h1 := (h.isLocalDiffeomorphAt t y ht).mdifferentiableAt (by simp)
  have h2 : (fun q => v (Φ q)) =ᶠ[𝓝 (t, y)] fun q => v (Φ (t, q.2)) := by
    filter_upwards [(hS.preimage continuous_fst).mem_nhds (show (t, y) ∈ Prod.fst ⁻¹' S from ht)]
      with q hq
    exact (hc q.1 hq q.2).trans (hc t ht q.2).symm
  have h3 := mfderiv_comp_time (I := 𝓘(ℝ, V)) (Φ := fun q => v (Φ q)) (hasDerivAt_const t t)
    ((hv _).comp _ h1) ((1, 0) : ℝ × F)
  have h4 := mfderiv_comp_apply (t, y) (hv (Φ (t, y))) h1 ((1, 0) : ℝ × F)
  have h5 : ∑ k, frameDeriv e k σ (Φ (t, y)) • frameDeriv e k v (Φ (t, y)) = 0 := by
    rw [h.frameGradient_time hS hσ hw ht, frameGradient, map_sum] at h4
    refine (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).symm).trans (h4.symm.trans ?_)
    refine (congrArg (fun A : ℝ × F →L[ℝ] V => A (1, 0)) h2.mfderiv_eq).trans (h3.trans ?_)
    rw [mul_zero]
    exact map_zero _
  rw [frameDeriv_stretchFrame, h5, smul_zero, add_zero]

/-- Continuous functions are bounded on the middle of a neck over a compact slice. -/
theorem IsCylinder.exists_time_le [CompactSpace P] (h : IsCylinder J r a w e σ Φ (Ioo (-1) 1))
    {τ : M → ℝ} (hτ : Continuous τ) : ∃ b : ℝ, 0 ≤ b ∧ ∀ x, |σ x| ≤ 1 / 2 → τ x ≤ b := by
  obtain ⟨b, hb⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
    (s := Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ (univ : Set P)) (f := fun q => τ (Φ q)) fun q hq =>
      (hτ.continuousAt.comp (h.isLocalDiffeomorphAt q.1 q.2 ⟨by linarith [hq.1.1],
        by linarith [hq.1.2]⟩).contMDiffAt.continuousAt).continuousWithinAt).bddAbove
  refine ⟨max b 0, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨y, hy⟩ := h.exists_eq x ⟨by linarith, by linarith⟩
  exact (hb ⟨(σ x, y), ⟨⟨by linarith, hx2⟩, mem_univ y⟩, congrArg τ hy⟩).trans (le_max_left _ _)

end Cylinder

section Half

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The half `L` is the part `σ < 1 / 2` of the twisted space `X`, up to the frame near the neck. -/
structure TwistedHalf.IsSide (L : TwistedHalf f A c) {X : TwistedSpace} (σ : X → ℝ)
    (l : L.toPiece → X.toPiece) : Prop where
  isPart : Piece.IsPart l
  range_eq : range l = {x | σ x < 1 / 2}
  neckTime_eq (x : L.toPiece) : σ (l x) ≤ -1 / 2 → L.neckTime x = -1
  mfderiv_frame (i : Fin 4) (x : L.toPiece) : σ (l x) < -1 / 2 →
    mfderiv (𝓡 4) (𝓡 4) l x (L.toPiece.frame i x) = X.frame i (l x)
  complexField_eq (x : L.toPiece) : X.complexField (l x) = L.complexField x

/-- **The half of a twisted space** on one side of the middle of a neck.  It is also a half of the
space with a stretched neck. -/
theorem TwistedSpace.exists_half [CompactSpace N] [Nonempty N] (X : TwistedSpace) {σ : X → ℝ}
    (hσ : IsNeckTimeFunction (Fin 2 → ℤˣ) X.frame σ) {Φ : ℝ × N → X}
    (hA : ∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k)
    (hA' : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ)
    (h : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) X.frame σ Φ
      (Ioo (-1) 1))
    (hc : ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ y, X.complexField (Φ (t, y)) = c y) :
    ∃ (L : TwistedHalf f A c) (l : L.toPiece → X.toPiece), L.IsSide σ l ∧
      ∀ T S, 0 < T → T + 3 / 4 ≤ S → ∃ i : OpenPartialHomeomorph L.toPiece X,
        IsNeckHalf (Fin 2 → ℤˣ) L.toPiece.frame (neckFrame X.frame σ S) i L.neckTime
          (fun x => lateTime (neckTime S (σ x) + S) - T) T ∧
        (∀ x ∈ i.source, X.complexField (i x) = L.complexField x) ∧
        (∀ x, σ (l x) < -1 / 2 → i x = l x) ∧
        ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ t < 2 * T, neckTime S u + S = t + 2 →
          ∀ y, i (L.neck (t, y)) = Φ (u, y) := by
  have hτ := X.isEndSystem
  have hv := X.isComplexField
  set τ := X.time
  set v := X.complexField
  have hw : ∀ y : N, ∑ i, (sliceFrame f A i y).1 • sliceFrame f A i y = (1, 0) := sum_sliceFrame hA'
  have hσc : Continuous σ := hσ.contMDiff.continuous
  let U : Opens X.toPiece := ⟨{x | σ x < 1 / 2}, isOpen_lt hσc continuous_const⟩
  have hU : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U, g • x ∈ U := fun g x hx => (hσ.smul g x).trans_lt hx
  -- the open part
  obtain ⟨L₀, j, hj, hjs, hjt, hjg⟩ : ∃ (L₀ : Piece (Fin 2 → ℤˣ) pairTwist)
      (j : OpenPartialHomeomorph L₀ X), IsFrameIdentification L₀.frame X.frame j ∧
        j.source = univ ∧ j.target = {x | σ x < 1 / 2} ∧
          ∀ (g : Fin 2 → ℤˣ) x, j (g • x) = g • j x := by
    have : Nonempty (X.toPiece.restrict U hU) := ⟨⟨Φ (0, Classical.arbitrary N), by
      show σ _ < 1 / 2
      rw [h.height 0 _ ⟨by norm_num, by norm_num⟩]
      norm_num⟩⟩
    have hv := Piece.isEmbedding_val U hU
    obtain ⟨j, hj, hjs, hjt, hji⟩ := hv.exists_identification
    exact ⟨_, j, hji, hjs, hjt.trans Subtype.range_coe, fun g x =>
      (congrFun hj _).trans ((hv.map_smul g x).trans (congrArg (g • ·) (congrFun hj x).symm))⟩
  have hjm : ∀ x, j x ∈ j.target := fun x => j.map_source (by rw [hjs]; exact mem_univ x)
  have hσj : ∀ x, σ (j x) < 1 / 2 := fun x => hjt.subset (hjm x)
  have hj0 : ContMDiff (𝓡 4) (𝓡 4) ∞ j := contMDiffOn_univ.1 (hjs ▸ hj.contMDiffOn)
  have h' : IsCylinder J Eq (fun (g : Fin 2 → ℤˣ) (y : N) => g • y) (sliceFrame f A) L₀.frame
      (fun x => σ (j x)) (fun q => j.symm (Φ q)) (Ioo (-1) (1 / 2)) :=
    (h.mono (Ioo_subset_Ioo_right (by norm_num))).comap hj hjs hjg fun x hx => hjt.superset hx.2
  have hσ' : IsNeckTimeFunction (Fin 2 → ℤˣ) L₀.frame fun x => σ (j x) := hσ.comap hj hjs hjg
  -- the infinite end
  obtain ⟨Φ', h1, hΦ'⟩ := h.exists_end hj hjs hjg hjt hw hσ.contMDiff
  obtain ⟨n, hn, hn'⟩ := (h1.late (by norm_num)).exists_isProductPart isOpen_Ioi hA hA'
  have he := h'.isLocalFrameOn_endFrame L₀.isLocalFrameOn hσ'.contMDiff hσj hw
  have ht : IsTwist (endFrame L₀.frame fun x => σ (j x)) pairTwist :=
    L₀.isTwist.stretchFrame hσ'.contMDiff hσ'.smul
  -- the torus ends
  obtain ⟨r, hr0, hr⟩ := h.exists_time_le hτ.contMDiff.continuous
  have hfar : ∀ x, r + 2 < τ x → 1 / 2 < |σ x| := fun x hx => by
    by_contra! h2
    linarith [hr x h2]
  have hτc : Continuous τ := hτ.contMDiff.continuous
  obtain ⟨m, Θ, hΘ1, hΘ2, hΘ3⟩ := hτ.exists_ends (V := {x | σ x < -1 / 2}) (c := r + 2)
    (by linarith) ((isOpen_lt hσc continuous_const).inter (isOpen_lt continuous_const hτc)) (by
      have h2 : {x | x ∉ {x | σ x < -1 / 2} ∧ r + 2 < τ x} =
          {x | 1 / 2 < σ x} ∩ {x | r + 2 < τ x} := by
        ext x
        refine and_congr_left fun hx => ⟨fun h2 => ?_, fun h2 => ?_⟩
        · rcases lt_abs.1 (hfar x hx) with h3 | h3
          · exact h3
          · exact absurd (show σ x < -1 / 2 by linarith) h2
        · have h3 : 1 / 2 < σ x := h2
          exact fun h4 : σ x < -1 / 2 => by linarith
      rw [h2]
      exact (isOpen_lt continuous_const hσc).inter (isOpen_lt continuous_const hτc))
  -- the frames agree far from the neck
  let l := j.restrOpen {x | σ (j x) < -1 / 2} (isOpen_lt hσ'.contMDiff.continuous continuous_const)
  have hls : l.source = {x | σ (j x) < -1 / 2} := by
    show j.source ∩ _ = _
    rw [hjs, univ_inter]
  have hl : IsFrameIdentification (endFrame L₀.frame fun x => σ (j x)) X.frame l := by
    refine ⟨hj.contMDiffOn.mono inter_subset_left, hj.contMDiffOn_symm.mono inter_subset_left,
      fun x hx i => ?_⟩
    rw [hls] at hx
    rw [endFrame_eq_self L₀.frame hx]
    exact hj.mfderiv_eq x (by rw [hjs]; exact mem_univ x) i
  have hlt : l.target = {x | σ x < -1 / 2} := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · have h2 := l.map_target hx
      rw [hls] at h2
      have h3 : σ (l (l.symm x)) < -1 / 2 := h2
      rwa [l.right_inv hx] at h3
    · have h2 : σ x < -1 / 2 := hx
      have h3 : x ∈ j.target := hjt.superset (show σ x < 1 / 2 by linarith)
      exact ⟨h3, show σ (j (j.symm x)) < -1 / 2 by rwa [j.right_inv h3]⟩
  have hlg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ l.symm.source, l.symm (g • x) = g • l.symm x :=
    fun g x hx => by
      have h2 := l.map_target hx
      have h3 : l (g • l.symm x) = g • x := by
        show j (g • l.symm x) = g • x
        rw [hjg]
        exact congrArg (g • ·) (l.right_inv hx)
      have h4 : g • l.symm x ∈ l.source := by
        rw [hls] at h2 ⊢
        show σ (j (g • l.symm x)) < _
        rw [hjg, hσ.smul]
        exact h2
      rw [← h3, l.left_inv h4]
  let Θ' : Fin m → TorusEnd (L₀.reframe he ht).frame (Fin 2 → ℤˣ) := fun k =>
    (Θ k).map hl.symm hlg fun t x ht => hlt.superset (hΘ1 k t x ht).1
  have hΘ' : ∀ k t x, 0 < t → j ((Θ' k).toFun (t, x)) = (Θ k).toFun (t, x) := fun k t x ht =>
    l.right_inv (hlt.superset (hΘ1 k t x ht).1)
  have hL : IsNeckTimeFunction (Fin 2 → ℤˣ) (endFrame L₀.frame fun x => σ (j x))
      fun x => lateTime (endTime (σ (j x))) := by
    simpa using (h'.isNeckTimeFunction_end hσ' hσj hw).late 0 0
  -- the times
  have hT1 : ∀ x : L₀, 0 < lateTime (endTime (σ (j x))) → lateTime (τ (j x) - r) = -1 :=
    fun x hx => by
      have h2 := lateTime_pos_iff.1 hx
      have h3 : -1 / 2 ≤ σ (j x) := by
        by_contra! h3
        linarith [(endTime_neg_iff (hσj x)).2 h3]
      exact lateTime_of_nonpos (sub_nonpos.2 (hr _ (abs_le.2 ⟨by linarith, (hσj x).le⟩)))
  have hT2 : ∀ x : L₀, 0 < lateTime (τ (j x) - r) → σ (j x) < -1 / 2 := fun x hx => by
    rcases lt_abs.1 (hfar (j x) (by linarith [lateTime_pos_iff.1 hx])) with h2 | h2
    · exact absurd (hσj x) h2.not_gt
    · linarith
  have hT3 : ∀ x : L₀, 0 < lateTime (τ (j x) - r) → lateTime (endTime (σ (j x))) = -1 := fun x hx =>
    lateTime_of_nonpos ((endTime_neg_iff (hσj x)).2 (hT2 x hx)).le
  have hcomp : ∀ b : ℝ, IsCompact {x : L₀ | lateTime (τ (j x) - r) ≤ b ∧
      lateTime (endTime (σ (j x))) ≤ b} := fun b => by
    have hb : 0 < |b| + 1 := by positivity
    have hb' : b < |b| + 1 := (le_abs_self b).trans_lt (lt_add_one _)
    obtain ⟨u, hu, hu'⟩ : |b| + 1 + 2 ∈ endTime '' Ioo (-1) (1 / 2) := by
      rw [image_endTime]
      exact (show (-1 / 2 : ℝ) < 0 by norm_num).trans (by linarith)
    have h2 : IsCompact (j.symm '' {x | τ x ≤ |b| + 1 + 2 + r ∧ σ x ≤ u}) := by
      refine ((hτ.isCompact_le _).inter_right (isClosed_le hσc
        continuous_const)).image_of_continuousOn
          (j.continuousOn_symm.mono fun x hx => hjt.superset ?_)
      exact hx.2.trans_lt hu.2
    refine h2.of_isClosed_subset ((isClosed_le (contDiff_lateTime.continuous.comp
      ((hτc.comp hj0.continuous).sub continuous_const)) continuous_const).inter (isClosed_le
        hL.contMDiff.continuous continuous_const)) fun x hx => ⟨j x, ⟨?_, ?_⟩, j.left_inv (by
          rw [hjs]
          exact mem_univ x)⟩
    · linarith [(lateTime_lt_iff hb).1 (hx.1.trans_lt hb')]
    · have h3 := (lateTime_lt_iff hb).1 (hx.2.trans_lt hb')
      rw [← hu'] at h3
      exact ((strictMonoOn_endTime.lt_iff_lt (hσj x) hu.2).1 h3).le
  have hbound : ∃ C, ∀ i x,
      ‖frameDeriv (endFrame L₀.frame fun x => σ (j x)) i (fun x => v (j x)) x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hv.exists_bound
    refine ⟨C, fun i x => ?_⟩
    have h2 : frameDeriv (endFrame L₀.frame fun x => σ (j x)) i (fun x => v (j x)) x =
        frameDeriv L₀.frame i (fun x => v (j x)) x := by
      rcases lt_or_ge (σ (j x)) (-1 / 2) with h3 | h3
      · exact congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (fun x => v (j x)) x)
          (endFrame_eq_self L₀.frame h3 i)
      · exact h'.frameDeriv_stretchFrame_eq isOpen_Ioo hσ'.contMDiff hw (c := c)
          ((hv.contMDiff.comp hj0).mdifferentiable (by simp)) (fun t ht y => by
            show v (j (j.symm (Φ (t, y)))) = c y
            rw [j.right_inv (hjt.superset ?_), hc t ⟨ht.1, by linarith [ht.2]⟩]
            show σ (Φ (t, y)) < 1 / 2
            rw [h.height t y ⟨ht.1, by linarith [ht.2]⟩]
            exact ht.2) ⟨by linarith, hσj x⟩ _ i
    rw [h2]
    exact (congrArg norm (hj.frameDeriv_comp (by rw [hjs]; exact mem_univ x) i
      (hv.contMDiff.mdifferentiableAt (x := j x) (by simp)))).trans_le (hC i _)
  have hcomm : ∃ b, ∀ x : L₀, b < lateTime (τ (j x) - r) →
      leftCommutator he (fun x => v (j x)) x = 0 := by
    obtain ⟨b, hb⟩ := (hv.hasCompactSupport.isCompact.image hτc).bddAbove
    refine ⟨|b|, fun x hx => ?_⟩
    have h2 : 0 < lateTime (τ (j x) - r) := (abs_nonneg b).trans_lt hx
    have h3 : x ∈ l.source := hls.superset (hT2 x h2)
    refine (leftCommutator_comp (he := X.isLocalFrameOn) (he' := he) hl hv.contMDiff
      (s' := fun x => v (j x)) (fun _ _ => rfl) h3).symm.trans
        (image_eq_zero_of_notMem_tsupport fun h4 => ?_)
    have h5 := hb ⟨_, h4, rfl⟩
    rw [lateTime_of_ge (lateTime_pos_iff.1 h2).le] at hx
    linarith [le_abs_self b, show τ (j x) ≤ b from h5]
  have hsmul : ∀ (g : Fin 2 → ℤˣ) (x : L₀), lateTime (τ (j (g • x)) - r) = lateTime (τ (j x) - r) ∧
      v (j (g • x)) = v (j x) := fun g x => by rw [hjg, hτ.smul, hv.smul]; exact ⟨rfl, rfl⟩
  have hT4 : ∀ x : L₀, 0 < lateTime (τ (j x) - r) →
      ∃ k y, (Θ' k).toFun (lateTime (τ (j x) - r), y) = x := fun x hx => by
    have h2 := lateTime_pos_iff.1 hx
    obtain ⟨k, y, hy⟩ := hΘ2 (j x) (hT2 x hx) (by linarith)
    refine ⟨k, y, j.injOn (by rw [hjs]; trivial) (by rw [hjs]; trivial) ?_⟩
    rw [hΘ' k _ y hx, lateTime_of_ge h2.le, sub_sub, hy]
  have hT5 : ∀ t y, 0 < t → ∃ u ∈ Ioo (-1 : ℝ) (1 / 2), j (n (t, y)) = Φ (u, y) := fun t y ht => by
    obtain ⟨u, hu, hu'⟩ : t + 2 ∈ endTime '' Ioo (-1) (1 / 2) := by
      rw [image_endTime]
      exact (show (-1 / 2 : ℝ) < 0 by norm_num).trans (by linarith)
    refine ⟨u, hu, ?_⟩
    rw [hn', ← hΦ' u hu y, hu']
  have hpart : ∀ x : L₀, ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧
      ∀ i, mfderiv (𝓡 4) (𝓡 4) j x (endFrame L₀.frame (fun x => σ (j x)) i x) =
        ∑ k, B i k • X.frame k (j x) := fun x => by
    obtain ⟨B, hB, hB'⟩ := exists_matrix_stretchFrame (e := L₀.frame) (σ := fun x => σ (j x))
      (ρ := fun t => (deriv endTime t)⁻¹) (x := x)
      (inv_pos.2 (one_pos.trans_le (one_le_deriv_endTime (hσj x))))
      ((h'.deriv_endTime_eq_one_or hσ'.contMDiff hσj hw x).imp_left fun h2 => by rw [h2, inv_one])
    refine ⟨B, by simpa using hB 1 ⟨zero_le_one, le_rfl⟩, fun i =>
      (congrArg (mfderiv (𝓡 4) (𝓡 4) j x) (hB' i)).trans ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans
      (congrArg (B i k • ·) (hj.mfderiv_eq x (by rw [hjs]; trivial) k))
  have hlong : ∀ T S, 0 < T → T + 3 / 4 ≤ S → ∃ i : OpenPartialHomeomorph L₀ X,
      IsNeckHalf (Fin 2 → ℤˣ) (endFrame L₀.frame fun x => σ (j x)) (neckFrame X.frame σ S) i
        (fun x => lateTime (endTime (σ (j x)))) (fun x => lateTime (neckTime S (σ x) + S) - T) T ∧
      (∀ x ∈ i.source, v (i x) = v (j x)) ∧ (∀ x, σ (j x) < -1 / 2 → i x = j x) ∧
      ∀ u ∈ Ioo (-1 : ℝ) 1, ∀ t < 2 * T, neckTime S u + S = t + 2 →
        ∀ y, i (n (t, y)) = Φ (u, y) := fun T S hT hTS => by
    have : Nonempty L₀ := ⟨j.symm (Φ (0, Classical.arbitrary N))⟩
    obtain ⟨i, hi, hi1, hi2⟩ := h.exists_isNeckHalf hj hjs hjg hjt hw hσ h1 hΦ' hT hTS
    refine ⟨i, hi, fun x hx => ?_, hi1, fun u hu t ht hut y => ?_⟩
    · rcases lt_or_ge (σ (j x)) (-1 / 2) with h3 | h3
      · rw [hi1 x h3]
      have h4 : 0 ≤ endTime (σ (j x)) := not_lt.1 fun h4 =>
        ((endTime_neg_iff (hσj x)).1 h4).not_ge h3
      rw [hi.source_eq] at hx
      have h5 := (lateTime_lt_iff (by linarith)).1 hx
      obtain ⟨y, hy⟩ := h1.exists_eq x (show -1 / 2 < endTime (σ (j x)) by linarith)
      obtain ⟨u, hu, hu'⟩ : endTime (σ (j x)) - S ∈ neckTime S '' Ioo (-1) 1 := by
        rw [image_neckTime (by linarith)]
        exact ⟨by linarith, by linarith⟩
      have h6 := hi2 u hu (by linarith) y
      rw [hu', sub_add_cancel, hy] at h6
      have h7 : σ (j x) ∈ Ioo (-1 : ℝ) (1 / 2) := ⟨by linarith, hσj x⟩
      have h8 := hΦ' _ h7 y
      rw [hy] at h8
      rw [h6, hc u hu, h8, hc _ ⟨h7.1, by linarith [h7.2]⟩]
    · rw [hn', ← hi2 u hu (by linarith) y, hut]
  refine ⟨{
    toPiece := L₀.reframe he ht
    time := fun x => lateTime (τ (j x) - r)
    card := m
    ends := Θ'
    neckTime := fun x => lateTime (endTime (σ (j x)))
    neck := n
    complexField := fun x => v (j x)
    isProductEnd := hn.isProductEnd
    isNeckTimeFunction := hL
    contMDiff_time := contDiff_lateTime.comp_contMDiff ((hτ.contMDiff.comp hj0).sub contMDiff_const)
    time_smul := fun g x => (hsmul g x).1
    time_toFun := fun k t x ht => by
      show lateTime (τ (j _) - r) = t
      rw [hΘ' k t x ht, (hΘ1 k t x ht).2, lateTime_of_ge (by linarith)]
      ring
    exists_toFun_eq := hT4
    eq_of_toFun_eq := fun k l t x y ht h2 => hΘ3 k l t x y ht (by
      rw [← hΘ' k t x ht, ← hΘ' l t y ht]
      exact congrArg j h2)
    time_eq_of_neckTime := hT1
    neckTime_eq_of_time := hT3
    isCompact_le := hcomp
    contMDiff_complexField := hv.contMDiff.comp hj0
    complexField_mul_self := fun x => hv.mul_self _
    complexField_smul := fun g x => (hsmul g x).2
    complexField_neck := fun t y ht => by
      obtain ⟨u, hu, hu'⟩ := hT5 t y ht
      exact (congrArg v hu').trans (hc u ⟨hu.1, by linarith [hu.2]⟩ y)
    exists_bound := hbound
    exists_leftCommutator_eq_zero := hcomm }, j,
      ⟨⟨fun x y hxy => j.injOn (by rw [hjs]; trivial) (by rw [hjs]; trivial) hxy, hj0, hjg,
        hpart⟩, ?_, fun x hx => lateTime_of_nonpos (by rw [endTime_of_le hx]; linarith),
          fun i x hx => hl.mfderiv_eq x (hls.superset hx) i, fun _ => rfl⟩, hlong⟩
  rw [← hjt, ← j.image_source_eq_target, hjs, image_univ]
  rfl

end Half

end FurtherProofs.PropertyP
