/-
Values at two positions of all cocores, given the crossing of one fold.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Position.Shrink
import Canon.Lemmas.Lasagna.TwoHandle.Fold.Segment

/-!
# Values do not depend on the position of the cocores

A filling transverse to the cocores at two positions has the same values at both.  Its balls are
first shrunk through fillings transverse at both, and bent segments between the positions are
chosen off the centres.  Then one cocore after the other is moved along its segment.

## Main results

* `Lasagna.exists_diffeomorph_segment`: a segment bent off finitely many points.
* `Lasagna.HandleChart.hasValue_shift_iff`: values at two positions of the cocores.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- A diffeomorphism of the plane which fixes the points outside the open unit disc and the ends
of a segment of the disc and carries the segment off a given finite set. -/
theorem exists_diffeomorph_segment {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {S : Set ℂ}
    (hS : S.Finite) (haS : a ∉ S) (hbS : b ∉ S) :
    ∃ φ : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, (∀ w, 1 ≤ ‖w‖ → φ w = w) ∧ φ a = a ∧ φ b = b ∧
      ∀ w ∈ segment ℝ a b, φ w ∉ S := by
  rcases eq_or_ne a b with rfl | hab
  · refine ⟨Diffeomorph.refl _ _ _, fun _ _ => rfl, rfl, rfl, fun w hw => ?_⟩
    rw [segment_same] at hw
    rw [mem_singleton_iff.1 hw]
    exact haS
  have hd : b - a ≠ 0 := sub_ne_zero.2 hab.symm
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCb, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    ((segment_eq_image' ℝ a b).symm ▸ isCompact_Icc.image (by fun_prop)) isOpen_ball
    ((convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 ha) (mem_ball_zero_iff.2 hb))
  let ℓ : ℂ → ℝ := fun w => ((w - a) / (b - a)).re
  let f : ℂ → ℝ := fun w => χ w * (ℓ w * (1 - ℓ w))
  have hℓ : ContDiff ℝ ∞ ℓ :=
    Complex.reCLM.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hf : ContDiff ℝ ∞ f := hχ.mul (hℓ.mul (contDiff_const.sub hℓ))
  obtain ⟨δ, hδ, hfam⟩ := Manifold.exists_forall_isSupportedFamily_add
    (G := fun (q : ℝ) (x : ℂ) => q • (f x • (Complex.I * (b - a))))
    (contDiff_fst.smul ((hf.comp contDiff_snd).smul contDiff_const)) (fun x => zero_smul ℝ _) hC
    hCb (fun q x hx => by simp [f, hχ0 x hx])
  let bad : Set ℝ :=
    (fun p => ((p - a) / (b - a)).im / (ℓ p * (1 - ℓ p))) '' S
  obtain ⟨t, ⟨ht0, htδ⟩, htbad⟩ := ((Ioo_infinite hδ).sdiff (hS.image _ : bad.Finite)).nonempty
  have hσ : ∀ s, ‖t * Real.smoothTransition s‖ < δ := fun s => by
    rw [norm_mul, Real.norm_of_nonneg ht0.le, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_right ht0.le (Real.smoothTransition.le_one s)).trans_lt htδ
  have hB := hfam _ (contDiff_const.mul Real.smoothTransition.contDiff)
    (by simp [Real.smoothTransition.zero]) hσ
  obtain ⟨B', hB', hinv⟩ := hB.exists_inverse
  refine ⟨⟨⟨_, B' 1, fun w => (hinv 1 w).1, fun w => (hinv 1 w).2⟩,
    contMDiff_iff_contDiff.2 (hB.contDiff 1), contMDiff_iff_contDiff.2 (hB'.contDiff 1)⟩,
    fun w hw => hB.eq_of_notMem 1 fun h => not_lt.2 hw (mem_ball_zero_iff.1 h), ?_, ?_,
    fun w hw hwS => ?_⟩
  · show a + (t * Real.smoothTransition 1) • (f a • _) = a
    simp [f, ℓ]
  · show b + (t * Real.smoothTransition 1) • (f b • _) = b
    simp [f, ℓ, hd]
  have hwS' : w + (t * Real.smoothTransition 1) • (f w • (Complex.I * (b - a))) ∈ S := hwS
  obtain ⟨s, hs, rfl⟩ := (segment_eq_image' ℝ a b).subset hw
  rw [Real.smoothTransition.one, mul_one] at hwS'
  have hs' : ℓ (a + s • (b - a)) = s := by
    simp [ℓ, Complex.real_smul, hd]
  have hfs : f (a + s • (b - a)) = s * (1 - s) := by
    have h1 : χ (a + s • (b - a)) = 1 := hχ1.self_of_nhdsSet _ hw
    simp only [f, hs', h1, one_mul]
  simp only [hfs] at hwS'
  set p := a + s • (b - a) + t • ((s * (1 - s)) • (Complex.I * (b - a))) with hp
  have hζ : (p - a) / (b - a) = (s : ℂ) + ((t * (s * (1 - s)) : ℝ) : ℂ) * Complex.I := by
    rw [hp, div_eq_iff hd]
    simp only [Complex.real_smul]
    push_cast
    ring
  rcases eq_or_ne (s * (1 - s)) 0 with h0 | h0
  · rcases mul_eq_zero.1 h0 with h | h
    · exact haS (by simpa [hp, h] using hwS')
    · have h1 : s = 1 := by linarith
      exact hbS (by simpa [hp, h1] using hwS')
  · refine htbad ⟨p, hwS', ?_⟩
    have hre : ℓ p = s := by simp [ℓ, hζ]
    simp only [hre, hζ]
    simp [h0]

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L} {W : Type}
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {g : EuclideanSpace ℝ (Fin 4) → W}
  {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

namespace HandleChart

omit [T2Space W] in
/-- Two handle charts with the same maps are equal. -/
theorem eq_of_toFun_eq {H H' : HandleChart o g η T} (h : H.toFun = H'.toFun) : H = H' := by
  cases H
  cases H'
  cases h
  rfl

omit [T2Space W] in
/-- A shifted chart shifted again by a position seen from it. -/
theorem shift_shift_symm (A P : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
    (hA : ∀ i w, 1 ≤ ‖w‖ → A i w = w) (hP : ∀ i w, 1 ≤ ‖w‖ → P i w = w)
    (hQ : ∀ i w, 1 ≤ ‖w‖ → (P i).trans (A i).symm w = w) :
    (H.shift A hA).shift (fun i => (P i).trans (A i).symm) hQ = H.shift P hP := by
  refine eq_of_toFun_eq (funext fun i => funext fun q => ?_)
  show H i (A i ((A i).symm (P i q.1)), q.2) = H i (P i q.1, q.2)
  rw [Diffeomorph.apply_symm_apply]

variable {ι : Type} [Fintype ι] [LinearOrder ι] {Ls : ι → SphereLink}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
  {A : Theory.{v} R N} {d : ι → ℤ × ℤ} {v : ∀ j, A.space (Ls j) (d j)}
  {x : ⨁ α : Fin m → ℤ, CabledHomology A T α}
  {P P' : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {hP : ∀ j w, 1 ≤ ‖w‖ → P j w = w}
  {hP' : ∀ j w, 1 ≤ ‖w‖ → P' j w = w}

omit [LinearOrder ι] in
/-- An isotopy which moves only points of a closed set off the cocores, and keeps the balls in
it, is an isotopy through transverse fillings. -/
theorem transverseIsotopic_of_eq_self (hF : (H.shift P hP).IsTransverse
      (fun j => (F.ball j).image) F.surface.frames)
    {F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W} (hψ : F.IsIsotopyTo ψ F') {K : Set W} (hK : IsClosed K)
    (hout : ∀ u, ∀ y ∉ K, ψ u y = y) (hball : ∀ j, (F.ball j).image ⊆ K)
    (hco : ∀ i (z : ℂ), ‖z‖ < 1 → H i (P i 0, z) ∉ K) :
    (H.shift P hP).TransverseIsotopic F F' := by
  have hkeep : ∀ u, ∀ y ∈ K, ψ u y ∈ K := fun u y hy => by
    by_contra h
    exact h (((ψ u).injective (hout u _ h)).symm ▸ hy)
  refine ⟨ψ, hψ, fun u _ => ?_⟩
  obtain ⟨-, ht⟩ := (isTransverse_shift_iff H P hP).1 hF
  refine (isTransverse_shift_iff H P hP).2 ⟨fun j i z hz hmem => ?_,
    fun i => transverseAt_iff_transversePoint.2 fun z hz => ?_⟩
  · obtain ⟨y, hy, e⟩ := hmem
    exact hco i z hz (e ▸ hkeep u y (hball j hy))
  · exact (transverseAt_iff_transversePoint.1 (ht i) z hz).map (ψ u) (hout u _ (hco i z hz))
      fun v => tangentMap_eq_self_of_eventuallyEq
        (eventually_of_mem (hK.isOpen_compl.mem_nhds (hco i z hz)) (hout u))

/-- **A value for cocores at one position is one at every other**, if the filling is transverse
there and values are carried across the box of one fold. -/
theorem HasValue.of_shift (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {c₀ c₁ r₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : c₀ < 13 / 5) (hc₁ : 13 / 5 < c₁) (hc₀r : |c₀| ≤ r₀)
    (hc₁r : |c₁| ≤ r₀)
    (hneck : ∀ (H : HandleChart o g η T) (i : Fin m)
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (pos : ℝ → ℂ) (R' : ℝ)
      (K : FoldModel.Space → ℂ × ℂ) (P₀ P₁ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
      (hP₀ : ∀ j w, 1 ≤ ‖w‖ → P₀ j w = w) (hP₁ : ∀ j w, 1 ≤ ‖w‖ → P₁ j w = w),
      H.IsFoldBox i F pos r₀ R' K → r₀ < R' → P₀ i 0 = pos c₀ → P₁ i 0 = pos c₁ →
      (∀ j ≠ i, P₁ j 0 = P₀ j 0) →
      (H.shift P₀ hP₀).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift P₁ hP₁).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      ∀ x, (H.shift P₀ hP₀).HasValue A F d v x ↔ (H.shift P₁ hP₁).HasValue A F d v x)
    (hFP' : (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (h : (H.shift P hP).HasValue A F d v x) : (H.shift P' hP').HasValue A F d v x := by
  classical
  have hFP : (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames := by
    obtain ⟨k, r, D, G, hFG, -⟩ := h
    exact hFG.isTransverse.1
  obtain ⟨hPb, -⟩ := (isTransverse_shift_iff H P hP).1 hFP
  obtain ⟨hP'b, -⟩ := (isTransverse_shift_iff H P' hP').1 hFP'
  have ha : ∀ i, ‖P i 0‖ < 1 := fun i => norm_apply_lt_one (P i) (hP i) (by simp)
  have hb : ∀ i, ‖P' i 0‖ < 1 := fun i => norm_apply_lt_one (P' i) (hP' i) (by simp)
  -- a compact neighbourhood of the balls, off the cocores at both positions
  have : LocallyCompactSpace W := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 4)
  have hB : IsCompact (⋃ j, (F.ball j).image) :=
    isCompact_iUnion fun j => (F.ball j).isCompact_image
  obtain ⟨K₀, hK₀, hBK₀, hK₀i⟩ := exists_compact_between hB
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)) (iUnion_subset fun j => by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨U, -, hU, -, -, -, hint⟩ := (F.ball j).exists_open'
      exact hint p (hU hp))
  let co : Set W := ⋃ i, H i '' ((({P i 0, P' i 0} : Set ℂ) ×ˢ ball (0 : ℂ) 1) ∩
    H.handlePart i K₀)
  have hco : IsClosed co := isClosed_iUnion_of_finite fun i =>
    ((isCompact_prod_handlePart hg i hK₀ hK₀i (toFinite _).isClosed
      (insert_subset (mem_closedBall_zero_iff.2 (ha i).le)
        (singleton_subset_iff.2 (mem_closedBall_zero_iff.2 (hb i).le)))).image_of_continuousOn
      ((H.contMDiffOn_apply i).continuousOn.mono fun q hq => hq.2.1)).isClosed
  obtain ⟨K, hK, hBK, hKU⟩ := exists_compact_between hB
    (U := interior K₀ \ co) (isOpen_interior.sdiff hco) fun y hy => ⟨hBK₀ hy, fun hy' => by
      obtain ⟨i, ⟨w, z⟩, ⟨⟨hw, hz⟩, -⟩, rfl⟩ := mem_iUnion.1 hy'
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      rcases hw with rfl | rfl
      · exact hPb j i z (mem_ball_zero_iff.1 hz) hj
      · exact hP'b j i z (mem_ball_zero_iff.1 hz) hj⟩
  have hKco : ∀ (i : Fin m) (w z : ℂ), w ∈ ({P i 0, P' i 0} : Set ℂ) → ‖z‖ < 1 →
      H i (w, z) ∉ K := fun i w z hw hz hmem => by
    have hw1 : ‖w‖ < 1 := by rcases hw with rfl | rfl <;> [exact ha i; exact hb i]
    exact (hKU hmem).2 (mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨⟨hw, mem_ball_zero_iff.2 hz⟩,
      ball_prod_subset ⟨mem_ball_zero_iff.2 hw1, mem_ball_zero_iff.2 hz⟩,
      interior_subset (hKU hmem).1⟩⟩)
  -- bent segments off the centres
  let cen : Fin m → Set ℂ := fun i =>
    {w | ‖w‖ < 1 ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ ∃ j, H i (w, z) = (F.ball j).centre}
  have hcen : ∀ i, (cen i).Finite := fun i => by
    refine Set.Finite.subset (finite_iUnion fun j : ι => (Set.Subsingleton.finite
      (s := {w : ℂ | ‖w‖ < 1 ∧ ∃ z : ℂ, ‖z‖ < 1 ∧ H i (w, z) = (F.ball j).centre}) ?_))
      fun w ⟨hw, z, hz, j, e⟩ => mem_iUnion.2 ⟨j, hw, z, hz, e⟩
    rintro w ⟨hw, z, hz, e⟩ w' ⟨hw', z', hz', e'⟩
    exact congrArg Prod.fst (H.injOn_apply i
      (ball_prod_subset ⟨mem_ball_zero_iff.2 hw, mem_ball_zero_iff.2 hz⟩)
      (ball_prod_subset ⟨mem_ball_zero_iff.2 hw', mem_ball_zero_iff.2 hz'⟩) (e.trans e'.symm))
  have hcenK : ∀ j, (F.ball j).centre ∈ K := fun j => interior_subset
    (hBK (mem_iUnion.2 ⟨j, mem_image_of_mem _ (mem_closedBall_self zero_le_one)⟩))
  choose B hBfix hBa hBb hBseg using fun i => exists_diffeomorph_segment (ha i) (hb i) (hcen i)
    (fun ⟨_, z, hz, j, e⟩ => hKco i _ z (mem_insert _ _) hz (e ▸ hcenK j))
    (fun ⟨_, z, hz, j, e⟩ => hKco i _ z (mem_insert_of_mem _ rfl) hz (e ▸ hcenK j))
  set H' := H.shift B hBfix with hH'
  -- the balls shrunk off the bent segments
  have hKi : ∀ y ∈ K, (𝓡∂ 4).IsInteriorPoint y := fun y hy =>
    hK₀i (interior_subset (hKU hy).1)
  let seg : Set W := ⋃ i, H' i '' ((segment ℝ (P i 0) (P' i 0) ×ˢ ball (0 : ℂ) 1) ∩
    H'.handlePart i K)
  have hseg : IsClosed seg := isClosed_iUnion_of_finite fun i =>
    ((isCompact_prod_handlePart hg i hK hKi (isClosed_segment_disc _ _)
      (((convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 (ha i))
        (mem_ball_zero_iff.2 (hb i))).trans ball_subset_closedBall)).image_of_continuousOn
      ((H'.contMDiffOn_apply i).continuousOn.mono fun q hq => hq.2.1)).isClosed
  obtain ⟨ψ, hψ, hψout, hψseg⟩ := exists_isFixingIsotopy_balls_disjoint F.ball F.disjoint' hseg
    (fun j hj => by
      obtain ⟨i, ⟨w, z⟩, ⟨⟨hw, hz⟩, -⟩, e⟩ := mem_iUnion.1 hj
      exact hBseg i w hw ⟨norm_apply_lt_one (B i) (hBfix i) (mem_ball_zero_iff.1
        ((convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 (ha i))
          (mem_ball_zero_iff.2 (hb i)) hw)), z, mem_ball_zero_iff.1 hz, j, e⟩)
    isOpen_interior fun j => (subset_iUnion (fun j => (F.ball j).image) j).trans hBK
  obtain ⟨F₁, hF₁, -, -⟩ := F.exists_isIsotopyTo hψ.contMDiff hψ.apply_zero hψ.apply_boundary
  have hout : ∀ u, ∀ y ∉ K, ψ u y = y := fun u y hy =>
    hψout u y fun h => hy (interior_subset h)
  have hsubK : ∀ j, (F.ball j).image ⊆ K := fun j =>
    (subset_iUnion (fun j => (F.ball j).image) j).trans (hBK.trans interior_subset)
  have hiso := transverseIsotopic_of_eq_self hFP hF₁ hK.isClosed hout hsubK
    fun i z hz => hKco i _ z (mem_insert _ _) hz
  have hiso' := transverseIsotopic_of_eq_self hFP' hF₁ hK.isClosed hout hsubK
    fun i z hz => hKco i _ z (mem_insert_of_mem _ rfl) hz
  suffices key : (H.shift P' hP').HasValue A F₁ d v x from key.of_transverseIsotopic hiso'
  have h₁ : (H.shift P hP).HasValue A F₁ d v x := h.of_transverseIsotopic hiso.symm
  have hmiss : ∀ j i, ∀ y ∈ segment ℝ (P i 0) (P' i 0) ×ˢ ball (0 : ℂ) 1,
      H' i y ∉ (F₁.ball j).image := fun j i y hy hmem => by
    rw [← image_image_ball hF₁] at hmem
    obtain ⟨y', hy', e⟩ := hmem
    have hK' : H' i y ∈ K := by
      by_contra hn
      have : y' = H' i y := (ψ 1).injective (e.trans (hout 1 _ hn).symm)
      exact hn (this ▸ hsubK j hy')
    exact disjoint_left.1 (hψseg j) ⟨y', hy', e⟩ (mem_iUnion.2 ⟨i, mem_image_of_mem _
      ⟨hy, ball_prod_subset ⟨(convex_ball (0 : ℂ) 1).segment_subset (mem_ball_zero_iff.2 (ha i))
        (mem_ball_zero_iff.2 (hb i)) hy.1, hy.2⟩, hK'⟩⟩)
  -- one cocore at a time
  let Q : Finset (Fin m) → Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := fun s i =>
    if i ∈ s then (P' i).trans (B i).symm else (P i).trans (B i).symm
  have hBsymm : ∀ i w, 1 ≤ ‖w‖ → (B i).symm w = w := fun i w hw => by
    conv_lhs => rw [← hBfix i w hw]
    exact (B i).symm_apply_apply w
  have hQ : ∀ s i w, 1 ≤ ‖w‖ → Q s i w = w := fun s i w hw => by
    by_cases hi : i ∈ s <;> simp [Q, hi, hP i w hw, hP' i w hw, hBsymm i w hw]
  have hBa' : ∀ i, (B i).symm (P i 0) = P i 0 := fun i => by
    conv_lhs => rw [← hBa i]
    exact (B i).symm_apply_apply _
  have hBb' : ∀ i, (B i).symm (P' i 0) = P' i 0 := fun i => by
    conv_lhs => rw [← hBb i]
    exact (B i).symm_apply_apply _
  have hQ0 : ∀ s i, Q s i 0 = if i ∈ s then P' i 0 else P i 0 := fun s i => by
    by_cases hi : i ∈ s <;> simp [Q, hi, hBa', hBb']
  have e₀ : H'.shift (Q ∅) (hQ ∅) = H.shift P hP := by
    have e : Q ∅ = fun i => (P i).trans (B i).symm := funext fun i => by simp [Q]
    simp only [e]
    exact shift_shift_symm B P hBfix hP _
  have e₁ : H'.shift (Q Finset.univ) (hQ _) = H.shift P' hP' := by
    have e : Q Finset.univ = fun i => (P' i).trans (B i).symm := funext fun i => by simp [Q]
    simp only [e]
    exact shift_shift_symm B P' hBfix hP' _
  have htb : ∀ i, H'.TransverseAt i (P' i 0) F₁.surface.frames := fun i => by
    have hT := e₁.symm ▸ hiso'.isTransverse.2
    simpa [hQ0] using ((isTransverse_shift_iff H' _ _).1 hT).2 i
  suffices hind : ∀ s : Finset (Fin m), (H'.shift (Q s) (hQ s)).HasValue A F₁ d v x from
    e₁ ▸ hind Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact e₀.symm ▸ h₁
  | @insert i s hi ih =>
    refine ih.across_segment hg hr₀ hc₀ hc₁ hc₀r hc₁r (hneck H' i) (a := P i 0) (b := P' i 0)
      (by simp [hQ0, hi]) (by simp [hQ0]) (fun j hj => ?_) (fun j => hmiss j i) (htb i)
    simp [hQ0, hj]

/-- **Values do not depend on the position of the cocores**, if values are carried across the
box of one fold. -/
theorem hasValue_shift_iff (hg : IsOpen (g '' ball (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {c₀ c₁ r₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : c₀ < 13 / 5) (hc₁ : 13 / 5 < c₁) (hc₀r : |c₀| ≤ r₀)
    (hc₁r : |c₁| ≤ r₀)
    (hneck : ∀ (H : HandleChart o g η T) (i : Fin m)
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (pos : ℝ → ℂ) (R' : ℝ)
      (K : FoldModel.Space → ℂ × ℂ) (P₀ P₁ : Fin m → ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ)
      (hP₀ : ∀ j w, 1 ≤ ‖w‖ → P₀ j w = w) (hP₁ : ∀ j w, 1 ≤ ‖w‖ → P₁ j w = w),
      H.IsFoldBox i F pos r₀ R' K → r₀ < R' → P₀ i 0 = pos c₀ → P₁ i 0 = pos c₁ →
      (∀ j ≠ i, P₁ j 0 = P₀ j 0) →
      (H.shift P₀ hP₀).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      (H.shift P₁ hP₁).IsTransverse (fun j => (F.ball j).image) F.surface.frames →
      ∀ x, (H.shift P₀ hP₀).HasValue A F d v x ↔ (H.shift P₁ hP₁).HasValue A F d v x)
    (hFP : (H.shift P hP).IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hFP' : (H.shift P' hP').IsTransverse (fun j => (F.ball j).image) F.surface.frames) :
    (H.shift P hP).HasValue A F d v x ↔ (H.shift P' hP').HasValue A F d v x :=
  ⟨fun h => h.of_shift hg hr₀ hc₀ hc₁ hc₀r hc₁r hneck hFP',
    fun h => h.of_shift hg hr₀ hc₀ hc₁ hc₀r hc₁r hneck hFP⟩

end HandleChart

end Lasagna

end
