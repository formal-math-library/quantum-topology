/-
The complement of the 0-framed Hopf handlebody in `S² × S²` is an open ball.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.ComplementBall
import Canon.Lemmas.Lasagna.SphereSquare.Handlebody.Embedding

/-!
# The complement of the handlebody

The image of the handlebody is closed, and by the inverse function theorem its frontier lies where
the gauge is `1`.  The set below the gauge is connected and contains a point outside the image,
and every other point is joined off the frontier to the two spheres through the origin, which lie
in the image.  So the complement is the ball of `Canon.Lemmas.Lasagna.SphereSquare.Handlebody`
below the gauge.

## Main results

* `Lasagna.SphereSquare.Handlebody.exists_of_mem_frontier`: the frontier of the image.
* `Lasagna.SphereSquare.Handlebody.exists_ball_range`: the image as the complement of a ball.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter Kirby HandleRounding CornerRounding

noncomputable section

namespace Lasagna.SphereSquare.Handlebody

/-- The handlebody is compact. -/
theorem compactSpace_handlebody : CompactSpace (roundedGluing modelTube).Space :=
  haveI : CompactSpace (Trace (attachingMap modelTube)) := ⟨by
    rw [← (Trace.surjective_mk (attachingMap modelTube)).range_eq]
    exact isCompact_range (Trace.continuous_mk _)⟩
  (roundedTraceHomeomorph modelTube).compactSpace

/-- The image is closed. -/
theorem isClosed_range_embedding : IsClosed (range embedding) :=
  haveI := compactSpace_handlebody
  (isCompact_range contMDiff_embedding.continuous).isClosed

/-- A local diffeomorphism which maps a neighbourhood into a set maps into its interior. -/
theorem mem_interior_of_immersion {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    {f : V → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {x : V} {C : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, V) ((𝓡 2).prod (𝓡 2)) ∞ f y)
    (hb : Bijective (mfderiv 𝓘(ℝ, V) ((𝓡 2).prod (𝓡 2)) f x)) (hC : ∀ᶠ y in 𝓝 x, f y ∈ C) :
    f x ∈ interior C := by
  obtain ⟨Φ, hx, heq⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hf hb
  rw [mem_interior_iff_mem_nhds]
  have h := Φ.toOpenPartialHomeomorph.map_nhds_eq hx
  rw [show Φ.toOpenPartialHomeomorph x = f x from (heq hx).symm] at h
  rw [← h, mem_map]
  filter_upwards [hC, Φ.open_source.mem_nhds hx] with y hy hys
  show Φ y ∈ C
  rwa [← heq hys]

/-- A nonzero point of four-space with given far coordinates. -/
theorem exists_farChart_eq {A B : ℂ} (hne : A ≠ 0 ∨ B ≠ 0) (hg : lengthGauge ‖A‖ ‖B‖ = 1)
    {X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hX : fibreEndChart (A, B) = X) : ∃ x, x ≠ 0 ∧ farGauge x = 1 ∧ farChart x = X := by
  refine ⟨complexCoords.symm (A, B), fun h => ?_, ?_, ?_⟩
  · have h' := congrArg complexCoords h
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h'
    rcases hne with h1 | h1
    · exact h1 (congrArg Prod.fst h')
    · exact h1 (congrArg Prod.snd h')
  · rw [farGauge, complexCoords.apply_symm_apply]
    exact hg
  · rw [farChart, complexCoords.apply_symm_apply, hX]

/-- A point `(z : 1)` in the chart at infinity. -/
theorem spherePoint_inv {z : ℂ} (hz : z ≠ 0) : spherePoint (1, z⁻¹) = spherePoint (z, 1) := by
  rw [spherePoint_eq_one (z := ((1 : ℂ), z⁻¹)) (inv_ne_zero hz)]
  simp

/-- A point of the sphere near a core is in a box. -/
theorem exists_mem_attachingBox {z w : ℂ} (hlt : ‖w‖ < ‖z‖) (h : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1)
    (hY : ‖w‖ / √(‖z‖ ^ 2 - ‖w‖ ^ 2) ≤ 11 / 10) :
    ∃ q ∈ attachingBox, complexCoords (collarMap modelTube 0 q) = (z, w) ∧
      complexCoords (collarMap modelTube 1 q) = (w, z) := by
  have hz : 0 < ‖z‖ := lt_of_le_of_lt (norm_nonneg _) hlt
  set D := ‖z‖ ^ 2 - ‖w‖ ^ 2 with hD
  have hD0 : 0 < D := by nlinarith [norm_nonneg w]
  obtain ⟨e1, e2⟩ := widths_of_sphere (norm_nonneg w) hlt h
  rw [← hD] at e1 e2
  set a : ℂ := ‖z‖⁻¹ • z with ha
  set b : ℂ := (√D)⁻¹ • w with hb
  have hna : ‖a‖ = 1 := by
    rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne']
  have hnb : ‖b‖ = ‖w‖ / √D := by
    rw [hb, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_eq_inv_mul]
  have hexp : Complex.exp (Complex.arg a * Complex.I) = a := by
    simpa [hna] using Complex.norm_mul_exp_arg_mul_I a
  have f1 : widthFst (Complex.normSq b) • Complex.exp (Complex.arg a * Complex.I) = z := by
    rw [← Complex.sq_norm, hnb, e1, hexp, ha, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
  have f2 : widthSnd (Complex.normSq b) • b = w := by
    rcases eq_or_ne w 0 with hw | hw
    · simp [hb, hw]
    rw [← Complex.sq_norm, hnb, hb, smul_smul]
    have h1 : widthSnd ((‖w‖ / √D) ^ 2) * (√D)⁻¹ = 1 := by
      refine mul_right_cancel₀ (norm_ne_zero_iff.2 hw) ?_
      rw [mul_assoc, inv_mul_eq_div, e2, one_mul]
    rw [h1, one_smul]
  refine ⟨(a, b), ⟨hna.ge, by rw [hna]; norm_num, hnb.trans_le hY⟩, ?_, ?_⟩
  · rw [collarMap, hna, complexCoords_smul, complexCoords_modelTube_zero, f1, f2]
    norm_num
  · rw [collarMap, hna, complexCoords_smul, complexCoords_modelTube_one, f1, f2]
    norm_num

/-- Off the boxes the sphere lies where the gauge is `1`. -/
theorem lengthGauge_of_notMem_boxes {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (hb : p ∉ boxes modelTube) :
    0 < ‖(complexCoords p).1‖ ∧ 0 < ‖(complexCoords p).2‖ ∧
      lengthGauge (stretchLength ‖(complexCoords p).1‖)⁻¹
        (stretchLength ‖(complexCoords p).2‖)⁻¹ = 1 := by
  set z := (complexCoords p).1 with hz
  set w := (complexCoords p).2 with hw
  have hsum : ‖z‖ ^ 2 + ‖w‖ ^ 2 = 1 := by rw [← sq_norm_eq, hp, one_pow]
  have key : ∀ i : Fin 2, ∀ z' w' : ℂ, ‖w'‖ < ‖z'‖ → ‖z'‖ ^ 2 + ‖w'‖ ^ 2 = 1 →
      (∀ q, complexCoords (collarMap modelTube 0 q) = (z', w') ∧
        complexCoords (collarMap modelTube 1 q) = (w', z') → collarMap modelTube i q = p) →
      0 < ‖z'‖ ∧ 0 < ‖w'‖ ∧ lengthGauge (stretchLength ‖z'‖)⁻¹ (stretchLength ‖w'‖)⁻¹ = 1 := by
    intro i z' w' hlt h hq
    have hY : 11 / 10 < ‖w'‖ / √(‖z'‖ ^ 2 - ‖w'‖ ^ 2) := by
      by_contra hY
      obtain ⟨q, hqb, hqe⟩ := exists_mem_attachingBox hlt h (not_lt.1 hY)
      exact hb (mem_iUnion.2 ⟨i, q, hqb, hq q hqe⟩)
    have hw' : 0 < ‖w'‖ := by
      rcases eq_or_ne ‖w'‖ 0 with h0 | h0
      · rw [h0, zero_div] at hY
        linarith
      · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    exact ⟨hw'.trans hlt, hw', lengthGauge_sphere hw' hlt h (by linarith)⟩
  rcases lt_trichotomy ‖z‖ ‖w‖ with h | h | h
  · obtain ⟨h1, h2, h3⟩ := key 1 w z h (by linarith) fun q hq => complexCoords.injective hq.2
    exact ⟨h2, h1, lengthGauge_comm _ _ ▸ h3⟩
  · have hpos : 0 < ‖z‖ := by
      rcases eq_or_ne ‖z‖ 0 with h0 | h0
      · rw [← h, h0] at hsum
        norm_num at hsum
      · exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [← h] at hsum ⊢
    exact ⟨hpos, hpos, lengthGauge_middle hpos hsum⟩
  · exact key 0 z w h hsum fun q hq => complexCoords.injective hq.1

/-- **The frontier of the image lies where the gauge is `1`.** -/
theorem exists_of_mem_frontier
    {X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hX : X ∈ frontier (range embedding)) : ∃ x, x ≠ 0 ∧ farGauge x = 1 ∧ farChart x = X := by
  rw [isClosed_range_embedding.frontier_eq] at hX
  obtain ⟨⟨ξ, rfl⟩, hint⟩ := hX
  obtain ⟨⟨i, q⟩ | y, rfl⟩ := (roundedGluing modelTube).surjective_proj ξ
  · obtain ⟨⟨a, b⟩, hlt, hge⟩ := q
    rcases hge.lt_or_eq with hpos | heq
    · refine absurd ?_ hint
      refine mem_interior_of_immersion (f := handleMap i) (x := (a, b)) ?_
        (contMDiffAt_handleMap i hlt).2 ?_
      · filter_upwards [(continuous_fst.norm.continuousAt).eventually_lt continuousAt_const hlt]
          with z hz using (contMDiffAt_handleMap i hz).1
      · have hc : Continuous fun z : ℂ × ℂ => wCoord z + profile (uCoord z) :=
          (continuous_fst.norm.sub continuous_snd.norm).add (contDiff_profile.continuous.comp
            ((continuous_fst.norm.add continuous_snd.norm).sub continuous_const))
        filter_upwards [(continuous_fst.norm.continuousAt).eventually_lt continuousAt_const hlt,
          continuousAt_const.eventually_lt hc.continuousAt hpos] with z hz hz'
        exact ⟨(roundedGluing modelTube).inl (i, ⟨z, hz, hz'.le⟩), rfl⟩
    · set u := uCoord (a, b) with hu
      have hu' : u = ‖a‖ + ‖b‖ - 2 := rfl
      have hw' : wCoord (a, b) = ‖a‖ - ‖b‖ := rfl
      have hu1 : -1 ≤ u := by
        by_contra h
        have hp : profile u = -u := by
          rw [profile_eq_abs (by rw [abs_of_neg (by linarith)]; linarith),
            abs_of_neg (by linarith)]
        linarith [norm_nonneg a]
      have hx : edgeX u = ‖a‖ := by rw [edgeX]; linarith
      have hy : edgeY u = ‖b‖ := by rw [edgeY]; linarith
      have hn : ‖(handleCoord (a, b)).2‖ = nearLength (edgeX u) (edgeY u) := by
        rw [norm_handleCoord_snd hlt, hx, hy]
      have hf : ‖(handleCoord (a, b)).1‖ = farLength (edgeX u) (edgeY u) := by
        rw [norm_handleCoord_fst hlt, hx, hy]
      have hw0 : (handleCoord (a, b)).2 ≠ 0 :=
        norm_pos_iff.1 (hn.symm ▸ nearLength_edge_pos hu1)
      have hg := lengthGauge_edge hu1
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · refine exists_farChart_eq (A := (handleCoord (a, b)).1) (B := (handleCoord (a, b)).2⁻¹)
          (Or.inr (inv_ne_zero hw0)) ?_ ?_
        · rw [norm_inv, hn, hf]
          exact hg
        · show _ = handleMap 0 (a, b)
          rw [handleMap_zero]
          exact Prod.ext rfl (spherePoint_inv hw0)
      · refine exists_farChart_eq (A := (handleCoord (a, b)).2⁻¹) (B := (handleCoord (a, b)).1)
          (Or.inl (inv_ne_zero hw0)) ?_ ?_
        · rw [norm_inv, hn, hf, lengthGauge_comm]
          exact hg
        · show _ = handleMap 1 (a, b)
          rw [handleMap_one]
          exact Prod.ext (spherePoint_inv hw0) rfl
  · obtain ⟨p, hp, hpb⟩ := y
    have hval : embedding ((roundedGluing modelTube).proj (Sum.inr ⟨p, hp, hpb⟩)) = ballMap p :=
      embedding_inr ⟨p, hp, hpb⟩
    rw [hval] at hint ⊢
    rcases (mem_closedBall_zero_iff.1 hp).lt_or_eq with h | h
    · refine absurd ?_ hint
      refine mem_interior_of_immersion (Eventually.of_forall fun q => contMDiff_ballMap q)
        (bijective_mfderiv_ballMap p) ?_
      filter_upwards [(isClosed_boxes modelTube).isOpen_compl.mem_nhds hpb,
        isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h)] with z hz hz'
      exact ⟨(roundedGluing modelTube).inr ⟨z, ball_subset_closedBall hz', hz⟩,
        embedding_inr ⟨z, ball_subset_closedBall hz', hz⟩⟩
    · obtain ⟨h1, h2, hg⟩ := lengthGauge_of_notMem_boxes h hpb
      have n1 : stretchCoord (complexCoords p).1 ≠ 0 :=
        norm_pos_iff.1 (by rw [norm_stretchCoord]; exact stretchLength_pos h1)
      have n2 : stretchCoord (complexCoords p).2 ≠ 0 :=
        norm_pos_iff.1 (by rw [norm_stretchCoord]; exact stretchLength_pos h2)
      refine exists_farChart_eq (A := (stretchCoord (complexCoords p).1)⁻¹)
        (B := (stretchCoord (complexCoords p).2)⁻¹) (Or.inl (inv_ne_zero n1)) ?_
        (Prod.ext (spherePoint_inv n1) (spherePoint_inv n2))
      rwa [norm_inv, norm_inv, norm_stretchCoord, norm_stretchCoord]

/-- A point of the sphere other than `(0 : 1)` lies in the chart at infinity. -/
theorem exists_spherePoint_one {X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hX : X ≠ spherePoint (0, 1)) : ∃ a : ℂ, spherePoint (1, a) = X := by
  rcases eq_or_ne X northPole with h | h
  · exact ⟨0, spherePoint_one_zero.trans h.symm⟩
  · obtain ⟨z, hz⟩ := exists_spherePoint_one_eq h
    have hz0 : z ≠ 0 := fun h0 => hX (by rw [← hz, h0])
    exact ⟨z⁻¹, (spherePoint_inv hz0).trans hz⟩

/-- The point `(ε : a)` as a function of `ε`, constant for `a = 0`. -/
theorem continuous_raySphere (a : ℂ) :
    Continuous fun ε : ℝ => if a = 0 then northPole else spherePoint ((ε : ℂ), a) := by
  split_ifs with h
  · exact continuous_const
  refine continuous_iff_continuousAt.2 fun ε => ?_
  exact (contMDiffAt_spherePoint fun e => h (congrArg Prod.snd e)).continuousAt.comp
    (f := fun e : ℝ => ((e : ℂ), a))
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt

/-- At a positive parameter it is the scaled point of the chart at infinity. -/
theorem raySphere_eq {ε : ℝ} (hε : 0 < ε) (a : ℂ) :
    (if a = 0 then northPole else spherePoint ((ε : ℂ), a)) = spherePoint (1, ε⁻¹ • a) := by
  split_ifs with h
  · rw [h, smul_zero, spherePoint_one_zero]
  · have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    rw [← spherePoint_mul hε' (1, ε⁻¹ • a)]
    simp [Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ hε']

/-- **The image of the handlebody is the complement of an open ball.** -/
theorem exists_ball_range : ∃ φ : Ball productOrientation,
    range embedding = (φ.toFun '' ball 0 1)ᶜ := by
  obtain ⟨φ, hφ⟩ := exists_complementBall
  refine ⟨φ, ?_⟩
  set C := range embedding with hCdef
  have hC : IsClosed C := isClosed_range_embedding
  -- a connected set off the frontier is on one side
  have hside : ∀ S : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), IsPreconnected S →
      (∀ X ∈ S, X ∉ frontier C) → S ⊆ interior C ∨ S ⊆ Cᶜ := by
    intro S hS hf
    have hu : S ⊆ interior C ∪ Cᶜ := fun X hX => by
      by_cases hXC : X ∈ C
      · exact Or.inl (by_contra fun h => hf X hX (hC.frontier_eq ▸ ⟨hXC, h⟩))
      · exact Or.inr hXC
    exact hS.subset_or_subset isOpen_interior hC.isOpen_compl
      (disjoint_compl_right.mono_left interior_subset) hu
  set O : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := spherePoint (0, 1) with hO
  -- the origin is in the image
  have horigin : (O, O) ∈ C := by
    refine ⟨(roundedGluing modelTube).inr ⟨0, zero_mem_ballRegion modelTube⟩, ?_⟩
    rw [embedding_inr]
    simp [ballMap, productChart, stretchPair, stretchCoord_zero, hO]
  have hfar : ∀ (x : EuclideanSpace ℝ (Fin 4)), (farChart x).1 ≠ O ∧ (farChart x).2 ≠ O :=
    fun x => ⟨fun h => by simpa using mul_eq_one_of_spherePoint_eq h,
      fun h => by simpa using mul_eq_one_of_spherePoint_eq h⟩
  have hzero : ∀ X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X.1 = O ∨ X.2 = O → X ∉ frontier C := by
    intro X hX hf
    obtain ⟨x, -, -, rfl⟩ := exists_of_mem_frontier hf
    exact hX.elim (hfar x).1 (hfar x).2
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hsph : IsPreconnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    @PreconnectedSpace.isPreconnected_univ _ _
      (isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere hrank 0 1))
  have hZ : ∀ X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, X.1 = O ∨ X.2 = O → X ∈ interior C := by
    rintro ⟨X₁, X₂⟩ hX
    rcases hX with h | h
    · rcases hside _ (isPreconnected_singleton.prod hsph)
        (fun Y hY => hzero Y (Or.inl (show Y.1 = O from hY.1))) with h' | h'
      · exact h' ⟨h, mem_univ _⟩
      · exact absurd horigin (h' ⟨rfl, mem_univ _⟩)
    · rcases hside _ (hsph.prod isPreconnected_singleton)
        (fun Y hY => hzero Y (Or.inr (show Y.2 = O from hY.2))) with h' | h'
      · exact h' ⟨mem_univ _, h⟩
      · exact absurd horigin (h' ⟨mem_univ _, rfl⟩)
  -- the corner at infinity is not in the image
  have hinf : farChart 0 ∉ C := by
    rintro ⟨ξ, hξ⟩
    have hN : farChart 0 = (northPole, northPole) := by
      simp [farChart, fibreEndChart, spherePoint_one_zero]
    rw [hN] at hξ
    obtain ⟨⟨i, q⟩ | y, rfl⟩ := (roundedGluing modelTube).surjective_proj ξ
    · replace hξ : handleMap i q = (northPole, northPole) := hξ
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [handleMap_zero] at hξ
        exact spherePoint_one_ne_northPole _ (congrArg Prod.snd hξ)
      · rw [handleMap_one] at hξ
        exact spherePoint_one_ne_northPole _ (congrArg Prod.fst hξ)
    · exact spherePoint_one_ne_northPole _
        (congrArg Prod.fst ((embedding_inr y).symm.trans hξ))
  have hout : φ.toFun '' ball 0 1 ⊆ Cᶜ := by
    have hconn : IsPreconnected (φ.toFun '' ball 0 1) := by
      obtain ⟨U, -, hU, hsm, -⟩ := φ.exists_open'
      exact (convex_ball _ _).isPreconnected.image _
        (hsm.continuousOn.mono (ball_subset_closedBall.trans hU))
    refine (hside _ hconn fun X hX hf => ?_).resolve_left fun h => hinf ?_
    · rw [hφ] at hX
      obtain ⟨P, hP, rfl⟩ := hX
      obtain ⟨x, hx0, hx1, hxe⟩ := exists_of_mem_frontier hf
      rw [← injective_farChart hxe] at hP
      exact hP.elim hx0 fun h => h.ne' hx1
    · exact interior_subset (h (hφ ▸ mem_image_of_mem farChart (Or.inl rfl)))
  refine subset_antisymm (fun X hX h => hout h hX) fun X hX => ?_
  by_cases hXZ : X.1 = O ∨ X.2 = O
  · exact interior_subset (hZ X hXZ)
  push Not at hXZ
  obtain ⟨a, ha⟩ := exists_spherePoint_one hXZ.1
  obtain ⟨b, hb⟩ := exists_spherePoint_one hXZ.2
  set x := complexCoords.symm (a, b) with hx
  have hcx : complexCoords x = (a, b) := complexCoords.apply_symm_apply _
  have hxX : farChart x = X := by
    rw [farChart, hcx]
    exact Prod.ext ha hb
  have hD : ¬(x = 0 ∨ 1 < farGauge x) := fun h => hX (by
    rw [hφ, ← hxX]
    exact mem_image_of_mem _ h)
  push Not at hD
  let ray : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun ε =>
    (if a = 0 then northPole else spherePoint ((ε : ℂ), a),
      if b = 0 then northPole else spherePoint ((ε : ℂ), b))
  have hray : Continuous ray := (continuous_raySphere a).prodMk (continuous_raySphere b)
  have hpos : ∀ ε : ℝ, 0 < ε → ray ε = farChart (ε⁻¹ • x) := fun ε hε => by
    rw [farChart, map_smul, hcx]
    exact Prod.ext (raySphere_eq hε a) (raySphere_eq hε b)
  have hray0 : (ray 0).1 = O ∨ (ray 0).2 = O := by
    have hO' : ∀ c : ℂ, c ≠ 0 → spherePoint (((0 : ℝ) : ℂ), c) = O := fun c hc => by
      rw [Complex.ofReal_zero, spherePoint_eq_one (z := ((0 : ℂ), c)) hc, zero_div]
    rcases eq_or_ne a 0 with ha0 | ha0
    · refine Or.inr ((if_neg fun hb0 => hD.1 ?_).trans (hO' b fun hb0 => hD.1 ?_))
      all_goals exact complexCoords.injective (by rw [hcx, map_zero, ha0, hb0, Prod.mk_zero_zero])
    · exact Or.inl ((if_neg ha0).trans (hO' a ha0))
  have hfree : ∀ Y ∈ ray '' Ico 0 1, Y ∉ frontier C := by
    rintro _ ⟨ε, ⟨hε0, hε1⟩, rfl⟩
    rcases hε0.eq_or_lt with h | h
    · rw [← h]
      exact hzero _ hray0
    · intro hf
      obtain ⟨y, -, hy, hye⟩ := exists_of_mem_frontier hf
      rw [injective_farChart (hye.trans (hpos ε h)), farGauge_smul (inv_pos.2 h),
        div_inv_eq_mul] at hy
      nlinarith [mul_le_mul_of_nonneg_right hD.2 h.le]
  have h0mem : ray 0 ∈ ray '' Ico 0 1 := mem_image_of_mem ray ⟨le_rfl, zero_lt_one⟩
  have hsub : ray '' Ico 0 1 ⊆ interior C :=
    (hside _ (isPreconnected_Ico.image _ hray.continuousOn) hfree).resolve_right fun h =>
      h h0mem (interior_subset (hZ _ hray0))
  have h1 : ray 1 ∈ C := hC.closure_subset (closure_mono (hsub.trans interior_subset)
    (image_closure_subset_closure_image hray (mem_image_of_mem ray (by
      rw [closure_Ico zero_ne_one]
      exact right_mem_Icc.2 zero_le_one))))
  rwa [hpos 1 one_pos, inv_one, one_smul, hxX] at h1

end Lasagna.SphereSquare.Handlebody

end
