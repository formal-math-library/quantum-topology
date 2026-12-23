/-
The splitting of a holomorphic disc of a stabilised diagram near an edge of the strip.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFreePoints
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit
import Canon.Lemmas.FloerAnalysis.Stab.SplitOuter
import Canon.Lemmas.FloerAnalysis.TR.DiagramSetting

/-!
# The collar of a disc of a stabilised diagram

On the edge `s = 0` of the strip a disc of the model of a stabilised diagram lies in the product of
the old torus with the new circle.  So it lies in the product piece near this edge, and there, for
a split path whose cut-off is one near the new circles, its part in the old surface solves the
equation of the old path.

## Main results

* `FurtherProofs.FloerNaturality.exists_stripForm_mem_edge`: a disc near an edge.
* `FurtherProofs.FloerNaturality.isOpenStripSolution_rescaled`: solutions near an edge, rescaled.
* `FurtherProofs.FloerNaturality.exists_collar`: the collar of a disc.
-/

open Set Filter Topology SymmetricProductSpace HeegaardFloer Metric
open FloerAnalysis FloerAnalysis.GLUB FloerAnalysis.TR FloerAnalysis.Stab
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Near the edge `s = 0` a Whitney disc lies in every open set that contains the second of its
two sets and its corners. -/
theorem exists_stripForm_mem_edge {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u) {O : Set X} (hO : IsOpen O)
    (hT : Tβ ⊆ O) (hx : x ∈ O) (hy : y ∈ O) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, ∀ q ∈ Ico (0 : ℝ) δ ×ˢ univ, stripForm u q ∈ O := by
  obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu (hO.mem_nhds hy)
  obtain ⟨R', hR'⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu (hO.mem_nhds hx)
  obtain ⟨G, hG, hGs⟩ := continuousOn_iff'.1 (StripDisc.continuousOn_stripForm u) O hO
  obtain ⟨U, V, hU, -, h0, hV, hUV⟩ := generalized_tube_lemma (isCompact_singleton (x := (0 : ℝ)))
    (isCompact_Icc (a := -R') (b := R)) hG fun q hq => by
      rw [show q = (0, q.2) from Prod.ext hq.1 rfl]
      exact (hGs.subset ⟨hT (StripDisc.stripForm_mem_of_zero hu q.2),
        left_mem_Icc.2 zero_le_one, mem_univ _⟩).1
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU 0 (h0 rfl)
  refine ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩, fun q hq => ?_⟩
  have hq1 : q.1 ∈ Icc (0 : ℝ) 1 := ⟨hq.1.1, (hq.1.2.trans_le (min_le_right _ _)).le⟩
  rcases le_total R q.2 with h | h
  · exact hR ⟨hq1, h⟩
  rcases le_total q.2 (-R') with h' | h'
  · simpa using hR' (show ((q.1, -q.2) : ℝ × ℝ) ∈ halfStrip R' from ⟨hq1, le_neg.1 h'⟩)
  refine (hGs.superset ⟨hUV ⟨hδU ?_, hV ⟨h', h⟩⟩, hq1, mem_univ _⟩).1
  rw [mem_ball_zero_iff, Real.norm_of_nonneg hq.1.1]
  exact hq.1.2.trans_le (min_le_left _ _)

/-- A map that solves the equation of a path for `0 < s < δ` and tends to `x` and `y` at the ends
is, rescaled to the strip, a solution for the rescaled path. -/
theorem isOpenStripSolution_rescaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : EndomorphismPath 𝓘(ℝ, E) X} (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) {δ : ℝ}
    (hδ : δ ∈ Ioc (0 : ℝ) 1) {v : ℝ × ℝ → X} {x y : X}
    (hv : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ v (Ioo 0 δ ×ˢ univ))
    (he : ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v q (1, 0) +
      J q.1 (v q) (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v q (0, 1)) = 0)
    (hx : ∀ W ∈ 𝓝 x, ∃ R : ℝ, ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ), R ≤ -q.2 → v q ∈ W)
    (hy : ∀ W ∈ 𝓝 y, ∃ R : ℝ, ∀ q ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ), R ≤ q.2 → v q ∈ W) :
    IsOpenStripSolution (fun s => J (δ * s)) (fun q => v (δ * q.1, δ * q.2)) x y := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, δ * s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨mul_nonneg hδ.1.le hs.1, mul_le_one₀ hδ.2 hs.1 hs.2⟩
  have hm : ∀ q ∈ openStrip, (δ * q.1, δ * q.2) ∈ Ioo (0 : ℝ) δ ×ˢ (univ : Set ℝ) := fun q hq =>
    ⟨⟨mul_pos hδ.1 hq.1.1, mul_lt_of_lt_one_right hδ.1 hq.1.2⟩, mem_univ _⟩
  have hmc : ContDiff ℝ ∞ fun q : ℝ × ℝ => (δ * q.1, δ * q.2) := by fun_prop
  have hvd : ∀ q ∈ openStrip, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) v (δ * q.1, δ * q.2) :=
    fun q hq => (hv.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hm q hq))).mdifferentiableAt (by simp)
  refine ⟨⟨fun s h => hJ.1 _ (hs s h), ?_⟩, hv.comp hmc.contMDiff.contMDiffOn hm,
    fun x₀ q hq hqx => ?_, fun W hW => ?_, fun W hW => ?_⟩
  · exact hJ.2.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd).contMDiffOn fun a ha => ⟨hs _ ha.1, mem_univ _⟩
  · have hg : HasFDerivAt (fun q : ℝ × ℝ => (δ * q.1, δ * q.2))
        (δ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q := (hasFDerivAt_id q).const_smul δ
    have hc : ∀ w, flatDeriv (E := E) (fun q => v (δ * q.1, δ * q.2)) q w =
        δ • flatDeriv (E := E) v (δ * q.1, δ * q.2) w := fun w => by
      have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, E)) q
        (hvd q hq) hg.differentiableAt.mdifferentiableAt
      rw [mfderiv_eq_fderiv, hg.fderiv] at h
      exact (DFunLike.congr_fun h w).trans
        ((flatDeriv (E := E) v (δ * q.1, δ * q.2)).map_smul δ w)
    have h0 : flatDeriv (E := E) v (δ * q.1, δ * q.2) (1, 0) + flatPath J (δ * q.1)
        (v (δ * q.1, δ * q.2)) (flatDeriv v (δ * q.1, δ * q.2) (0, 1)) = 0 := he _ (hm q hq)
    have heq : flatDeriv (E := E) (fun q => v (δ * q.1, δ * q.2)) q (1, 0) + flatPath J (δ * q.1)
        (v (δ * q.1, δ * q.2)) (flatDeriv (fun q => v (δ * q.1, δ * q.2)) q (0, 1)) = 0 := by
      rw [hc, hc, map_smul, ← smul_add, h0, smul_zero]
    exact Continuation.chart_equation (K := fun _ s => J (δ * s))
      (MDifferentiableAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) q (hvd q hq)
        hg.differentiableAt.mdifferentiableAt) heq (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  · obtain ⟨R, hR⟩ := hx W hW
    refine ⟨R / δ, fun q hq h => hR _ (hm q hq) ?_⟩
    rw [← mul_neg]
    exact (div_le_iff₀' hδ.1).1 h
  · obtain ⟨R, hR⟩ := hy W hW
    exact ⟨R / δ, fun q hq h => hR _ (hm q hq) ((div_le_iff₀' hδ.1).1 h)⟩

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {A : AnalyticData D} {J : A.PathsOf} {χ : ModelSurface c → ℝ}
  {A' : AnalyticData (modelDiagram D c hc hdis)} {J' : A'.PathsOf}
  {x y : (modelDiagram D c hc hdis).Generator}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}

/-- **The collar of a disc.**  Near the edge `s = 0` a holomorphic disc of the model of a
stabilised diagram, for the split path of `J` whose cut-off is one near the new circles, splits
into a map `v` to the old symmetric product and a point where the cut-off is one.  Rescaled to the
strip, `v` solves the equation of the rescaled path and tends to two generators. -/
theorem exists_collar
    (hJ' : J'.1 = splitPath (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) χ J.1)
    (hχ1 : ∀ t, (∀ᶠ e in 𝓝 (newMap c (torusLower t)), χ e = 1) ∧
      ∀ᶠ e in 𝓝 (newMap c (torusUpper t)), χ e = 1)
    (hu : IsDisc A' J' x y u) :
    ∃ (δ : ℝ) (_ : δ ∈ Ioc (0 : ℝ) 1) (v : ℝ × ℝ → SymmetricProductSpace D.Surface D.d)
      (b : ℝ × ℝ → ModelSurface c) (x₀ y₀ : D.Generator),
      (∀ q ∈ Ioo (0 : ℝ) δ ×ˢ univ, (v q, b q) ∈ (splitChart (d := D.d) (oldPiece c)
          (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)).source ∧
        splitChart (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) (v q, b q) =
          stripForm u q ∧ χ (b q) = 1) ∧
      ∀ δ' ∈ Ioc (0 : ℝ) δ, IsOpenStripSolution (fun s => J.1 (δ' * s))
        (fun q => v (δ' * q.1, δ' * q.2)) x₀.1 y₀.1 := by
  set Φ := splitChart (d := D.d) (oldPiece c) (isOpen_torusBand c) (disjoint_oldPiece_torusBand c)
    with hΦ
  obtain ⟨-, hus, -⟩ := mem_oldPiece_source_of_circles (hc := hc) (hdis := hdis)
  set O : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1)) :=
    Φ '' (Φ.source ∩ Prod.snd ⁻¹' {e | ∀ᶠ e' in 𝓝 e, χ e' = 1})
  have hO : IsOpen O := Φ.isOpen_image_of_subset_source
    (Φ.open_source.inter (isOpen_setOfPred_eventually_nhds.preimage continuous_snd))
    inter_subset_left
  have hT : upperTorus (modelDiagram D c hc hdis) ⊆ O := by
    intro z hz
    rw [show upperTorus (modelDiagram D c hc hdis) = _ from
      torus_modelCircles D.upper torusUpper, torus_cons] at hz
    obtain ⟨⟨z₀, e⟩, ⟨hz₀, t, rfl⟩, rfl⟩ := hz
    refine ⟨(z₀, _), ⟨?_, (hχ1 t).2⟩, rfl⟩
    rw [hΦ, splitChart_source]
    exact mem_piece_of_mem_torus hus hz₀ ((newMap_range_subset_torusBand c hc).2 ⟨t, rfl⟩)
  obtain ⟨δ, hδ, hδO⟩ := exists_stripForm_mem_edge hu.1 hO hT (hT x.2.2) (hT y.2.2)
  have hF : ∀ z ∈ O, Φ.symm z ∈ Φ.source ∧ Φ (Φ.symm z) = z ∧ χ (Φ.symm z).2 = 1 := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Φ.left_inv hp.1]
    exact ⟨hp.1, rfl, hp.2.self_of_nhds⟩
  have hOΦ : O ⊆ Φ.target := fun z hz => (hF z hz).2.1 ▸ Φ.map_source (hF z hz).1
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  have hgen : ∀ z : (modelDiagram D c hc hdis).Generator,
      ∀ W ∈ 𝓝 ((modelGenerator hc hdis).symm z).1, (fun p => (Φ.symm p).1) ⁻¹' W ∈ 𝓝 z.1 := by
    intro z W hW
    have hp : (((modelGenerator hc hdis).symm z).1, newMap c (AngleTorus.mk 1 1)) ∈ Φ.source := by
      rw [hΦ, splitChart_source]
      exact mem_piece_of_mem_torus hus ((modelGenerator hc hdis).symm z).2.2
        (newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1)
    have hz : Φ (((modelGenerator hc hdis).symm z).1, newMap c (AngleTorus.mk 1 1)) = z.1 :=
      (coe_modelGenerator _).symm.trans (congrArg _ ((modelGenerator hc hdis).apply_symm_apply z))
    have hz' : (Φ.symm z.1).1 = ((modelGenerator hc hdis).symm z).1 :=
      congrArg Prod.fst ((congrArg Φ.symm hz.symm).trans (Φ.left_inv hp))
    exact (continuousAt_fst.comp (Φ.continuousAt_symm (hOΦ (hT z.2.2)))).preimage_mem_nhds
      (show W ∈ 𝓝 (Φ.symm z.1).1 by rwa [hz'])
  refine ⟨δ, hδ, fun q => (Φ.symm (stripForm u q)).1, fun q => (Φ.symm (stripForm u q)).2,
    (modelGenerator hc hdis).symm x, (modelGenerator hc hdis).symm y,
    fun q hq => hF _ (hδO q ⟨Ioo_subset_Ico_self hq.1, hq.2⟩), fun δ' hδ' => ?_⟩
  have hsub : ∀ q ∈ Ioo (0 : ℝ) δ' ×ˢ (univ : Set ℝ), q ∈ openStrip ∧ stripForm u q ∈ O :=
    fun q hq => ⟨⟨⟨hq.1.1, hq.1.2.trans_le (hδ'.2.trans hδ.2)⟩, mem_univ _⟩,
      hδO q ⟨⟨hq.1.1.le, hq.1.2.trans_le hδ'.2⟩, mem_univ _⟩⟩
  have hsm := StripDisc.contMDiffOn_stripForm hu.2.1
  refine isOpenStripSolution_rescaled (v := fun q => (Φ.symm (stripForm u q)).1) J.2.1
    ⟨hδ'.1, hδ'.2.trans hδ.2⟩ ?_ (fun q hq => ?_) (fun W hW => ?_) fun W hW => ?_
  · exact contMDiff_fst.comp_contMDiffOn ((contMDiffOn_splitChart_symm _ _ _ hf hf').comp
      (hsm.mono fun q hq => (hsub q hq).1) fun q hq => hOΦ (hsub q hq).2)
  · have hs := Ioo_subset_Icc_self (hsub q hq).1.1
    have h := (split_equation _ (isOpen_torusBand c) (disjoint_oldPiece_torusBand c) hf hf' (χ := χ)
      (J := J.1) (s := q.1)
      ((hsm.contMDiffAt (isOpen_openStrip.mem_nhds (hsub q hq).1)).mdifferentiableAt (by simp))
      (hOΦ (hsub q hq).2) (A := J'.1 q.1 (stripForm u q))
      (fun ξ => congrArg (fun P => P q.1 (stripForm u q) ξ) hJ')
      (StripDisc.mfderiv_stripForm_equation J'.2.1.1 hu.2 (hsub q hq).1.1)).1
    have h1 : Scaling.scaleToI (χ (Φ.symm (stripForm u q)).2)
        (Scaling.modelMap (J.1 q.1 (Φ.symm (stripForm u q)).1)) =
          Scaling.modelMap (J.1 q.1 (Φ.symm (stripForm u q)).1) := by
      rw [(hF _ (hsub q hq).2).2.2]
      exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun w => J.2.1.1 q.1 hs _ w)
        (isUnit_scaling A.diagonal_subset A.metric_mul_I J.2 hs (right_mem_Icc.2 zero_le_one) _).1
    exact (congrArg (fun w : Fin D.d → ℂ => (_ : Fin D.d → ℂ) + w)
      (DFunLike.congr_fun h1 _).symm).trans h
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_bot hu.1 (hgen x W hW)
    refine ⟨R, fun q hq h => ?_⟩
    have h' := hR (show ((q.1, -q.2) : ℝ × ℝ) ∈ halfStrip R from
      ⟨Ioo_subset_Icc_self (hsub q hq).1.1, h⟩)
    simp only [neg_neg] at h'
    exact h'
  · obtain ⟨R, hR⟩ := StripDisc.exists_mapsTo_halfStrip_top hu.1 (hgen y W hW)
    exact ⟨R, fun q hq h => hR ⟨Ioo_subset_Icc_self (hsub q hq).1.1, h⟩⟩

end FurtherProofs.FloerNaturality

end
