/-
The regions of the disc about and away from the crossings of a low triangle.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LiftHolomorphic
import Canon.Lemmas.FurtherProofs.NeckTriangles.DiscValues
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkCutoffs
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.InnerRegion
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.OuterTriangle

/-!
# The regions of a low triangle

Away from finitely many discs, on whose circles its tuples are outer ones, a bounded low triangle is
split with sum near the cross, so it lies in the image of the map from the product with the torus.
In a disc on whose circle the outer parts are near a crossing tuple and the sums near a point that
is off the marked ones, it lies there too.

## Main results

* `FurtherProofs.NeckTriangles.NeckTriangle.IsBounded.mem_target_outside`: away from the
  crossings.
* `FurtherProofs.NeckTriangles.NeckTriangle.IsBounded.mem_target_inside`: near the crossings.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The area of a function of the disc is at most its Dirichlet integral in a chart. -/
theorem lintegral_abs_det_ball_le (F : ℂ → ℂ) {r : ℂ} (hr : ‖r‖ = 1) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal |(fderiv ℝ F z).det| ≤
      ∫⁻ p in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength (cornerForm r F) p) := by
  have hform : cornerForm r F ∘ Complex.equivRealProdCLM = F ∘ discChart r := funext fun w => by
    simp [cornerForm, Complex.equivRealProdCLM_apply, Complex.re_add_im]
  rw [lintegral_ball_eq_discChart hr,
    ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _ Pinch.openStrip]
  refine (setLIntegral_mono_ae' (isOpen_Ioo.preimage Complex.continuous_re).measurableSet
    (Eventually.of_forall fun w hw => ?_)).trans (lintegral_mono_set (preimage_openStrip.ge))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (abs_det_comp_equivRealProd_le (cornerForm r F) w))
  rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _), hform]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hF : DifferentiableAt ℝ F (discChart r w)
  · rw [fderiv_comp w hF
      ((hasDerivAt_discChart hr hw).hasFDerivAt.restrictScalars ℝ).differentiableAt,
      ((hasDerivAt_discChart hr hw).hasFDerivAt.restrictScalars ℝ).fderiv,
      ← abs_det_toSpanSingleton, mul_comm, ← abs_mul]
    exact (congrArg abs (LinearMap.det_comp _ _)).ge
  · rw [fderiv_zero_of_not_differentiableAt hF]
    simp [ContinuousLinearMap.det]

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

namespace NeckTriangle

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {x : D.Generator 0 1}
  {y : D.Generator 1 2} {v : D.Generator 0 2} (X : NeckTriangle S B C O ρ t x y v)

/-- The triangle is continuous. -/
theorem continuousOn : ContinuousOn (diskExtension X.u) (closedBall 0 1) :=
  MultiplicityUnique.continuousOn_diskExtension X.u

/-- It solves the equation. -/
theorem solvesAt {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    SolvesAt (X.family z) (diskExtension X.u) z :=
  ⟨(X.mem.2.2.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp),
    X.mem.2.2.2 z hz⟩

variable {X} {k M : ℕ} {δ : ℝ} (hX : X.IsBounded k M δ)

include hX

/-- The sum has a lift of little area. -/
theorem IsBounded.exists_lift_of_little_area : ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧
    (∀ z ∈ closedBall (0 : ℂ) 1, AngleTorus.proj (F z) = X.sum z) ∧
    ∀ Q ⊆ closedBall (0 : ℂ) 1, ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ F w).det| <
      ENNReal.ofReal (Real.pi / 4) := by
  obtain ⟨F, hF⟩ := hX.exists_lift
  refine ⟨F, hF.continuousOn, hF.proj_eq, fun Q hQ => ?_⟩
  have hsub : interior Q ⊆ ball 0 1 :=
    (interior_mono hQ).trans (interior_closedBall _ one_ne_zero).le
  refine ((lintegral_mono_set hsub).trans ((lintegral_abs_det_ball_le F norm_one).trans
    (hF.dirichlet_le 1 (Or.inl rfl)))).trans_lt ((ENNReal.ofReal_lt_ofReal_iff ?_).2 ?_)
  · positivity
  · linarith [Real.pi_gt_three]

/-- **Away from the crossings** a bounded triangle lies in the image of `Θ`. -/
theorem IsBounded.mem_target_outside (hT : T.IsThin) {A : Set ℂ} (hA : A.Finite) {s r : ℝ}
    (hr₃ : t ^ 3 < r) (hr : r ≤ 2)
    (hsph : ∀ a ∈ A, ∀ z ∈ sphere a s,
      IsOuterNeckTuple X.c S.coord X.β t r (diskExtension X.u z))
    {q : ModelSurface X.c} (hq : q ∈ neckBand X.c S.coord (t ^ 4) r)
    (hnone : ∀ z ∈ closedBall (0 : ℂ) 1, (∀ a ∈ A, s ≤ dist z a) →
      q ∉ points (diskExtension X.u z)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1)
    (hzA : ∀ a ∈ A, s ≤ dist z a) : diskExtension X.u z ∈ X.Θ.target := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hC := X.isNeckTriple.toIsNeckCoordinate
  obtain ⟨F, hFc, hF, harea⟩ := hX.exists_lift_of_little_area
  set Q : Set ℂ := closedBall 0 1 \ ⋃ a ∈ A, ball a s with hQ
  have hmem : ∀ p, p ∈ Q ↔ p ∈ closedBall (0 : ℂ) 1 ∧ ∀ a ∈ A, s ≤ dist p a := fun p => by
    simp [hQ]
  have hQ1 : Q ⊆ closedBall 0 1 := sdiff_subset
  have hball : ∀ p ∈ interior Q, p ∈ ball (0 : ℂ) 1 := fun p hp =>
    (interior_closedBall (0 : ℂ) one_ne_zero).le (interior_mono hQ1 hp)
  have hbd : ∀ p ∈ Q, p ∉ interior Q →
      IsOuterNeckTuple X.c S.coord X.β t r (diskExtension X.u p) := by
    intro p hp hpi
    obtain ⟨hp1, hpA⟩ := (hmem p).1 hp
    by_cases hp1' : ‖p‖ = 1
    · exact (X.isEdgeTuple_iUnion hp1').isOuterNeckTuple hC hT.iUnion_subset
    by_contra hcon
    exact hpi (mem_interior.2 ⟨ball 0 1 ∩ ⋂ a ∈ A, {p | s < dist p a}, fun w hw => (hmem w).2
      ⟨ball_subset_closedBall hw.1, fun a ha => (mem_iInter₂.1 hw.2 a ha).le⟩,
      isOpen_ball.inter (hA.isOpen_biInter fun a _ =>
        isOpen_lt continuous_const (continuous_id.dist continuous_const)),
      mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hp1).lt_of_ne hp1'), mem_iInter₂.2 fun a ha =>
        (hpA a ha).lt_of_ne fun h => hcon (hsph a ha p (mem_sphere.2 h.symm))⟩)
  obtain ⟨h1, h2⟩ := hC.split_and_near_outside
    ((isCompact_closedBall 0 1).diff (isOpen_biUnion fun a _ => isOpen_ball))
    (fun p hp => (X.isNeckTriple.structure_ball (hball p hp)).toIsNeckStructure)
    (X.continuousOn.mono hQ1) (fun p hp => X.solvesAt (hball p hp)) hr₃ hr hbd hq
    (fun p hp => hnone p (hQ1 hp) ((hmem p).1 hp).2) (hFc.mono hQ1) (fun p hp => hF p (hQ1 hp))
    (harea Q hQ1) ((hmem z).2 ⟨hz, hzA⟩)
  exact X.isNeckTriple.mem_target_one _ h1 (crossNbhd_mono (by norm_num) h2)

/-- **Near the crossings** a bounded triangle lies in the image of `Θ`. -/
theorem IsBounded.mem_target_inside {a : ℂ} {s r : ℝ} (hs : 0 < s)
    (has : closedBall a s ⊆ ball (0 : ℂ) 1) {W : Set (SymmetricProductSpace D.Surface D.d)}
    {L : Set D.Surface} (hR : IsCrossingRegion S.coord O W L)
    (hsph : ∀ z ∈ sphere a s, IsOuterNeckTuple X.c S.coord X.β t r (diskExtension X.u z) ∧
      X.outer z ∈ W)
    {q : ModelSurface X.c} (hq : q ∈ neckBand X.c S.coord (1 / 2) (3 / 2))
    (hnone : ∀ z ∈ closedBall a s, q ∉ points (diskExtension X.u z)) {w : ℂ} {η : ℝ} (hη : η ≤ 1)
    (hw : ∀ y ∈ closedBall w η, AngleTorus.proj y ∉ markDiscs T.mark (2 * T.radius))
    (hsum : ∀ z ∈ sphere a s, X.sum z ∈ AngleTorus.proj '' closedBall w η) {z : ℂ}
    (hz : z ∈ closedBall a s) : diskExtension X.u z ∈ X.Θ.target := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hC := X.isNeckTriple.toIsNeckCoordinate
  obtain ⟨τ, -, hfam⟩ := X.isNeckTriple.family
  obtain ⟨F, hFc, hF, harea⟩ := hX.exists_lift_of_little_area
  have hQ1 : closedBall a s ⊆ closedBall 0 1 := has.trans ball_subset_closedBall
  have hint : interior (closedBall a s) = ball a s := interior_closedBall a hs.ne'
  have hball : ∀ p ∈ interior (closedBall a s), p ∈ ball (0 : ℂ) 1 := fun p hp =>
    has (interior_subset hp)
  have hbd : ∀ p ∈ closedBall a s, p ∉ interior (closedBall a s) →
      IsOuterNeckTuple X.c S.coord X.β t r (diskExtension X.u p) ∧ X.outer p ∈ W :=
    fun p hp hpi => hsph p (mem_sphere.2 (le_antisymm hp (not_lt.1 fun h => hpi (hint ▸ h))))
  have hJ := fun p hp => (X.isNeckTriple.structure_ball (hball p hp)).toIsNeckStructure
  have hσ := fun p hp => (X.isNeckTriple.structure_ball (hball p hp)).sum_holomorphic
  have hQ := isCompact_closedBall a s
  have hvc := X.continuousOn.mono hQ1
  have hv := fun p hp => X.solvesAt (hball p hp)
  have hrep : {p ∈ interior (closedBall a s) | ¬ (points (diskExtension X.u p)).Nodup}.Finite :=
    (finite_setOf_not_nodup_triangle X.data hfam X.mem).subset fun p hp => ⟨hball p hp.1, hp.2⟩
  have hN : markDiscs T.mark (2 * T.radius) ⊆ crossNbhd (3 / 4) :=
    T.markDiscs_subset.trans (crossNbhd_mono (by norm_num))
  have hnear := fun p hp => hC.near_inside hbd hR hQ hJ hvc hv hq hnone
    (union_subset subset_union_right (hN.trans subset_union_left)) hσ hrep (hFc.mono hQ1)
    (fun p hp => hF p (hQ1 hp)) (harea _ hQ1) (z := p) hp
  refine X.isNeckTriple.mem_target_two _ (hC.countP_inside hbd hR hQ hJ hvc hv hq hnone hz).1
    (hC.map_oldRetract_inside hbd hR hQ hJ hvc hv hq hnone hz)
    ⟨crossNbhd_mono (by norm_num) (hnear z hz), ?_⟩
  have hclosed := (isCompact_markDiscs T.mark (2 * T.radius)).isClosed
  have h := proj_notMem_of_sphere hs hη hclosed hw (hFc.mono hQ1)
    (fun p hp => hF p (hQ1 (sphere_subset_closedBall hp)) ▸ hsum p hp) (fun p hp hpN => ?_) hz
  · rwa [hF z (hQ1 hz)] at h
  have hpQ := ball_subset_closedBall hp
  refine Complex.analyticAt_iff_eventually_differentiableAt.2
    (hC.eventually_differentiableAt_inside hbd hR hQ hJ hvc hv hq hnone hσ hrep (hFc.mono hQ1)
      (fun p hp => hF p (hQ1 hp))
      (((isOpen_crossNbhd 2).inter hclosed.isOpen_compl).preimage AngleTorus.continuous_proj)
      (fun y hy h => h.elim (notMem_punctureDisc_of_mem_crossNbhd le_rfl hy.1) hy.2) (hint ▸ hp)
      ⟨?_, hpN⟩)
  rw [hF p (hQ1 hpQ)]
  exact crossNbhd_mono (by norm_num) (hnear p hpQ)

end NeckTriangle

end FurtherProofs.NeckTriangles

end
