/-
The sum in the torus at the tuples of a long neck that split.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.NeckGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPathSum

/-!
# The sum at split tuples

At a tuple with one point inside `‖ζ‖ < t ^ 3` and the others outside, the sum in the torus is the
pinch of the point inside.  When it is off the disc at the puncture that point is a point of the
torus, the sum is holomorphic, and it turns the path into `i`, as the path is there a product with
`i` in the point of the torus.

## Main results

* `FloerAnalysis.Stab.IsNeckModel.mem_newMap_target_of_sum`: the point of the torus.
* `FloerAnalysis.Stab.IsNeckModel.sum_intertwines`: the derivative of the sum.
* `FloerAnalysis.Stab.IsNeckModel.notMem_neckBand_of_split`: no other point in a band.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- The disc at the puncture avoids the neighbourhoods of the cross of width below two. -/
theorem notMem_punctureDisc_of_mem_crossNbhd {η : ℝ} (hη : η ≤ 2) {e : AngleTorus}
    (he : e ∈ crossNbhd η) : e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 3 := by
  rintro ⟨w, hw, rfl⟩
  exact disjoint_left.1 (disjoint_torusCoord_source_crossNbhd hη)
    ((torusCoordinates.coord 0).map_target
      (torusCoordinates_target ▸ closedBall_subset_ball (by norm_num) hw)) he

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}
  {S : StabSetup D A J}
  {B : ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
  {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}
  {β : ℂ → ℝ} {A' : AnalyticData (modelDiagram D c hc hdis)}
  {J' : MinusContinuation.DiagramPath (modelDiagram D c hc hdis)}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hM : IsNeckModel S B K χ O t c hc hdis β A' J' Θ)

include hM

/-- The radii of a long neck are in order. -/
theorem IsNeckModel.radii : 4 * t ^ 20 ≤ t ^ 15 ∧ t ^ 15 ≤ t ^ 5 ∧ 2 * t ^ 5 ≤ t ^ 4 ∧
    t ^ 4 ≤ t ^ 3 ∧ t ^ 3 < 1 / 8 := by
  have h0 := hM.pos
  have h2 := hM.lt_half
  have h1 : t ≤ 1 := by linarith
  refine ⟨?_, pow_le_pow_of_le_one h0.le h1 (by norm_num), ?_,
    pow_le_pow_of_le_one h0.le h1 (by norm_num), ?_⟩
  · have h : t ^ 5 ≤ 1 / 4 := by
      calc t ^ 5 ≤ t ^ 2 := pow_le_pow_of_le_one h0.le h1 (by norm_num)
        _ ≤ 1 / 4 := by nlinarith
    nlinarith [pow_pos h0 15]
  · nlinarith [pow_pos h0 4]
  · calc t ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 h0.le (by norm_num)
      _ = 1 / 8 := by norm_num

/-- The factor is small against the radius of the cut-off. -/
theorem IsNeckModel.four_mul_le : 4 * t ^ 20 ≤ t ^ 5 :=
  hM.radii.1.trans hM.radii.2.1

/-- The pinch is smooth. -/
theorem IsNeckModel.contMDiff_pinch :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pinchMap c (neckFunction S.coord β (t ^ 20))) :=
  (hM.shrunk.isPinchFunction hM.cutoff hM.four_mul_le).contMDiff

/-- The outer piece lies outside the cut-off. -/
theorem IsNeckModel.two_mul_le_of_mem_outerPiece {a : D.Surface}
    (ha : a ∈ (outerPiece c S.coord (t ^ 3)).source) (ha₀ : a ∈ (S.coord.coord 0).source) :
    2 * t ^ 5 < ‖S.coord.coord 0 a‖ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hM.radii
  by_contra hle
  exact (hM.shrunk.mem_outerPiece_source (by linarith [hM.four_mul_le, pow_pos hM.pos 5])
    (by linarith)).1 ha ⟨ha₀, by linarith⟩

/-- A point of the outer piece is pinched to the centre. -/
theorem IsNeckModel.pinch_outer {a : D.Surface}
    (ha : a ∈ (outerPiece c S.coord (t ^ 3)).source) :
    pinchMap c (neckFunction S.coord β (t ^ 20)) (oldMap c a) = torusCenter :=
  hM.shrunk.pinchMap_eq_center hM.cutoff hM.four_mul_le ha.1
    fun h => (hM.two_mul_le_of_mem_outerPiece ha h).le

/-- **The sum of a split tuple** is the pinch of the point inside. -/
theorem IsNeckModel.torusSum_split
    {p : SymmetricProductSpace D.Surface D.d × ModelSurface c}
    (hp : p ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).source) :
    torusSum (pinchMap c (neckFunction S.coord β (t ^ 20)))
        (splitChart (outerPiece c S.coord (t ^ 3)) (isOpen_innerSide c S.coord (t ^ 3))
          (disjoint_outerPiece_innerSide c S.coord _) p) =
      pinchMap c (neckFunction S.coord β (t ^ 20)) p.2 := by
  obtain ⟨x, e⟩ := p
  obtain ⟨q, rfl⟩ := mk_surjective x
  rw [splitChart_apply, show SymmetricProductSpace.map (outerPiece c S.coord (t ^ 3))
      (SymmetricProductSpace.mk q) = SymmetricProductSpace.mk (outerPiece c S.coord (t ^ 3) ∘ q)
    from SymmetricProductSpace.ext (by
      rw [points_map, points_mk, points_mk, Multiset.map_coe, List.map_ofFn]),
    appendPoint_mk, torusSum_eq_of_forall_eq (k := 0) fun j hj => ?_, Fin.cons_zero]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
  rw [Fin.cons_succ]
  exact hM.pinch_outer (((mem_splitChart_source _ _ _).1 hp).1 _ (mem_points_mk.2 ⟨i, rfl⟩))

/-- **Off the puncture the point inside is a point of the torus.** -/
theorem IsNeckModel.mem_newMap_target_of_sum
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).target)
    (hsum : torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3) :
    ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).symm y).2 ∈ (newMap c).target := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _)
  by_contra h
  refine hsum (image_mono (closedBall_subset_closedBall (show (1 / 4 : ℝ) ≤ 3 by norm_num)) ?_)
  rw [← Φ.right_inv hy, hM.torusSum_split (Φ.map_target hy)]
  exact hM.shrunk.pinchMap_mem_closedBall hM.cutoff hM.four_mul_le h

/-- **The derivative of the sum turns the path into `i`**, where it is off the puncture. -/
theorem IsNeckModel.sum_intertwines {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).target)
    (hsum : torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3) :
    MDifferentiableAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ)
        (torusSum (pinchMap c (neckFunction S.coord β (t ^ 20)))) y ∧
      ∀ v : Fin (D.d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ)
            (torusSum (pinchMap c (neckFunction S.coord β (t ^ 20)))) y (J' s y v) =
          Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ)
            (torusSum (pinchMap c (neckFunction S.coord β (t ^ 20)))) y v) := by
  set π' := pinchMap c (neckFunction S.coord β (t ^ 20)) with hπ'
  set f := outerPiece c S.coord (t ^ 3) with hf
  set hW := isOpen_innerSide c S.coord (t ^ 3)
  set hd := disjoint_outerPiece_innerSide c S.coord (t ^ 3)
  set Φ := splitChart (d := D.d) f hW hd with hΦ
  have hfc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source :=
    (contMDiffOn_oldMap c).1.mono fun x hx => hx.1
  have hfc' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target :=
    (contMDiffOn_oldMap c).2.mono fun x hx => hx.2
  have hp := Φ.map_target hy
  have hnew := hM.mem_newMap_target_of_sum hy hsum
  set p := Φ.symm y with hpdef
  have hyp : Φ p = y := Φ.right_inv hy
  obtain ⟨hsrc, -⟩ := (mem_splitChart_source f hW hd).1 hp
  -- the sum is holomorphic at the tuple
  have hhol : MDifferentiableAt 𝓘(ℂ, Fin (D.d + 1) → ℂ) 𝓘(ℂ) (torusSum π') y := by
    refine mdifferentiableAt_torusSum fun a ha => ?_
    refine hM.shrunk.eventually_mdifferentiableAt_pinchMap hM.cutoff hM.four_mul_le
      fun b hb hba hb₀ => ?_
    rw [← hyp, hΦ, coe_splitChart, points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at ha
    rcases ha with rfl | ⟨x, hx, rfl⟩
    · exact Or.inl ((hM.shrunk.norm_lt_of_mem_newMap_target hb (hba ▸ hnew)).2.trans_le
        hM.four_mul_le)
    · obtain rfl := (oldMap c).injOn hb (hsrc _ hx).1 hba
      exact Or.inr (hM.two_mul_le_of_mem_outerPiece (hsrc _ hx) hb₀)
  have hreal : MDifferentiableAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum π') y := by
    have hc := hhol.hasMFDerivAt
    set L : (Fin (D.d + 1) → ℂ) →L[ℂ] ℂ :=
      mfderiv 𝓘(ℂ, Fin (D.d + 1) → ℂ) 𝓘(ℂ) (torusSum π') y
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin (D.d + 1) → ℂ) 𝓘(ℂ) y
        (torusSum π')) L (Set.range 𝓘(ℂ, Fin (D.d + 1) → ℂ))
        (extChartAt 𝓘(ℂ, Fin (D.d + 1) → ℂ) y y) := hc.2
    have hr : HasMFDerivAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum π') y
        (L.restrictScalars ℝ) := ⟨hc.1, h2.restrictScalars ℝ⟩
    exact hr.mdifferentiableAt
  refine ⟨hreal, fun v => ?_⟩
  have hsplit : J' s y v = splitPath f hW hd (torusFunction c χ) J s y v :=
    hM.eq_split s hs y hy v
  set u := splitDerivInv f hW hd y v with hu
  have hv : splitDeriv f hW hd p u = v := by
    have h := (splitDeriv_inverse f hW hd hfc hfc' hp).2 v
    rwa [hyp] at h
  -- the composite with the splitting is the pinch of the second factor
  have hΦd : MDifferentiableAt ((𝓘(ℝ, Fin D.d → ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin (D.d + 1) → ℂ) Φ p :=
    ((contMDiffOn_splitChart f hW hd hfc hfc').contMDiffAt
      (Φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hπd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π' p.2 :=
    (hM.contMDiff_pinch p.2).mdifferentiableAt (by simp)
  have hcomp : ∀ w : (Fin D.d → ℂ) × ℂ,
      mfderiv 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum π') y (splitDeriv f hW hd p w) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π' p.2 w.2 := fun w => by
    have hev : torusSum π' ∘ Φ =ᶠ[𝓝 p] π' ∘ Prod.snd := by
      filter_upwards [Φ.open_source.mem_nhds hp] with q hq using hM.torusSum_split hq
    have h1 := mfderiv_comp p (g := torusSum π') (hyp.symm ▸ hreal) hΦd
    have h2 := mfderiv_comp p (g := π') (f := Prod.snd) hπd
      (mdifferentiableAt_snd (I := 𝓘(ℝ, Fin D.d → ℂ)) (I' := 𝓘(ℝ, ℂ)))
    rw [hev.mfderiv_eq, h2, mfderiv_snd, hyp] at h1
    exact (DFunLike.congr_fun h1 w).symm
  have hnear : ∀ᶠ x in 𝓝 p.2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π' x :=
    hM.shrunk.eventually_mdifferentiableAt_pinchMap hM.cutoff hM.four_mul_le
      fun b hb hba _ => Or.inl
        ((hM.shrunk.norm_lt_of_mem_newMap_target hb (hba ▸ hnew)).2.trans_le hM.four_mul_le)
  rw [hsplit]
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hv]
  have happ := splitPath_apply f hW hd hfc hfc' (χ := torusFunction c χ) (J := J) s
    (x := p.1) (e := p.2) hp u.1 u.2
  have hyp' : splitChart f hW hd (p.1, p.2) = y := hyp
  rw [hyp'] at happ
  refine (congrArg _ happ).trans ((hcomp _).trans ?_)
  refine Eq.trans ?_ (congrArg (Complex.I * ·) (hcomp u).symm)
  exact mfderiv_smul_I_of_mdifferentiableAt hnear.self_of_nhds u.2

/-- **The points in a band.**  If the point inside is a point of the torus and the others are
outside the radius `r`, none is in a band below `r`. -/
theorem IsNeckModel.notMem_neckBand_of_split {a r : ℝ} (ha : 4 * t ^ 20 ≤ a)
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ (splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).target)
    (hsum : torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3)
    (hout : ∀ x ∈ points ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
        (isOpen_innerSide c S.coord (t ^ 3))
        (disjoint_outerPiece_innerSide c S.coord _)).symm y).1,
      x ∈ (S.coord.coord 0).source → r ≤ ‖S.coord.coord 0 x‖) :
    ∀ z ∈ points y, z ∉ neckBand c S.coord a r := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _) with hΦ
  have hnew := hM.mem_newMap_target_of_sum hy hsum
  intro z hz hband
  rw [← Φ.right_inv hy, hΦ, coe_splitChart, points_gluePoint, Multiset.mem_cons,
    Multiset.mem_map] at hz
  obtain ⟨b, ⟨hb, hb₀, hlo, hhi⟩, hbz⟩ := hband
  rcases hz with rfl | ⟨x, hx, rfl⟩
  · linarith [(hM.shrunk.norm_lt_of_mem_newMap_target hb (hbz ▸ hnew)).2]
  · obtain rfl := (oldMap c).injOn hb
      (((mem_splitChart_source _ _ _).1 (Φ.map_target hy)).1 x hx).1 hbz
    linarith [hout b hx hb₀]

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
