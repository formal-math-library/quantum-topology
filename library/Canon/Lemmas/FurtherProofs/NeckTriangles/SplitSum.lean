/-
The sum in the torus at the tuples of a long neck that split, for one structure.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.NeckSum
import Canon.Lemmas.FurtherProofs.NeckTriangles.NeckStructure

/-!
# The sum at split tuples

At a tuple with one point inside `‖ζ‖ < t ^ 3` and the others outside, the sum in the torus is the
pinch of the point inside.  When it is off the disc at the puncture that point is a point of the
torus, and the derivative of the sum turns the structure of the neck into `i`.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckCoordinate.mem_newMap_target_of_sum`: the point of the torus.
* `FurtherProofs.NeckTriangles.IsNeckStructure.sum_intertwines`: the derivative of the sum.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c₀ c : BoundaryCoordinates X 1} {B t : ℝ} {β : ℂ → ℝ}

section Coordinate

variable (hC : IsNeckCoordinate c₀ B t c β)
include hC

omit [RiemannSurface X] in
/-- The radii of a long neck are in order. -/
theorem IsNeckCoordinate.radii : 4 * t ^ 20 ≤ t ^ 15 ∧ t ^ 15 ≤ t ^ 5 ∧ 2 * t ^ 5 ≤ t ^ 4 ∧
    t ^ 4 < t ^ 3 ∧ t ^ 3 < 1 / 8 := by
  have h0 := hC.pos
  have h2 := hC.lt_half
  have h1 : t < 1 := h2.trans_le (by norm_num)
  refine ⟨?_, pow_le_pow_of_le_one h0.le h1.le (by norm_num), ?_,
    pow_lt_pow_right_of_lt_one₀ h0 h1 (by norm_num), ?_⟩
  · have h : t ^ 5 ≤ 1 / 4 := by
      calc t ^ 5 ≤ t ^ 2 := pow_le_pow_of_le_one h0.le h1.le (by norm_num)
        _ ≤ 1 / 4 := by nlinarith
    nlinarith [pow_pos h0 15]
  · nlinarith [pow_pos h0 4]
  · calc t ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ h2 h0.le (by norm_num)
      _ = 1 / 8 := by norm_num

omit [RiemannSurface X] in
/-- The factor is small against the radius of the cut-off. -/
theorem IsNeckCoordinate.four_mul_le : 4 * t ^ 20 ≤ t ^ 5 :=
  hC.radii.1.trans hC.radii.2.1

omit [RiemannSurface X] in
/-- The factor is small against the radius `t ^ 3`. -/
theorem IsNeckCoordinate.four_mul_le_cube : 4 * t ^ 20 ≤ t ^ 3 := by
  linarith [hC.four_mul_le, hC.radii.2.2.1, hC.radii.2.2.2.1, pow_pos hC.pos 5]

omit [RiemannSurface X] in
/-- The factor is small. -/
theorem IsNeckCoordinate.four_mul_le_one : 4 * t ^ 20 ≤ 1 := by
  linarith [hC.four_mul_le_cube, hC.radii.2.2.2.2]

/-- The pinch is smooth. -/
theorem IsNeckCoordinate.contMDiff_pinch :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (pinchMap c (neckFunction c₀ β (t ^ 20))) :=
  (hC.shrunk.isPinchFunction hC.cutoff hC.four_mul_le).contMDiff

variable [CompactSpace X]

/-- The outer piece lies outside the cut-off. -/
theorem IsNeckCoordinate.two_mul_le_of_mem_outerPiece {a : X}
    (ha : a ∈ (outerPiece c c₀ (t ^ 3)).source) (ha₀ : a ∈ (c₀.coord 0).source) :
    2 * t ^ 5 < ‖c₀.coord 0 a‖ := by
  obtain ⟨-, -, h3, h4, h5⟩ := hC.radii
  by_contra hle
  exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube (h5.trans_le (by norm_num))).1 ha
    ⟨ha₀, ((not_lt.1 hle).trans h3).trans h4.le⟩

/-- A point of the outer piece is pinched to the centre. -/
theorem IsNeckCoordinate.pinch_outer {a : X} (ha : a ∈ (outerPiece c c₀ (t ^ 3)).source) :
    pinchMap c (neckFunction c₀ β (t ^ 20)) (oldMap c a) = torusCenter :=
  hC.shrunk.pinchMap_eq_center hC.cutoff hC.four_mul_le ha.1
    fun h => (hC.two_mul_le_of_mem_outerPiece ha h).le

variable {d : ℕ}

/-- **The sum of a split tuple** is the pinch of the point inside. -/
theorem IsNeckCoordinate.torusSum_split {p : SymmetricProductSpace X d × ModelSurface c}
    (hp : p ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
      (disjoint_outerPiece_innerSide c c₀ _)).source) :
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))
        (splitChart (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
          (disjoint_outerPiece_innerSide c c₀ _) p) =
      pinchMap c (neckFunction c₀ β (t ^ 20)) p.2 := by
  obtain ⟨x, e⟩ := p
  obtain ⟨q, rfl⟩ := mk_surjective x
  rw [splitChart_apply, show SymmetricProductSpace.map (outerPiece c c₀ (t ^ 3))
      (SymmetricProductSpace.mk q) = SymmetricProductSpace.mk (outerPiece c c₀ (t ^ 3) ∘ q)
    from SymmetricProductSpace.ext (by
      rw [points_map, points_mk, points_mk, Multiset.map_coe, List.map_ofFn]),
    appendPoint_mk, torusSum_eq_of_forall_eq (k := 0) fun j hj => ?_, Fin.cons_zero]
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hj
  rw [Fin.cons_succ]
  exact hC.pinch_outer (((mem_splitChart_source _ _ _).1 hp).1 _ (mem_points_mk.2 ⟨i, rfl⟩))

/-- **Off the puncture the point inside is a point of the torus.** -/
theorem IsNeckCoordinate.mem_newMap_target_of_sum
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
      (disjoint_outerPiece_innerSide c c₀ _)).target)
    (hsum : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3) :
    ((splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
      (disjoint_outerPiece_innerSide c c₀ _)).symm y).2 ∈ (newMap c).target := by
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3))
    (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _)
  by_contra h
  refine hsum (image_mono (closedBall_subset_closedBall (show (1 / 4 : ℝ) ≤ 3 by norm_num)) ?_)
  rw [← Φ.right_inv hy, hC.torusSum_split (Φ.map_target hy)]
  exact hC.shrunk.pinchMap_mem_closedBall hC.cutoff hC.four_mul_le h

end Coordinate

/-- **The derivative of the sum turns the structure into `i`**, where it is off the puncture. -/
theorem IsNeckStructure.sum_intertwines [CompactSpace X] [Nonempty X] {d : ℕ} {K : ℝ≥0}
    {χ : AngleTorus → ℝ}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    {J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hJ : IsNeckStructure c₀ K χ t c β g J J') (hC : IsNeckCoordinate c₀ B t c β)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)}
    (hy : y ∈ (splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
      (disjoint_outerPiece_innerSide c c₀ _)).target)
    (hsum : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∉
      (torusCoordinates.coord 0).symm '' closedBall 0 3) :
    MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
        (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))) y ∧
      ∀ v : Fin (d + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
            (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))) y (J' y v) =
          Complex.I * (show ℂ from mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ)
            (torusSum (pinchMap c (neckFunction c₀ β (t ^ 20)))) y v) := by
  set π' := pinchMap c (neckFunction c₀ β (t ^ 20)) with hπ'
  set f := outerPiece c c₀ (t ^ 3) with hf
  set hW := isOpen_innerSide c c₀ (t ^ 3)
  set hd := disjoint_outerPiece_innerSide c c₀ (t ^ 3)
  set Φ := splitChart (d := d) f hW hd with hΦ
  have hfc : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source :=
    (contMDiffOn_oldMap c).1.mono fun x hx => hx.1
  have hfc' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target :=
    (contMDiffOn_oldMap c).2.mono fun x hx => hx.2
  have hp := Φ.map_target hy
  have hnew := hC.mem_newMap_target_of_sum hy hsum
  set p := Φ.symm y with hpdef
  have hyp : Φ p = y := Φ.right_inv hy
  obtain ⟨hsrc, -⟩ := (mem_splitChart_source f hW hd).1 hp
  -- the sum is holomorphic at the tuple
  have hhol : MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (torusSum π') y := by
    refine mdifferentiableAt_torusSum fun a ha => ?_
    refine hC.shrunk.eventually_mdifferentiableAt_pinchMap hC.cutoff hC.four_mul_le
      fun b hb hba hb₀ => ?_
    rw [← hyp, hΦ, coe_splitChart, points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at ha
    rcases ha with rfl | ⟨x, hx, rfl⟩
    · exact Or.inl ((hC.shrunk.norm_lt_of_mem_newMap_target hb (hba ▸ hnew)).2.trans_le
        hC.four_mul_le)
    · obtain rfl := (oldMap c).injOn hb (hsrc _ hx).1 hba
      exact Or.inr (hC.two_mul_le_of_mem_outerPiece (hsrc _ hx) hb₀)
  have hreal : MDifferentiableAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum π') y := by
    have hc := hhol.hasMFDerivAt
    set L : (Fin (d + 1) → ℂ) →L[ℂ] ℂ :=
      mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) (torusSum π') y
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ) y
        (torusSum π')) L (Set.range 𝓘(ℂ, Fin (d + 1) → ℂ))
        (extChartAt 𝓘(ℂ, Fin (d + 1) → ℂ) y y) := hc.2
    have hr : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum π') y
        (L.restrictScalars ℝ) := ⟨hc.1, h2.restrictScalars ℝ⟩
    exact hr.mdifferentiableAt
  refine ⟨hreal, fun v => ?_⟩
  have hsplit : J' y v = splitPath f hW hd (torusFunction c χ) (fun _ => J) 0 y v :=
    hJ.eq_split y hy v
  set u := splitDerivInv f hW hd y v with hu
  have hv : splitDeriv f hW hd p u = v := by
    have h := (splitDeriv_inverse f hW hd hfc hfc' hp).2 v
    rwa [hyp] at h
  -- the composite with the splitting is the pinch of the second factor
  have hΦd : MDifferentiableAt ((𝓘(ℝ, Fin d → ℂ)).prod 𝓘(ℝ, ℂ))
      𝓘(ℝ, Fin (d + 1) → ℂ) Φ p :=
    ((contMDiffOn_splitChart f hW hd hfc hfc').contMDiffAt
      (Φ.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hπd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π' p.2 :=
    (hC.contMDiff_pinch p.2).mdifferentiableAt (by simp)
  have hcomp : ∀ w : (Fin d → ℂ) × ℂ,
      mfderiv 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, ℂ) (torusSum π') y (splitDeriv f hW hd p w) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π' p.2 w.2 := fun w => by
    have hev : torusSum π' ∘ Φ =ᶠ[𝓝 p] π' ∘ Prod.snd := by
      filter_upwards [Φ.open_source.mem_nhds hp] with q hq using hC.torusSum_split hq
    have h1 := mfderiv_comp p (g := torusSum π') (hyp.symm ▸ hreal) hΦd
    have h2 := mfderiv_comp p (g := π') (f := Prod.snd) hπd
      (mdifferentiableAt_snd (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, ℂ)))
    rw [hev.mfderiv_eq, h2, mfderiv_snd, hyp] at h1
    exact (DFunLike.congr_fun h1 w).symm
  have hnear : ∀ᶠ x in 𝓝 p.2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) π' x :=
    hC.shrunk.eventually_mdifferentiableAt_pinchMap hC.cutoff hC.four_mul_le
      fun b hb hba _ => Or.inl
        ((hC.shrunk.norm_lt_of_mem_newMap_target hb (hba ▸ hnew)).2.trans_le hC.four_mul_le)
  rw [hsplit]
  conv_lhs => rw [← hv]
  conv_rhs => rw [← hv]
  have happ := splitPath_apply f hW hd hfc hfc' (χ := torusFunction c χ) (J := fun _ => J) 0
    (x := p.1) (e := p.2) hp u.1 u.2
  have hyp' : splitChart f hW hd (p.1, p.2) = y := hyp
  rw [hyp'] at happ
  refine (congrArg _ happ).trans ((hcomp _).trans ?_)
  refine Eq.trans ?_ (congrArg (Complex.I * ·) (hcomp u).symm)
  exact mfderiv_smul_I_of_mdifferentiableAt hnear.self_of_nhds u.2

end FurtherProofs.NeckTriangles

end
