import Canon.Bridge.Proofs.Heegaard.CurveSystem
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerTheory.BorderedPairing.ChartTransfer
import Canon.Lemmas.Links3.HeegaardDiagram.TwoChain

/-!
# Regions, 2-chains and their boundaries

Some proofs use their own systems of curves `Canon.Floer.Heegaard.CurveSystem`, with regions,
chains, multiplicities, corner sums and boundaries.  They are compared with the official ones.

## Main results

* `Published3.Links.HeegaardChain.crossings_eq`: the intersection points are the same.
* `Published3.Links.HeegaardChain.regionEquiv`: the regions correspond.
* `Published3.Links.HeegaardChain.chainHom`: the official 2-chains are the chains of the proofs with
  finitely many non-zero coefficients; for finitely many regions these are all, `chainEquiv`.
* `Published3.Links.HeegaardChain.mult_chainHom`: the multiplicities are equal.
* `Published3.Links.HeegaardChain.cornerSum_eq_four_mul_pointMeasureAt`: the corner sum is four
  times the point measure.
* `Published3.Links.HeegaardChain.alphaVertexBoundary_chainHom`: the boundaries of the part of the
  boundary on the `α`-curves are equal.
-/

open Set Function Topology Metric FloerAnalysis FloerAnalysis.CornerChart
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.HeegaardChain

open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem HeegaardDiagram

/-- **Intersection points.** The crossings of a system of curves are the official intersection
points of its two families. -/
theorem crossings_eq {S : Type*} {m k : ℕ} (H : CurveSystem S m k) :
    H.crossings = intersectionPoints H.alpha H.beta :=
  rfl

variable {S : Type*} [TopologicalSpace S] {m k : ℕ} (H : CurveSystem S m k)

/-- **Regions.** The regions of a system of curves are the official regions of its two families. -/
def regionEquiv : H.Region ≃ HeegaardDiagram.Region H.alpha H.beta :=
  Equiv.ofBijective (fun R => ⟨H.regionSet R, by
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    exact ⟨y, hy, (regionSet_mk hy).symm⟩⟩) <| by
  constructor
  · intro R R' h
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    have h' : H.regionSet (ConnectedComponents.mk ⟨y, hy⟩) = H.regionSet R' :=
      congrArg Subtype.val h
    have hy' : y ∈ H.regionSet R' := h' ▸ ⟨⟨y, hy⟩, rfl, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hy'
    exact hz
  · rintro ⟨_, y, hy, rfl⟩
    exact ⟨ConnectedComponents.mk ⟨y, hy⟩, Subtype.ext (regionSet_mk hy)⟩

/-- A region of a system of curves and the official region have the same points. -/
theorem coe_regionEquiv (R : H.Region) : (regionEquiv H R : Set S) = H.regionSet R :=
  rfl

/-- A 2-chain of the official kind, as a chain of the proofs. -/
def chainHom : TwoChain H.alpha H.beta →+ H.Chain where
  toFun φ R := φ (regionEquiv H R)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Different 2-chains are different chains. -/
theorem chainHom_injective : Injective (chainHom H) := fun φ ψ h =>
  Finsupp.ext fun R => by
    obtain ⟨R, rfl⟩ := (regionEquiv H).surjective R
    exact congrFun h R

/-- **2-chains.** The official 2-chains are the chains of the proofs with finitely many non-zero
coefficients. -/
theorem range_chainHom : range (chainHom H) = {φ | (support φ).Finite} := by
  ext φ
  constructor
  · rintro ⟨ψ, rfl⟩
    exact ψ.hasFiniteSupport.preimage (regionEquiv H).injective.injOn
  · intro h
    refine ⟨Finsupp.ofSupportFinite (φ ∘ (regionEquiv H).symm)
      (h.preimage (regionEquiv H).symm.injective.injOn), funext fun R => ?_⟩
    exact congrArg φ ((regionEquiv H).symm_apply_apply R)

/-- When there are finitely many regions, as on every Heegaard diagram, the official 2-chains are
the chains of the proofs. -/
def chainEquiv [Finite H.Region] : TwoChain H.alpha H.beta ≃+ H.Chain :=
  AddEquiv.ofBijective (chainHom H) ⟨chainHom_injective H, range_eq_univ.1 <| by
    rw [range_chainHom]
    exact eq_univ_of_forall fun φ => toFinite _⟩

variable {H}

/-- **Multiplicities.** The coefficient of a chain at a point is the official local multiplicity. -/
theorem mult_chainHom (φ : TwoChain H.alpha H.beta) (z : S) :
    H.mult (chainHom H φ) z = φ.multiplicity z := by
  by_cases hz : z ∈ H.complement
  · rw [mult, dif_pos hz]
    exact (φ.multiplicity_of_mem _ (⟨_, rfl, rfl⟩ :
      z ∈ H.regionSet (ConnectedComponents.mk ⟨z, hz⟩))).symm
  · rw [mult, dif_neg hz]
    exact (φ.multiplicity_of_notMem hz).symm

/-- The shrinking of the plane onto the unit disc has the identity as its derivative at the
centre. -/
theorem hasFDerivAt_univUnitBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    HasFDerivAt (OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph E E)
      (ContinuousLinearMap.id ℝ E) 0 := by
  have h : HasFDerivAt (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹)
      (fderiv ℝ (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹) 0) 0 :=
    ((((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun x => by positivity).inv
      fun x => by positivity).differentiable (n := ∞) (by simp) 0).hasFDerivAt
  refine (h.smul (hasFDerivAt_id (0 : E))).congr_fderiv ?_
  ext v
  simp

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Canon.ManifoldOrientation (𝓡 2) S} {p : S}

/-- A crossing chart of the proofs, followed by the shrinking of the plane onto the unit disc of the
complex plane. -/
def discChart (c : H.CrossingChart o p) : OpenPartialHomeomorph S ℂ :=
  c.chart.trans (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.transOpenPartialHomeomorph
    OpenPartialHomeomorph.univUnitBall)

/-- A point with a crossing chart is a crossing. -/
theorem mem_crossings (c : H.CrossingChart o p) : p ∈ H.crossings :=
  ⟨(c.alpha_iff p c.mem_source).2 (by rw [c.apply_eq_zero]; rfl),
    (c.beta_iff p c.mem_source).2 (by rw [c.apply_eq_zero]; rfl)⟩

/-- The chart is defined where the crossing chart is. -/
theorem source_discChart (c : H.CrossingChart o p) : (discChart c).source = c.chart.source := by
  simp [discChart, OpenPartialHomeomorph.univUnitBall]

/-- The chart maps onto the unit disc. -/
theorem target_discChart (c : H.CrossingChart o p) : (discChart c).target = ball 0 1 := by
  simp [discChart, c.target_eq, OpenPartialHomeomorph.univUnitBall]

/-- The coordinates in the disc are those in the plane, times a positive number. -/
theorem exists_discChart_apply (c : H.CrossingChart o p) (x : S) :
    ∃ s : ℝ, 0 < s ∧ (discChart c x).re = s * c.chart x 0 ∧
      (discChart c x).im = s * c.chart x 1 := by
  refine ⟨(√(1 + ‖Complex.orthonormalBasisOneI.repr.symm (c.chart x)‖ ^ 2))⁻¹, by positivity,
    ?_, ?_⟩ <;>
  simp [discChart, OpenPartialHomeomorph.univUnitBall_apply]

/-- The chart is a crossing chart of the official kind. -/
theorem isCrossingChart_discChart (c : H.CrossingChart o p) :
    Manifold3.IsCrossingChart univ (curveUnion H.alpha) (curveUnion H.beta) p
      (onUniv (discChart c)) := by
  refine isCrossingChart_onUniv (target_discChart c) (source_discChart c ▸ c.mem_source)
    (by simp [discChart, c.apply_eq_zero]) fun x hx => ?_
  obtain ⟨s, hs, h0, h1⟩ := exists_discChart_apply c x
  rw [source_discChart] at hx
  exact ⟨(c.alpha_iff x hx).trans (by simp [h1, hs.ne']),
    (c.beta_iff x hx).trans (by simp [h0, hs.ne'])⟩

/-- The inverse of a crossing chart of the proofs keeps the orientation at the centre. -/
theorem preservesAt_symm (c : H.CrossingChart o p) :
    (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.ofOther o) c.chart.symm
      0 := by
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) c.chart p :=
    (contMDiffAt_of_mem_maximalAtlas c.isPositive.1 c.mem_source).mdifferentiableAt (by simp)
  have hd' : MDifferentiableAt (𝓡 2) (𝓡 2) c.chart.symm (c.chart p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas c.isPositive.1
      (c.chart.map_source c.mem_source)).mdifferentiableAt (by simp)
  have h : (Manifold.Orientation.ofOther o).PreservesAt (Manifold.Orientation.euclidean 2) c.chart
      p := by
    refine (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 ?_
    have he : (Manifold.Orientation.euclidean 2).toFun (c.chart p) = Canon.euclideanOrientation 2 :=
      congrArg (fun o => o.orient (c.chart p)) (Manifold.Orientation.toOther_euclidean 2)
    rw [he]
    exact c.isPositive.2 p c.mem_source
  rw [← c.apply_eq_zero]
  refine Manifold.Orientation.PreservesAt.of_comp_right h ?_ hd' hd
  refine (Manifold.Orientation.preservesAt_id _ p).congr_of_eventuallyEq ?_
  filter_upwards [c.chart.open_source.mem_nhds c.mem_source] with y hy
  exact (c.chart.left_inv hy).symm

/-- The chart is positive. -/
theorem isPositiveChart_discChart (c : H.CrossingChart o p) :
    IsPositiveChart (Manifold.Orientation.ofOther o) (onUniv (discChart c)) := by
  set L := Complex.orthonormalBasisOneI.repr.symm with hL
  set f : EuclideanSpace ℝ (Fin 2) → S := fun v => (discChart c).symm (L v) with hf
  set u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    ⇑(OpenPartialHomeomorph.univUnitBall :
      OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) with hu
  have hu0 : u 0 = 0 := OpenPartialHomeomorph.univUnitBall_apply_zero
  have hud : HasFDerivAt u (ContinuousLinearMap.id ℝ _) 0 := hasFDerivAt_univUnitBall
  have hfu : f ∘ u = c.chart.symm := by
    funext v
    have h1 : discChart c (c.chart.symm v) = L (u v) := by
      show OpenPartialHomeomorph.univUnitBall (L (c.chart (c.chart.symm v))) = L (u v)
      rw [c.chart.right_inv (c.mem_target v), hu, OpenPartialHomeomorph.univUnitBall_apply,
        OpenPartialHomeomorph.univUnitBall_apply, map_smul, L.norm_map]
    show (discChart c).symm (L (u v)) = c.chart.symm v
    rw [← h1]
    exact (discChart c).left_inv (source_discChart c ▸ c.symm_mem_source v)
  suffices h : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.ofOther o) f
      (u 0) by rwa [hu0] at h
  have hid : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) u
      0 := by
    have hi := Manifold.Orientation.preservesAt_iff_carriesOrientation.1
      ((Manifold.Orientation.euclidean 2).preservesAt_id (0 : EuclideanSpace ℝ (Fin 2)))
    refine Manifold.Orientation.preservesAt_iff_carriesOrientation.2 ?_
    rw [mfderiv_eq_fderiv, hud.fderiv, show u 0 = id 0 from hu0]
    rwa [mfderiv_id] at hi
  refine Manifold.Orientation.PreservesAt.of_comp_right hid (hfu ▸ preservesAt_symm c) ?_
    hud.differentiableAt.mdifferentiableAt
  have hs : DifferentiableAt ℝ (OpenPartialHomeomorph.univUnitBall :
      OpenPartialHomeomorph ℂ ℂ).symm (L (u 0)) :=
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := 1)).contDiffAt
      (isOpen_ball.mem_nhds (by simp [hu0]))).differentiableAt one_ne_zero
  let w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    L.symm ((OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ).symm (L v))
  have hw : DifferentiableAt ℝ w (u 0) :=
    L.symm.differentiableAt.comp _ (hs.comp _ L.differentiableAt)
  exact MDifferentiableAt.comp (g := c.chart.symm) (f := w) (u 0)
    ((contMDiffAt_symm_of_mem_maximalAtlas c.isPositive.1 (c.mem_target _)).mdifferentiableAt
      (by simp)) hw.mdifferentiableAt

/-- The value of a chain in a quarter of the chart is its coefficient in the quadrant. -/
theorem multiplicity_quadrantPoint (c : H.CrossingChart o p) (φ : TwoChain H.alpha H.beta)
    (j : Fin 4) : φ.multiplicity (quadrantPoint (onUniv (discChart c)) j) =
      H.quadrantMult o c (chainHom H φ) j := by
  set z : ℂ := (1 + Complex.I) / 2 * Complex.I ^ (j : ℕ) with hz
  have hzj : z.re * quadrant j 0 = 1 / 2 ∧ z.im * quadrant j 1 = 1 / 2 := by
    fin_cases j <;> norm_num [hz, quadrant, pow_succ]
  have hmem : z ∈ (discChart c).target :=
    target_discChart c ▸ mem_ball_zero_iff.2 (middle_mem_sector j).1
  have hx := (discChart c).map_target hmem
  obtain ⟨s, hs, h0, h1⟩ := exists_discChart_apply c ((discChart c).symm z)
  rw [(discChart c).right_inv hmem] at h0 h1
  rw [← mult_chainHom, ← c.mult_symm_eq_quadrantMult (v := c.chart ((discChart c).symm z)) _ ?_,
    c.chart.left_inv (source_discChart c ▸ hx)]
  · rfl
  · rw [h0, h1, mul_assoc, mul_assoc] at hzj
    exact ⟨pos_of_mul_pos_right (hzj.1 ▸ by norm_num) hs.le,
      pos_of_mul_pos_right (hzj.2 ▸ by norm_num) hs.le⟩

/-- **Corner sums.** On a transverse system the corner sum of a chain at a point is four times the
official point measure of its domain. -/
theorem cornerSum_eq_four_mul_pointMeasureAt (hH : H.IsTransverse o) (φ : TwoChain H.alpha H.beta)
    (p : S) : (H.cornerSum o (chainHom H φ) p : ℚ) =
      4 * pointMeasureAt H.alpha H.beta φ.multiplicity p := by
  by_cases hp : p ∈ H.crossings
  · obtain ⟨c⟩ := hH p hp
    rw [FloerTheory.BorderedPairing.pointMeasureAt_eq_sum rfl rfl φ.multiplicity_const
      (isCrossingChart_discChart c), cornerSum_eq c, mul_div_cancel₀ _ four_ne_zero]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => (multiplicity_quadrantPoint c φ j).symm)
  · rw [cornerSum, dif_neg fun h => hp (mem_crossings h.some), pointMeasureAt,
      dif_neg fun h => hp (mem_intersectionPoints_of_isCrossing h), Int.cast_zero, mul_zero]

/-- **Boundaries.** On a transverse system the boundary of the part of `∂φ` on the `α`-curves has
the same coefficient at every point in both senses. -/
theorem alphaVertexBoundary_chainHom (hH : H.IsTransverse o) (φ : TwoChain H.alpha H.beta) (p : S) :
    H.alphaVertexBoundary o (chainHom H φ) p =
      φ.alphaBoundary (Manifold.Orientation.ofOther o) p := by
  by_cases hp : p ∈ H.crossings
  · obtain ⟨c⟩ := hH p hp
    rw [alphaVertexBoundary_eq c, φ.alphaBoundary_eq (isCrossingChart_discChart c)
      (isPositiveChart_discChart c), alternatingSum]
    have h := fun j : Fin 4 => multiplicity_quadrantPoint c φ j
    linear_combination h 0 - h 1 + h 2 - h 3
  · rw [alphaVertexBoundary, dif_neg fun h => hp (mem_crossings h.some),
      φ.alphaBoundary_of_not_isCrossing fun h => hp (mem_intersectionPoints_of_isCrossing h)]

end Published3.Links.HeegaardChain
