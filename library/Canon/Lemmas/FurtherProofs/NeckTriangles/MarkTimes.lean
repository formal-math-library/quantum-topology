/-
A solution of a long neck passes a small disc of the torus only near the times of its centre.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.LogBump
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.ThetaSets
import Canon.Lemmas.FurtherProofs.NeckTriangles.InnerTimes

/-!
# The times in a small disc of the torus

Let the structures of a long neck be `i` at the tuples with a point in a disc of the torus that are
not split.  A solution on the open strip whose edges avoid the disc has then a point in a much
smaller disc with the same centre only near the times at which it passes the centre.

## Main definitions

* `FurtherProofs.NeckTriangles.torusDisc`: a disc of the torus in the model.

## Main results

* `FurtherProofs.NeckTriangles.exists_torusDisc_bump`: a bump of small Dirichlet integral.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.exists_near_disc_time`: the statement.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

/-- The chart of the torus at a point is the translation over the square of half side `π`. -/
theorem chartAt_proj_eq_sub {m w : ℂ} (hw : ‖w - m‖ < Real.pi) :
    AngleTorus.proj w ∈ (chartAt ℂ (AngleTorus.proj m)).source ∧
      chartAt ℂ (AngleTorus.proj m) (AngleTorus.proj w) = w - m := by
  have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)
  have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hw)
  have hmem : w - m ∈ (chartAt ℂ (AngleTorus.proj m)).target := ⟨hre, him⟩
  have hval : (chartAt ℂ (AngleTorus.proj m)).symm (w - m) = AngleTorus.proj w := by
    refine (AngleTorus.chart_symm_apply _ _).trans (congrArg₂ AngleTorus.mk ?_ ?_)
    · exact (Circle.exp_add _ _).symm.trans (by simp)
    · exact (Circle.exp_add _ _).symm.trans (by simp)
  exact ⟨hval ▸ (chartAt ℂ _).map_target hmem, hval ▸ (chartAt ℂ _).right_inv hmem⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The disc of radius `R` about the point of the torus over `m`, in the model. -/
def torusDisc (c : BoundaryCoordinates X 1) (m : ℂ) (R : ℝ) : Set (ModelSurface c) :=
  newMap c '' (AngleTorus.proj '' ball m R)

section Disc

variable {c : BoundaryCoordinates X 1} (hc : (c.coord 0).target = ball 0 4) {m : ℂ} {R : ℝ}
  (hR : 0 < R) (hRπ : R ≤ Real.pi)
  (hcross : ∀ w ∈ ball m R, AngleTorus.proj w ∈ crossNbhd 1)

include hc hR hRπ hcross

/-- The chart of the model at the centre of the disc is the translation over it. -/
theorem chartAt_torusDisc {w : ℂ} (hw : w ∈ ball m R) :
    newMap c (AngleTorus.proj w) ∈ (chartAt ℂ (newMap c (AngleTorus.proj m))).source ∧
      chartAt ℂ (newMap c (AngleTorus.proj m)) (newMap c (AngleTorus.proj w)) = w - m := by
  have hm : AngleTorus.proj m ∉ (torusCoordinates.coord 0).source := fun h =>
    disjoint_left.1 (disjoint_torusCoord_source_crossNbhd (by norm_num)) h
      (hcross m (mem_ball_self hR))
  obtain ⟨h1, h2⟩ := chartAt_proj_eq_sub ((mem_ball_iff_norm.1 hw).trans_le hRπ)
  have hs := (mem_newMap_source_crossNbhd hc (hcross w hw)).1
  rw [chartAt_newMap c hc hm]
  have hinv : (newMap c).symm (newMap c (AngleTorus.proj w)) = AngleTorus.proj w :=
    (newMap c).left_inv hs
  refine ⟨⟨(newMap c).map_source hs, ?_⟩, ?_⟩
  · show (newMap c).symm (newMap c (AngleTorus.proj w)) ∈ (chartAt ℂ (AngleTorus.proj m)).source
    rwa [hinv]
  · show chartAt ℂ _ ((newMap c).symm (newMap c (AngleTorus.proj w))) = _
    rw [hinv, h2]

/-- The disc is open, and its image in the chart is the disc about zero. -/
theorem isOpen_torusDisc : IsOpen (torusDisc c m R) ∧
    torusDisc c m R ⊆ (chartAt ℂ (newMap c (AngleTorus.proj m))).source ∧
    chartAt ℂ (newMap c (AngleTorus.proj m)) '' torusDisc c m R = ball 0 R := by
  set φ := chartAt ℂ (newMap c (AngleTorus.proj m)) with hφ
  have key := fun w (hw : w ∈ ball m R) => chartAt_torusDisc hc hR hRπ hcross hw
  have hsub : torusDisc c m R ⊆ φ.source := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact (key w hw).1
  have himage : φ '' torusDisc c m R = ball 0 R := by
    ext ζ
    constructor
    · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      rw [(key w hw).2, mem_ball_zero_iff]
      exact mem_ball_iff_norm.1 hw
    · intro hζ
      have hw : m + ζ ∈ ball m R := by
        rwa [mem_ball_iff_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
      exact ⟨_, ⟨_, ⟨_, hw, rfl⟩, rfl⟩, (key _ hw).2.trans (add_sub_cancel_left _ _)⟩
  refine ⟨?_, hsub, himage⟩
  have hback : φ.symm '' (φ '' torusDisc c m R) = torusDisc c m R :=
    φ.toPartialEquiv.symm_image_image_of_subset_source hsub
  rw [← hback, himage]
  refine φ.isOpen_image_symm_of_subset_target isOpen_ball ?_
  rw [← himage]
  rintro _ ⟨p, hp, rfl⟩
  exact φ.map_source (hsub hp)

end Disc

/-- **A bump about a small disc of the torus.**  It is supported in the disc of radius `R`, at least
one on that of radius `ρ`, and has in the chart at the centre Dirichlet integral at most
`C / log (R / ρ)`. -/
theorem exists_torusDisc_bump : ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : BoundaryCoordinates X 1),
    (c.coord 0).target = ball 0 4 → ∀ (m : ℂ) (ρ R : ℝ), 0 < ρ → ρ < R → R ≤ Real.pi →
    (∀ w ∈ ball m R, AngleTorus.proj w ∈ crossNbhd 1) →
    ∃ ψ : ModelSurface c → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ ∧ (∀ p, 0 ≤ ψ p) ∧
      tsupport ψ ⊆ torusDisc c m R ∧
      (∀ w ∈ closedBall m ρ, 1 ≤ ψ (newMap c (AngleTorus.proj w))) ∧
      ∫⁻ y in chartAt ℂ (newMap c (AngleTorus.proj m)) '' torusDisc c m R,
        ENNReal.ofReal (sqGrad (ψ ∘ (chartAt ℂ (newMap c (AngleTorus.proj m))).symm) y) ≤
          ENNReal.ofReal (C / Real.log (R / ρ)) := by
  obtain ⟨C, hC, hdisc⟩ := exists_disc_logBump
  refine ⟨C, hC, fun c hc m ρ R hρ hρR hRπ hcross => ?_⟩
  have hR := hρ.trans hρR
  obtain ⟨g, hgs, hg01, hg1, hg0, hgI⟩ := hdisc 0 ρ R hρ hρR
  obtain ⟨hU, hUc, hUi⟩ := isOpen_torusDisc hc hR hRπ hcross
  have hsR : √(ρ * R) < R := by
    rw [Real.sqrt_lt' hR, sq]
    exact mul_lt_mul_of_pos_right hρR hR
  have hsupp : tsupport g ⊆ closedBall 0 (√(ρ * R)) := closure_minimal (fun ζ hζ => by
    by_contra h
    rw [mem_closedBall_zero_iff, not_le] at h
    exact hζ (hg0 ζ (by rw [sub_zero]; exact h.le))) isClosed_closedBall
  obtain ⟨ψ, hψs, hψ0, hψU, hψv, hψI⟩ := exists_bump_of_chart
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (newMap c (AngleTorus.proj m))) hU hUc
    hgs (fun ζ => (hg01 ζ).1)
    ((isCompact_closedBall (0 : ℂ) _).of_isClosed_subset (isClosed_tsupport g) hsupp)
    (hsupp.trans (hUi ▸ closedBall_subset_ball hsR))
  refine ⟨ψ, hψs, hψ0, hψU, fun w hw => ?_, hψI.trans hgI⟩
  obtain ⟨h1, h2⟩ := chartAt_torusDisc hc hR hRπ hcross (closedBall_subset_ball hρR hw)
  rw [hψv _ h1, h2, hg1 _ (by rw [sub_zero]; exact mem_closedBall_iff_norm.1 hw)]

section Times

variable [CompactSpace X] [Nonempty X] {d : ℕ} {c₀ c : BoundaryCoordinates X 1} {B t : ℝ}
  {β : ℂ → ℝ} {K : ℝ≥0} {χ : AngleTorus → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℝ × ℝ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℝ × ℝ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
  {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)}

omit [CompactSpace X] in
/-- **The structures near a disc of the torus.**  If a structure of a long neck is `i` at the tuples
with a point in an open set inside that are not split, it is `i` on the tuples with a further point
inside or one in the band. -/
theorem IsNeckStructure.eq_I_of_mem_crowdedTuples
    {J : ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {J' : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
      TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
    (hJ : IsNeckStructure c₀ K χ t c β g J J') {U : Set (ModelSurface c)}
    (hI : ∀ y ∉ splitTuples c c₀ t d, (∃ p ∈ points y, p ∈ U) →
      ∀ ξ : Fin (d + 1) → ℂ, J' y ξ = Complex.I • ξ)
    {y : SymmetricProductSpace (ModelSurface c) (d + 1)} (hy : y ∈ crowdedTuples c c₀ t d U)
    (ξ : Fin (d + 1) → ℂ) : J' y ξ = Complex.I • ξ := by
  classical
  rcases hy.2 with h2 | ⟨a, ha, hab⟩
  · refine hI y (fun hs => ?_) hy.1 ξ
    have h1 := ((mem_splitChart_target_iff _ _ _).1 hs).2
    exact absurd (h2.trans_eq (by convert h1)) (by norm_num)
  · exact hJ.eq_I_band y ⟨a, ha, Or.inr hab⟩ ξ

/-- **The times in a small disc of the torus.**  Every time with a point in the small disc is within
`δ` of a time at which its centre is passed. -/
theorem IsNeckCoordinate.exists_near_disc_time [CompactSpace (ModelSurface c)]
    (hC : IsNeckCoordinate c₀ B t c β)
    (hJ : ∀ z ∈ Pinch.openStrip, IsNeckStructure c₀ K χ t c β g (J z) (J' z))
    (hvc : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ))
    (hv : IsStripSolution univ univ J' Pinch.openStrip v)
    (hsq : ∀ z ∈ Pinch.openStrip, ∀ ξ : Fin (d + 1) → ℂ, J' z (v z) (J' z (v z) ξ) = -ξ)
    (hdiag : {z ∈ Pinch.openStrip | ¬ (points (v z)).Nodup}.Countable)
    {m : ℂ} {ρ R : ℝ} (hR : 0 < R) (hRπ : R ≤ Real.pi) (hρ : 0 < ρ) (hρR : ρ < R)
    (hcross : ∀ w ∈ ball m R, AngleTorus.proj w ∈ crossNbhd 1)
    (hI : ∀ z ∈ Pinch.openStrip, ∀ y ∉ splitTuples c c₀ t d,
      (∃ p ∈ points y, p ∈ torusDisc c m R) → ∀ ξ : Fin (d + 1) → ℂ, J' z y ξ = Complex.I • ξ)
    (hedge : ∀ s : ℝ, (∀ p ∈ points (v (0, s)), p ∉ torusDisc c m R) ∧
      ∀ p ∈ points (v (1, s)), p ∉ torusDisc c m R) {k : ℕ}
    (hcount : ∀ p ∈ torusDisc c m R, {z ∈ Pinch.openStrip | p ∈ points (v z)}.Finite ∧
      {z ∈ Pinch.openStrip | p ∈ points (v z)}.ncard ≤ k)
    {ψ : ModelSurface c → ℝ} (hψ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ ψ) (hψ0 : ∀ p, 0 ≤ ψ p)
    (hψU : tsupport ψ ⊆ torusDisc c m R)
    (hψ1 : ∀ w ∈ closedBall m ρ, 1 ≤ ψ (newMap c (AngleTorus.proj w))) {I δ : ℝ} (hI0 : 0 ≤ I)
    (hIψ : ∫⁻ y in chartAt ℂ (newMap c (AngleTorus.proj m)) '' torusDisc c m R,
        ENNReal.ofReal (sqGrad (ψ ∘ (chartAt ℂ (newMap c (AngleTorus.proj m))).symm) y) ≤
          ENNReal.ofReal I)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hIδ : 16 * ((d + 1 : ℕ) * k * I) < δ)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) {w : ℂ} (hw : w ∈ closedBall m ρ)
    (hzw : newMap c (AngleTorus.proj w) ∈ points (v z)) :
    ∃ w ∈ Pinch.openStrip, newMap c (AngleTorus.proj m) ∈ points (v w) ∧ dist z w ≤ δ := by
  set e := Complex.equivRealProdCLM with he
  set U := torusDisc c m R with hU
  obtain ⟨hUo, hUc, -⟩ := isOpen_torusDisc hC.shrunk.target hR hRπ hcross
  have hnew : ∀ w ∈ ball m R, AngleTorus.proj w ∈ (newMap c).source := fun w hw =>
    (mem_newMap_source_crossNbhd hC.shrunk.target (hcross w hw)).1
  have hUi : U ⊆ innerSide c c₀ (t ^ 3) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact Or.inl ((newMap c).map_source (hnew w hw))
  have hO : IsOpen (e ⁻¹' Pinch.openStrip) :=
    (isOpen_Ioo.prod isOpen_univ).preimage e.continuous
  have hsub := closedBall_subset_ball (x := m) hρR
  refine exists_near_time_of_component hvc hv hdiag (isOpen_crowdedTuples hUo)
    (fun z hz x hx ξ => (hJ z hz).eq_I_of_mem_crowdedTuples (hI z hz) hx ξ)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (newMap c (AngleTorus.proj m))) hUo hUc
    (fun z hz h => (hC.mem_crowdedTuples_or_mem_splitTuples hUi h).imp_right fun hs => ?_)
    hedge hcount hψ hψ0 hψU hI0 hIψ hδ hδ₁ hIδ
    (P := newMap c '' (AngleTorus.proj '' closedBall m ρ)) ?_ ?_
    (mem_image_of_mem _ (mem_image_of_mem _ (mem_closedBall_self hρ.le))) hz
    ⟨_, hzw, mem_image_of_mem _ (mem_image_of_mem _ hw)⟩
  · have hz' : e.symm z ∈ e ⁻¹' Pinch.openStrip := by rwa [mem_preimage, e.apply_symm_apply]
    refine isSingleComponent_innerPoint (K := K) (χ := χ) (β := β) (g' := g)
      (J := fun w => J (e w)) (J' := fun w => J' (e w)) ?_ ?_
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (newMap c (AngleTorus.proj m))) hUo
      hUi hUc ?_
    · filter_upwards [hO.mem_nhds hz'] with w hw
      exact ⟨hJ _ hw, solvesAt_of_isStripSolution hv ⟨hw, hw⟩ fun ξ => hsq _ hw ξ⟩
    · rwa [Function.comp_apply, e.apply_symm_apply]
    · rwa [Function.comp_apply, e.apply_symm_apply]
  · rw [image_image]
    exact (convex_closedBall m ρ).isPreconnected.image _ ((newMap c).continuousOn.comp
      AngleTorus.continuous_proj.continuousOn fun w hw => hnew w (hsub hw))
  · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hψ1 w hw

end Times

end FurtherProofs.NeckTriangles

end
