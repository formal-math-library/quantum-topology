/-
A disc of a long neck in a small square about one of its crossings.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.DivisorIsolated
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.NeckBoundsStrip
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.CrossAvoidance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.CrossingPoints
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.Proofs.NeckEdges

/-!
# Near the crossings

Let a disc of the path have on the boundary of a small square outer tuples whose old points are in
the region of a crossing tuple, and let one point of the band `1/2 < ‖ζ‖ < 3/2` be missed in the
square.  Then the band is missed there, two points are inside `‖ζ‖ < 1`, and the others avoid the
connected set of the region, so they stay near the crossing tuple; the sum is holomorphic off the
puncture and of small Dirichlet integral, so it stays near the cross.  Hence the disc is in the
image of `Θ` on the square.

## Main results

* `FloerAnalysis.Stab.IsNeckModel.notMem_band_inside`: the band is missed.
* `FloerAnalysis.Stab.IsNeckModel.countP_inside`: two points are inside.
* `FloerAnalysis.Stab.IsNeckModel.notMem_image_inside`: the connected set is missed.
* `FloerAnalysis.Stab.IsNeckModel.mem_target_inside`: the statement.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery

/-- A map of tuples that turns the structure of a solution into `i` gives, in the complex
coordinate, a map that satisfies the Cauchy–Riemann equations. -/
theorem planeDeriv_comp_eq_smul {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d d' : ℕ} {T₀ T₁ : Set (SymmetricProductSpace S d)}
    {J : ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {L' : Set (ℝ × ℝ)} {v : ℝ × ℝ → SymmetricProductSpace S d}
    (hv : IsStripSolution T₀ T₁ J L' v) 
    {g : SymmetricProductSpace S d → SymmetricProductSpace S' d'}
    {w : ℂ} (hw : Complex.equivRealProdCLM w ∈ L' ∩ Ioo (0 : ℝ) 1 ×ˢ univ)
    (hJ : ∀ a, J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w))
      (J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) a) = -a)
    (hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) g
      (v (Complex.equivRealProdCLM w)))
    (hgJ : ∀ a : Fin d → ℂ,
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) g (v (Complex.equivRealProdCLM w))
          (J (Complex.equivRealProdCLM w) (v (Complex.equivRealProdCLM w)) a) =
        Complex.I • (show Fin d' → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) g
          (v (Complex.equivRealProdCLM w)) a)) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d' → ℂ) (fun z => g (v (Complex.equivRealProdCLM z))) w ∧
      FloerAnalysis.planeDeriv (fun z => g (v (Complex.equivRealProdCLM z))) w Complex.I =
        Complex.I • FloerAnalysis.planeDeriv (fun z => g (v (Complex.equivRealProdCLM z))) w 1 := by
  set e := Complex.equivRealProdCLM with he
  obtain ⟨hd, -⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv hw
  have hed : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) e w := e.differentiableAt.mdifferentiableAt
  have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (e w) :=
    ((hv.contMDiffOn _ ⟨hw.1, prod_mono Ioo_subset_Icc_self Subset.rfl hw.2⟩).contMDiffAt
      (inter_mem (hv.isOpen.mem_nhds hw.1) (mem_of_superset
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw.2)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)))).mdifferentiableAt (by simp)
  have hfd : ∀ a : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w a =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (e w) (e a) := fun a => by
    rw [mfderiv_comp w hvd hed, mfderiv_eq_fderiv, ContinuousLinearEquiv.fderiv]
    rfl
  have hI : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w Complex.I =
      J (e w) (v (e w)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w (1 : ℂ)) := by
    rw [hfd, hfd, show e (1 : ℂ) = ((1 : ℝ), (0 : ℝ)) by simp [he],
      show e Complex.I = ((0 : ℝ), (1 : ℝ)) by simp [he]]
    exact eq_apply_of_add_apply_eq_zero (J (e w) _) hJ (hv.equation _ hw)
  have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d' → ℂ) (g ∘ (v ∘ e)) w := hg.comp w hd
  refine ⟨hcomp, ?_⟩
  have hval : ∀ a : ℂ, FloerAnalysis.planeDeriv (fun z => g (v (e z))) w a =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d' → ℂ) g (v (e w))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (v ∘ e) w a) := fun a => by
    show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d' → ℂ) (g ∘ (v ∘ e)) w a = _
    rw [mfderiv_comp w hg hd]
    rfl
  rw [hval, hval, hI]
  exact hgJ _

/-- The sides of larger circles of the neck are larger. -/
theorem innerSide_subset_innerSide {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {c c₀ : BoundaryCoordinates X 1} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    innerSide c c₀ ρ₁ ⊆ innerSide c c₀ ρ₂ :=
  union_subset_union_right _ (image_mono (inter_subset_inter_right _
    (inter_subset_inter_right _ (preimage_mono (ball_subset_ball h)))))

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

/-- The factor is small against the radius `t ^ 3`. -/
theorem IsNeckModel.four_mul_le_cube : 4 * t ^ 20 ≤ t ^ 3 := by
  linarith [hM.four_mul_le, hM.radii.2.2.1, hM.radii.2.2.2.1, pow_pos hM.pos 5]

/-- A point that is not in the band `1/2 < ‖ζ‖ < 3/2` is off the circle of radius one. -/
theorem IsNeckModel.notMem_frontier_of_notMem_band {a : ModelSurface c}
    (ha : a ∉ neckBand c S.coord (1 / 2) (3 / 2)) : a ∉ frontier (innerSide c S.coord 1) := by
  intro hfr
  obtain ⟨b, ⟨hb, hb₀, hb1⟩, rfl⟩ :=
    hM.shrunk.frontier_innerSide hM.four_mul_le_one (by norm_num) hfr
  rw [mem_preimage, mem_sphere_zero_iff_norm] at hb1
  exact ha ((oldMap_mem_neckBand_iff hb).2 ⟨hb₀, by linarith, by linarith⟩)

variable {x y : (modelDiagram D c hc hdis).Generator}
  {φ : WhitneyClass (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (modelDiagram D c hc hdis).d → ℂ) J'
    (torus (range ∘ (modelDiagram D c hc hdis).lower))
    (torus (range ∘ (modelDiagram D c hc hdis).upper)) x.1 y.1 φ)
  {W : Set (SymmetricProductSpace D.Surface D.d)} {L : Set D.Surface}
  {a : ℝ × ℝ} {ρ r : ℝ} (hρ : 0 < ρ)
  (hball : closedBall a ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))
  (hsph : ∀ z ∈ sphere a ρ, IsOuterTuple c S.coord β t r (stripForm u z) ∧
    ((splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
      (isOpen_innerSide c S.coord (t ^ 3))
      (disjoint_outerPiece_innerSide c S.coord _)).symm (stripForm u z)).1 ∈ W)

open Classical in
include hsph in
/-- The points of a tuple on the boundary: one inside `‖ζ‖ < t ^ 3`, the others those of a tuple
of the region. -/
theorem IsNeckModel.exists_points_sphere {z : ℝ × ℝ} (hz : z ∈ sphere a ρ) :
    ∃ (b : ModelSurface c) (w : SymmetricProductSpace D.Surface D.d),
      b ∈ innerSide c S.coord (t ^ 3) ∧ w ∈ W ∧
      (∀ p ∈ points w, p ∈ (oldMap c).source ∧
        ¬ (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ ≤ t ^ 3)) ∧
      points (stripForm u z) = b ::ₘ (points w).map (oldMap c) := by
  obtain ⟨hout, hW⟩ := hsph z hz
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _) with hΦ
  obtain ⟨hsrc, hin⟩ := (mem_splitChart_source _ _ _).1 (Φ.map_target hout.split)
  refine ⟨(Φ.symm (stripForm u z)).2, _, hin, hW, fun p hp => ⟨(hsrc p hp).1, ?_⟩, ?_⟩
  · exact (hM.shrunk.mem_outerPiece_source hM.four_mul_le_cube
      (by linarith [hM.radii.2.2.2.2])).1 (hsrc p hp)
  · conv_lhs => rw [← Φ.right_inv hout.split]
    rw [hΦ, coe_splitChart, points_gluePoint]
    rfl

open scoped Classical

variable
  (hWp : ∀ x ∈ W, (points x).countP (· ∈ coordDisc S.coord 1) = 1 ∧
    ∀ p ∈ points x, (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ < 1 / 4) ∨
      (p ∉ L ∧ ¬ (p ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 p‖ ≤ 3)))

include hsph hWp

/-- On the boundary no point is in the band `1/2 < ‖ζ‖ < 3/2`. -/
theorem IsNeckModel.notMem_band_sphere {z : ℝ × ℝ} (hz : z ∈ sphere a ρ) {p : ModelSurface c}
    (hp : p ∈ points (stripForm u z)) : p ∉ neckBand c S.coord (1 / 2) (3 / 2) := by
  obtain ⟨b, w, hb, hw, hwo, hpts⟩ := hM.exists_points_sphere hsph hz
  rw [hpts, Multiset.mem_cons, Multiset.mem_map] at hp
  rintro ⟨q, ⟨hq, hq₀, hlo, hhi⟩, hqp⟩
  rcases hp with rfl | ⟨q', hq', rfl⟩
  · have h := (hM.shrunk.oldMap_mem_innerSide_iff hM.four_mul_le_cube hq).1 (hqp ▸ hb)
    linarith [h.2, hM.radii.2.2.2.2]
  · obtain rfl := (oldMap c).injOn hq (hwo q' hq').1 hqp
    rcases (hWp w hw).2 q hq' with h | h
    · linarith [h.2]
    · exact h.2 ⟨hq₀, by linarith⟩

include hu hρ hball

variable {q : ModelSurface c} (hq : q ∈ neckBand c S.coord (1 / 2) (3 / 2))
  (hnone : ∀ z ∈ closedBall a ρ, q ∉ points (stripForm u z))

include hq hnone

/-- **The band is missed on the square** when one of its points is. -/
theorem IsNeckModel.notMem_band_inside {z : ℝ × ℝ} (hz : z ∈ closedBall a ρ)
    {p : ModelSurface c} (hp : p ∈ points (stripForm u z)) :
    p ∉ neckBand c S.coord (1 / 2) (3 / 2) := by
  intro hpb
  have hv : IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ (stripForm u) :=
    (exists_strip_facts A' hM.isPath hu).1
  set e := Complex.equivRealProdCLM with he
  set Qc : Set ℂ := e.toHomeomorph ⁻¹' closedBall a ρ with hQc
  have hintc : interior Qc = e.toHomeomorph ⁻¹' ball a ρ := by
    rw [hQc, ← e.toHomeomorph.preimage_interior, interior_closedBall a hρ.ne']
  have hband : neckBand c S.coord (1 / 2) (3 / 2) ⊆ neckBand c S.coord (t ^ 4) 2 := by
    rintro _ ⟨b, ⟨hb, hb₀, h1, h2⟩, rfl⟩
    exact (oldMap_mem_neckBand_iff hb).2
      ⟨hb₀, by linarith [hM.radii.2.2.2.1, hM.radii.2.2.2.2], by linarith⟩
  set V : Set (SymmetricProductSpace (modelDiagram D c hc hdis).Surface
    (modelDiagram D c hc hdis).d) := {y | ∃ b ∈ points y, b ∈ neckBand c S.coord (t ^ 4) 2}
  set v : ℂ → SymmetricProductSpace (modelDiagram D c hc hdis).Surface
    (modelDiagram D c hc hdis).d := fun w => stripForm u (e w) with hvdef
  obtain ⟨w, hw, hqw⟩ := Bubble.forall_exists_mem_points
    (S := (modelDiagram D c hc hdis).Surface) (f := v) (Q := Qc)
    (P := neckBand c S.coord (1 / 2) (3 / 2)) (O := V)
    (e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    (hM.shrunk.isPreconnected_neckBand
      (by linarith [hM.four_mul_le_cube, hM.radii.2.2.2.2, pow_pos hM.pos 20]) (by norm_num))
    (Bubble.isOpen_setOf_exists_mem (S := (modelDiagram D c hc hdis).Surface)
      (isOpen_neckBand _ _))
    ((hv.contMDiffOn.continuousOn.mono fun w hw =>
      ⟨mem_univ w, prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw)⟩).comp
      e.continuous.continuousOn fun w hw => hw)
    (fun b hb w hw hbw => by
      have hwi : e w ∈ ball a ρ := (mem_closedBall.1 hw).lt_of_ne fun h =>
        hM.notMem_band_sphere hsph hWp (mem_sphere.2 h) hbw hb
      refine ⟨hintc ▸ hwi, ⟨b, hbw, hband hb⟩, ?_⟩
      have hfin := (hM.isolated_band_times hu (hband hb)).preimage e.injective.injOn
      filter_upwards [nhdsWithin_le_nhds
          ((hfin.subset (sdiff_subset (t := {w}))).isClosed.compl_mem_nhds (x := w) (by simp)),
        self_mem_nhdsWithin (a := w),
        nhdsWithin_le_nhds ((isOpen_ball.preimage e.continuous).mem_nhds hwi)]
        with w' h1 h2 h3 h4
      exact h1 ⟨⟨hball (ball_subset_closedBall h3), h4⟩, h2⟩)
    (fun w hw => by
      rw [hintc] at hw
      have hwT := hball (ball_subset_closedBall hw)
      obtain ⟨hd, hCR⟩ := Bubble.mdifferentiableAt_comp_equivRealProd hv (w := w)
        ⟨mem_univ _, hwT⟩
      exact ⟨hd, fun ⟨b, hb, hbb⟩ => hCR fun ξ => hM.eq_I_band _
        (Ioo_subset_Icc_self hwT.1) _ ⟨b, hb, Or.inr hbb⟩ ξ⟩)
    hpb (z₁ := e.symm z) (show e (e.symm z) ∈ closedBall a ρ by rwa [e.apply_symm_apply])
    (by simp only [hvdef]; rwa [e.apply_symm_apply]) q hq
  rw [hintc] at hw
  exact hnone _ (ball_subset_closedBall hw) hqw

/-- **Two points are inside** `‖ζ‖ < 1`, and none is on the circle. -/
theorem IsNeckModel.countP_inside {z : ℝ × ℝ} (hz : z ∈ closedBall a ρ) :
    (points (stripForm u z)).countP (· ∈ innerSide c S.coord 1) = 2 ∧
      ∀ b ∈ points (stripForm u z),
        b ∈ innerSide c S.coord 1 ∪ (closure (innerSide c S.coord 1))ᶜ := by
  have hv : IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ (stripForm u) :=
    (exists_strip_facts A' hM.isPath hu).1
  have hfr : ∀ w ∈ closedBall a ρ, ∀ b ∈ points (stripForm u w),
      b ∉ frontier (innerSide c S.coord 1) := fun w hw b hb =>
    hM.notMem_frontier_of_notMem_band (hM.notMem_band_inside hu hρ hball hsph hWp hq hnone hw hb)
  refine ⟨?_, fun b hb => ?_⟩
  · obtain ⟨z₀, hz₀⟩ : (sphere a ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
    obtain ⟨b, w, hb, hw, hwo, hpts⟩ := hM.exists_points_sphere hsph hz₀
    have hvc : ContinuousOn (fun w => (stripForm u w : SymmetricProductSpace (ModelSurface c)
        (D.d + 1))) (closedBall a ρ) :=
      hv.contMDiffOn.continuousOn.mono fun w hw =>
        ⟨mem_univ w, prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw)⟩
    refine (countP_eq_of_isPreconnected (S := ModelSurface c) (convex_closedBall a ρ).isPreconnected
      hvc
      (isOpen_innerSide c S.coord 1) hfr hz (sphere_subset_closedBall hz₀)).trans ?_
    rw [hpts, Multiset.countP_cons_of_pos _
        (innerSide_subset_innerSide (by linarith [hM.radii.2.2.2.2]) hb), Multiset.countP_map,
      ← Multiset.countP_eq_card_filter]
    rw [Multiset.countP_congr (p' := (· ∈ coordDisc S.coord 1)) rfl fun p hp => propext ?_,
      (hWp w hw).1]
    rw [hM.shrunk.oldMap_mem_innerSide_iff hM.four_mul_le_one (hwo p hp).1]
    exact and_congr Iff.rfl mem_ball_zero_iff.symm
  · by_cases hbi : b ∈ innerSide c S.coord 1
    · exact Or.inl hbi
    · refine Or.inr fun hcl => hfr z hz b hb ?_
      rw [(isOpen_innerSide c S.coord 1).frontier_eq]
      exact ⟨hcl, hbi⟩

variable (hL : IsPreconnected L)
  (hL₁ : ∀ b ∈ L, ¬ (b ∈ (S.coord.coord 0).source ∧ ‖S.coord.coord 0 b‖ ≤ 1))
  (hL₂ : ∃ b ∈ L, b ∈ (S.coord.coord 0).source ∧ 1 < ‖S.coord.coord 0 b‖ ∧
    ‖S.coord.coord 0 b‖ < 3 / 2)

include hL hL₁ hL₂

/-- **The connected set of the region is missed.** -/
theorem IsNeckModel.notMem_image_inside {z : ℝ × ℝ} (hz : z ∈ closedBall a ρ) {b : D.Surface}
    (hb : b ∈ L) : oldMap c b ∉ points (stripForm u z) := by
  intro hbz
  have hv : IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ (stripForm u) :=
    (exists_strip_facts A' hM.isPath hu).1
  have hvc : ContinuousOn (stripForm u) (closedBall a ρ) :=
    hv.contMDiffOn.continuousOn.mono fun w hw =>
      ⟨mem_univ w, prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw)⟩
  have : CompactSpace (ModelSurface c) :=
    inferInstanceAs (CompactSpace (modelDiagram D c hc hdis).Surface)
  have h20 : t ^ 20 / 4 ≤ 1 := by linarith [hM.four_mul_le_one, pow_pos hM.pos 20]
  have hLs : ∀ p ∈ L, p ∈ (oldMap c).source := fun p hp =>
    hM.shrunk.mem_oldMap_source fun h => hL₁ p hp ⟨h.1, h.2.trans h20⟩
  have hLi : ∀ p ∈ L, oldMap c p ∉ innerSide c S.coord 1 := fun p hp h => by
    have h' := (hM.shrunk.oldMap_mem_innerSide_iff hM.four_mul_le_one (hLs p hp)).1 h
    exact hL₁ p hp ⟨h'.1, h'.2.le⟩
  -- collapse the inner side to one point
  obtain ⟨z₀, hz₀⟩ : (sphere a ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  obtain ⟨b₀, w₀, hb₀, -, -, -⟩ := hM.exists_points_sphere hsph hz₀
  have hb₀' : b₀ ∈ innerSide c S.coord 1 :=
    innerSide_subset_innerSide (by linarith [hM.radii.2.2.2.2]) hb₀
  set f : ModelSurface c → ModelSurface c :=
    fun p => if p ∈ innerSide c S.coord 1 then b₀ else p with hf
  have hmem : ∀ p ∈ L, ∀ y' : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      (oldMap c p ∈ points (SymmetricProductSpace.map f y') ↔ oldMap c p ∈ points y') := by
    intro p hp y'
    rw [points_map, Multiset.mem_map]
    constructor
    · rintro ⟨p', hp', he⟩
      simp only [hf] at he
      split_ifs at he with h
      · exact absurd (he ▸ hb₀') (hLi p hp)
      · exact he ▸ hp'
    · exact fun h => ⟨_, h, if_neg (hLi p hp)⟩
  have hhol : ∀ w ∈ closedBall a ρ, MDifferentiableAt 𝓘(ℂ, Fin (D.d + 1) → ℂ)
      𝓘(ℂ, Fin (D.d + 1) → ℂ) (SymmetricProductSpace.map (d := D.d + 1) f)
      (stripForm u w) := by
    intro w hw
    refine mdifferentiableAt_map fun p hp => ?_
    rcases (hM.countP_inside hu hρ hball hsph hWp hq hnone hw).2 p hp with h | h
    · filter_upwards [(isOpen_innerSide c S.coord 1).mem_nhds h] with p' hp'
      refine (mdifferentiableAt_const (c := b₀)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_innerSide c S.coord 1).mem_nhds hp'] with p'' hp''
      exact if_pos hp''
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with p' hp'
      refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'] with p'' hp''
      exact if_neg fun h' => hp'' (subset_closure h')
  set e := Complex.equivRealProdCLM with he
  set Qc : Set ℂ := e.toHomeomorph ⁻¹' closedBall a ρ with hQc
  have hintc : interior Qc = e.toHomeomorph ⁻¹' ball a ρ := by
    rw [hQc, ← e.toHomeomorph.preimage_interior, interior_closedBall a hρ.ne']
  set g : ℂ → SymmetricProductSpace (ModelSurface c) (D.d + 1) :=
    fun w => SymmetricProductSpace.map f (stripForm u (e w)) with hg
  have hQcc : IsCompact Qc := e.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _)
  have hgc : ContinuousOn g Qc := fun w hw =>
    ContinuousAt.comp_continuousWithinAt (f := fun w' => stripForm u (e w')) (x := w)
      (hhol (e w) hw).continuousAt
      ((hvc (e w) hw).comp e.continuous.continuousWithinAt fun w' hw' => hw')
  have hgd : ∀ w ∈ interior Qc, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ) g w ∧
      FloerAnalysis.planeDeriv g w Complex.I = Complex.I • FloerAnalysis.planeDeriv g w 1 := by
    intro w hw
    rw [hintc] at hw
    have hwT := hball (ball_subset_closedBall hw)
    have hc' := (hhol (e w) (ball_subset_closedBall hw)).hasMFDerivAt
    set L' : (Fin (D.d + 1) → ℂ) →L[ℂ] (Fin (D.d + 1) → ℂ) :=
      mfderiv 𝓘(ℂ, Fin (D.d + 1) → ℂ) 𝓘(ℂ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace.map f) (stripForm u (e w))
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin (D.d + 1) → ℂ)
        𝓘(ℂ, Fin (D.d + 1) → ℂ) (stripForm u (e w)) (SymmetricProductSpace.map f)) L'
        (Set.range 𝓘(ℂ, Fin (D.d + 1) → ℂ))
        (extChartAt 𝓘(ℂ, Fin (D.d + 1) → ℂ) (stripForm u (e w)) (stripForm u (e w))) := hc'.2
    have hr : HasMFDerivAt 𝓘(ℝ, Fin (D.d + 1) → ℂ) 𝓘(ℝ, Fin (D.d + 1) → ℂ)
        (SymmetricProductSpace.map f) (stripForm u (e w)) (L'.restrictScalars ℝ) :=
      ⟨hc'.1, h2.restrictScalars ℝ⟩
    have hcnt := hM.countP_inside hu hρ hball hsph hWp hq hnone (ball_subset_closedBall hw)
    exact planeDeriv_comp_eq_smul (S' := ModelSurface c) hv
      (g := SymmetricProductSpace.map f) ⟨mem_univ _, hwT⟩
      (A'.sq_apply_of_isPath hM.isPath _ (Ioo_subset_Icc_self hwT.1) _) hr.mdifferentiableAt
      fun v => hM.collapse _ (Ioo_subset_Icc_self hwT.1) _ b₀ hcnt.2 hcnt.1 f
        (fun p hp => if_pos hp) (fun p hp => if_neg hp) v
  have hbd : ∀ p ∈ L, ∀ w ∈ Qc, w ∉ interior Qc → oldMap c p ∉ points (g w) := by
    intro p hp w hw hwi h
    rw [hintc] at hwi
    have hws : e w ∈ sphere a ρ := (mem_closedBall.1 hw).eq_of_not_lt hwi
    obtain ⟨b', w', hb', hw', hwo', hpts⟩ := hM.exists_points_sphere hsph hws
    rw [hmem p hp, hpts, Multiset.mem_cons, Multiset.mem_map] at h
    rcases h with h | ⟨p', hp', hpe⟩
    · exact hLi p hp (h ▸ innerSide_subset_innerSide (by linarith [hM.radii.2.2.2.2]) hb')
    · obtain rfl := (oldMap c).injOn (hwo' p' hp').1 (hLs p hp) hpe
      rcases (hWp w' hw').2 p' hp' with h | h
      · exact hL₁ p' hp ⟨h.1, h.2.le.trans (by norm_num)⟩
      · exact h.1 hp
  have hLc : IsPreconnected (oldMap c '' L) :=
    hL.image _ ((oldMap c).continuousOn.mono hLs)
  obtain ⟨b₁, hb₁, hb₁s, hb₁lo, hb₁hi⟩ := hL₂
  obtain ⟨w, hw, hbw⟩ := Bubble.forall_exists_mem_points
    (S := ModelSurface c) (f := g) (Q := Qc) (P := oldMap c '' L) (O := univ) hQcc hLc isOpen_univ
    hgc
    (by
      rintro _ ⟨p, hp, rfl⟩ w hw hpw
      obtain ⟨hwi, hiso⟩ := Bubble.mem_interior_and_isolated (S := ModelSurface c) (f := g) hQcc
        (hintc ▸ (e.toHomeomorph.isPreconnected_preimage).2 (convex_ball a ρ).isPreconnected)
        (by
          rw [hintc, ← e.toHomeomorph.preimage_closure, closure_ball a hρ.ne'])
        ⟨e.symm z₀, show e (e.symm z₀) ∈ closedBall a ρ by
            rw [e.apply_symm_apply]; exact sphere_subset_closedBall hz₀, fun h => by
            rw [hintc] at h
            have h' : e (e.symm z₀) ∈ ball a ρ := h
            rw [e.apply_symm_apply] at h'
            exact (mem_ball.1 h').ne (mem_sphere.1 hz₀)⟩
        hgc hgd (hbd p hp) hw hpw
      exact ⟨hwi, mem_univ _, hiso⟩)
    (fun w hw => ⟨(hgd w hw).1, fun _ => (hgd w hw).2⟩)
    (mem_image_of_mem _ hb) (z₁ := e.symm z)
    (show e (e.symm z) ∈ closedBall a ρ by rwa [e.apply_symm_apply])
    ((hmem b hb _).2 (by rwa [e.apply_symm_apply])) _ (mem_image_of_mem _ hb₁)
  rw [hintc] at hw
  refine hM.notMem_band_inside hu hρ hball hsph hWp hq hnone (ball_subset_closedBall hw)
    ((hmem b₁ hb₁ _).1 hbw) ((oldMap_mem_neckBand_iff (hLs b₁ hb₁)).2 ⟨hb₁s, ?_, hb₁hi⟩)
  linarith

variable
  (hcont : ∀ (T : Set (ℝ × ℝ)) (G : ℝ × ℝ → SymmetricProductSpace D.Surface (D.d + 1)),
    IsPreconnected T → ContinuousOn G T →
    (∀ z ∈ T, ∀ p ∈ points (G z), p = S.coord.point 0 ∨
      (p ∉ L ∧ p ∉ coordDisc S.coord (3 / 2))) →
    ∀ z₀ ∈ T, (∃ x ∈ W, G z₀ =
      appendPoint (SymmetricProductSpace.map (collapseDisc S.coord 1) x, S.coord.point 0)) →
    ∀ z ∈ T, G z ∈ (fun x => appendPoint (x, S.coord.point 0)) '' O)

include hcont

/-- The tuple read on the surface is a crossing tuple of the region with the centre added. -/
theorem IsNeckModel.map_oldRetract_inside {z : ℝ × ℝ} (hz : z ∈ closedBall a ρ) :
    SymmetricProductSpace.map (oldRetract c S.coord 1) (stripForm u z) ∈
      (fun x => appendPoint (x, S.coord.point 0)) '' O := by
  have hv : IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ (stripForm u) :=
    (exists_strip_facts A' hM.isPath hu).1
  have hout : ∀ w ∈ closedBall a ρ, ∀ p ∈ points (stripForm u w),
      p ∉ innerSide c S.coord 1 → p ∈ (oldMap c).target ∧ p ∉ closure (innerSide c S.coord 1) :=
    fun w hw p hp hpi => ⟨(mem_oldMap_target_or c p).resolve_right fun h => hpi (Or.inl h),
      ((hM.countP_inside hu hρ hball hsph hWp hq hnone hw).2 p hp).resolve_left hpi⟩
  obtain ⟨z₀, hz₀⟩ : (sphere a ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  refine hcont (closedBall a ρ)
    (fun w => SymmetricProductSpace.map (oldRetract c S.coord 1) (stripForm u w))
    (convex_closedBall a ρ).isPreconnected (fun w hw => ?_) (fun w hw p hp => ?_) z₀
    (sphere_subset_closedBall hz₀) ?_ z hz
  rotate_left 2
  · obtain ⟨b, w, hb, hw, hwo, hpts⟩ := hM.exists_points_sphere hsph hz₀
    refine ⟨w, hw, SymmetricProductSpace.ext ?_⟩
    rw [points_appendPoint, points_map, points_map, hpts, Multiset.map_cons, Multiset.map_map,
      oldRetract, if_pos (innerSide_subset_innerSide (by linarith [hM.radii.2.2.2.2]) hb)]
    congr 1
    refine Multiset.map_congr rfl fun p hp => ?_
    rw [Function.comp_apply, oldRetract, collapseDisc, (oldMap c).left_inv (hwo p hp).1]
    exact if_congr (hM.shrunk.oldMap_mem_innerSide_iff hM.four_mul_le_one (hwo p hp).1) rfl rfl
  · refine (mdifferentiableAt_map fun p hp => ?_).continuousAt.comp_continuousWithinAt
      ((hv.contMDiffOn.continuousOn.mono fun w' hw' =>
        ⟨mem_univ w', prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw')⟩) w hw)
    by_cases hpi : p ∈ innerSide c S.coord 1
    · filter_upwards [(isOpen_innerSide c S.coord 1).mem_nhds hpi] with p' hp'
      refine (mdifferentiableAt_const (c := S.coord.point 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_innerSide c S.coord 1).mem_nhds hp'] with p'' hp''
      exact if_pos hp''
    · obtain ⟨ht', hcl⟩ := hout w hw p hp hpi
      filter_upwards [((oldMap c).open_target.inter isClosed_closure.isOpen_compl).mem_nhds
        ⟨ht', hcl⟩] with p' hp'
      refine (((contMDiffOn_oldMap c).2.contMDiffAt ((oldMap c).open_target.mem_nhds hp'.1))
        |>.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'.2] with p'' hp''
      exact if_neg fun h => hp'' (subset_closure h)
  · rw [points_map, Multiset.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    by_cases hpi : p' ∈ innerSide c S.coord 1
    · exact Or.inl (if_pos hpi)
    obtain ⟨ht', hcl⟩ := hout w hw p' hp' hpi
    have hsrc := (oldMap c).map_target ht'
    have hinv := (oldMap c).right_inv ht'
    refine Or.inr ?_
    rw [oldRetract, if_neg hpi]
    refine ⟨fun hL' => hM.notMem_image_inside hu hρ hball hsph hWp hq hnone hL hL₁ hL₂ hw hL'
      (by rwa [hinv]), fun hD => ?_⟩
    obtain ⟨hs, hlt⟩ := hD
    refine hM.notMem_band_inside hu hρ hball hsph hWp hq hnone hw hp' (hinv ▸
      (oldMap_mem_neckBand_iff hsrc).2 ⟨hs, ?_, mem_ball_zero_iff.1 hlt⟩)
    by_contra hle
    exact hpi (hinv ▸ (hM.shrunk.oldMap_mem_innerSide_iff hM.four_mul_le_one hsrc).2
      ⟨hs, by linarith⟩)

/-- **On the square the disc is in the image of `Θ`.** -/
theorem IsNeckModel.mem_target_inside {F : ℝ × ℝ → ℂ}
    (hFc : ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ))
    (hF : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction S.coord β (t ^ 20))) (stripForm u z))
    (harea : ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) <
      ENNReal.ofReal (Real.pi / 4))
    {z : ℝ × ℝ} (hz : z ∈ closedBall a ρ) : stripForm u z ∈ Θ.target := by
  have hv : IsStripSolution (torus (range ∘ (modelDiagram D c hc hdis).upper))
      (torus (range ∘ (modelDiagram D c hc hdis).lower)) (fun z => J' z.1) univ (stripForm u) :=
    (exists_strip_facts A' hM.isPath hu).1
  set π' := pinchMap c (neckFunction S.coord β (t ^ 20)) with hπ'
  set e := Complex.equivRealProdCLM with he
  have hQT : closedBall a ρ ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun w hw =>
    prod_mono Ioo_subset_Icc_self Subset.rfl (hball hw)
  refine hM.mem_target_two _ (hM.countP_inside hu hρ hball hsph hWp hq hnone hz).1
    (hM.map_oldRetract_inside hu hρ hball hsph hWp hq hnone hL hL₁ hL₂ hcont hz) ?_
  obtain ⟨z₀, hz₀⟩ : (sphere a ρ).Nonempty := NormedSpace.sphere_nonempty.2 hρ.le
  rw [← hF z (hQT hz)]
  refine proj_mem_crossNbhd_of_region (isCompact_closedBall a ρ) (hFc.mono hQT)
    (fun w hw hwi => ?_) ?_ ?_ (convex_closedBall a ρ).isPreconnected Subset.rfl
    (sphere_subset_closedBall hz₀) ?_ hz
  · rw [interior_closedBall a hρ.ne'] at hwi
    rw [hF w (hQT hw)]
    exact crossNbhd_mono (by norm_num)
      (hsph w (mem_sphere.2 ((mem_closedBall.1 hw).eq_of_not_lt hwi))).1.near
  · rintro w hw ⟨m, n, hcell⟩
    rw [interior_closedBall a hρ.ne'] at hw
    have hrep := (finite_repeated_times A' hM.isPath hu).preimage e.injective.injOn
    have hopen : IsOpen (ball a ρ ∩ F ⁻¹' frameCell m n) :=
      (hFc.mono (ball_subset_closedBall.trans hQT)).isOpen_inter_preimage isOpen_ball
        (isOpen_frameCell m n)
    refine eventually_differentiableAt_of_finite
      (G := e ⁻¹' (ball a ρ ∩ F ⁻¹' frameCell m n)) (hopen.preimage e.continuous) hrep
      ((hFc.comp e.continuous.continuousOn fun w' hw' => hQT (ball_subset_closedBall hw'.1)))
      (fun w' hw' hnd => ?_) ⟨hw, hcell⟩
    have hwT := hball (ball_subset_closedBall hw'.1)
    have hwQ := ball_subset_closedBall hw'.1
    have hnodup : (points (stripForm u (e w'))).Nodup := not_not.1 fun h => hnd ⟨hwT, h⟩
    have hTn : Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 (e w') :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hwT)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    refine differentiableAt_lift (S := (modelDiagram D c hc hdis).Surface) hv
      ⟨mem_univ _, hwT⟩ (A'.sq_apply_of_isPath hM.isPath _ (Ioo_subset_Icc_self hwT.1) _)
      (hFc.continuousAt hTn) (eventually_of_mem hTn hF)
      (mdifferentiableAt_torusSum_of_nodup (S := ModelSurface c) hM.contMDiff_pinch hnodup)
      (hM.sum_holomorphic _ (Ioo_subset_Icc_self hwT.1) _
        (hM.countP_inside hu hρ hball hsph hWp hq hnone hwQ).1
        (hM.map_oldRetract_inside hu hρ hball hsph hWp hq hnone hL hL₁ hL₂ hcont hwQ) ?_)
    show torusSum π' (stripForm u (e w')) ∉ _
    rw [← hF _ (hQT hwQ)]
    exact proj_notMem_punctureDisc hw'.2
  · rw [interior_closedBall a hρ.ne']
    exact (lintegral_mono_set (ball_subset_closedBall.trans hball)).trans_lt harea
  · rw [interior_closedBall a hρ.ne']
    exact fun h => (mem_ball.1 h).ne (mem_sphere.1 hz₀)

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
