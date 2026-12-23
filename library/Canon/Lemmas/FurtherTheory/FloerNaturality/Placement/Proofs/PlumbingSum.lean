/-
The connected sum with a torus glued by `z w = ε` is a sum at the centre of the disc.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.ModelSum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.TorusSum
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StabilisedFamilies
import Canon.Lemmas.FloerAnalysis.Stab.ModelPieces

/-!
# Plumbed sums are torus sums

The surface without the centre of the disc is diffeomorphic to the sum glued by `z w = ε` without
the two circles of the torus, by a map which is the inclusion off a disc of radius `4 ε`.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_isTorusSum_model`: the standard model.
* `FurtherTheory.FloerNaturality.Placement.exists_isTorusSum`: the statement.
-/

open Set Function Metric Topology HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The standard model of a stabilised surface is a sum. -/
theorem exists_isTorusSum_model (c : BoundaryCoordinates S 1) (hc : (c.coord 0).target = ball 0 4) :
    ∃ f : OpenPartialHomeomorph S (Stab.ModelSurface c),
      IsTorusSum (c.point 0) (Stab.newMap c ∘ Stab.torusLower) (Stab.newMap c ∘ Stab.torusUpper) f ∧
        EqOn f (Stab.oldMap c) ((c.coord 0).symm '' closedBall 0 1)ᶜ := by
  obtain ⟨f, hsrc, htgt, hold, hf, hf', hor⟩ := Stab.exists_stabilisation_map c hc
  have hs : range Stab.torusLower ∪ range Stab.torusUpper ⊆ (Stab.newMap c).source :=
    Stab.torusCircles_subset_source c hc
  obtain ⟨hn, hn'⟩ := Stab.contMDiffOn_newMap c
  have hnr := Stab.contMDiffOn_real hn
  have hpos : IsOrientationPreservingOn (Stab.newMap c) (Stab.newMap c).source := fun x hx =>
    Stab.det_mfderiv_pos _ hn hn' hx
  refine ⟨f, ⟨?_, ?_, ?_, fun s t hst => ?_, hsrc, ?_, hf, hf', hor⟩, hold⟩
  · exact MOV.isSmoothEmbedding_comp_of_source hnr hpos
      (TorusCircles.isSmoothEmbedding_meridianCurve 1 0) fun u => hs (Or.inl (mem_range_self u))
  · exact MOV.isSmoothEmbedding_comp_of_source hnr hpos
      (TorusCircles.isSmoothEmbedding_longitudeCurve 1 0) fun u => hs (Or.inr (mem_range_self u))
  · refine ⟨Stab.newMap c (AngleTorus.mk 1 1), ?_⟩
    rw [range_comp, range_comp, ← (Stab.newMap c).injOn.image_inter
      (subset_union_left.trans hs) (subset_union_right.trans hs),
      Stab.range_torusLower_inter_range_torusUpper, image_singleton]
  · have h1 : Stab.torusLower s ∈ (Stab.newMap c).source := hs (Or.inl (mem_range_self s))
    have h2 : Stab.torusUpper t ∈ (Stab.newMap c).source := hs (Or.inr (mem_range_self t))
    have he : Stab.torusLower s = Stab.torusUpper t := (Stab.newMap c).injOn h1 h2 hst
    have hd := (hnr.contMDiffAt ((Stab.newMap c).open_source.mem_nhds h2)).mdifferentiableAt
      (by simp)
    have hd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Stab.newMap c) (Stab.torusLower s) := he ▸ hd
    have e1 : velocity (Stab.newMap c ∘ Stab.torusLower) s =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Stab.newMap c) (Stab.torusUpper t) (1 : ℂ) := by
      rw [← TorusCircles.velocity_meridianCurve 1 0 s, ← he]
      exact MOV.velocity_comp_at (TorusCircles.isSmoothEmbedding_meridianCurve 1 0).contMDiff hd'
    have e2 : velocity (Stab.newMap c ∘ Stab.torusUpper) t =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Stab.newMap c) (Stab.torusUpper t) Complex.I := by
      rw [← TorusCircles.velocity_longitudeCurve 1 0 t]
      exact MOV.velocity_comp_at (TorusCircles.isSmoothEmbedding_longitudeCurve 1 0).contMDiff hd
    rw [e1, e2]
    exact (MOV.im_conj_mul_apply _ _ _).trans_ne (mul_ne_zero (hpos _ h2).ne' (by simp))
  · rw [htgt, range_comp, range_comp]

/-- **The connected sum glued by `z w = ε` is a sum** at the centre of the disc, and the map is the
inclusion off the disc of radius `4 ε`. -/
theorem exists_isTorusSum {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    {z : OpenPartialHomeomorph S ℂ} (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hz : closedBall (0 : ℂ) 1 ⊆ z.target) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 16))
    {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph AngleTorus S'}
    (h : IsPlumbing z torusCoordinate ε e₁ e₂) :
    ∃ (α β : Circle → S') (f : OpenPartialHomeomorph S S'), IsTorusSum (z.symm 0) α β f ∧
      range α = e₂ '' range newLower ∧ range β = e₂ '' range newUpper ∧
        EqOn f e₁ (z.symm '' closedBall 0 (4 * ε))ᶜ := by
  set c := neckCoordinates hzm hz hε
  have hc : (c.coord 0).target = ball 0 4 := neckCoordinates_target hzm hz hε
  obtain ⟨F, hF, hF', hF₁, hF₂⟩ := exists_modelSum hzm hz hε h
  obtain ⟨f, hf, hfo⟩ := exists_isTorusSum_model c hc
  obtain ⟨hω, hω'⟩ := FloerTheory.StageEdges.contMDiffOn_omega_and_symm
    (e := F.toOpenPartialHomeomorph) hF.mdifferentiableOn
  set k : Stab.ModelSurface c ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S' := ModuliTransport.realDiffeomorph
    { F.toEquiv with
      contMDiff_toFun := contMDiffOn_univ.1 hω
      contMDiff_invFun := contMDiffOn_univ.1 hω' }
  have hk : IsOrientationPreservingOn k univ := fun x _ =>
    Stab.det_mfderiv_pos _ hω hω' (mem_univ x)
  have hrange : ∀ {a : Circle → AngleTorus} {b : Circle → AngleTorus},
      torusShift '' range b = range a → range a ⊆ (Stab.newMap c).source →
      range (k ∘ Stab.newMap c ∘ a) = e₂ '' range b := fun {a b} hab ha => by
    rw [range_comp, range_comp, ← hab, image_image, image_image]
    exact image_congr fun y hy => hF₂ y (ha (hab ▸ mem_image_of_mem _ hy))
  have hs := Stab.torusCircles_subset_source c hc
  refine ⟨_, _, _, hf.trans_diffeomorph k hk,
    hrange image_torusShift_newLower (subset_union_left.trans hs),
    hrange image_torusShift_newUpper (subset_union_right.trans hs), fun x hx => ?_⟩
  have hxe : x ∈ e₁.source := by
    rw [h.1]
    exact fun hx' => hx (image_mono (closedBall_subset_closedBall (by linarith [hε.1])) hx')
  refine (congrArg k (hfo ?_)).trans (hF₁ x hxe)
  exact fun hx' => hx (by simpa using image_neckCoordinates_subset hzm hz hε (by norm_num) hx')

end FurtherTheory.FloerNaturality.Placement

end
