/-
Fields that fit on the two sides of an excision are normal to the tori and carried into each other.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.TorusPieces
import Canon.Lemmas.FurtherProofs.Excision.Matched

/-!
# Fields that fit

A unit field that is flat near the tori of an excision is their positive normal, since the lengths
give the angles between vectors.  If isometries of the charts over the identification of the
complements carry one field to the other, so does the identification.

## Main results

* `FarTopology.Excision.IsFlatNear.isPositiveNormal`: flat fields are normal to the tori.
* `FarTopology.Excision.TorusExcision.IsMatched.isCarriedField`: fields that fit are carried into
  each other.
* `FarTopology.Excision.TorusExcision.IsTransported.symm`: the reverse excision carries them back.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis.ExcisionDataExample

noncomputable section

namespace FarTopology.Excision

variable {X X' : TwistedLink}

/-- A field that is flat near the tori, for a metric that is, is their positive normal. -/
theorem IsFlatNear.isPositiveNormal {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
    (hc : IsCollarPair X F c) {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} {g : BifoldMetric A}
    {ξ : OrbifoldField g} (h : IsFlatNear c ξ) :
    TorusExcision.IsAdapted.IsPositiveNormal c ξ := by
  refine isPositiveNormal_of_straight fun i x hx k θ hxp => ?_
  obtain ⟨q, hq, hθ⟩ := exists_torusCoord (θ, 0)
  rw [← hθ] at hxp ⊢
  obtain ⟨h1, h2⟩ := h i x hx k q (by simp [hq]) hxp
  have hcomp : ∀ u : Coord 3, mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q u =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) (torusCoord q)
        (mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q u) := fun u =>
    DFunLike.congr_fun (mfderiv_comp q (((hc.1 k).2.1 _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_torusCoord q).contMDiffAt.mdifferentiableAt (by simp))) u
  refine ⟨?_, fun v w hv => ?_⟩
  · rw [h2, hcomp, mfderiv_torusCoord_up]
  · obtain ⟨u, hu⟩ : ∃ u : Coord 3,
        mfderiv (𝓡 3) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) torusCoord q u = (w, (0 : ℝ)) :=
      ((isLocalDiffeomorph_torusCoord q).bijective_mfderiv (by simp)).2 (w, (0 : ℝ))
    have hu2 : u 2 = 0 := by rw [← snd_mfderiv_torusCoord q u, hu]
    rw [← hu, ← hcomp] at hv
    have h3 := h1 v u hv
    have h4 := h1 (ξ.toFun i x + v) (EuclideanSpace.single 2 1 + u)
      ((map_add _ _ _).trans ((congrArg₂ (· + ·) h2 hv).trans (map_add _ _ _).symm))
    have h5 := ξ.unit i x hx
    have hs : ∀ μ ν, g.gram i x μ ν = g.gram i x ν μ := fun μ ν =>
      (g.posDef_gram i x hx).isHermitian.apply ν μ
    have h6 : ‖(EuclideanSpace.single 2 1 + u : Coord 3)‖ ^ 2 = 1 + ‖u‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hu2]
      ring
    simp only [OrbifoldField.flat, Fin.sum_univ_three, PiLp.add_apply, hs 1 0, hs 2 0,
      hs 2 1] at h3 h4 h5 ⊢
    linear_combination (h4 + h6 - h3 - h5) / 2

/-- Fields over which changes of charts lie are carried into each other. -/
theorem TorusExcision.IsMatched.isCarriedField {D : TorusExcision X X'}
    {A : BifoldAtlas 3 (𝓡 3) X.Y X.link} {A' : BifoldAtlas 3 (𝓡 3) X'.Y X'.link}
    {g : BifoldMetric A} {g' : BifoldMetric A'} {ξ : OrbifoldField g} {ξ' : OrbifoldField g'}
    (h : D.IsMatched ξ ξ') : IsTransported.IsCarriedField D.cut D.tori ξ ξ' := by
  intro i x hx j x' hx' hT hK hcut
  obtain ⟨U, ψ, hU, hxU, hUi, rfl, hψ, hψs, hψU⟩ := h.isCovered i j x hx x' hx' hT hcut
  have hK' : A'.chart j (ψ x) ∉ X'.link := by
    rw [hcut, ← D.image_link]
    rintro ⟨y, hy, hyx⟩
    have h1 := D.uncut_cut y (D.isCollarPair.notMem_coreTori_of_mem_link hy)
    rw [hyx, D.uncut_cut _ hT] at h1
    exact hK (h1 ▸ hy)
  have h1 := (A.contMDiffAt_chart i x hx (by_contra fun h0 => hK ((A.chart_mem_iff i x hx).2 h0)))
    |>.mdifferentiableAt (by simp)
  have h2 := (A'.contMDiffAt_chart j _ hx' (by_contra fun h0 =>
    hK' ((A'.chart_mem_iff j _ hx').2 h0))).mdifferentiableAt (by simp)
  have h3 := (D.contMDiffOn_cut.contMDiffAt ((isClosed_tori D).isOpen_compl.mem_nhds hT))
    |>.mdifferentiableAt (by simp)
  have h4 : DifferentiableAt ℝ ψ x :=
    (hψs.contDiffAt (hU.mem_nhds hxU)).differentiableAt (by simp)
  have h5 := h2.hasMFDerivAt.comp x h4.hasFDerivAt.hasMFDerivAt
  have h6 := h3.hasMFDerivAt.comp x h1.hasMFDerivAt
  have h7 := hasMFDerivAt_unique (h5.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (hU.mem_nhds hxU) fun r hr => (hψU r hr).1.symm)) h6
  refine ⟨1, one_pos, ?_⟩
  rw [one_smul, ← (hψU x hxU).2.2]
  exact (DFunLike.congr_fun h7 (ξ.toFun i x)).symm

/-- The reverse excision carries the fields back. -/
theorem TorusExcision.IsTransported.symm {D : TorusExcision X X'} {a a'}
    (h : D.IsTransported a a') : D.symm.IsTransported a' a := by
  intro i x' hx' j x hx hT hK he
  have h1 : D.cut (a.atlas.chart j x) = a'.atlas.chart i x' := he ▸ D.cut_uncut _ hT
  have h2 : a.atlas.chart j x ∈ D.toriᶜ := he ▸ D.mapsTo_uncut hT
  have h3 := D.contMDiffOn_cut.contMDiffAt ((isClosed_tori D).isOpen_compl.mem_nhds h2)
  have h4 := D.contMDiffOn_uncut.contMDiffAt ((isClosed_tori D.symm).isOpen_compl.mem_nhds hT)
  have h5 := mfderiv_comp_of_eq (h4.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)) h1
  rw [(Filter.eventuallyEq_of_mem ((isClosed_tori D).isOpen_compl.mem_nhds h2)
    D.uncut_cut : D.uncut ∘ D.cut =ᶠ[_] id).mfderiv_eq, mfderiv_id, h1] at h5
  obtain ⟨r, hr, h6⟩ := h j x hx i x' hx' h2
    (fun h => hK (h1 ▸ D.image_link.le (mem_image_of_mem D.cut h))) h1.symm
  exact ⟨r⁻¹, inv_pos.2 hr, (eq_inv_smul_iff₀ hr.ne').2
    ((map_smul (mfderiv (𝓡 3) (𝓡 3) D.uncut (a'.atlas.chart i x')) r _).symm.trans
      ((congrArg (mfderiv (𝓡 3) (𝓡 3) D.uncut (a'.atlas.chart i x')) h6.symm).trans
        (DFunLike.congr_fun h5.symm _)))⟩

end FarTopology.Excision
