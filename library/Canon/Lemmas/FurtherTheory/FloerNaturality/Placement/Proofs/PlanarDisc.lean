/-
The disc in which an embedded surface meets the ball of a chart.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo

/-!
# The disc of a surface in a ball

Let a surface in a three-manifold be horizontal in a chart with a ball in its target.  The ball
meets the surface in a disc, which is parametrised by the first two coordinates.  If need be after a
reflection, the parametrisation preserves orientation.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_planarDisc`: the parametrisation.
-/

noncomputable section

open Set Metric Function Filter Topology FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

namespace FurtherTheory.FloerNaturality.Placement

variable {M : Canon.ClosedOrientedManifold 3} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S]

/-- The reflection of the plane, as a homeomorphism. -/
abbrev planeReflection : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph

/-- **The disc of a surface in a ball.**  A surface which is horizontal in a chart meets the ball of
radius `R` of the chart in a disc, with an orientation preserving coordinate of the norm that the
chart gives. -/
theorem exists_planarDisc [Nonempty S] {ι : S → M.carrier}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℂ) (𝓡 3) ∞ ι)
    {c : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier) {R : ℝ} (hR0 : 0 < R)
    (hR : ball 0 R ⊆ c.target) (hsurf : ∀ x ∈ c.source, x ∈ range ι ↔ c x 2 = 0) :
    ∃ ζ : OpenPartialHomeomorph S ℂ, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ ζ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ.symm ζ.target ∧ IsOrientationPreservingOn ζ ζ.source ∧
      ζ.target = ball 0 R ∧ (∀ x, x ∈ ζ.source ↔ ι x ∈ c.symm '' ball 0 R) ∧
      ∀ x ∈ ζ.source, ‖ζ x‖ = ‖c (ι x)‖ := by
  classical
  set E := EuclideanSpace ℝ (Fin 3)
  -- the plane in space
  let flat : ℂ → E := fun v => !₂[v.re, v.im, 0]
  have hflat : ContDiff ℝ ∞ flat := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact Complex.reCLM.contDiff
    · exact Complex.imCLM.contDiff
    · exact contDiff_const
  have hnorm : ∀ v, ‖flat v‖ = ‖v‖ := fun v => by
    rw [EuclideanSpace.norm_eq, Complex.norm_eq_sqrt_sq_add_sq]
    simp [flat, Fin.sum_univ_three]
  let proj : E → ℂ := fun y => ⟨y 0, y 1⟩
  have hproj : ContDiff ℝ ∞ proj := by
    have hi : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : E => y i := fun i =>
      (EuclideanSpace.proj i : E →L[ℝ] ℝ).contDiff
    have : proj = fun y : E => (Complex.equivRealProdCLM.symm (y 0, y 1)) := by
      funext y
      exact Complex.ext (by simp [proj]) (by simp [proj])
    rw [this]
    exact Complex.equivRealProdCLM.symm.contDiff.comp ((hi 0).prodMk (hi 1))
  have hpf : ∀ v, proj (flat v) = v := fun v => Complex.ext (by simp [proj, flat])
    (by simp [proj, flat])
  have hfp : ∀ y : E, y 2 = 0 → flat (proj y) = y := fun y hy => by
    ext i
    fin_cases i <;> simp [proj, flat, hy]
  have hflatR : ∀ v ∈ ball (0 : ℂ) R, flat v ∈ ball (0 : E) R := fun v hv => by
    rw [mem_ball_zero_iff] at hv ⊢
    rwa [hnorm]
  -- the points of the surface over the disc
  have hex : ∀ v : ℂ, ∃ x : S, v ∈ ball (0 : ℂ) R → ι x = c.symm (flat v) := fun v => by
    by_cases hv : v ∈ ball (0 : ℂ) R
    · have ht := hR (hflatR v hv)
      obtain ⟨x, hx⟩ := (hsurf _ (c.map_target ht)).2 (by
        rw [c.right_inv ht]
        simp [flat])
      exact ⟨x, fun _ => hx⟩
    · exact ⟨Classical.arbitrary S, fun h => absurd h hv⟩
  choose g hg using hex
  set O : Set S := ι ⁻¹' (c.source ∩ c ⁻¹' ball 0 R) with hO
  have hOo : IsOpen O := (c.isOpen_inter_preimage isOpen_ball).preimage hι.isEmbedding.continuous
  have hcs := contMDiffOn_of_mem_maximalAtlas hc
  have hcs' := contMDiffOn_symm_of_mem_maximalAtlas hc
  have hval : ∀ x ∈ O, flat (proj (c (ι x))) = c (ι x) := fun x hx =>
    hfp _ ((hsurf _ hx.1).1 (mem_range_self x))
  have hto : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x => proj (c (ι x))) O :=
    hproj.contMDiff.comp_contMDiffOn (hcs.comp hι.contMDiff.contMDiffOn fun x hx => hx.1)
  have hinv : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (ball 0 R) :=
    contMDiffOn_of_comp_embedding hι isOpen_ball ((hcs'.comp hflat.contMDiff.contMDiffOn
      fun v hv => hR (hflatR v hv)).congr fun v hv => hg v hv)
  have hmemO : ∀ v ∈ ball (0 : ℂ) R, g v ∈ O ∧ proj (c (ι (g v))) = v := fun v hv => by
    have ht := hR (hflatR v hv)
    refine ⟨?_, ?_⟩
    · show ι (g v) ∈ c.source ∩ c ⁻¹' ball 0 R
      rw [hg v hv]
      refine ⟨c.map_target ht, ?_⟩
      rw [mem_preimage, c.right_inv ht]
      exact hflatR v hv
    · rw [hg v hv, c.right_inv ht, hpf]
  have hmemR : ∀ x ∈ O, proj (c (ι x)) ∈ ball (0 : ℂ) R := fun x hx => by
    rw [mem_ball_zero_iff, ← hnorm, hval x hx]
    exact mem_ball_zero_iff.1 hx.2
  let ζ₀ : OpenPartialHomeomorph S ℂ :=
    { toFun := fun x => proj (c (ι x))
      invFun := g
      source := O
      target := ball 0 R
      map_source' := hmemR
      map_target' := fun v hv => (hmemO v hv).1
      left_inv' := fun x hx => hι.isEmbedding.injective (by
        rw [hg _ (hmemR x hx), hval x hx, c.left_inv hx.1])
      right_inv' := fun v hv => (hmemO v hv).2
      open_source := hOo
      open_target := isOpen_ball
      continuousOn_toFun := hto.continuousOn
      continuousOn_invFun := hinv.continuousOn }
  have hmem : ∀ x, x ∈ O ↔ ι x ∈ c.symm '' ball 0 R := fun x => by
    rw [hO, mem_preimage, c.symm.image_eq_target_inter_inv_preimage hR]
    rfl
  have hn : ∀ x ∈ O, ‖proj (c (ι x))‖ = ‖c (ι x)‖ := fun x hx => by
    rw [← hnorm, hval x hx]
  have hconn : IsPreconnected O := by
    have := (convex_ball (0 : ℂ) R).isPreconnected.image g hinv.continuousOn
    rwa [show g '' ball 0 R = O from ζ₀.symm.image_source_eq_target] at this
  obtain ⟨h0, -⟩ := hmemO 0 (mem_ball_self hR0)
  by_cases hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ₀ (g 0) : ℂ →L[ℝ] ℂ).det
  · exact ⟨ζ₀, hto, hinv, isOrientationPreservingOn_of_isPreconnected ζ₀ hto hinv hconn h0 hdet,
      rfl, hmem, hn⟩
  · -- reflect the disc
    set ζ := ζ₀.transHomeomorph planeReflection
    have hconj : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (planeReflection : ℂ → ℂ) :=
      Complex.conjCLE.contDiff.contMDiff
    have ht : ζ.target = ball 0 R := by
      ext v
      show (starRingEnd ℂ) v ∈ ball (0 : ℂ) R ↔ _
      simp
    have hζ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ ζ.source := hconj.comp_contMDiffOn hto
    have hζ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ.symm ζ.target :=
      hinv.comp (Complex.conjCLE.symm.contDiff.contMDiff.contMDiffOn) fun v hv => hv
    refine ⟨ζ, hζ, hζ', isOrientationPreservingOn_of_isPreconnected ζ hζ hζ' hconn h0 ?_, ht, hmem,
      fun x hx => ?_⟩
    · have hd := (hto.contMDiffAt (hOo.mem_nhds h0)).mdifferentiableAt (by simp)
      have hcomp := det_mfderiv_comp (g := planeReflection) (f := ζ₀) (x := g 0)
        (hconj.mdifferentiable (by simp) _) hd
      have hne : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ₀ (g 0) : ℂ →L[ℝ] ℂ).det ≠ 0 := fun hz => by
        have h := det_mfderiv_comp (g := ζ₀.symm) (f := ζ₀) (x := g 0)
          ((hinv.contMDiffAt (isOpen_ball.mem_nhds (hmemR _ h0))).mdifferentiableAt (by simp)) hd
        have he : ζ₀.symm ∘ ζ₀ =ᶠ[𝓝 (g 0)] id :=
          eventually_of_mem (hOo.mem_nhds h0) fun u hu => ζ₀.left_inv hu
        rw [he.mfderiv_eq, mfderiv_id, hz, mul_zero] at h
        have h1 : (ContinuousLinearMap.id ℝ ℂ).det = 1 := by simp [ContinuousLinearMap.det]
        exact one_ne_zero (h1.symm.trans h)
      have hc1 : (Complex.conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
      refine lt_of_lt_of_eq ?_ hcomp.symm
      have e1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (planeReflection : ℂ → ℂ) (ζ₀ (g 0)) =
          Complex.conjCLE.toContinuousLinearMap := by
        rw [mfderiv_eq_fderiv]
        exact Complex.conjCLE.toContinuousLinearMap.fderiv
      rw [e1]
      erw [hc1]
      have : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ζ₀ (g 0) : ℂ →L[ℝ] ℂ).det < 0 :=
        lt_of_le_of_ne (not_lt.1 hdet) hne
      linarith
    · show ‖(starRingEnd ℂ) (proj (c (ι x)))‖ = _
      rw [RCLike.norm_conj]
      exact hn x hx

end FurtherTheory.FloerNaturality.Placement

end
