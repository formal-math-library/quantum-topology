/-
A diagram of genus zero with a given disc of the manifold as the disc of a plane coordinate.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.Proofs.PlanarDisc
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SphereTorus
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.Manifold.BallNormalise

/-!
# Discs in a sphere

By the disc theorem a smooth disc in a Riemann surface, inside the domain of a coordinate onto the
plane, is the unit disc of the coordinate after a diffeomorphism of the surface.  So a diagram of
genus zero has an inclusion for which the disc in which a ball of the manifold meets the surface is
the unit disc of a coordinate onto the plane.

## Main results

* `FurtherTheory.FloerNaturality.Placement.exists_diffeomorph_planeDisc`: the disc theorem.
* `FurtherTheory.FloerNaturality.Placement.exists_sphereDisc`: the diagram.
-/

open Set Topology Function Metric Filter HeegaardFloer FloerAnalysis
  FloerAnalysis.StabilisationExample FloerTheory.StageEdges
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- **The disc theorem in a plane.**  A disc in the domain of a coordinate onto the plane is the
unit disc of the coordinate after an orientation preserving diffeomorphism that is at rest off the
domain of the coordinate. -/
theorem exists_diffeomorph_planeDisc {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z ζ : OpenPartialHomeomorph S ℂ}
    (hz : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hzt : z.target = univ)
    (hζ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ ζ.source)
    (hζ' : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ζ.symm ζ.target)
    (hor : IsOrientationPreservingOn ζ ζ.source) {R : ℝ} (hR : 1 < R) (hRt : ball 0 R ⊆ ζ.target)
    (hsub : ∀ v ∈ ball (0 : ℂ) R, ζ.symm v ∈ z.source) :
    ∃ Ψ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S,
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Ψ x : ℂ →L[ℝ] ℂ).det) ∧ (∀ x ∉ z.source, Ψ x = x) ∧
      ∀ v ∈ closedBall (0 : ℂ) 1, Ψ (z.symm v) = ζ.symm v := by
  have := SmoothEmbedding.isManifold_real S
  have hzs := contMDiffOn_of_mem_maximalAtlas hz
  have hzs' := contMDiffOn_symm_of_mem_maximalAtlas hz
  have h1R : closedBall (0 : ℂ) 1 ⊆ ball 0 R := closedBall_subset_ball hR
  have h0 : (0 : ℂ) ∈ ball 0 R := h1R (mem_closedBall_self zero_le_one)
  have hzt' : ∀ v, v ∈ z.symm.source := fun v => hzt.ge (mem_univ v)
  have hdisc : BP.IsDisc z.symm univ := ⟨isOpen_univ, hzt ▸ Stab.contMDiffOn_real hzs',
    hzt ▸ z.symm.injOn, fun v _ => Stab.det_mfderiv_pos z.symm hzs' hzs (hzt' v)⟩
  have hd : ∀ v ∈ ball (0 : ℂ) R, 0 < (fderiv ℝ (fun v => z (ζ.symm v)) v).det := fun v hv => by
    have hs : ζ.symm v ∈ ζ.source := ζ.map_target (hRt hv)
    have h1 := hζ.mdifferentiableOn (by simp) |>.mdifferentiableAt (ζ.open_source.mem_nhds hs)
    have h2 := hζ'.mdifferentiableOn (by simp) |>.mdifferentiableAt
      (ζ.open_target.mem_nhds (hRt hv))
    have h3 := det_mfderiv_pos_of_leftInverse (g := ζ.symm) (f := ζ) (x := ζ.symm v)
      (by rwa [ζ.right_inv (hRt hv)]) h1 (eventually_of_mem (ζ.open_source.mem_nhds hs)
        fun x hx => ζ.left_inv hx) (hor _ hs)
    rw [ζ.right_inv (hRt hv)] at h3
    rw [← mfderiv_eq_fderiv]
    exact BP.det_mfderiv_comp_pos h2 ((Stab.contMDiffOn_real hzs).mdifferentiableOn (by simp)
      |>.mdifferentiableAt (z.open_source.mem_nhds (hsub v hv))) h3
      (Stab.det_mfderiv_pos z hzs hzs' (hsub v hv))
  obtain ⟨Θ, hΘ, hag⟩ := Manifold.exists_supportedFamily_eqOn_ball (ψ := fun v => z (ζ.symm v))
    isOpen_ball h1R ((Stab.contMDiffOn_real hzs).comp (hζ'.mono hRt) hsub).contDiffOn
    (fun v hv w hw h => ζ.symm.injOn (hRt hv) (hRt hw) (z.injOn (hsub v hv) (hsub w hw) h))
    (fun v hv => BP.bijective_of_det_ne_zero (hd v hv).ne') (hd 0 h0)
  obtain ⟨Ψ, hΨd, hΨ, hΨf⟩ := BP.exists_diffeomorph_of_supportedFamily hdisc subset_rfl hΘ
  refine ⟨Ψ, hΨd, fun x hx => hΨf x ?_, fun v hv => ?_⟩
  · rintro ⟨v, -, rfl⟩
    exact hx (z.map_target (hzt ▸ mem_univ v))
  · rw [hΨ v (mem_univ v), hag.self_of_nhdsSet v hv, z.left_inv (hsub v (h1R hv))]

/-- **A sphere with a given disc.**  On the surface of a diagram of genus zero is a diagram for
which the ball of a chart that shows the surface as a plane meets it in the disc of a coordinate
onto the plane, and the sums with a torus at the centre of the coordinate are tori. -/
theorem exists_sphereDisc {X : BasedThreeManifold} (D : AnalyticDiagram X.orientation)
    (hg : D.genus = 0) {c : OpenPartialHomeomorph X.carrier (EuclideanSpace ℝ (Fin 3))}
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X.carrier) {R : ℝ} (hR : 1 < R)
    (hRt : ball 0 R ⊆ c.target) (hsurf : ∀ x ∈ c.source, x ∈ range D.inclusion ↔ c x 2 = 0)
    (hw : D.inclusion D.basepoint ∉ c.symm '' ball 0 R) :
    ∃ (D₁ : AnalyticDiagram X.orientation) (z : OpenPartialHomeomorph D₁.Surface ℂ),
      D₁.genus = 0 ∧ D₁.upperBody = D.upperBody ∧
      D₁.inclusion D₁.basepoint = D.inclusion D.basepoint ∧
      z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D₁.Surface ∧ closedBall 0 1 ⊆ z.target ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (e₁ : OpenPartialHomeomorph D₁.Surface AngleTorus)
        (e₂ : OpenPartialHomeomorph AngleTorus AngleTorus),
        IsPlumbing z torusCoordinate ε e₁ e₂ ∧ ∀ y, e₂ y = y) ∧
      ∀ r ≤ 1, ∀ x, x ∈ z.symm '' closedBall 0 r ↔ D₁.inclusion x ∈ c.symm '' closedBall 0 r := by
  have hemp : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
  have hS := FloerTheory.GradingDefect.isOfType_surface D
  have := hS.compactSpace
  have hcs := D.isDiagram.complexStructure
  obtain ⟨z, hzm, hzs, hzt, hsum⟩ := exists_sphereChart (hg ▸ hS) D.basepoint
  obtain ⟨ζ, hζ, hζ', hor, htgt, hsrc, hnorm⟩ := exists_planarDisc (M := X.toClosed)
    ((Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
      ⟨hcs.contMDiff, hcs.isEmbedding.injective, hcs.injective_mfderiv⟩) hc (one_pos.trans hR) hRt
    hsurf
  obtain ⟨Ψ, hΨd, hΨw, hΨ⟩ := exists_diffeomorph_planeDisc hzm hzt hζ hζ' hor hR htgt.ge
    fun v hv => hzs.ge fun h => hw (h ▸ (hsrc _).1 (ζ.map_target (htgt.ge hv)))
  have hΨb : Ψ D.basepoint = D.basepoint := hΨw _ fun h => hzs.le h rfl
  let D₁ : AnalyticDiagram X.orientation :=
    { D with
      inclusion := D.inclusion ∘ Ψ
      isDiagram := FloerTheory.GradingDefect.isComplexHeegaardDiagram_of_range_eq (D := D) (e := Ψ)
        rfl hΨd (fun i => hemp.elim i) (fun i => hemp.elim i)
        ((range_eq_empty _).trans (range_eq_empty _).symm)
        ((range_eq_empty _).trans (range_eq_empty _).symm) hΨb }
  refine ⟨D₁, z, hg, rfl, congrArg D.inclusion hΨb, hzm, hzt ▸ subset_univ _, hsum,
    fun r hr x => ⟨?_, ?_⟩⟩
  · rintro ⟨v, hv, rfl⟩
    have hv1 := closedBall_subset_closedBall hr hv
    have hvR : v ∈ ζ.target := htgt.ge (closedBall_subset_ball hR hv1)
    obtain ⟨w, hw, he⟩ := (hsrc _).1 (ζ.map_target hvR)
    have hn := hnorm _ (ζ.map_target hvR)
    rw [ζ.right_inv hvR, ← he, c.right_inv (hRt hw)] at hn
    exact ⟨w, mem_closedBall_zero_iff.2 (hn.symm.trans_le (mem_closedBall_zero_iff.1 hv)),
      he.trans (congrArg D.inclusion (hΨ v hv1).symm)⟩
  · rintro ⟨w, hw, he⟩
    have hwR := closedBall_subset_ball (hr.trans_lt hR) hw
    have hx : Ψ x ∈ ζ.source := (hsrc _).2 ⟨w, hwR, he⟩
    have hn := hnorm _ hx
    rw [show D.inclusion (Ψ x) = c.symm w from he.symm, c.right_inv (hRt hwR)] at hn
    have hv : ζ (Ψ x) ∈ closedBall (0 : ℂ) r :=
      mem_closedBall_zero_iff.2 (hn.trans_le (mem_closedBall_zero_iff.1 hw))
    exact ⟨_, hv, Ψ.injective ((hΨ _ (closedBall_subset_closedBall hr hv)).trans (ζ.left_inv hx))⟩

end FurtherTheory.FloerNaturality.Placement

end
