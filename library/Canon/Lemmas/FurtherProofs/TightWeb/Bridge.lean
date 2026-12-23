/-
A smooth sphere in the 3-sphere that crosses a web once shows an embedded bridge.
-/
import Canon.Lemmas.GaugeAnalysis.WebAtlas.SphereFrames
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Canon.Lemmas.FurtherProofs.TightWeb.SphereSides

/-!
# A sphere that crosses a web once

A smooth sphere in the 3-sphere that crosses a web in a single point, not a vertex, is moved off the
point at infinity by a diffeomorphism that fixes the web.  Seen in space it is a smoothly embedded
sphere, and the edge through the common point is an embedded bridge.

## Main results

* `FurtherProofs.TightWeb.exists_spaceEmbedding`: a smooth sphere in the 3-sphere, seen in space.
* `FurtherProofs.TightWeb.exists_isEmbeddedBridge`: a sphere that crosses once gives a bridge.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

open InstantonWeb InstantonWeb.SphereModel GaugeAnalysis.WebAtlas

/-- A level sphere is not a neighbourhood of any point. -/
theorem frequently_notMem_of_isLevelSphere {Z : Set ThreeSphere} (hZ : Port.IsLevelSphere Z)
    (p : ThreeSphere) : ∃ᶠ q in 𝓝 p, q ∉ Z := fun h => by
  obtain ⟨-, U, f, -, -, hd, rfl⟩ := hZ
  have h' : ∀ᶠ q in 𝓝 p, q ∈ U ∧ f q = 0 := h.mono fun q hq => not_not.1 hq
  have h0 : f =ᶠ[𝓝 p] fun _ => 0 := h'.mono fun q hq => hq.2
  exact hd p h'.self_of_nhds.1 h'.self_of_nhds.2 (h0.mfderiv_eq.trans mfderiv_const)

theorem contMDiff_toSphere : ContMDiff (𝓡 3) (𝓡 3) ∞ toSphere := by
  rw [← signedPoint_true]
  exact contMDiff_signedPoint _

/-- The stereographic projection of a point of the 3-sphere. -/
abbrev toSpace (q : ThreeSphere) : Space := coords (standardSigns true) (q : Four)

theorem toSpace_toSphere (y : Space) : toSpace (toSphere y) = y := by
  rw [← signedPoint_true, toSpace, coords_signedPoint]

/-- A smooth sphere in the 3-sphere is a smoothly embedded sphere in space, up to a diffeomorphism
of the 3-sphere that fixes a compact set in space. -/
theorem exists_spaceEmbedding {C : Set Space} (hC : IsCompact C) {Z : Set ThreeSphere}
    (hZ : Port.IsLevelSphere Z) :
    ∃ (φ : ThreeSphere ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ ThreeSphere) (f : sphere (0 : Space) 1 → Space),
      (∀ y ∈ toSphere '' C, φ y = y) ∧ Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧
        range (fun u => φ (toSphere (f u))) = Z := by
  have := fact_four
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hp₀ : fromInfinity 0 ∉ toSphere '' C := by
    rintro ⟨y, -, hy⟩
    have := norm_mul_norm_eq_one hy
    simp at this
  obtain ⟨p, hpZ, φ, hφp, hφC, -⟩ := ((frequently_notMem_of_isLevelSphere hZ _).and_eventually
    (Manifold.eventually_exists_diffeomorph_apply_eq (I := 𝓡 3)
      (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
      ((hC.image contMDiff_toSphere.continuous).isClosed.isOpen_compl.mem_nhds hp₀))).exists
  obtain ⟨Φ, ⟨hΦ, hΦ', hΦt, hΦZ⟩, hΦs⟩ := exists_chart_of_notMem hZ hpZ
  have hΦu (u : Space) : Φ.symm u ∈ Φ.source := Φ.map_target (hΦt ▸ mem_univ u)
  have hmem (u : Space) : (φ.symm (Φ.symm u) : Four) ∈ half (standardSigns true) := by
    have h (y : Space) (hy : toSphere y = φ.symm (Φ.symm u)) :
        (φ.symm (Φ.symm u) : Four) ∈ half (standardSigns true) := by
      rw [← hy, ← signedPoint_true]
      exact signedPoint_mem_half _ y
    obtain ⟨⟨y, hy⟩, -⟩ | ⟨y, -, hy⟩ | ⟨y, hy0, hy⟩ := exists_coordinates (φ.symm (Φ.symm u))
    · exact h y hy
    · exact h y hy
    · rw [norm_eq_zero.1 hy0] at hy
      exact absurd (by rw [← hφp, hy, φ.apply_symm_apply]; rfl) (hΦs.subset (hΦu u))
  let F (u : Space) : Space := toSpace (φ.symm (Φ.symm u))
  have hF (u) : φ (toSphere (F u)) = Φ.symm u := by
    rw [← signedPoint_true, signedPoint_coords _ (hmem u), φ.apply_symm_apply]
  have hG (u) : Φ (φ (toSphere (F u))) = u := by rw [hF, Φ.right_inv (hΦt ▸ mem_univ u)]
  have hFc : ContMDiff (𝓡 2) (𝓡 3) ∞ fun u : sphere (0 : Space) 1 => F u :=
    ((contMDiffOn_iff_contDiffOn.2 (contDiffOn_coords _)).comp_contMDiff
      ((contMDiff_coe_sphere (n := 3)).comp (φ.symm.contMDiff.comp
        (contMDiffOn_univ.1 (hΦt ▸ hΦ')))) hmem).comp contMDiff_coe_sphere
  refine ⟨φ, fun u => F u, fun y hy => hφC y fun h => h hy,
    Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hFc
      (fun u v h => Subtype.ext ?_) fun u => ?_, ?_⟩
  · rw [← hG u, ← hG v]
    exact congrArg (fun y => Φ (φ (toSphere y))) h
  · have hs : φ (toSphere (F u)) ∈ Φ.source := hF u ▸ hΦu u
    have hd : MDifferentiableAt (𝓡 3) (𝓡 3) (fun y => Φ (φ (toSphere y))) (F u) :=
      ((hΦ.contMDiffAt (Φ.open_source.mem_nhds hs)).comp (F u)
        ((φ.contMDiff.comp contMDiff_toSphere) (F u))).mdifferentiableAt (by simp)
    have hi : Function.Injective
        (mfderiv (𝓡 2) (𝓡 3) (fun v : sphere (0 : Space) 1 => Φ (φ (toSphere (F v)))) u) := by
      rw [show (fun v : sphere (0 : Space) 1 => Φ (φ (toSphere (F v)))) = Subtype.val from
        funext fun v => hG v]
      exact injective_mvfderiv_subtypeVal_sphere u
    rw [show (fun v : sphere (0 : Space) 1 => Φ (φ (toSphere (F v)))) =
      (fun y => Φ (φ (toSphere y))) ∘ fun v : sphere (0 : Space) 1 => F v from rfl,
      mfderiv_comp u hd (hFc.mdifferentiable (by simp) u)] at hi
    exact Function.Injective.of_comp hi
  · rw [← hΦZ, image_eq_range]
    exact congrArg range (funext fun u => hF u)

/-- A smooth sphere in the 3-sphere that crosses a web in a single point off the vertices is an
embedded bridge. -/
theorem exists_isEmbeddedBridge (K : Web) {Z : Set ThreeSphere} (hZ : Port.IsLevelSphere Z)
    {x : ThreeSphere} (hx : x ∉ toSphere '' K.vertices) (hK : Z ∩ toSphere '' K.carrier = {x})
    (hc : CrossesAt (toSphere '' K.carrier) Z x) : ∃ e : K.Edge, K.IsEmbeddedBridge e := by
  have := fact_four
  obtain ⟨φ, f, hφ, hf, rfl⟩ := exists_spaceEmbedding K.isCompact_carrier hZ
  have hback {y a : Space} (h : toSphere y = toSphere a) : y = a := by
    rw [← toSpace_toSphere y, h, toSpace_toSphere]
  obtain ⟨⟨u, hu⟩, a, ha, hax⟩ := hK.superset rfl
  have hφa : φ (toSphere a) = x := (hφ _ (mem_image_of_mem _ ha)).trans hax
  obtain rfl : f u = a := hback (φ.injective (hu.trans hφa.symm))
  have haV : f u ∈ K.carrier \ K.vertices := ⟨ha, fun h => hx (hax ▸ mem_image_of_mem _ h)⟩
  refine ⟨⟨_, f u, haV, rfl⟩, f, u, hf, ?_, mem_connectedComponentIn haV, ?_⟩
  · refine (subset_singleton_iff.2 ?_).antisymm (singleton_subset_iff.2 ⟨mem_range_self u, ha⟩)
    rintro _ ⟨⟨v, rfl⟩, hv⟩
    have h1 := hφ _ (mem_image_of_mem _ hv)
    exact hback ((hK.subset ⟨⟨v, h1⟩, mem_image_of_mem _ hv⟩).trans hax.symm)
  obtain ⟨χ, hxχ, hχ0, hχ, hχ', hχK⟩ := hc
  -- the web near the common point, and a function that vanishes on the sphere
  let l (t : ℝ) : Space := t • EuclideanSpace.single 0 1
  have hl : ContDiff ℝ ∞ l := contDiff_id.smul contDiff_const
  let γ (t : ℝ) : Space := toSpace (χ.symm (l t))
  let H (y : Space) : ℝ := χ (φ (toSphere y)) 0
  have hl0 : χ.symm (l 0) = x := by simp only [l, zero_smul, ← hχ0, χ.left_inv hxχ]
  have hlt : l 0 ∈ χ.target := by simpa only [l, zero_smul, ← hχ0] using χ.map_source hxχ
  have hγ : DifferentiableAt ℝ γ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Four) ∞ (fun t => (χ.symm (l t) : Four)) 0 :=
      (contMDiff_coe_sphere (n := 3) _).comp 0
        ((hχ'.contMDiffAt (χ.open_target.mem_nhds hlt)).comp 0 hl.contMDiff.contMDiffAt)
    refine (((contDiffOn_coords _).contDiffAt ((isOpen_half _).mem_nhds ?_)).comp 0
      (contMDiffAt_iff_contDiffAt.1 h1)).differentiableAt (by simp)
    rw [hl0, ← hax, ← signedPoint_true]
    exact signedPoint_mem_half _ (f u)
  have hH : DifferentiableAt ℝ H (f u) := by
    have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => χ (φ (toSphere y))) (f u) :=
      (hχ.contMDiffAt (χ.open_source.mem_nhds (hφa ▸ hxχ))).comp (f u)
        (φ.contMDiff.comp contMDiff_toSphere).contMDiffAt
    exact differentiableAt_euclidean.1
      ((contMDiffAt_iff_contDiffAt.1 h1).differentiableAt (by simp)) 0
  have hγ0 : γ 0 = f u := by simp only [γ, hl0, ← hax, toSpace_toSphere]
  have hγK : ∀ᶠ t in 𝓝 0, γ t ∈ K.carrier ∧ H (γ t) = t := by
    filter_upwards [hl.continuous.continuousAt.eventually_mem (χ.open_target.mem_nhds hlt)]
      with t ht
    obtain ⟨y, hy, hyt⟩ := (hχK _ (χ.map_target ht)).1.2 (by
      rw [χ.right_inv ht]
      simp [l])
    have h1 : γ t = y := by simp only [γ, ← hyt, toSpace_toSphere]
    refine ⟨h1 ▸ hy, ?_⟩
    simp only [H]
    rw [h1, hφ _ (mem_image_of_mem _ hy), hyt, χ.right_inv ht]
    simp [l]
  have hHf : H ∘ f =ᶠ[𝓝 u] fun _ => 0 := by
    have h1 : Continuous fun v => φ (toSphere (f v)) :=
      φ.continuous.comp (contMDiff_toSphere.continuous.comp hf.isEmbedding.continuous)
    filter_upwards [h1.continuousAt.eventually_mem (χ.open_source.mem_nhds
      (hφa ▸ hxχ : φ (toSphere (f u)) ∈ χ.source))] with v hv
    exact (hχK _ hv).2.1 ⟨v, rfl⟩
  refine ⟨deriv γ 0, ?_, ?_⟩
  · have hs : (1 : ℝ) ∈ tangentConeAt ℝ (γ ⁻¹' K.carrier) 0 :=
      (tangentConeAt_of_mem_nhds (hγK.mono fun t h => h.1)).superset trivial
    have h := hγ.hasDerivAt.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hs
    rw [hγ0] at h
    simpa using tangentConeAt_mono (image_preimage_subset _ _) h
  · rintro ⟨w, hw⟩
    have h1 : fderiv ℝ H (f u) (deriv γ 0) = 1 := by
      rw [← hγ0] at hH ⊢
      rw [← fderiv_comp_deriv 0 hH hγ]
      have h2 : H ∘ γ =ᶠ[𝓝 0] id := hγK.mono fun t h => h.2
      exact h2.deriv_eq.trans (deriv_id 0)
    have h2 := mfderiv_comp (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℝ)) u (g := H) (f := f)
      hH.mdifferentiableAt (hf.contMDiff.mdifferentiable (by simp) _)
    rw [hHf.mfderiv_eq, mfderiv_const] at h2
    have h3 : (0 : ℝ) = fderiv ℝ H (f u) (mfderiv (𝓡 2) (𝓡 3) f u w) := by
      rw [← mfderiv_eq_fderiv]
      exact DFunLike.congr_fun h2 w
    exact zero_ne_one (h3.trans ((congrArg (fderiv ℝ H (f u)) hw).trans h1))

end FurtherProofs.TightWeb
