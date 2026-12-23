import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Images
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Liouville

/-!
# Images of graded Lagrangian submanifolds

A compact submanifold on which the pullback of the Liouville form is the differential of a function
is carried to an exact Lagrangian submanifold.

## Main results

* `SeidelSmith.symplecticForm_eq_zero_of_exact`: the image is isotropic.
* `SeidelSmith.isGradedLagrangian_image`.
-/

open EmbeddedKahler Function HigherBord Module Set Topology FurtherTheory.SymplecticKhovanov
open scoped ContDiff InnerProductSpace Manifold

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {d : ℕ}
  {L : Set E} {f : E → E} {k : E → ℝ}

/-- If the pullback of the Liouville form to a submanifold is the differential of a function, then
that of the symplectic form vanishes. -/
theorem symplecticForm_eq_zero_of_exact (hL : IsSubmanifold d L) (hf : ContDiff ℝ ∞ f)
    (hk : ContDiff ℝ ∞ k) (he : ∀ y ∈ L, ∀ v ∈ tangent L y,
      liouvilleForm (f y) (fderiv ℝ f y v) = fderiv ℝ k y v) {y : E} (hy : y ∈ L) {v w : E}
    (hv : v ∈ tangent L y) (hw : w ∈ tangent L y) :
    symplecticForm (fderiv ℝ f y v) (fderiv ℝ f y w) = 0 := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨C⟩ := hL.exists_graphChart hy
  have ht : ∀ u ∈ Metric.ball 0 C.radius, tangent L (C.param u) =
      LinearMap.range (fderiv ℝ C.param u : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) := fun u hu => by
    obtain ⟨c, F, -, hF⟩ := hL _ (C.param_mem hu).1
    rw [tangent_eq_ker (C.param_mem hu).1 hF, ← tangentSpace_eq_ker hF (C.param_mem hu).1,
      C.tangentSpace_eq_range hu]
  have hd : ∀ u e, fderiv ℝ (f ∘ C.param) u e = fderiv ℝ f (C.param u) (fderiv ℝ C.param u e) :=
    fun u e => by
      rw [fderiv_comp u (hf.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) _)]
      rfl
  have h0 := C.param_zero
  have hy0 := ht 0 (Metric.mem_ball_self C.radius_pos)
  rw [h0] at hy0
  obtain ⟨a, rfl⟩ := hy0 ▸ hv
  obtain ⟨b, rfl⟩ := hy0 ▸ hw
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h1 := im_inner_eq_of_exact (u := fun _ : EuclideanSpace ℝ (Fin d) => (0 : E))
    (u' := f ∘ C.param) (k := k ∘ C.param) (p := 0) contDiffAt_const
    ((hf.comp C.contDiff_param).of_le h2).contDiffAt
    ((hk.comp C.contDiff_param).of_le h2).contDiffAt (by
      filter_upwards [Metric.ball_mem_nhds 0 C.radius_pos] with u hu e
      have h3 := he _ (C.param_mem hu).1 (fderiv ℝ C.param u e) (ht u hu ▸ ⟨e, rfl⟩)
      rw [hd, fderiv_comp u (hk.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) _)]
      simpa [liouvilleForm, symplecticForm] using h3) a b
  rw [hd, hd, h0] at h1
  simpa [symplecticForm] using h1

/-- A closed graded Lagrangian submanifold has a smooth primitive of the Liouville form on the whole
space. -/
theorem exists_contDiff_primitive {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {θ : E → ℝ}
    (h : IsGradedLagrangian Y η L θ) (hc : IsClosed L) : ∃ k : E → ℝ, ContDiff ℝ ∞ k ∧
      ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ k y v = liouvilleForm y v := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨-, -, -, ⟨U, g, hU, hLU, hg, hgL⟩, -⟩ := h
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    hU.isClosed_compl hc (disjoint_compl_left_iff_subset.2 hLU)
  have hχ : tsupport χ ⊆ U := fun x hx => by_contra fun h =>
    notMem_tsupport_iff_eventuallyEq.2 (h0.filter_mono (nhds_le_nhdsSet h)) hx
  refine ⟨fun y => χ y • g y, contDiff_smul_of_tsupport_subset hU χ.contMDiff.contDiff hχ hg,
    fun y hy v hv => ?_⟩
  have h2 : (fun y => χ y • g y) =ᶠ[𝓝 y] g := by
    filter_upwards [h1.filter_mono (nhds_le_nhdsSet hy)] with z hz
    rw [hz, one_smul]
  rw [← hgL y hy v hv, h2.fderiv_eq]

omit [FiniteDimensional ℂ E] in
/-- The derivative of a left inverse along a subset is a left inverse on tangent vectors. -/
theorem fderiv_leftInverse {g : E → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : ∀ y ∈ L, g (f y) = y) {y v : E} (hy : y ∈ L) (hv : v ∈ tangent L y) :
    fderiv ℝ g (f y) (fderiv ℝ f y v) = v := by
  have h1 : HasFDerivWithinAt (g ∘ f) ((fderiv ℝ g (f y)).comp (fderiv ℝ f y)) L y :=
    ((hg.differentiable (by simp) _).hasFDerivAt.comp y
      (hf.differentiable (by simp) y).hasFDerivAt).hasFDerivWithinAt
  have h2 : HasFDerivWithinAt (g ∘ f) (ContinuousLinearMap.id ℝ E) L y :=
    (hasFDerivWithinAt_id y L).congr (fun z hz => hgf z hz) (hgf y hy)
  have h3 : tangent L y ≤ LinearMap.eqLocus
      ((fderiv ℝ g (f y)).comp (fderiv ℝ f y) : E →ₗ[ℝ] E) LinearMap.id :=
    Submodule.span_le.2 fun w hw => h1.unique_on h2 hw
  exact h3 hv

/-- **Images of graded Lagrangian submanifolds.**  A map with a smooth inverse on a compact
submanifold, on which the pullback of the Liouville form is the differential of a function, carries
it to an exact Lagrangian submanifold; its gradings are those of the map. -/
theorem isGradedLagrangian_image {Y : Set E} {η : E → E [⋀^Fin d]→ₗ[ℂ] ℂ} {g : E → E} {θ : E → ℝ}
    (hc : IsCompact L) (hL : IsSubmanifold d L) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hgf : ∀ y ∈ L, g (f y) = y) (hfY : MapsTo f L Y) (hk : ContDiff ℝ ∞ k)
    (he : ∀ y ∈ L, ∀ v ∈ tangent L y, liouvilleForm (f y) (fderiv ℝ f y v) = fderiv ℝ k y v)
    (hθ : ContinuousOn θ L) (hp : ∀ y ∈ L, HasSquaredPhase (η (f y)) (tangent (f '' L) (f y))
      (Circle.exp (2 * Real.pi * θ y))) :
    IsGradedLagrangian Y η (f '' L) (θ ∘ g) := by
  have hd : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ g (f y) (fderiv ℝ f y v) = v :=
    fun y hy v hv => fderiv_leftInverse hf hg hgf hy hv
  obtain ⟨h1, h2⟩ := isSubmanifold_image hc hL hf (fun y hy z hz h => by
    rw [← hgf y hy, h, hgf z hz]) fun y hy v hv h => by
      rw [← hd y hy v hv, h, map_zero]
  refine ⟨image_subset_iff.2 hfY, h1, ?_, ⟨univ, k ∘ g, isOpen_univ, subset_univ _,
    (hk.comp hg).contDiffOn, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩ v hv w hw
    rw [h2 y hy] at hv hw
    obtain ⟨a, ha, rfl⟩ := hv
    obtain ⟨b, hb, rfl⟩ := hw
    exact symplecticForm_eq_zero_of_exact hL hf hk he hy ha hb
  · rintro _ ⟨y, hy, rfl⟩ v hv
    rw [h2 y hy] at hv
    obtain ⟨a, ha, rfl⟩ := hv
    rw [fderiv_comp _ (hk.differentiable (by simp) _) (hg.differentiable (by simp) _), hgf y hy]
    show fderiv ℝ k y (fderiv ℝ g (f y) (fderiv ℝ f y a)) = liouvilleForm (f y) (fderiv ℝ f y a)
    rw [hd y hy a ha, he y hy a ha]
  · refine hθ.comp hg.continuous.continuousOn ?_
    rintro _ ⟨y, hy, rfl⟩
    rwa [hgf y hy]
  · rintro _ ⟨y, hy, rfl⟩
    rw [comp_apply, hgf y hy]
    exact hp y hy

end SeidelSmith
