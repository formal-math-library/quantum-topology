import Canon.Lemmas.Bordism.Higher.EmbeddingImage
import Canon.Lemmas.Bordism.Torus.GraphChart
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Frames

/-!
# Images of compact submanifolds

An injective map that immerses a compact submanifold carries it to a submanifold, whose tangent
spaces are the images of those of the first.
-/

open Set Module EmbeddedKahler Filter Topology
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] [FiniteDimensional ℂ E'] {d : ℕ}

/-- The image of a compact submanifold under an injective map that immerses it. -/
theorem isSubmanifold_image {L : Set E} (hc : IsCompact L) (hL : HigherBord.IsSubmanifold d L)
    {f : E → E'} (hf : ContDiff ℝ ∞ f) (hi : InjOn f L)
    (him : ∀ y ∈ L, ∀ v ∈ tangent L y, fderiv ℝ f y v = 0 → v = 0) :
    HigherBord.IsSubmanifold d (f '' L) ∧
      ∀ y ∈ L, tangent (f '' L) (f y) = (tangent L y).map (fderiv ℝ f y : E →ₗ[ℝ] E') := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : FiniteDimensional ℝ E' := FiniteDimensional.complexToReal E'
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have key : ∀ y ∈ L, ∃ (c : ℕ) (F : E' → Fin c → ℝ), c + d = finrank ℝ E' ∧
      HigherBord.IsLocalEquation (f '' L) (f y) F ∧
        tangent (f '' L) (f y) = (tangent L y).map (fderiv ℝ f y : E →ₗ[ℝ] E') := fun y hy => by
    obtain ⟨C⟩ := hL.exists_graphChart hy
    obtain ⟨c, F, -, hF⟩ := hL y hy
    have ht : tangent L y = LinearMap.range
        (fderiv ℝ C.param 0 : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] E) := by
      rw [tangent_eq_ker hy hF, ← HigherBord.tangentSpace_eq_ker hF hy,
        ← C.tangentSpace_eq_range (Metric.mem_ball_self C.radius_pos), C.param_zero]
    have hd : fderiv ℝ (f ∘ C.param) 0 = (fderiv ℝ f y).comp (fderiv ℝ C.param 0) := by
      rw [fderiv_comp 0 (hf.differentiable (by simp) _)
        (C.contDiff_param.differentiable (by simp) _), C.param_zero]
    have huniv : HigherBord.IsLocalEquation univ (0 : EuclideanSpace ℝ (Fin d))
        (fun _ => (0 : Fin 0 → ℝ)) :=
      ⟨contDiff_const, fun _ => ⟨0, Subsingleton.elim _ _⟩, univ, isOpen_univ, trivial, by
        ext; simp⟩
    obtain ⟨c', F', hc', hF', hker⟩ := huniv.exists_image (M' := f '' L) (hf.comp C.contDiff_param)
      (fun u v huv => by
        rw [hd] at huv
        have h1 := him y hy (fderiv ℝ C.param 0 (u - v)) (ht ▸ ⟨u - v, rfl⟩) (by
          rw [map_sub, map_sub, sub_eq_zero]
          exact huv)
        have h2 := C.proj_fderiv_param 0 (u - v)
        rw [h1, map_zero] at h2
        exact sub_eq_zero.1 h2.symm)
      (by
        filter_upwards [Metric.ball_mem_nhds 0 C.radius_pos] with u hu _
        exact mem_image_of_mem f (C.param_mem hu).1)
      fun W hW => by
        obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
        let C' := C.restrict (min r C.radius) (lt_min hr C.radius_pos) (min_le_right _ _) univ
          isOpen_univ (subset_univ _)
        have h1 : IsClosed (f '' (L \ C'.nhd)) :=
          ((hc.diff C'.isOpen_nhd).image hf.continuous).isClosed
        have h2 : f y ∉ f '' (L \ C'.nhd) := by
          rintro ⟨z, hz, hzy⟩
          exact hz.2 (hi hz.1 hy hzy ▸ C'.mem_nhd)
        filter_upwards [h1.isOpen_compl.mem_nhds (show (f ∘ C.param) 0 ∈ _ by
          rw [Function.comp_apply, C.param_zero]; exact h2)] with z hz hzL
        obtain ⟨x, hx, rfl⟩ := hzL
        have hx' : x ∈ C'.nhd := by_contra fun h => hz ⟨x, ⟨hx, h⟩, rfl⟩
        obtain ⟨h3, h4⟩ := C'.param_proj hx hx'
        exact ⟨_, ⟨trivial, hrW (Metric.ball_subset_ball (min_le_left _ _) h3)⟩, congrArg f h4⟩
    rw [Function.comp_apply, C.param_zero] at hF' hker
    refine ⟨c', F', by simpa using hc', hF', ?_⟩
    rw [tangent_eq_ker (mem_image_of_mem f hy) hF', ht]
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hker, hd]
    simp
  exact ⟨by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, F, h1, h2, -⟩ := key y hy
    exact ⟨c, F, h1, h2⟩, fun y hy => by
    obtain ⟨-, -, -, -, h⟩ := key y hy
    exact h⟩

end FurtherTheory.SymplecticKhovanov
