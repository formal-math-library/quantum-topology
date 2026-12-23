import Canon.Bridge.Proofs.PiecewiseLinear.Ends.Basic
import Canon.Lemmas.FurtherProofs.PLTopology.Proofs.Polyhedra
import Canon.Lemmas.StatementNotions.PLTopology.Germs

/-!
# Germs of polyhedra

Maps that are piecewise linear on a set are piecewise affine there, and piecewise-affine maps are
piecewise linear near every point.  So isomorphisms of germs of polyhedra come from piecewise-affine
bijections of compact polyhedra.

## Main results

* `PLTopology.isPL_iff_isPiecewiseAffineOn`: piecewise-linear maps as ambient maps.
* `PLTopology.IsGermIso.exists_bijOn`: isomorphisms of germs of polyhedra are restrictions of
  piecewise-affine bijections of compact polyhedra.
-/

open Set Filter Topology Canon Geometry.SimplicialComplex PLBlob

namespace PLTopology

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A piecewise-affine map is piecewise linear near every point. -/
theorem exists_isPLOn {f : E → F} {s : Set E} (hf : IsPiecewiseAffineOn f s) {x : E} (hx : x ∈ s) :
    ∃ U ∈ 𝓝[s] x, IsPLOn f U := by
  classical
  obtain ⟨U, hU, A, hA, hUA⟩ := hf.2 x hx
  refine ⟨s ∩ U, inter_mem self_mem_nhdsWithin hU, hf.1.mono inter_subset_left,
    hA.toFinset.image fun a : E →ᴬ[ℝ] F ↦ (a : E →ᵃ[ℝ] F), fun y hy ↦ ?_⟩
  obtain ⟨a, ha, hya⟩ := hUA y hy.2
  exact ⟨a, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha), hya⟩

/-- A map that is piecewise affine everywhere is piecewise linear near every point. -/
theorem exists_nhds_isPLOn {f : E → F} (hf : IsPiecewiseAffineOn f univ) (x : E) :
    ∃ U ∈ 𝓝 x, IsPLOn f U :=
  nhdsWithin_univ x ▸ exists_isPLOn hf (mem_univ x)

/-- A piecewise-linear map is piecewise affine. -/
theorem IsPLOn.isPiecewiseAffineOn [FiniteDimensional ℝ E] {f : E → F} {s : Set E}
    (hf : IsPLOn f s) : IsPiecewiseAffineOn f s := by
  obtain ⟨A, hA⟩ := hf.2
  let c : (E →ᵃ[ℝ] F) → E →ᴬ[ℝ] F := fun a ↦ ⟨a, a.continuous_of_finiteDimensional⟩
  refine ⟨hf.1, fun x _ ↦ ⟨s, self_mem_nhdsWithin, c '' A, A.finite_toSet.image c, fun y hy ↦ ?_⟩⟩
  obtain ⟨a, ha, hya⟩ := hA y hy
  exact ⟨c a, mem_image_of_mem c ha, hya⟩

/-- A map between subsets of normed spaces, the first finite-dimensional, is piecewise linear if and
only if the ambient map that restricts to it is piecewise affine on the source. -/
theorem isPL_iff_isPiecewiseAffineOn [FiniteDimensional ℝ V] {P : Set V} {Q : Set W} {f : P → Q}
    {F : V → W} (hF : ∀ x : P, F x = f x) : IsPL f ↔ IsPiecewiseAffineOn F P := by
  classical
  have hc : Continuous f ↔ ContinuousOn F P := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_induced_rng]
    exact iff_of_eq (congrArg _ (funext fun x ↦ (hF x).symm))
  rw [isPL_iff, hc]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨u, hu, A, hA⟩ := h ⟨x, hx⟩
    let c : (V →ᵃ[ℝ] W) → V →ᴬ[ℝ] W := fun a ↦ ⟨a, a.continuous_of_finiteDimensional⟩
    refine ⟨_, mem_nhds_subtype_iff_nhdsWithin.1 hu, c '' A, A.finite_toSet.image c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, hya⟩ := hA y hy
    exact ⟨c a, mem_image_of_mem c ha, (hF y).trans hya⟩
  · obtain ⟨U, hU, A, hA, hUA⟩ := h x x.2
    refine ⟨_, preimage_coe_mem_nhds_subtype.2 hU,
      hA.toFinset.image fun a : V →ᴬ[ℝ] W ↦ (a : V →ᵃ[ℝ] W), fun y hy ↦ ?_⟩
    obtain ⟨a, ha, hya⟩ := hUA y hy
    exact ⟨a, Finset.mem_image_of_mem _ (hA.mem_toFinset.2 ha), (hF y).symm.trans hya⟩

/-- An isomorphism of germs of polyhedra is the restriction of a piecewise-affine bijection of
compact polyhedra with these germs. -/
theorem IsGermIso.exists_bijOn [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f : E → F}
    {g : F → E} {P : Set E} {x : E} {Q : Set F} {y : F} (h : IsGermIso f g P x Q y) {A : Set E}
    (hA : IsCompactPolyhedron A) (hAP : ∀ᶠ z in 𝓝 x, z ∈ A ↔ z ∈ P) :
    ∃ A' B', IsCompactPolyhedron A' ∧ IsCompactPolyhedron B' ∧ (∀ᶠ z in 𝓝 x, z ∈ A' ↔ z ∈ P) ∧
      (∀ᶠ w in 𝓝 y, w ∈ B' ↔ w ∈ Q) ∧ IsPiecewiseAffineBijOn f A' B' := by
  obtain ⟨U, hU, hf⟩ := h.left_affine
  replace hf := hf.isPiecewiseAffineOn
  obtain ⟨C, hC, hCU, hCc⟩ := exists_isCompactPolyhedron_nhds
    (((eventually_nhdsWithin_iff.1 (show ∀ᶠ z in 𝓝[P] x, z ∈ U from hU)).and
      (eventually_nhdsWithin_iff.1 h.left_inv)).and hAP)
  have hmem : ∀ z ∈ A ∩ C, z ∈ P ∧ z ∈ U ∧ f z ∈ Q ∧ g (f z) = z := fun z hz ↦
    have hP := (hCU hz.2).2.1 hz.1
    ⟨hP, (hCU hz.2).1.1 hP, (hCU hz.2).1.2 hP⟩
  have hfA : IsPiecewiseAffineOn f (A ∩ C) := hf.mono fun z hz ↦ (hmem z hz).2.1
  have hAC := isCompactPolyhedron_inter hA hCc
  refine ⟨A ∩ C, f '' (A ∩ C), hAC, GluingSpines.isCompactPolyhedron_image hAC hfA, ?_, ?_, hfA,
    InjOn.bijOn_image fun z hz w hw he ↦ ?_⟩
  · filter_upwards [hAP, hC] with z hz hzC
    exact ⟨fun h ↦ hz.1 h.1, fun h ↦ ⟨hz.2 h, hzC⟩⟩
  · have ht := tendsto_nhdsWithin_iff.1 h.symm.tendsto
    filter_upwards [eventually_nhdsWithin_iff.1 (ht.1.eventually (hAP.and hC)),
      eventually_nhdsWithin_iff.1 h.right_inv] with w hw hw'
    exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ (hmem z hz).2.2.1,
      fun hwQ ↦ ⟨g w, ⟨(hw hwQ).1.2 (hw' hwQ).1, (hw hwQ).2⟩, (hw' hwQ).2⟩⟩
  · rw [← (hmem z hz).2.2.2, he, (hmem w hw).2.2.2]

end PLTopology
