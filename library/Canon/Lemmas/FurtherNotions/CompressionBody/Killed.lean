/-
The circles that are killed in a compression body.
-/
import Canon.Lemmas.FurtherNotions.CompressionBody.Basic
import Canon.Lemmas.Sutured.Slides.PotentialExtension
import Canon.Lemmas.Sutured.Slides.Systems

/-!
# Circles killed in a compression body

A local cocycle on the surface that has potentials on the circles of a compression body extends
over the body: near the circles it can be made trivial, and then it continues by `1` over the
handles.  So the circles of one compression body kill those of every other one that is mapped to
it with the bottom fixed.

## Main results

* `FurtherNotions.IsHandleAttachment.exists_isLocalCocycle`: the extension over handles.
* `FurtherNotions.CompressionBody.isKilledBy`: the circles that are killed.
-/

open Set Function Filter Topology FloerAnalysis IsLocalCocycle
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherNotions

/-- A local diffeomorphism maps neighbourhoods to neighbourhoods. -/
private theorem map_nhds_eq {W M : Type*} [TopologicalSpace W] [TopologicalSpace M]
    [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W]
    [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) M] {f : W → M} {x : W}
    (h : IsLocalDiffeomorphAt productModel productModel ∞ f x) : map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨Φ, hx, hf⟩ := h
  rw [map_congr (hf.eventuallyEq_of_mem (Φ.open_source.mem_nhds hx)), hf hx]
  exact Φ.toOpenPartialHomeomorph.map_nhds_eq hx

/-- **Cocycles extend over handles** when they are trivial near the closed set in whose place the
handles are. -/
theorem IsHandleAttachment.exists_isLocalCocycle {W M : Type*} [TopologicalSpace W]
    [TopologicalSpace M] [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) W]
    [ChartedSpace (ModelProd ℂ (EuclideanHalfSpace 1)) M] {ι : Type*} {K : Set W}
    {q : ι → ℂ × I → W} {j : W → M} {h : ι → ℂ × I → M} (A : IsHandleAttachment K q j h)
    {G : Type*} [Group G] {φ : W → W → G} (hφ : IsLocalCocycle φ)
    (h1 : ∀ i s, ∀ᶠ p in 𝓝 ((0 : ℂ), (s : I)), p.1 ≠ 0 → ∀ᶠ y in 𝓝 (q i p), φ (q i p) y = 1) :
    ∃ ψ : M → M → G, IsLocalCocycle ψ ∧ ∀ x ∉ K, ∀ y ∉ K, ψ (j x) (j y) = φ x y := by
  obtain ⟨F, hF, hF'⟩ := A.exists_desc some fun _ _ => none
  let ψ : M → M → G := fun m n => ((F m).bind fun x => (F n).map fun y => φ x y).getD 1
  have hψ : ∀ x ∉ K, ∀ y ∉ K, ψ (j x) (j y) = φ x y := fun x hx y hy => by
    simp [ψ, hF x hx, hF y hy]
  have hψ0 : ∀ i s n, ψ (h i (0, s)) n = 1 := fun i s n => by simp [ψ, hF' i s]
  have hK : ∀ x ∉ K, ∀ᶠ y in 𝓝 x, y ∉ K := fun x hx => A.isClosed.isOpen_compl.mem_nhds hx
  have hj : ∀ x ∉ K, 𝓝 (j x) = map j (𝓝 x) := fun x hx =>
    (map_nhds_eq (A.isLocalDiffeomorphAt x hx)).symm
  refine ⟨ψ, ⟨fun m => ?_, fun m => ?_⟩, hψ⟩
  · rcases A.cover m with ⟨x, hx, rfl⟩ | ⟨i, s, rfl⟩
    · rw [hψ x hx x hx, hφ.self]
    · exact hψ0 i s _
  · rcases A.cover m with ⟨x, hx, rfl⟩ | ⟨i, s, rfl⟩
    · rw [hj x hx, eventually_map]
      filter_upwards [hφ.trans x, hK x hx] with y hy hyK
      rw [hj y hyK, eventually_map]
      filter_upwards [hy, hK y hyK] with z hz hzK
      rw [hψ x hx z hzK, hψ x hx y hyK, hψ y hyK z hzK, hz]
    · rw [← map_nhds_eq (A.isLocalDiffeomorph i (0, s)), eventually_map]
      filter_upwards [h1 i s] with p hp
      by_cases h0 : p.1 = 0
      · obtain ⟨w, t⟩ := p
        obtain rfl : w = 0 := h0
        exact Eventually.of_forall fun n => by rw [hψ0, hψ0, hψ0, one_mul]
      · have hpK := A.notMem i p h0
        rw [A.apply_eq i p h0, hj _ hpK, eventually_map]
        filter_upwards [hp h0, hK _ hpK] with y hy hyK
        rw [hψ0, hψ0, hψ _ hpK y hyK, hy, one_mul]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {ι κ : Type*} {δ : ι → Circle → X}
  {δ' : κ → Circle → X}

namespace IsTubeFamily

variable {a : ι → Circle × ℝ → X} (h : IsTubeFamily δ a)
include h

/-- Tubes are continuous. -/
theorem continuous (i : ι) : Continuous (a i) := (h.isLocalDiffeomorph i).contMDiff.continuous

/-- The circles are compact. -/
theorem isCompact_range (i : ι) : IsCompact (range (δ i)) := by
  rw [← h.range_core i]
  exact _root_.isCompact_range ((h.continuous i).comp (by fun_prop))

/-- The circles are disjoint. -/
theorem disjoint_range : Pairwise fun i k => Disjoint (range (δ i)) (range (δ k)) :=
  fun i k hik => by
    show Disjoint (range (δ i)) (range (δ k))
    rw [← h.range_core i, ← h.range_core k]
    exact (h.disjoint hik).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)

end IsTubeFamily

namespace CompressionBody

/-- A cocycle on a compression body is carried along the circles at the bottom: they bound discs
in the handles. -/
theorem exists_follows_core (C : CompressionBody δ) {G : Type*} [Group G]
    {ψ : C.carrier → C.carrier → G} (hψ : IsLocalCocycle ψ) (i : ι) :
    ∃ μ : Circle → G, Follows ψ (fun u => C.product (C.tube i (u, 0), 0)) μ := by
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let l : I := cornerLevel (1, m)
  have hl : l < 1 := by
    have : ((l : ℝ))⁻¹ = 1 + ‖(1 : ℂ)‖ ^ 2 * (1 / 2 * (1 - 1 / 2)) := coe_cornerLevel_inv (1, m)
    rw [norm_one] at this
    have h2 : (l : ℝ) = 4 / 5 := by rw [← inv_inv (l : ℝ), this]; norm_num
    exact Subtype.coe_lt_coe.1 (by rw [h2]; norm_num)
  -- the disc in the handle
  obtain ⟨ν, hν⟩ := exists_follows_of_homotopy hψ
    (K := fun p : I × Circle => C.handle i ((p.1 : ℝ) * (p.2 : ℂ), m))
    ((C.isHandleAttachment.isLocalDiffeomorph i).contMDiff.continuous.comp (by fun_prop))
    (ν := fun _ => 1) fun u => Eventually.of_forall fun v => by simp [hψ.self]
  -- the annulus below it
  have hc : Continuous fun p : I × Circle =>
      C.product (C.tube i (p.2, 0), unitInterval.symm p.1 * l) := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hp : (C.tube i (p.2, 0), unitInterval.symm p.1 * l) ∉ topCircles δ := fun h =>
      (unitInterval.mul_le_right.trans_lt hl).ne h.1
    refine ContinuousAt.comp (g := C.product)
      (C.isHandleAttachment.isLocalDiffeomorphAt _ hp).contMDiffAt.continuousAt ?_
    have := C.isTubeFamily.continuous i
    exact Continuous.continuousAt (by fun_prop)
  have hcore : ∀ u : Circle, C.handle i (((1 : I) : ℝ) * (u : ℂ), m) =
      C.product (C.tube i (u, 0), unitInterval.symm 0 * l) := fun u => by
    have hu : (u : ℂ) ≠ 0 := u.coe_ne_zero
    rw [show ((1 : I) : ℝ) * (u : ℂ) = u by simp, C.isHandleAttachment.apply_eq i (u, m) hu,
      unitInterval.symm_zero, one_mul]
    refine congrArg C.product (Prod.ext (congrArg (C.tube i) (Prod.ext ?_ ?_)) (Subtype.ext ?_))
    · simpa using PlanarDomain.dir_mul_coe one_pos u
    · show ‖(u : ℂ)‖ * (2 * (1 / 2) - 1) = 0
      norm_num
    · show (1 + ‖(u : ℂ)‖ ^ 2 * _)⁻¹ = (1 + ‖(1 : ℂ)‖ ^ 2 * _)⁻¹
      rw [Circle.norm_coe, norm_one]
  obtain ⟨μ, hμ⟩ := exists_follows_of_homotopy hψ hc (ν := ν) (by simpa only [hcore] using hν)
  exact ⟨μ, by simpa using hμ⟩

/-- **The circles of a compression body are killed** by those of every compression body to which
it is mapped with the bottom fixed. -/
theorem isKilledBy [T2Space X] [Finite ι] (C : CompressionBody δ) (C' : CompressionBody δ')
    {f : C'.carrier → C.carrier} (hf : Continuous f)
    (hfb : ∀ x, f (C'.product (x, 0)) = C.product (x, 0)) (k : κ) :
    Sutured.Slides.IsKilledBy (fun i => range (δ i)) (range (δ' k)) := by
  intro G _ φ hφ hA
  have := ChartedSpace.locallyCompactSpace ℂ X
  have hcl := fun i => (C.isTubeFamily.isCompact_range i).isClosed
  obtain ⟨φ', hφ', hkill, N, hN, hKN, hφN⟩ :=
    (Killed.iUnion hcl C.isTubeFamily.disjoint_range hA).exists_gauge hφ
      (isCompact_iUnion C.isTubeFamily.isCompact_range)
  refine hkill _ ?_
  obtain ⟨ψ, hψ, hψe⟩ := C.isHandleAttachment.exists_isLocalCocycle
    (isLocalCocycle_comap hφ' continuous_fst) fun i s => by
      have hev := eventually_attachingMap_mem (C.isTubeFamily.continuous i) (V := N ×ˢ univ)
        fun u => prod_mem_nhds (hN.mem_nhds (hKN (mem_iUnion.2
          ⟨i, (C.isTubeFamily.range_core i).subset ⟨u, rfl⟩⟩))) univ_mem
      filter_upwards [(continuous_fst.tendsto ((0 : ℂ), s)).eventually hev] with p hp _
      exact (continuous_fst.tendsto _).eventually (hφN _ (hp p.2).1)
  obtain ⟨μ, hμ⟩ := C'.exists_follows_core (isLocalCocycle_comap hψ hf) k
  rw [← C'.isTubeFamily.range_core k]
  have hc := (C'.isTubeFamily.continuous k).comp
    (show Continuous fun u : Circle => (u, (0 : ℝ)) by fun_prop)
  have hb : ∀ x : X, (x, (0 : I)) ∉ topCircles δ := fun x h => zero_ne_one h.1
  refine killed_range (ν := μ) (hc.isClosedEmbedding fun u v h =>
    congrArg Prod.fst (C'.isTubeFamily.injective k h)).isEmbedding fun u =>
      (hμ u).mono fun v hv => ?_
  simp only [hfb, hψe _ (hb _) _ (hb _)] at hv
  exact hv

end CompressionBody

end FurtherNotions

end
