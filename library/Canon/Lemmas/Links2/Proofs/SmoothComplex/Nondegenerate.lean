import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Basic
import Canon.Published2.SmoothComplex.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# Complexes of class `C¹` in a manifold

`Canon.IsC1Complex` asks the map of a finite complex to be injective and, in each chart, strictly
differentiable within each face with injective differential. On a manifold of class `C¹` this says
that the map is injective and nondegenerate of class `C¹`, as in
`Published2.SmoothComplex.IsNondegenerate`.
-/

open Set Filter Geometry Metric
open scoped Manifold Topology

namespace Published2.Links.SmoothComplex

open Published2.SmoothComplex

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A strict differential within a set is a differential within it. -/
theorem hasDerivWithinAt {u : E → F} {A : E →L[ℝ] F} {C : Set E} {x : E}
    (h : Canon.StrictWithin u A C x) (hx : x ∈ C) : HasFDerivWithinAt u A C x :=
  HasFDerivAtFilter.mono h (prod_mono le_rfl (pure_le_nhdsWithin hx))

/-- Two differentials within a simplex agree on its directions. -/
theorem eq_of_mem_vectorSpan {u : E → F} {A B : E →L[ℝ] F} {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E)) (hA : HasFDerivWithinAt u A (convexHull ℝ (s : Set E)) x)
    (hB : HasFDerivWithinAt u B (convexHull ℝ (s : Set E)) x) {w : E}
    (hw : w ∈ vectorSpan ℝ (s : Set E)) : A w = B w := by
  have h {p : E} (hp : p ∈ convexHull ℝ (s : Set E)) : A (p - x) = B (p - x) :=
    hA.unique_on hB (mem_tangentConeAt_of_segment_subset
      ((convex_convexHull ℝ _).segment_subset hx hp))
  obtain ⟨c, p, q, hp, hq, rfl⟩ := Canon.exists_smul_sub_of_mem_vectorSpan
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx⟩)) hw
  rw [← sub_sub_sub_cancel_right p q x, map_smul, map_smul, map_sub A (p - x), map_sub B (p - x),
    h hp, h hq]

/-- Strict differentials within a simplex depend continuously on the point, in each direction of the
simplex. -/
theorem continuousOn_apply {u : E → F} {A : E → E →L[ℝ] F} {s : Finset E} {U : Set E}
    (hA : ∀ y ∈ convexHull ℝ (s : Set E) ∩ U,
      Canon.StrictWithin u (A y) (convexHull ℝ (s : Set E)) y) {w : E}
    (hw : w ∈ vectorSpan ℝ (s : Set E)) :
    ContinuousOn (fun y => A y w) (convexHull ℝ (s : Set E) ∩ U) := by
  intro x hx
  obtain ⟨c, p, q, hp, hq, rfl⟩ := Canon.exists_smul_sub_of_mem_vectorSpan
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨x, hx.1⟩)) hw
  suffices h : ∀ p ∈ convexHull ℝ (s : Set E),
      ContinuousWithinAt (fun y => A y (p - y)) (convexHull ℝ (s : Set E) ∩ U) x by
    have e (y : E) : A y (c • (p - q)) = c • (A y (p - y) - A y (q - y)) := by
      rw [← map_sub, sub_sub_sub_cancel_right, map_smul]
    exact (((h p hp).sub (h q hq)).const_smul c).congr (fun y _ => e y) (e x)
  intro p hp
  have key : (fun y => A y (p - y) - A x (p - y)) =o[𝓝[convexHull ℝ (s : Set E) ∩ U] x]
      fun y => p - y := by
    refine Asymptotics.isLittleO_iff.2 fun η hη => ?_
    obtain ⟨r, hr, hrx⟩ := (hA x hx).approx (half_pos hη)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds x hr)] with y hy hyr
    obtain ⟨r', hr', hry⟩ := (hA y hy).approx (half_pos hη)
    have hlim : Tendsto (fun t : ℝ => y + t • (p - y)) (𝓝[>] 0) (𝓝 y) := by
      have hc : Continuous fun t : ℝ => y + t • (p - y) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht₀, ht₁⟩, ht, ht'⟩ := (((eventually_mem_nhdsWithin (a := (0 : ℝ))).and
      (eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (zero_lt_one (α := ℝ))))).and
        ((hlim.eventually (isOpen_ball.mem_nhds hyr)).and
          (hlim.eventually (ball_mem_nhds y hr')))).exists
    replace ht₀ : 0 < t := ht₀
    have ha := (convex_convexHull ℝ (s : Set E)).add_smul_sub_mem hy.1 hp ⟨ht₀.le, ht₁⟩
    have h := norm_sub_le_of_le (hrx _ ⟨ha, ht⟩ y ⟨hy.1, hyr⟩)
      (hry _ ⟨ha, ht'⟩ y ⟨hy.1, mem_ball_self hr'⟩)
    rw [sub_sub_sub_cancel_left, add_sub_cancel_left, map_smul, map_smul, ← smul_sub, norm_smul,
      norm_smul, ← add_mul, add_halves] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_left_comm _ _ _)) (norm_pos_iff.2 ht₀.ne')
  have h₁ : ContinuousWithinAt (fun y => A x (p - y)) (convexHull ℝ (s : Set E) ∩ U) x := by
    fun_prop
  have h₂ := (Asymptotics.isLittleO_one_iff ℝ).1 (key.trans_isBigO (Tendsto.isBigO_one ℝ
    (by fun_prop : ContinuousWithinAt (fun y => p - y) (convexHull ℝ (s : Set E) ∩ U) x)))
  simpa [ContinuousWithinAt] using h₂.add h₁

/-- A map that is strictly differentiable within a simplex at the points near `x` is of class `C¹`
within it at `x`. -/
theorem contDiffWithinAt_of_strictWithin {u : E → F} {s : Finset E} {x : E}
    (hx : x ∈ convexHull ℝ (s : Set E))
    (h : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x,
      ∃ A, Canon.StrictWithin u A (convexHull ℝ (s : Set E)) y) :
    ContDiffWithinAt ℝ 1 u (convexHull ℝ (s : Set E)) x := by
  set C := convexHull ℝ (s : Set E)
  set U := {y | ∃ A, Canon.StrictWithin u A C y}
  choose! A hA using fun y (hy : y ∈ C ∩ U) => hy.2
  have : FiniteDimensional ℝ (vectorSpan ℝ (s : Set E)) :=
    finiteDimensional_vectorSpan_of_finite ℝ s.finite_toSet
  obtain ⟨π, hπ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (vectorSpan ℝ (s : Set E))
  have hU : C ∩ U ∈ 𝓝[insert x C] x := by
    rw [insert_eq_of_mem hx]
    exact inter_mem self_mem_nhdsWithin h
  have hxU : x ∈ C ∩ U := ⟨hx, mem_of_mem_nhdsWithin hx h⟩
  refine (contDiffWithinAt_succ_iff_hasFDerivWithinAt (n := 0) (by simp)).2
    ⟨C ∩ U, hU, by simp, fun y => ((A y).comp (Submodule.subtypeL _)).comp π, fun y hy => ?_, ?_⟩
  · refine (HasFDerivWithinAt.of_isLittleO ?_).mono (inter_subset_left (t := U))
    refine (hasDerivWithinAt (hA y hy) hy.1).isLittleO.congr' ?_ .rfl
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzy : z - y ∈ vectorSpan ℝ (s : Set E) :=
      Canon.vectorSpan_convexHull (s : Set E) ▸ vsub_mem_vectorSpan ℝ hz hy.1
    exact congrArg (u z - u y - A y ·) (congrArg Subtype.val (hπ ⟨_, hzy⟩)).symm
  · refine (contDiffWithinAt_zero hxU).2 ⟨univ, univ_mem, ?_⟩
    rw [inter_univ]
    have hc : ContinuousOn (fun y => (A y).comp (vectorSpan ℝ (s : Set E)).subtypeL) (C ∩ U) :=
      continuousOn_clm_apply.2 fun w => continuousOn_apply hA w.2
    exact hc.clm_comp continuousOn_const

variable {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) 1 M]
  {𝔄 : Set (OpenPartialHomeomorph M F)} {K : SimplicialComplex ℝ E} {h : E → M}

/-- **A complex is `C¹` in the charts of a manifold just when it is finite and mapped injectively
and nondegenerately of class `C¹`.** The charts are any that cover the manifold. -/
theorem isC1Complex_iff (h𝔄 : 𝔄 ⊆ IsManifold.maximalAtlas 𝓘(ℝ, F) 1 M)
    (hM : ∀ p : M, ∃ φ ∈ 𝔄, p ∈ φ.source) :
    Canon.IsC1Complex 𝔄 K h ↔
      K.faces.Finite ∧ InjOn h K.space ∧ IsNondegenerate 𝓘(ℝ, F) 1 K h := by
  refine ⟨fun H => ⟨H.finite, H.injOn, fun s hs => ⟨le_rfl, fun x hx => ?_, fun x hx L hL w hw h0 =>
    ?_⟩⟩, fun ⟨hfin, hinj, H⟩ => ⟨hfin, hinj, ?_, fun φ hφ s hs x hx hxφ => ?_⟩⟩
  · obtain ⟨φ, hφ, hxφ⟩ := hM (h x)
    have hc := (H.continuousOn x (K.convexHull_subset_space hs hx)).mono
      (K.convexHull_subset_space hs) |>.preimage_mem_nhdsWithin (φ.open_source.mem_nhds hxφ)
    have hu := contDiffWithinAt_of_strictWithin (u := φ ∘ h) hx (by
      filter_upwards [self_mem_nhdsWithin, hc] with y hy hyφ
      obtain ⟨A, hA, -⟩ := H.strict φ hφ s hs y hy hyφ
      exact ⟨A, hA⟩)
    refine ((contMDiffAt_symm_of_mem_maximalAtlas (h𝔄 hφ)
      (φ.map_source hxφ)).comp_contMDiffWithinAt x hu.contMDiffWithinAt).congr_of_eventuallyEq
        ?_ (φ.left_inv hxφ).symm
    filter_upwards [hc] with y hy using (φ.left_inv hy).symm
  · obtain ⟨φ, hφ, hxφ⟩ := hM (h x)
    obtain ⟨A, hA, hinj⟩ := H.strict φ hφ s hs x hx hxφ
    have hD := ((contMDiffAt_of_mem_maximalAtlas (h𝔄 hφ) hxφ).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt x hL
    exact hinj w hw ((eq_of_mem_vectorSpan hx (hasDerivWithinAt hA hx)
      (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 hD) hw).trans
        ((congrArg _ h0).trans (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ (h x)))))
  · have := hfin.to_subtype
    have hK := locallyFinite_of_finite fun t : K.faces => convexHull ℝ (t.1 : Set E)
    refine (hK.continuousOn_iUnion (fun t => t.1.finite_toSet.isClosed_convexHull ℝ)
      fun t => (H t t.2).2.1.continuousOn).mono fun x hx => ?_
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact mem_iUnion.2 ⟨⟨t, ht⟩, hxt⟩
  · have hu := (contMDiffAt_of_mem_maximalAtlas (h𝔄 hφ) hxφ).comp_contMDiffWithinAt x
      ((H s hs).2.1 x hx)
    obtain ⟨A, hA, hA'⟩ := Canon.StrictWithin.of_contDiffWithinAt (convex_convexHull ℝ _) hx
      (contMDiffWithinAt_iff_contDiffWithinAt.1 hu)
    refine ⟨A, hA, fun w hw h0 => ?_⟩
    have hD := ((contMDiffAt_symm_of_mem_maximalAtlas (h𝔄 hφ) (φ.map_source hxφ)).mdifferentiableAt
      one_ne_zero).hasMFDerivAt.comp_hasMFDerivWithinAt x hA'.hasMFDerivWithinAt
    refine (H s hs).2.2 x hx _ (hD.congr_of_eventuallyEq ?_ (φ.left_inv hxφ).symm) w hw
      ((congrArg _ h0).trans (map_zero (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) φ.symm (φ (h x)))))
    filter_upwards [((H s hs).2.1 x hx).continuousWithinAt.preimage_mem_nhdsWithin
      (φ.open_source.mem_nhds hxφ)] with y hy using (φ.left_inv hy).symm

end Published2.Links.SmoothComplex
