/-
Functions carried along orbits from a level.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Follow.Tangent
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Walls

/-!
# Functions constant along orbits

A function of a manifold gives near the orbits which cross a level a function which is constant
along them and agrees with it on the level.  It moves a side of a surface in the level to the
other levels of the same orbits.

## Main results

* `HandleCalculus.Trisect.exists_invariant_extension`: the function, near any compact set of
  crossed points.
* `HandleCalculus.Trisect.exists_curve_in_level`: curves in a level with given velocity.
* `HandleCalculus.Trisect.linearIndependent_of_invariant`: such a function is transverse in the
  other levels where the first is in the first level.
-/

noncomputable section

open Set Filter Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}

/-- Functions which agree on a regular level near a point have the same differential along it
there. -/
theorem differential_eq_of_eq_on_level {a u w : M → ℝ} (ha : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ a)
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) (hw : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ w) {x : M}
    (he : ∀ᶠ y in 𝓝 x, a y = 0 → u y = w y) (hx : a x = 0)
    {z : EuclideanSpace ℝ (Fin 4)} (hz : differential (𝓡 4) 𝓘(ℝ, ℝ) a x z ≠ 0)
    {v : EuclideanSpace ℝ (Fin 4)} (hv : differential (𝓡 4) 𝓘(ℝ, ℝ) a x v = 0) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) u x v = differential (𝓡 4) 𝓘(ℝ, ℝ) w x v := by
  have h1 := differential_add_eq_zero_of_eq_neg (b := fun y => -w y) (c := u) ha hw.neg hu
    (he.mono fun y hy h0 => by rw [hy h0, neg_neg]) hx hz hv
  have hneg : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => -w y) x =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) w x :=
    (((hw x).mdifferentiableAt (by simp)).hasMFDerivAt.neg).mfderiv
  rw [hneg] at h1
  simp only [neg_apply] at h1
  linarith

variable [T2Space M] [CompactSpace M]

/-- A smooth function on the crossings extends from a compact set of crossed points to a smooth
function. -/
theorem exists_invariant_extension (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {C : Set M}
    (hC : IsCompact C) (hCc : C ⊆ IsFlowCut.crossed φ h) {u : M → ℝ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) :
    ∃ ũ : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ũ ∧
      ∀ x ∈ C, ũ =ᶠ[𝓝 x] fun y => u (crossPoint φ h y) := by
  obtain ⟨K, hK, hCK, hKD⟩ := exists_compact_between hC (isOpen_crossed hh hφ) hCc
  obtain ⟨ρ, hρ0, hρ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 4)
    (n := (⊤ : ℕ∞)) (isOpen_interior (s := K)).isClosed_compl hC.isClosed
    (disjoint_left.2 fun y hy hyC => hy (hCK hyC))
  refine ⟨fun y => ρ y * u (crossPoint φ h y), contMDiff_of_tsupport fun y hy => ?_, fun x hx => ?_⟩
  · have hyK : y ∈ K := by
      refine closure_minimal (fun z (hz : ρ z ≠ 0) => ?_) hK.isClosed (tsupport_mul_subset_left hy)
      by_contra hzK
      exact hz ((eventually_nhdsSet_iff_forall.1 hρ0 z
        fun hzi => hzK (interior_subset hzi)).self_of_nhds)
    exact ρ.contMDiff.contMDiffAt.mul
      (hu.contMDiffAt.comp y (contMDiffAt_crossPoint hh hφ (hKD hyK)))
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hρ1 x hx] with y hy
    simp [hy]

omit [T2Space M] [CompactSpace M] in
/-- Near a crossed point a function which is constant along orbits has no rate along the field. -/
theorem differential_invariant_apply (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {u ũ : M → ℝ}
    (hũ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ũ) {x : M} (hx : x ∈ IsFlowCut.crossed φ h)
    (he : ũ =ᶠ[𝓝 x] fun y => u (crossPoint φ h y)) :
    differential (𝓡 4) 𝓘(ℝ, ℝ) ũ x (X x) = 0 := by
  refine hφ.differential_eq_of_hasDerivAt hũ ?_
  refine (hasDerivAt_const (0 : ℝ) (ũ x)).congr_of_eventuallyEq ?_
  have hc : Tendsto (fun t => φ t x) (𝓝 0) (𝓝 x) :=
    (hφ.continuous.comp (continuous_id.prodMk continuous_const)).tendsto' 0 x (hφ.map_zero x)
  filter_upwards [hc.eventually he] with t ht
  rw [ht, crossPoint_flow hh hφ hx]
  exact he.self_of_nhds.symm

/-- In the level of a cut there is a curve with a given velocity tangent to it. -/
theorem exists_curve_in_level (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M} (hx : h x = 0)
    {w : EuclideanSpace ℝ (Fin 4)} (hw : differential (𝓡 4) 𝓘(ℝ, ℝ) h x w = 0) :
    ∃ γ : ℝ → M, γ 0 = x ∧ ContinuousAt γ 0 ∧ (∀ᶠ t in 𝓝 0, h (γ t) = 0) ∧
      ∀ u : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
        HasDerivAt (fun t => u (γ t)) (differential (𝓡 4) 𝓘(ℝ, ℝ) u x w) 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 4)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hxD : x ∈ IsFlowCut.crossed φ h := ⟨0, by rwa [hφ.map_zero]⟩
  set c : ℝ → M := fun t => e.symm (e x + t • w)
  have hc0 : c 0 = x := by simp [c, e.left_inv hxe]
  have hcc : ContinuousAt c 0 := (e.continuousAt_symm (e.map_source hxe)).comp_of_eq
    (by fun_prop) (by simp)
  have hfix : crossPoint φ h x = x := (crossPoint_eq_of_flow_eq hh hφ (hφ.map_zero x) hx).2
  have hD : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ IsFlowCut.crossed φ h :=
    hcc.preimage_mem_nhds (by rw [hc0]; exact (isOpen_crossed hh hφ).mem_nhds hxD)
  refine ⟨fun t => crossPoint φ h (c t), show crossPoint φ h (c 0) = x by rw [hc0, hfix],
    ((contMDiffAt_crossPoint hh hφ hxD).continuousAt).comp_of_eq hcc hc0,
    hD.mono fun t ht => apply_crossPoint ht, fun u hu => ?_⟩
  obtain ⟨ũ, hũ, hũe⟩ := exists_invariant_extension hh hφ (C := {x}) isCompact_singleton
    (singleton_subset_iff.2 hxD) hu
  have he := hũe x rfl
  have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) ũ x w = differential (𝓡 4) 𝓘(ℝ, ℝ) u x w := by
    refine differential_eq_of_eq_on_level hh.contMDiff hũ hu ?_ hx (hh.pos x hx).ne' hw
    filter_upwards [he] with y hy h0
    rw [hy, (crossPoint_eq_of_flow_eq hh hφ (hφ.map_zero y) h0).2]
  have hstrict : HasFDerivAt (ũ ∘ e.symm) (fderiv ℝ (ũ ∘ e.symm) (e x)) (e x) :=
    (((contMDiffOn_iff_contDiffOn.1 (hũ.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas x)))).contDiffAt
        (e.open_target.mem_nhds (e.map_source hxe))).differentiableAt (by simp)).hasFDerivAt
  have hde : fderiv ℝ (ũ ∘ e.symm) (e x) w = differential (𝓡 4) 𝓘(ℝ, ℝ) ũ x w := by
    rw [differential, ((hũ x).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hline : HasDerivAt (fun t : ℝ => e x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (e x)
  have h1 := hstrict.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  rw [hde, hd] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hcc.tendsto.eventually (hc0.symm ▸ he)] with t ht
  exact ht.symm

/-- Where a function cuts a surface transversely out of a level, its extension constant along
orbits cuts the orbits of the surface transversely out of every other level. -/
theorem linearIndependent_of_invariant {h' : M → ℝ} (hh : IsFlowCut X h) (hh' : IsFlowCut X h')
    (hφ : IsFlowOf φ X) {u ũ : M → ℝ} (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u)
    (hũ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ũ) {x : M} (hx : x ∈ IsFlowCut.crossed φ h)
    (hx' : h' x = 0) (he : ũ =ᶠ[𝓝 x] fun y => u (crossPoint φ h y))
    (hi : LinearIndependent ℝ ![differential (𝓡 4) 𝓘(ℝ, ℝ) h (crossPoint φ h x),
      differential (𝓡 4) 𝓘(ℝ, ℝ) u (crossPoint φ h x)]) :
    LinearIndependent ℝ
      ![differential (𝓡 4) 𝓘(ℝ, ℝ) h' x, differential (𝓡 4) 𝓘(ℝ, ℝ) ũ x] := by
  set y := crossPoint φ h x
  set T := IsFlowCut.crossTime φ h x
  have hy : h y = 0 := apply_crossPoint hx
  obtain ⟨-, w, -, -, hw, hw1⟩ := exists_dual_of_linearIndependent_pair hi
  obtain ⟨γ, hγ0, hγc, hγh, hγd⟩ := exists_curve_in_level hh hφ hy hw
  have hback : ContMDiff (𝓡 4) (𝓡 4) ∞ (φ T) :=
    hφ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hTx : φ T y = x := hφ.apply_neg _ _
  -- `ũ` moved back to the first level is `u` along the curve
  have hd : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => ũ (φ T z)) y w = 1 := by
    refine ((hγd _ (hũ.comp hback)).unique ((hw1 ▸ hγd u hu).congr_of_eventuallyEq ?_))
    have hlim : Tendsto (fun t => φ T (γ t)) (𝓝 0) (𝓝 x) := by
      have := (hback.continuous.tendsto y).comp (hγ0 ▸ hγc.tendsto)
      rwa [hTx] at this
    filter_upwards [hγh, hlim.eventually he] with t ht ht'
    show ũ (φ T (γ t)) = u (γ t)
    rw [ht', (crossPoint_eq_of_flow_eq hh hφ (x := φ T (γ t)) (y := γ t) (t := -T)
      (hφ.neg_apply _ _) ht).2]
  have hne : differential (𝓡 4) 𝓘(ℝ, ℝ) ũ x ≠ 0 := by
    intro h0
    have hc := mfderiv_comp y (g := ũ) (f := φ T) ((hũ _).mdifferentiableAt (by simp))
      ((hback _).mdifferentiableAt (by simp))
    have h0' : mfderiv (𝓡 4) 𝓘(ℝ, ℝ) ũ (φ T y) = 0 := hTx.symm ▸ h0
    have : differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => ũ (φ T z)) y w = 0 := by
      show mfderiv (𝓡 4) 𝓘(ℝ, ℝ) (ũ ∘ φ T) y w = 0
      rw [hc, h0']
      rfl
    linarith
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have hX := DFunLike.congr_fun hst (X x)
  simp only [add_apply, smul_apply, smul_eq_mul,
    differential_invariant_apply hh hφ hũ hx he, mul_zero, add_zero, zero_apply] at hX
  have hs : s = 0 := (mul_eq_zero.1 hX).resolve_right (hh'.pos x hx').ne'
  refine ⟨hs, ?_⟩
  by_contra ht
  rw [hs, zero_smul, zero_add] at hst
  exact hne ((smul_eq_zero.1 hst).resolve_left ht)

end HandleCalculus.Trisect

end
