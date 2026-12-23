/-
The turns of tangent vectors of the level along loops pushed off a lower circle.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.LowerExit
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.DiscTurning

/-!
# Loops beside a lower circle

A loop near a saddle off its unstable plane, carried by the flow to the level, gives a loop beside
the lower circle.  In a spinor lift of the field along the flow lines the normal coordinate of
the carried vector turns on the level as often as at the saddle.

## Main results

* `FloerAnalysis.SpinClass.LowerFlow.reading_saddleField`: the field in the coordinates.
* `FloerAnalysis.SpinClass.LowerFlow.winds_level`: the turns on the level.
-/

open scoped Manifold ContDiff Topology
open Set Metric Function PoleDegree EulerVect ComplexConjugate
open scoped Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow

open _root_.FloerAnalysis.SpinClass _root_.FloerAnalysis.SpinClass.LowerFlow
open FurtherProofs.RationalSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q} (F : LowerFlow w g)
  (i : Fin g) (L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ)

/-- The point with the coordinates `Y` at a saddle. -/
def point (Y : ℝ × ℂ) : M := (F.e i).symm (axes Y)

/-- The trivialisation in the coordinates at a saddle. -/
def reading (Y : ℝ × ℂ) : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := chartReading L (F.e i) axes Y

/-- The exit of the point with the coordinates `y`. -/
def exitMap (y : R3) : M := F.exit ((F.e i).symm y)

/-- The vector of the level carried from the coordinates of a saddle, in the trivialisation. -/
def levelVector (Y U : ℝ × ℂ) : ℝ × ℂ :=
  L (F.exitMap i (axes Y)) (mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes Y) (axes U))

/-- In the coordinates the field is the saddle field. -/
theorem reading_saddleField {Y : ℝ × ℂ} (hY : axes Y ∈ (F.e i).target) :
    F.reading i L Y (saddleField Y) = L (F.point i Y) (w (F.point i Y)) := by
  set e := F.e i
  have hq : e.symm (axes Y) ∈ e.source := e.map_target hY
  have h1 : (show R3 from mfderiv (𝓡 3) (𝓡 3) e (e.symm (axes Y)) (w (e.symm (axes Y)))) =
      axes (saddleField Y) := by
    rw [(F.linear i).2 _ hq, e.right_inv hY]
    ext k
    fin_cases k <;> simp [axes, saddleField]
  have h2 : mfderiv (𝓡 3) (𝓡 3) e.symm (e (e.symm (axes Y)))
      (mfderiv (𝓡 3) (𝓡 3) e (e.symm (axes Y)) (w (e.symm (axes Y)))) = w (e.symm (axes Y)) :=
    congrArg (fun A => A (w (e.symm (axes Y)))) ((F.linear i).mDifferentiable.symm_comp_deriv hq)
  have key : ∀ y : R3, y = axes Y → ∀ u : TangentSpace (𝓡 3) y, (show R3 from u) =
    axes (saddleField Y) →
      mfderiv (𝓡 3) (𝓡 3) e.symm y u = w (e.symm (axes Y)) →
      F.reading i L Y (saddleField Y) = L (e.symm (axes Y)) (w (e.symm (axes Y))) := by
    rintro y rfl u hu e'
    show L (e.symm (axes Y)) (mfderiv (𝓡 3) (𝓡 3) e.symm (axes Y) (axes (saddleField Y))) = _
    rw [← hu]
    exact congrArg _ e'
  exact key _ (e.right_inv hY) _ h1 h2

/-- The reading is continuous. -/
theorem continuousOn_reading (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2) :
    ContinuousOn (F.reading i L) (axes ⁻¹' (F.e i).target) := by
  refine continuousOn_clm_apply.2 fun h => ?_
  have he := IsManifold.maximalAtlas_subset_of_le (show (1 : ℕ∞ω) ≤ ∞ by decide) (F.linear i).1
  have h1 : ContinuousOn (tangentMap (𝓡 3) (𝓡 3) (F.e i).symm)
      (Bundle.TotalSpace.proj ⁻¹' (F.e i).target) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas he).continuousOn_tangentMapWithin le_rfl
      (F.e i).open_target.uniqueMDiffOn).congr fun a ha =>
        (tangentMapWithin_eq_tangentMap ((F.e i).open_target.uniqueMDiffWithinAt ha)
          (mdifferentiableAt_symm_of_mem_maximalAtlas he ha)).symm
  have h2 : Continuous fun Y : ℝ × ℂ =>
      ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm (axes Y, axes h) :
        TangentBundle (𝓡 3) R3) :=
    (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
      (axes.continuous.prodMk continuous_const)
  exact hLc.comp_continuousOn (h1.comp h2.continuousOn fun Y hY => hY)

/-- The reading is injective. -/
theorem reading_injective (hLi : ∀ q, Injective (L q)) {Y : ℝ × ℂ}
    (hY : axes Y ∈ (F.e i).target) : Injective (F.reading i L Y) := fun _ _ hab =>
  axes.injective ((F.linear i).mDifferentiable.symm.mfderiv_injective hY (hLi _ hab))

/-- The reading keeps its orientation on connected sets. -/
theorem exists_orientation (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {C : Set (ℝ × ℂ)} (hC : IsPreconnected C)
    (hsub : C ⊆ axes ⁻¹' (F.e i).target) :
    ∃ o : ℤ, (o = 1 ∨ o = -1) ∧
      ∀ Y ∈ C, 0 < (o : ℝ) * LinearMap.det (F.reading i L Y).toLinearMap := by
  have hdet : ContinuousOn (fun Y => LinearMap.det (F.reading i L Y).toLinearMap) C :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((F.continuousOn_reading i L hLc).mono hsub)
  have hne : ∀ Y ∈ C, LinearMap.det (F.reading i L Y).toLinearMap ≠ 0 := fun Y hY =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (F.reading i L Y).toLinearMap
      ⟨F.reading_injective i L hLi (hsub hY),
        LinearMap.injective_iff_surjective.1 (F.reading_injective i L hLi (hsub hY))⟩)).ne_zero
  by_cases hneg : ∃ Y ∈ C, LinearMap.det (F.reading i L Y).toLinearMap < 0
  · obtain ⟨Y₀, hY₀, h0⟩ := hneg
    refine ⟨-1, Or.inr rfl, fun Y hY => ?_⟩
    by_contra hle
    obtain ⟨Y', hY', e⟩ := hC.intermediate_value hY₀ hY hdet
      (show (0 : ℝ) ∈ Icc _ _ from ⟨h0.le, by push_cast at hle; linarith⟩)
    exact hne Y' hY' e
  · refine ⟨1, Or.inl rfl, fun Y hY => ?_⟩
    rw [Int.cast_one, one_mul]
    exact (not_lt.1 fun h => hneg ⟨Y, hY, h⟩).lt_of_ne' (hne Y hY)

variable [T2Space M]

/-- The exit map in the coordinates is smooth. -/
theorem contMDiffAt_exitMap {y : R3} (hy : y ∈ (F.e i).target)
    (hc : (F.e i).symm y ∈ F.crossing) : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (F.exitMap i) y :=
  (F.contMDiffAt_exit hc).comp y
    ((contMDiffOn_symm_of_mem_maximalAtlas (F.linear i).1).contMDiffAt
      ((F.e i).open_target.mem_nhds hy))

/-- A carried vector is no multiple of the field if the vector at the saddle is none. -/
theorem mfderiv_exitMap_ne_zero {Y U : ℝ × ℂ} (hY : axes Y ∈ (F.e i).target)
    (hc : F.point i Y ∈ F.crossing) (hU : ∀ r : ℝ, U ≠ r • saddleField Y) :
    mfderiv (𝓡 3) (𝓡 3) (F.exitMap i) (axes Y) (axes U) ≠ 0 := fun h => by
  have hd := (F.linear i).mDifferentiable
  have hY' : F.point i Y ∈ (F.e i).source := (F.e i).map_target hY
  obtain ⟨r, hr⟩ := F.eq_smul_field_of_mfderiv_exit hc
    ((mfderiv_comp_apply (f := (F.e i).symm) (g := F.exit) (axes Y)
      ((F.contMDiffAt_exit hc).mdifferentiableAt (by simp)) (hd.mdifferentiableAt_symm hY)
      (axes U)).symm.trans h)
  refine hU r (F.reading_injective i (fun q => ((axes.symm : R3 →L[ℝ] ℝ × ℂ).toLinearMap.comp
    (show TangentSpace (𝓡 3) q →ₗ[ℝ] R3 from LinearMap.id)))
    (fun q a b hab => axes.symm.injective hab) hY ?_)
  rw [map_smul, F.reading_saddleField i _ hY]
  exact (congrArg axes.symm (show (show R3 from mfderiv (𝓡 3) (𝓡 3) (F.e i).symm
    (axes Y) (axes U)) =
    r • (show R3 from w (F.point i Y)) from hr)).trans (map_smul axes.symm r _)

/-- **The turns on the level.**  A lift of the field along the flow lines from the saddle to the
level gives the carried vector the turns it has at the saddle. -/
theorem winds_level (hLc : Continuous fun v : TangentBundle (𝓡 3) M => L v.1 v.2)
    (hLi : ∀ q, Injective (L q)) {z U : ℝ → ℝ × ℂ} (hz : Continuous z) (hU : Continuous U)
    (hzp : Periodic z (2 * π)) (hUp : Periodic U (2 * π))
    (ht : ∀ θ, axes (z θ) ∈ (F.e i).target) (hc : ∀ θ, F.point i (z θ) ∈ F.crossing)
    (hne : ∀ θ, ∀ r : ℝ, U θ ≠ r • saddleField (z θ)) {S : Set M}
    (hS : ∀ θ, ∀ τ ∈ Icc (0 : ℝ) 1,
      F.Θ (τ * F.time (F.point i (z θ))) (F.point i (z θ)) ∈ S)
    {s : M → ℂ × ℂ} (hs : ContinuousOn s S)
    (hsp : ∀ q ∈ S, IsSpinor (L q (w q)) (s q) ∧ s q ≠ 0) {n : ℤ}
    (h : Winds (fun θ => normal (s (F.point i (z θ))) (F.reading i L (z θ) (U θ))) n) :
    Winds (fun θ => normal (s (F.exitMap i (axes (z θ)))) (F.levelVector i L (z θ) (U θ))) n := by
  set Φ : ℝ × R3 → M := fun p => F.Θ (p.1 * F.time ((F.e i).symm p.2)) ((F.e i).symm p.2) with hΦ
  set D : Set (ℝ × R3) :=
    {p | p.2 ∈ (F.e i).target ∧ (F.e i).symm p.2 ∈ F.crossing} with hD
  have hDo : IsOpen D :=
    ((F.e i).isOpen_inter_preimage_symm F.isOpen_crossing).preimage continuous_snd
  have hΦd : ∀ p ∈ D, ContMDiffAt 𝓘(ℝ, ℝ × R3) (𝓡 3) ∞ Φ p := fun p hp => by
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × R3) (𝓡 3) ∞ (fun p : ℝ × R3 => (F.e i).symm p.2) p :=
      ((contMDiffOn_symm_of_mem_maximalAtlas (F.linear i).1).contMDiffAt
        ((F.e i).open_target.mem_nhds hp.1)).comp p contDiffAt_snd.contMDiffAt
    exact F.contMDiff.contMDiffAt.comp p
      ((((contDiffAt_fst (𝕜 := ℝ)).contMDiffAt).smul
        ((F.contMDiffAt_time hp.2).comp p h2)).prodMk h2)
  have hmem : ∀ (τ θ : ℝ), (τ, axes (z θ)) ∈ D := fun τ θ => ⟨ht θ, hc θ⟩
  set V : ℝ → ℝ → ℝ × ℂ := fun τ θ =>
    L (Φ (τ, axes (z θ))) (mfderiv 𝓘(ℝ, ℝ × R3) (𝓡 3) Φ (τ, axes (z θ)) ((0 : ℝ), axes (U θ)))
    with hV
  have hslice : ∀ τ θ, mfderiv 𝓘(ℝ, R3) (𝓡 3) (fun y => Φ (τ, y)) (axes (z θ)) (axes (U θ)) =
      mfderiv 𝓘(ℝ, ℝ × R3) (𝓡 3) Φ (τ, axes (z θ)) ((0 : ℝ), axes (U θ)) := fun τ θ => by
    have hi : HasMFDerivAt 𝓘(ℝ, R3) 𝓘(ℝ, ℝ × R3) (fun y : R3 => (τ, y)) (axes (z θ))
        (ContinuousLinearMap.inr ℝ ℝ R3) :=
      ((hasFDerivAt_const τ (axes (z θ))).prodMk (hasFDerivAt_id _)).hasMFDerivAt
    have hh := (((hΦd _ (hmem τ θ)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (axes (z θ))
      hi).mfderiv
    exact congrArg (fun A => A (axes (U θ))) hh
  have hpt : ∀ τ θ, Φ (τ, axes (z θ)) =
      F.Θ (τ * F.time (F.point i (z θ))) (F.point i (z θ)) := fun _ _ => rfl
  have hVne : ∀ τ θ, ∀ r : ℝ,
      V τ θ ≠ r • L (Φ (τ, axes (z θ))) (w (Φ (τ, axes (z θ)))) := fun τ θ r e => by
    rw [hV, ← map_smul] at e
    have e' := hLi _ e
    have hcr : Φ (τ, axes (z θ)) ∈ F.crossing := F.flow_mem_crossing (hc θ) _
    have h1 := congrArg (mfderiv (𝓡 3) (𝓡 3) F.exit (Φ (τ, axes (z θ)))) e'
    rw [map_smul, F.mfderiv_exit_field hcr, smul_zero, ← hslice] at h1
    replace h1 := (mfderiv_comp_apply (f := fun y => Φ (τ, y)) (g := F.exit) (axes (z θ))
      ((F.contMDiffAt_exit hcr).mdifferentiableAt (by simp))
      (((hΦd _ (hmem τ θ)).comp (axes (z θ))
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt).mdifferentiableAt (by simp))
      (axes (U θ))).trans h1
    have hev : F.exit ∘ (fun y => Φ (τ, y)) =ᶠ[𝓝 (axes (z θ))] F.exitMap i :=
      Filter.mem_of_superset (((F.e i).isOpen_inter_preimage_symm F.isOpen_crossing).mem_nhds
        ⟨ht θ, hc θ⟩) fun y hy => F.exit_flow hy.2 _
    rw [hev.mfderiv_eq] at h1
    exact F.mfderiv_exitMap_ne_zero i (ht θ) (hc θ) (hne θ) h1
  have hcont : ContinuousOn (fun q : ℝ × ℝ => normal (s (Φ (q.1, axes (z q.2)))) (V q.1 q.2))
      (Icc 0 1 ×ˢ univ) := by
    have hq : Continuous fun q : ℝ × ℝ => (q.1, axes (z q.2)) :=
      continuous_fst.prodMk (axes.continuous.comp (hz.comp continuous_snd))
    have hΦc : ContinuousOn (fun q : ℝ × ℝ => Φ (q.1, axes (z q.2))) (Icc 0 1 ×ˢ univ) :=
      fun q _ => (ContinuousAt.comp (g := Φ) (f := fun q : ℝ × ℝ => (q.1, axes (z q.2))) (x := q)
        (hΦd _ (hmem q.1 q.2)).continuousAt hq.continuousAt).continuousWithinAt
    have hvec : Continuous fun q : ℝ × ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × R3)).symm
          ((q.1, axes (z q.2)), ((0 : ℝ), axes (U q.2))) : TangentBundle 𝓘(ℝ, ℝ × R3) (ℝ × R3)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × R3)).symm.continuous.comp
        (hq.prodMk (continuous_const.prodMk (axes.continuous.comp (hU.comp continuous_snd))))
    have htan : ContinuousOn (tangentMap 𝓘(ℝ, ℝ × R3) (𝓡 3) Φ) (Bundle.TotalSpace.proj ⁻¹' D) :=
      (ContMDiffOn.continuousOn_tangentMapWithin (s := D) (n := ∞)
        (fun p hp => (hΦd p hp).contMDiffWithinAt) (by simp) hDo.uniqueMDiffOn).congr fun a ha =>
          (tangentMapWithin_eq_tangentMap (hDo.uniqueMDiffWithinAt ha)
            ((hΦd _ ha).mdifferentiableAt (by simp))).symm
    have hLV : ContinuousOn (fun q : ℝ × ℝ => V q.1 q.2) (Icc 0 1 ×ˢ univ) :=
      hLc.comp_continuousOn (htan.comp hvec.continuousOn fun q _ => hmem q.1 q.2)
    exact Continuous.comp_continuousOn (g := fun p : (ℂ × ℂ) × (ℝ × ℂ) => normal p.1 p.2)
      (f := fun q : ℝ × ℝ => (s (Φ (q.1, axes (z q.2))), V q.1 q.2)) continuous_normal
      ((hs.comp hΦc fun q hq => hpt q.1 q.2 ▸ hS q.2 q.1 hq.1).prodMk hLV)
  have hw0 : ∀ τ θ, L (Φ (τ, axes (z θ))) (w (Φ (τ, axes (z θ)))) ≠ 0 := fun τ θ e =>
    F.ne_zero_of_crossing (F.flow_mem_crossing (hc θ) _) (hLi _ (e.trans (map_zero _).symm))
  have h0 : Winds (fun θ => normal (s (Φ (0, axes (z θ)))) (V 0 θ)) n := by
    refine (congrArg (Winds · n) (funext fun θ => ?_)).mpr h
    have e0 : (fun y : R3 => Φ (0, y)) = (F.e i).symm := funext fun y => by
      simp [hΦ, F.flow_zero]
    have key : ∀ f : R3 → M, f = (fun y : R3 => Φ (0, y)) →
        normal (s (f (axes (z θ)))) (L (f (axes (z θ)))
          (mfderiv (𝓡 3) (𝓡 3) f (axes (z θ)) (axes (U θ)))) =
        normal (s (Φ (0, axes (z θ)))) (V 0 θ) := by
      rintro f rfl
      exact congrArg (fun v => normal (s (Φ (0, axes (z θ)))) (L (Φ (0, axes (z θ))) v))
        (hslice 0 θ)
    exact (key _ e0.symm).symm
  have := winds_of_homotopy (G := fun τ θ => normal (s (Φ (τ, axes (z θ)))) (V τ θ)) hcont
    (fun τ hτ θ => normal_ne_zero (hw0 τ θ) (hsp _ (hpt τ θ ▸ hS θ τ hτ)).1
      (hsp _ (hpt τ θ ▸ hS θ τ hτ)).2 (hVne τ θ))
    (fun τ _ θ => by
      show (fun a b : ℝ × ℂ => normal (s (Φ (τ, axes a))) (L (Φ (τ, axes a))
        (mfderiv 𝓘(ℝ, ℝ × R3) (𝓡 3) Φ (τ, axes a) ((0 : ℝ), axes b)))) (z (θ + 2 * π))
          (U (θ + 2 * π)) = _
      rw [hzp θ, hUp θ]) h0
  refine (congrArg (Winds · n) (funext fun θ => ?_)).mp this
  have e1 : (fun y : R3 => Φ (1, y)) = F.exitMap i := funext fun y => by
    simp [hΦ, exitMap, exit]
  have key : ∀ f : R3 → M, f = (fun y : R3 => Φ (1, y)) →
      normal (s (f (axes (z θ)))) (L (f (axes (z θ)))
        (mfderiv (𝓡 3) (𝓡 3) f (axes (z θ)) (axes (U θ)))) =
      normal (s (Φ (1, axes (z θ)))) (V 1 θ) := by
    rintro f rfl
    exact congrArg (fun v => normal (s (Φ (1, axes (z θ)))) (L (Φ (1, axes (z θ))) v)) (hslice 1 θ)
  exact (key _ e1.symm).symm

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.LowerFlow
