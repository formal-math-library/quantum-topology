/-
Orientation-preserving homeomorphisms of surfaces, read through maps of the plane.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Topology.LocalDegreeBall
import Canon.Lemmas.Topology.OrientationPreserving
import Canon.Surface.PieceChart

/-!
# Homeomorphisms read through maps of the plane

A homeomorphism of oriented surfaces preserves orientation if, at every interior point, some local
parametrisation by the plane and its composite with the homeomorphism both do.

## Main results

* `Surface.homeomorphPreserves_of_preservesOrientationAt`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Module

noncomputable section

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}

/-- If a map `φ` of the plane into a surface and its composite with a homeomorphism `h` preserve
orientation at `z`, and `φ` has a continuous inverse near `φ z`, then `h` preserves orientation at
the interior point `φ z`. -/
private theorem exists_chart {h : S ≃ₜ S'} {φ : ℂ → S} {j : S → ℂ} {z : ℂ} (hz : j (φ z) = z)
    (hint : I.IsInteriorPoint (φ z)) (hφ : PreservesOrientationAt o φ z)
    (hh : PreservesOrientationAt o' (h ∘ φ) z)
    (hj : ∀ᶠ y in 𝓝 (φ z), ContinuousAt j y ∧ φ (j y) = y) :
    ∃ (A : TangentSpace I (φ z) ≃ₗ[ℝ] TangentSpace I' (h (φ z))) (U : Set E) (G : E × ℝ → E'),
      _root_.Orientation.reindex ℝ (TangentSpace I' (h (φ z))) (finCongr A.finrank_eq)
          (_root_.Orientation.map (Fin (finrank ℝ E)) A (o.toFun (φ z))) = o'.toFun (h (φ z)) ∧
        U ∈ 𝓝 (extChartAt I (φ z) (φ z)) ∧ ContinuousOn G (U ×ˢ Icc (0 : ℝ) 1) ∧
        ∀ v ∈ U,
          G (v, 0) = extChartAt I' (h (φ z)) (h ((extChartAt I (φ z)).symm v)) ∧
          G (v, 1) - extChartAt I' (h (φ z)) (h (φ z)) = A (v - extChartAt I (φ z) (φ z)) ∧
          ∀ t ∈ Icc (0 : ℝ) 1, G (v, t) = extChartAt I' (h (φ z)) (h (φ z)) ↔
            v = extChartAt I (φ z) (φ z) := by
  obtain ⟨A₀, hA₀, ha⟩ := hφ
  obtain ⟨B₀, hB₀, hb⟩ := hh
  let A₁ : ℂ ≃ₗ[ℝ] E := A₀
  let B₁ : ℂ ≃ₗ[ℝ] E' := B₀
  have hA₁ : Continuous A₁ := A₁.toContinuousLinearEquiv.continuous
  have hA₁' : Continuous A₁.symm := A₁.toContinuousLinearEquiv.symm.continuous
  have hB₁ : Continuous B₁ := B₁.toContinuousLinearEquiv.continuous
  set ψ := extChartAt I (φ z) with hψ
  set ψ' := extChartAt I' (h (φ z)) with hψ'
  set p : E := ψ (φ z) with hp
  let a : ℂ → ℂ := fun w => A₁.symm (ψ (φ w))
  let b : ℂ → ℂ := fun u => j (ψ.symm (A₁ u))
  have hap : A₁ (a z) = p := A₁.apply_symm_apply p
  have hψp : ψ.symm p = φ z := ψ.left_inv (mem_extChartAt_source (φ z))
  have htarget : ψ.target ∈ 𝓝 p :=
    mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hint)
  -- near the image of the point, the chart is inverted by `b`
  have hev : ∀ᶠ v in 𝓝 p, v ∈ interior ψ.target ∧ ContinuousAt j (ψ.symm v) ∧
      φ (j (ψ.symm v)) = ψ.symm v := by
    have h1 : ∀ᶠ v in 𝓝 p, v ∈ interior ψ.target :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 htarget)
    exact h1.and
      (((continuousOn_extChartAt_symm (φ z)).continuousAt htarget).eventually (hψp ▸ hj))
  have hev' : ∀ᶠ u in 𝓝 (a z), A₁ u ∈ interior ψ.target ∧ ContinuousAt j (ψ.symm (A₁ u)) ∧
      φ (j (ψ.symm (A₁ u))) = ψ.symm (A₁ u) :=
    hA₁.continuousAt.eventually (hap ▸ hev)
  have hbop : IsOrientationPreservingAt b (a z) := by
    refine IsOrientationPreservingAt.of_leftInverse (g := a) ha ?_ ?_ ?_
    · show j (ψ.symm (A₁ (a z))) = z
      rw [hap, hψp, hz]
    · filter_upwards [hev'] with u hu
      exact ContinuousAt.comp (g := j) (f := fun u => ψ.symm (A₁ u)) hu.2.1
        (ContinuousAt.comp (g := ψ.symm) ((continuousOn_extChartAt_symm (φ z)).continuousAt
          (mem_interior_iff_mem_nhds.1 hu.1)) hA₁.continuousAt)
    · filter_upwards [hev'] with u hu
      show A₁.symm (ψ (φ (j (ψ.symm (A₁ u))))) = u
      rw [hu.2.2, ψ.right_inv (interior_subset hu.1), A₁.symm_apply_apply]
  have hbz : b (a z) = z := by
    show j (ψ.symm (A₁ (a z))) = z
    rw [hap, hψp, hz]
  let k : ℂ → ℂ := (fun w => B₁.symm (ψ' (h (φ w)))) ∘ b
  have hk : IsOrientationPreservingAt k (a z) :=
    IsOrientationPreservingAt.comp (g := b) (by rw [hbz]; exact hb) hbop
  obtain ⟨ε, hε, K, hKc, hK, hK0⟩ := hk.exists_ball_homotopy
  have hkz : B₁ (k (a z)) = ψ' (h (φ z)) := by
    show B₁ (B₁.symm (ψ' (h (φ (b (a z)))))) = _
    rw [B₁.apply_symm_apply, hbz]
  let U : Set E := A₁.symm ⁻¹' ball (a z) ε ∩ {v | φ (j (ψ.symm v)) = ψ.symm v}
  have hU : U ∈ 𝓝 p := by
    refine Filter.inter_mem (hA₁'.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)) ?_
    filter_upwards [hev] with v hv using hv.2.2
  refine ⟨A₀.symm.trans B₀, U, fun v => ψ' (h (φ z)) + B₁ (K (v.2, A₁.symm v.1)), ?_, hU, ?_, ?_⟩
  · have h1 := Manifold.Orientation.PreservesAt.reindex_map_trans A₀ (A₀.symm.trans B₀)
      (Complex.finrank_real_complex.symm.trans A₀.finrank_eq) (A₀.symm.trans B₀).finrank_eq
      (Complex.finrank_real_complex.symm.trans (A₀.trans (A₀.symm.trans B₀)).finrank_eq)
      Complex.orientation
    have h2 : A₀.trans (A₀.symm.trans B₀) = B₀ := by
      ext v
      exact congrArg B₀ (A₀.symm_apply_apply v)
    simp only [h2] at h1
    refine Eq.trans ?_ hB₀
    rw [← hA₀]
    exact h1.symm
  · exact continuousOn_const.add (hB₁.comp_continuousOn (hKc.comp
      (continuous_snd.prodMk (hA₁'.comp continuous_fst)).continuousOn fun v hv => ⟨hv.2, hv.1.1⟩))
  · rintro v ⟨hv, hv'⟩
    have hv'' : φ (b (A₁.symm v)) = ψ.symm v := by
      show φ (j (ψ.symm (A₁ (A₁.symm v)))) = _
      rw [A₁.apply_symm_apply]
      exact hv'
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · show ψ' (h (φ z)) + B₁ (K (0, A₁.symm v)) = _
      rw [(hK _ hv).1, map_sub, hkz, add_sub_cancel]
      show B₁ (B₁.symm (ψ' (h (φ (b (A₁.symm v)))))) = _
      rw [B₁.apply_symm_apply, hv'']
    · show ψ' (h (φ z)) + B₁ (K (1, A₁.symm v)) - ψ' (h (φ z)) = B₁ (A₁.symm (v - p))
      rw [(hK _ hv).2, add_sub_cancel_left, map_sub A₁.symm]
    · show ψ' (h (φ z)) + B₁ (K (t, A₁.symm v)) = ψ' (h (φ z)) ↔ v = p
      rw [add_eq_left, B₁.map_eq_zero_iff, hK0 t ht _ hv]
      exact A₁.symm.injective.eq_iff

/-- A homeomorphism `h` of oriented surfaces preserves orientation if every interior point `x` is
the value of a map of the plane, with a continuous inverse near `x`, that preserves orientation
there, and so does its composite with `h`. -/
theorem homeomorphPreserves_of_preservesOrientationAt [FiniteDimensional ℝ E] {h : S ≃ₜ S'}
    (H : ∀ x, I.IsInteriorPoint x → ∃ (φ : ℂ → S) (j : S → ℂ), φ (j x) = x ∧
      PreservesOrientationAt o φ (j x) ∧ PreservesOrientationAt o' (h ∘ φ) (j x) ∧
        ∀ᶠ y in 𝓝 x, ContinuousAt j y ∧ φ (j y) = y) :
    o.HomeomorphPreserves o' h := by
  refine Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.2 fun x hx => ?_
  obtain ⟨φ, j, hφx, hφ, hh, hj⟩ := H x hx
  generalize hz : j x = z at hφx hφ hh
  subst hφx
  exact exists_chart hz hx hφ hh hj

end Surface
