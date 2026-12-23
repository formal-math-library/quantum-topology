/-
Automorphisms of bundles over orbifolds with ends do not depend on the time far out.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.EndPaths
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.StaticLines

/-!
# Automorphisms on the ends

On an end an automorphism of a bundle is a path of automorphisms of the bundle over the slice.  In
the gauge in which the image of the reference connection has no component in the direction of the
time, this path is constant.  So up to a gauge transformation all automorphisms are static far out.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_static`: **static automorphisms**.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {k : κ}

/-- The slices of automorphisms on an end are automorphisms. -/
theorem slice_mem_automorphisms (hU : U ∈ F.automorphisms) {t : ℝ} (ht : 0 < ε k * t) :
    (fun y => U ((W.endAt k).map (t, y))) ∈ (N k).bundle.automorphisms :=
  QuaternionBundle.slice_mem_automorphisms (W.endAt k).isIdentification.isCovered
    (fun y => ((W.endAt k).mem_source_map (t, y)).2 ht) hU

/-- **Automorphisms are static on the ends**, after the time `1 / 4`, up to a gauge
transformation. -/
theorem exists_static (hU : U ∈ F.automorphisms) :
    ∃ v ∈ F.gaugeGroup, ∃ V ∈ F.automorphisms, (∀ x q, U x q = v x * V x q * (v x)⁻¹) ∧
      ∀ k s t y, 1 / 4 < ε k * s → 1 / 4 < ε k * t →
        V ((W.endAt k).map (s, y)) = V ((W.endAt k).map (t, y)) := by
  obtain ⟨b, hb⟩ := inv_mem hU
  obtain ⟨g, hg, hg0⟩ := W.exists_gaugeTransform_zero (A := b)
    ⟨MetricBundle.isSmooth_iff.2 fun x => hb.isSmoothAt_shift (mem_univ x), hb.re_eq_zero⟩
  obtain ⟨V, hV, hUV⟩ := exists_eq_conj hU hg
  exact ⟨g, hg, V, hV, hUV, fun k s t y hs ht => apply_eq_of_gaugeTransform
    (W.endAt k).isIdentification hb hg hV hUV (A := LinearMap.mul ℝ ℝ (ε k) ⁻¹' Ioi (1 / 4))
      (isOpen_Ioi.preimage (by fun_prop)) ((convex_Ioi _).linear_preimage _).ordConnected
      (fun p hp => ((W.endAt k).mem_source_map p).2 (lt_trans (by norm_num) hp.1))
      (fun t ht y => hg0 k t y (le_of_lt ht)) hs ht y⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
