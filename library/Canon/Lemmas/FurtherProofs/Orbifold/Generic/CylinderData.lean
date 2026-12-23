/-
Terms on a cylinder which at each time only depend on the connection at this time.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.Continuation

/-!
# Data on a cylinder

The equation on a cylinder which is the same at all times has terms everywhere, so its data are not
sliced in the sense of `FurtherProofs.Orbifold.QuaternionBundle.Ends.slicedData`.  But at
each time they only depend on the connection at this time.  So they have unique continuation, too.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.mem_continuationData_of_dependsOn`: the
  theorem.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

open FurtherProofs.InstantonKnot (isDiracSymbol_imaginarySymbol)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {S : Type*} [TopologicalSpace S]
  [OrbifoldSpace J S] [CompactSpace S] [T2Space S] [MeasurableSpace (ℝ × S)] [BorelSpace (ℝ × S)]
  {T : MetricFrame J S 3} {F : QuaternionBundle T} {κ : Type} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {W : F.cylinder.Ends N ε}

/-- **Data on a cylinder** have unique continuation from the ends, if the terms at each time only
depend on the connection at this time. -/
theorem mem_continuationData_of_dependsOn (k : κ)
    (hW : ∀ k, (∀ p, ((W.endAt k).map p).1 = p.1 + ε k) ∧
      ∀ x, 0 < ε k * (x.1 - ε k) → x ∈ (W.endAt k).map.target)
    {G : T.cylinder.Stretch} {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hG : ∀ x, r < W.time x → G.toFun x = 1) {τ : (ℝ × S → FormSpace) → ℝ × S → FormSpace}
    (hτ : F.cylinder.DependsOn (fun x => {y | y.1 = x.1}) τ) : (G, τ) ∈ W.continuationData R := by
  have h1 {k x} (hx : x ∈ (W.endAt k).map.target) : ((W.endAt k).map.symm x).1 = x.1 - ε k := by
    rw [eq_sub_iff_add_eq, ← (hW k).1, (W.endAt k).map.right_inv hx]
  have h2 {k x} : x ∈ (W.endAt k).map.target ↔ 0 < ε k * (x.1 - ε k) := by
    refine ⟨fun hx => ?_, (hW k).2 x⟩
    rw [← h1 hx]
    exact ((W.endAt k).mem_source_map _).1 ((W.endAt k).map.map_target hx)
  refine mem_continuationData_iff.2 ⟨⟨r, hr, hrR, hG⟩, _, fun x y hxy => ⟨fun h => ?_,
    fun ⟨k, hx, hy, h⟩ => ?_⟩, fun G' r' f g hfg h0 => ?_, hτ⟩
  · have h : y.1 = x.1 := h
    obtain ⟨k, hk⟩ : ∃ k, 0 < ε k * (x.1 - ε k) := by
      obtain hx | hy := hxy
      · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((hr.trans_lt hrR).trans_le hx)
        exact ⟨k, h2.1 ((W.endAt k).map.map_source hp)⟩
      · obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq ((hr.trans_lt hrR).trans_le hy)
        exact ⟨k, h ▸ h2.1 ((W.endAt k).map.map_source hp)⟩
    exact ⟨k, h2.2 hk, h2.2 (h ▸ hk), by rw [h1 (h2.2 hk), h1 (h2.2 (h ▸ hk)), h]⟩
  · rwa [h1 hx, h1 hy, sub_left_inj] at h
  · have h3 := hfg.ae_eq_zero_of_isProduct isParallelSymbol_imaginarySymbol.adjoint
      isDiracSymbol_imaginarySymbol.adjoint
      ((MetricFrame.isProduct_stretch G').2 T.isProduct_cylinder)
      (fun x y hy _ => ⟨mem_univ x, mem_univ y, hy⟩)
      (O := {s | max r' 0 < ε k * (s - ε k)}) (isOpen_lt continuous_const (by fun_prop))
      ⟨ε k * (max r' 0 + 1) + ε k, mem_univ _, ?_⟩ ?_
    · filter_upwards [h3] with x hx using hx (mem_univ x)
    · show max r' 0 < ε k * (ε k * (max r' 0 + 1) + ε k - ε k)
      rw [add_sub_cancel_right, ← mul_assoc, W.sign_mul_self, one_mul]
      exact lt_add_one _
    · filter_upwards [h0] with x hx _ (hxO : max r' 0 < ε k * (x.1 - ε k))
      have h4 := h2.2 ((le_max_right r' 0).trans_lt hxO)
      refine hx ((le_max_left r' 0).trans_lt (hxO.trans_eq ?_))
      rw [time_eq h4, h1 h4]

end FurtherProofs.Orbifold.QuaternionBundle.Ends
