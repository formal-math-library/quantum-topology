/-
Extending a local cocycle across a closed set whose points have neighbourhoods with a potential.
-/
import Canon.Lemmas.Covering.LocalCocycle
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Local cocycles across a closed set with potentials

A local cocycle that is given off a closed set `L` extends to the whole space when every point of
`L` has arbitrarily small open neighbourhoods whose part off `L` is connected and carries a
potential of the cocycle.  So every point of the space has a potential near it, off `L`, and near a
second point two of them differ by a constant, which is the value of the extension.

## Main result

* `DualCore.exists_isLocalCocycle_extension`
-/

open Set Filter Topology

namespace FurtherProofs.ContactClass.DualCore

/-- **Extension of a local cocycle across a closed set** with good neighbourhoods. -/
theorem exists_isLocalCocycle_extension {E G : Type*} [TopologicalSpace E] [Group G] {L : Set E}
    {ψ : E → E → G} (hL : IsClosed L)
    (htrans : ∀ x ∉ L, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ψ x z = ψ x y * ψ y z)
    (hgood : ∀ x ∈ L, ∀ N ∈ 𝓝 x, ∃ W : Set E, W ⊆ N ∧ IsOpen W ∧ x ∈ W ∧ IsConnected (W \ L) ∧
      ∃ k : E → G, ∀ y ∈ W \ L, ∀ᶠ z in 𝓝 y, k z = k y * ψ y z) :
    ∃ φ : E → E → G, IsLocalCocycle φ ∧ ∀ x ∉ L, ∀ y ∉ L, φ x y = ψ x y := by
  classical
  have hW (x : E) (hx : x ∈ L) : ∃ W : Set E, IsOpen W ∧ x ∈ W ∧
      ∃ k : E → G, ∀ y ∈ W \ L, ∀ᶠ z in 𝓝 y, k z = k y * ψ y z := by
    obtain ⟨W, -, hWo, hxW, -, hk⟩ := hgood x hx univ univ_mem
    exact ⟨W, hWo, hxW, hk⟩
  choose! W hWo hxW k hk using hW
  -- near every point there is a potential off the closed set
  let K (x : E) : E → G := if x ∈ L then k x else ψ x
  have hne (y : E) : (𝓝[Lᶜ] y).NeBot := by
    by_cases hy : y ∈ L
    · refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_iff_nhds.2 fun N hN => ?_)
      obtain ⟨W, hWN, -, -, ⟨⟨z, hz⟩, -⟩, -⟩ := hgood y hy N hN
      exact ⟨z, hWN hz.1, hz.2⟩
    · rw [hL.isOpen_compl.nhdsWithin_eq hy]
      infer_instance
  -- two potentials differ by a constant
  let P (x y : E) (g : G) : Prop := ∀ᶠ z in 𝓝[Lᶜ] y, K x z = g * K y z
  have hP (x : E) : ∀ᶠ y in 𝓝 x, ∃ g, P x y g ∧ (x ∉ L → y ∉ L → g = ψ x y) := by
    by_cases hx : x ∈ L
    · filter_upwards [(hWo x hx).mem_nhds (hxW x hx)] with y hy
      by_cases hyL : y ∈ L
      · obtain ⟨W', hW', hW'o, hyW', hc, -⟩ := hgood y hyL (W x ∩ W y)
          (((hWo x hx).inter (hWo y hyL)).mem_nhds ⟨hy, hxW y hyL⟩)
        obtain ⟨z₀, hz₀⟩ := hc.1
        have : PreconnectedSpace ↥(W' \ L) := Subtype.preconnectedSpace hc.2
        have hlc : IsLocallyConstant fun z : ↥(W' \ L) => k x z * (k y z)⁻¹ := by
          refine (IsLocallyConstant.iff_eventually_eq _).2 fun z => ?_
          filter_upwards [continuousAt_subtype_val.eventually (hk x hx z ⟨(hW' z.2.1).1, z.2.2⟩),
            continuousAt_subtype_val.eventually (hk y hyL z ⟨(hW' z.2.1).2, z.2.2⟩)] with w h h'
          rw [h, h', mul_inv_rev, mul_assoc, mul_inv_cancel_left]
        refine ⟨k x z₀ * (k y z₀)⁻¹, ?_, fun h => (h hx).elim⟩
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hW'o.mem_nhds hyW'), self_mem_nhdsWithin]
          with z hz hzL
        rw [← hlc.apply_eq_of_preconnectedSpace ⟨z, hz, hzL⟩ ⟨z₀, hz₀⟩]
        simp [K, hx, hyL]
      · refine ⟨k x y, ?_, fun h => (h hx).elim⟩
        simpa [P, K, hx, hyL] using (hk x hx y ⟨hy, hyL⟩).filter_mono nhdsWithin_le_nhds
    · filter_upwards [htrans x hx, hL.isOpen_compl.mem_nhds hx] with y hy hyL
      refine ⟨ψ x y, ?_, fun _ _ => rfl⟩
      simpa [P, K, hx, show y ∉ L from hyL] using hy.filter_mono nhdsWithin_le_nhds
  let φ (x y : E) : G := if x ∉ L ∧ y ∉ L then ψ x y else Classical.epsilon (P x y)
  have hφ (x : E) : ∀ᶠ y in 𝓝 x, P x y (φ x y) := by
    filter_upwards [hP x] with y ⟨g, hg, hg'⟩
    by_cases h : x ∉ L ∧ y ∉ L
    · simp only [φ, if_pos h, ← hg' h.1 h.2, hg]
    · simp only [φ, if_neg h]
      exact Classical.epsilon_spec ⟨g, hg⟩
  refine ⟨φ, ⟨fun x => ?_, fun x => ?_⟩, fun x hx y hy => if_pos ⟨hx, hy⟩⟩
  · obtain ⟨z, hz⟩ := (hφ x).self_of_nhds.exists
    exact mul_eq_right.1 hz.symm
  · filter_upwards [hφ x, (hφ x).eventually_nhds] with y hy hxy
    filter_upwards [hxy, hφ y, eventually_nhds_nhdsWithin.2 hy] with z hxz hyz hy
    obtain ⟨w, h1, h2, h3⟩ := (hxz.and (hyz.and hy)).exists
    rw [h3, h2, ← mul_assoc] at h1
    exact (mul_right_cancel h1).symm

end FurtherProofs.ContactClass.DualCore
