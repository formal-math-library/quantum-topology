/-
Groups which contain the slices of an automorphism on a neck.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.JoinedAutomorphisms

/-!
# Groups of automorphisms on a neck

Let a four-orbifold with a bundle consist of two others whose ends are joined.  On a neck all slices
of an automorphism differ by gauge transformations.  So they lie in a group which contains the gauge
transformations if those far out on the end of the first part do.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasSlice.div_mem_of_pos`: the slices on an end.
* `FurtherProofs.Orbifold.IsJoin.comp_mem_of_mem_neckSlices`: **the slices on a neck**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {L : Type*} [TopologicalSpace L] [OrbifoldSpace I₁ L] [I₁.Boundaryless] {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂] {H₂ : Type*}
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R]
  [OrbifoldSpace I₂ R] [I₂.Boundaryless] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}

/-- **The slices of an automorphism on an end** are the same up to gauge transformations. -/
theorem QuaternionBundle.Ends.HasSlice.div_mem_of_pos {W : F.Ends N ε}
    {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {k : κ} {u : (N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : W.HasSlice U k u)
    (hU : U ∈ F.automorphisms) {t : ℝ} (ht : 0 < ε k * t) :
    (fun y => U ((W.endAt k).map (t, y))) / u ∈ (N k).bundle.innerAutomorphisms := by
  have h0 : 1 / 4 < ε k * ε k := by
    rw [W.sign_mul_self]
    norm_num
  have h1 := mul_mem (slice_mul_inv_mem_innerAutomorphisms (A := LinearMap.mul ℝ ℝ (ε k) ⁻¹' Ioi 0)
    ⟨(W.endAt k).isIdentification.toIsIdentification.isPositive,
      (W.endAt k).isIdentification.isCovered⟩ hU (isOpen_Ioi.preimage (by fun_prop))
    ((convex_Ioi _).linear_preimage _).ordConnected
    (fun p hp => ((W.endAt k).mem_source_map p).2 hp.1) ht
    ((by norm_num : (0 : ℝ) < 1 / 4).trans h0)) (h _ h0)
  rwa [← div_eq_mul_inv, div_mul_div_cancel] at h1

variable {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {a : OpenPartialHomeomorph L M}
  {a' : OpenPartialHomeomorph R M} {c : ∀ k, OpenPartialHomeomorph (ℝ × (K k).Slice) M}

/-- **All slices of an automorphism on a neck** lie in a group if those far out on the end of the
first part do. -/
theorem IsJoin.comp_mem_of_mem_neckSlices (h : IsJoin F W' W'' a a' c)
    {G : ∀ k, Subgroup (((Sum.elim K N : η ⊕ κ → SliceDatum J) k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {k : η}
    (hG : (K k).bundle.innerAutomorphisms ≤ G (.inl k)) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ F.automorphisms) (hU' : (fun x => U (a x)) ∈ W'.symmetries G)
    {φ : (K k).Slice → M} (hφ : φ ∈ neckSlices W' W'' a a' (fun k => c k) k) :
    (fun y => U (φ y)) ∈ G (.inl k) := by
  obtain ⟨u, -, h1, h2, v, δ, hδ, h3⟩ := h.exists_hasSlice hU k
  have hu : u ∈ G (.inl k) := h1.mem hG hU'
  have key {V : (K k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hV : V / u ∈ (K k).bundle.innerAutomorphisms) :
      V ∈ G (.inl k) := by
    have h4 := mul_mem (hG hV) hu
    rwa [div_mul_cancel] at h4
  rcases hφ with rfl | ⟨t, ht, rfl | rfl⟩
  · have h4 (y) := h3 0 (abs_zero.trans_lt hδ) y
    exact key ⟨fun y => v (0, y), ⟨MetricBundle.isSmooth_iff.2 fun y => (h4 y).2.1.slice,
      fun y => (h4 y).2.2.1⟩, fun y q => ((h4 y).2.2.2 ((u y).symm q)).trans
        (by rw [LinearIsometryEquiv.apply_symm_apply])⟩
  · exact key (h1.div_mem_of_pos (h.comp_left_mem_automorphisms hU) (by simpa))
  · exact key (h2.div_mem_of_pos (h.comp_right_mem_automorphisms hU) (by simpa))

end FurtherProofs.Orbifold
