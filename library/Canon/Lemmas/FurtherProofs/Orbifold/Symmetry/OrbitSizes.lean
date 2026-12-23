/-
The numbers of elements of orbits of classes of critical connections.
-/
import Canon.Lemmas.GroupTheory.RelIndex
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.EndSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitNumbers

/-!
# The sizes of orbits

A group of automorphisms acts freely on the classes of critical connections of a slice, apart from
the gauge transformations.  So each orbit has as many elements as the group modulo the gauge
transformations.

An automorphism of a bundle over an orbifold with ends moves the limits of connections as its slices
do.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsSymmetryGroup.natCard_orbit`: **the sizes of orbits**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_limitSetoid`: limits which correspond.
-/

open scoped Quaternion

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum.IsSymmetryGroup

variable {N : SliceDatum J} {G : Subgroup (N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}
  {u v : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c d : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {h : N.bundle.IsTurn N.bundle u c} {h' : N.bundle.IsTurn N.bundle v d} {x y z : N.CriticalClass}
  (hG : N.IsSymmetryGroup G)
include hG

/-- Automorphisms carry a class to the same class if they differ by a gauge transformation. -/
theorem inv_mul_mem_iff (hu : u ∈ G) (hv : v ∈ G) (hy : Carries h x y) (hz : Carries h' x z) :
    u⁻¹ * v ∈ N.bundle.innerAutomorphisms ↔ y = z := by
  obtain ⟨A, B, rfl, rfl, h1⟩ := hy
  obtain ⟨C, rfl, h2⟩ := hz.exists_eq rfl
  obtain ⟨e, h3, h4⟩ := h.symm.exists_mul h'
  have h5 : h3.carry B.1 = C.1 := by
    rw [h4, ← h1, ← h2]
    exact congrArg h'.carry (h.carry.injective h.carry_symm_carry)
  refine ⟨fun hi => Quotient.sound ?_, fun hBC => QuaternionBundle.IsTurn.isInner_iff.1
    ((hG.isFreeSymmetry h3 (mul_mem (inv_mem hu) hv)).isInner B.2
      (h5 ▸ Quotient.exact hBC.symm))⟩
  have h6 := (QuaternionBundle.IsTurn.isInner_iff (h := h3)).2 hi |>.isGaugeEquivalent B.2.1
  rwa [h5] at h6

/-- **The sizes of orbits.** -/
theorem natCard_orbit (x : N.CriticalClass) :
    Nat.card {y // orbit G y = orbit G x} = N.bundle.innerAutomorphisms.relIndex G := by
  refine (Subgroup.relIndex_eq_natCard (fun u y => ∃ c, ∃ h : N.bundle.IsTurn N.bundle u c,
    Carries h x y.1) (fun u hu => ?_) (fun y => ?_) ?_).symm
  · obtain ⟨c, h⟩ := N.bundle.exists_isTurn (hG.le_automorphisms hu)
    let s : N.Symmetries Unit := ⟨fun _ => u, fun _ => c, fun _ => h, fun _ =>
      hG.isFreeSymmetry h hu⟩
    exact ⟨⟨s.perm () x, (Quot.sound ⟨u, hu, c, h, s.carries_perm () x⟩).symm⟩, c, h,
      s.carries_perm () x⟩
  · obtain ⟨p, ⟨u, hu, c, h, hp⟩, h1⟩ := hG.orbit_eq_iff.1 y.2.symm
    exact ⟨u, hu, c, h, h1 ▸ hp x⟩
  · rintro u hu v hv y z ⟨c, h, h1⟩ ⟨d, h', h2⟩
    exact (hG.inv_mul_mem_iff hu hv h1 h2).trans Subtype.ext_iff.symm

end SliceDatum.IsSymmetryGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])}

namespace QuaternionBundle.Ends

/-- **An automorphism moves the limits** of connections as its slices do. -/
theorem exists_limitSetoid (hG : ∀ k, (N k).IsSymmetryGroup (G k)) {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : U ∈ W.symmetries G) : ∃ p : ∀ k, Equiv.Perm (N k).CriticalClass,
      (∀ k, p k ∈ (N k).permutations (G k)) ∧ (∀ x, W.limitSetoid G x fun k => p k (x k)) ∧
        ∀ k u c, ∀ h : (N k).bundle.IsTurn (N k).bundle u c, W.HasSlice U k u →
          ∀ x y, SliceDatum.Carries h x y → p k x = y := by
  have hi := fun k => (hG k).innerAutomorphisms_le
  obtain ⟨C, hC, u, hu⟩ := W.exists_hasSlice hU.1
  have h1 (k : κ) : 1 / 4 < ε k * ε k := by
    rw [W.sign_mul_self k]
    norm_num
  have hV : C * U ∈ W.staticSymmetries G := ⟨mul_mem (innerAutomorphisms_le hi hC) hU,
    fun k s t y hs ht => ((hu k).2.2 s (by linarith) y).trans ((hu k).2.2 t (by linarith) y).symm⟩
  obtain ⟨p, hp, h2⟩ := exists_carries (fun k => (hG k).isUniformGroup) hV
  obtain ⟨b, h⟩ := exists_isTurn hV
  refine ⟨p, fun k => ⟨_, sliceHom_mem hV k, hp k⟩, fun x => ?_, fun k v c h' hv x y hxy => ?_⟩
  · obtain ⟨A, hA⟩ := W.nonempty_withLimits x
    exact .rel _ _ ⟨A, hA, _, h2 b h x A hA, _, hV.1, b, h, rfl⟩
  · obtain ⟨d, h3, h4⟩ := hp k
    refine ((hG k).inv_mul_mem_iff (sliceHom_mem hV k) (hv.mem (hi k) hU) (h4 x) hxy).1 ?_
    have h5 : W.sliceHom k (C * U) = u k := funext fun y => (hu k).2.2 (ε k) (h1 k) y
    have h6 := conj_mem_innerAutomorphisms (inv_mem (hu k).1) (inv_mem ((hu k).2.1.div_mem hv))
    rwa [inv_div, div_eq_mul_inv, inv_inv, mul_assoc, inv_mul_cancel_right, ← h5] at h6

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
