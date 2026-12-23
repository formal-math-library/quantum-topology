/-
The inverses of motions of the half plane.
-/
import Canon.Lemmas.KnotContact.HalfPlane.Transform
import Canon.Lemmas.Manifold.ImmersionFactor
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Motion

/-!
# The inverses of motions

A smooth bijection of the closed half plane whose derivatives are injective, and which is a dilation
near infinity, has an inverse that is smooth up to the edge and preserves the real line.

## Main results

* `KnotContact.Gluing.exists_inverse_upperHalf`: the inverse of a map.
* `KnotContact.Gluing.Motion.IsMotion.exists_inverse`: the inverses of motions.
-/

open Set Filter Topology Metric
open scoped ContDiff

namespace KnotContact.Gluing

/-- A smooth bijection of the closed half plane with injective derivatives that is a dilation near
infinity has a smooth inverse. -/
theorem exists_inverse_upperHalf {φ : ℂ → ℂ} (hb : BijOn φ upperHalf upperHalf)
    (hφ : ContDiffOn ℝ ∞ φ upperHalf)
    (hi : ∀ z ∈ upperHalf, Function.Injective (fderivWithin ℝ φ upperHalf z)) {R c : ℝ} (hc : 0 < c)
    (htop : ∀ z ∈ upperHalf, R ≤ ‖z‖ → φ z = c * z) :
    ∃ ψ : ℂ → ℂ, ContDiffOn ℝ ∞ ψ upperHalf ∧ MapsTo ψ upperHalf upperHalf ∧
      (∀ z ∈ upperHalf, ψ (φ z) = z) ∧ (∀ z ∈ upperHalf, φ (ψ z) = z) ∧
        ∀ s : ℝ, (ψ s).im = 0 := by
  have hcl : IsClosed upperHalf := isClosed_le continuous_const Complex.continuous_im
  have hinv := hb.invOn_invFunOn
  set ψ := Function.invFunOn φ upperHalf
  have hm : MapsTo ψ upperHalf upperHalf := hb.surjOn.mapsTo_invFunOn
  have hinv' : ∀ z ∈ upperHalf, (fderivWithin ℝ φ upperHalf z).IsInvertible := fun z hz =>
    ⟨(LinearEquiv.ofInjectiveEndo (fderivWithin ℝ φ upperHalf z).toLinearMap
      (hi z hz)).toContinuousLinearEquiv, rfl⟩
  have hψc : ContinuousOn ψ upperHalf := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨φ '' (t ∩ upperHalf), ?_, ?_⟩
    · have h1 : φ '' (t ∩ upperHalf) = φ '' (t ∩ upperHalf ∩ closedBall 0 R) ∪
          (fun z : ℂ => c * z) '' (t ∩ upperHalf ∩ {z | R ≤ ‖z‖}) := by
        have h2 : (fun z : ℂ => c * z) '' (t ∩ upperHalf ∩ {z | R ≤ ‖z‖}) =
            φ '' (t ∩ upperHalf ∩ {z | R ≤ ‖z‖}) :=
          image_congr fun z hz => (htop z hz.1.2 hz.2).symm
        rw [h2, ← image_union, ← inter_union_distrib_left]
        congr 1
        refine (inter_eq_left.2 fun z _ => ?_).symm
        exact (le_total ‖z‖ R).imp (fun h => mem_closedBall_zero_iff.2 h) id
      rw [h1]
      refine IsClosed.union ?_ ?_
      · exact (((isCompact_closedBall (0 : ℂ) R).inter_left (ht.inter hcl)).image_of_continuousOn
          (hφ.continuousOn.mono fun z hz => hz.1.2)).isClosed
      · exact (Homeomorph.mulLeft₀ (c : ℂ) (Complex.ofReal_ne_zero.2 hc.ne')).isClosedMap _
          ((ht.inter hcl).inter (isClosed_le continuous_const continuous_norm))
    · ext z
      constructor
      · exact fun hz => ⟨⟨ψ z, ⟨hz.1, hm hz.2⟩, hinv.2 hz.2⟩, hz.2⟩
      · rintro ⟨⟨y, hy, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        rw [mem_preimage, hinv.1 hy.2]
        exact hy.1
  refine ⟨ψ, Manifold.contDiffOn_of_comp_left uniqueDiffOn_upperHalf uniqueDiffOn_upperHalf hφ hinv'
    hm hψc (contDiffOn_id.congr fun z hz => hinv.2 hz), hm, fun z hz => hinv.1 hz,
      fun z hz => hinv.2 hz, fun s => ?_⟩
  -- interior points are sent to interior points
  have hs : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  by_contra h0
  have hpos : 0 < (ψ s).im := (hm hs).lt_of_ne' h0
  have hn : upperHalf ∈ 𝓝 (ψ s) :=
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hpos)
      fun z (hz : 0 < z.im) => hz.le
  have h1 : ContDiffAt ℝ ∞ φ (ψ s) := hφ.contDiffAt hn
  obtain ⟨A, hA⟩ := hinv' _ (hm hs)
  rw [fderivWithin_of_mem_nhds hn] at hA
  have h2 : HasStrictFDerivAt φ (A : ℂ →L[ℝ] ℂ) (ψ s) := hA ▸ h1.hasStrictFDerivAt (by simp)
  have h3 : upperHalf ∈ 𝓝 (φ (ψ s)) := by
    rw [← h2.map_nhds_eq_of_equiv]
    exact mem_map.2 (mem_of_superset hn hb.mapsTo)
  rw [hinv.2 hs, ← mem_interior_iff_mem_nhds, upperHalf, Complex.interior_setOfPred_le_im] at h3
  exact absurd (Complex.ofReal_im s) (ne_of_gt h3)

/-- **The inverses of motions.** -/
theorem Motion.IsMotion.exists_inverse {U : Type*} {m : Motion U} {X : Finset ℝ}
    (h : m.IsMotion X) :
    ∃ ψ : (U → ℝ) → ℂ → ℂ, ∀ q, m.IsSmall q → ContDiffOn ℝ ∞ (ψ q) upperHalf ∧
      MapsTo (ψ q) upperHalf upperHalf ∧ (∀ z ∈ upperHalf, ψ q (m.map q z) = z) ∧
        (∀ z ∈ upperHalf, m.map q (ψ q z) = z) ∧ ∀ s : ℝ, (ψ q s).im = 0 := by
  obtain ⟨R, hR⟩ := h.affine_top
  have key : ∀ q, ∃ ψ : ℂ → ℂ, m.IsSmall q → ContDiffOn ℝ ∞ ψ upperHalf ∧
      MapsTo ψ upperHalf upperHalf ∧ (∀ z ∈ upperHalf, ψ (m.map q z) = z) ∧
        (∀ z ∈ upperHalf, m.map q (ψ z) = z) ∧ ∀ s : ℝ, (ψ s).im = 0 := fun q => by
    by_cases hq : m.IsSmall q
    · obtain ⟨c, hc, htop⟩ := hR q hq
      obtain ⟨ψ, hψ⟩ := exists_inverse_upperHalf (h.bijOn q hq) (h.contDiffOn q hq)
        (h.injective_fderivWithin q hq) hc htop
      exact ⟨ψ, fun _ => hψ⟩
    · exact ⟨id, fun h => absurd h hq⟩
  choose ψ hψ using key
  exact ⟨ψ, hψ⟩

end KnotContact.Gluing
