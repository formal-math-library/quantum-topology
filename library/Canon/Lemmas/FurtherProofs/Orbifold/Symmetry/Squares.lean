/-
Squares of automorphisms of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Inner
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.SliceAutomorphisms

/-!
# Squares of automorphisms

An automorphism of a bundle of quaternion algebras is at each point the conjugation with a unit
quaternion, which is unique up to its sign.  The squares of these quaternions are unique.  So the
square of the automorphism is a gauge transformation.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.mul_self_mem_innerAutomorphisms`
-/

open scoped Manifold Quaternion Topology
open Set

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}

/-- Unit quaternions with the same conjugation have the same square. -/
private theorem mul_self_eq {p r : ℍ[ℝ]} (hp : ‖p‖ = 1) (hr : ‖r‖ = 1)
    (h : ∀ q, p * q * p⁻¹ = r * q * r⁻¹) : p * p = r * r := by
  obtain rfl | rfl := PropertyP.eq_or_eq_neg_of_forall_conj hp hr h <;> simp

/-- **The squares of automorphisms** are gauge transformations. -/
theorem mul_self_mem_innerAutomorphisms {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hU : U ∈ F.automorphisms) :
    U * U ∈ F.innerAutomorphisms := by
  obtain ⟨b, hb⟩ := id hU
  have h0 : F.IsCovered F.toMetricBundle (.ofSet univ isOpen_univ) U := fun x _ => by
    obtain ⟨s, hs, W, h⟩ := hb.exists_isCoveredLift x
    rw [OpenPartialHomeomorph.ofSet_univ_eq_refl]
    exact ⟨_, W, h⟩
  obtain ⟨Φ, hΦmul, hΦ, hΦU⟩ := exists_isCovered_onCover hb.map_mul h0
  choose s hs hsΦ using fun y : Cover I M => F.onCover.exists_isSmoothAt_conj hΦmul hΦ (mem_univ y)
  have h1 (y : Cover I M) (q : ℍ[ℝ]) : Φ y q = s y y * q * (s y y)⁻¹ := (hsΦ y).self_of_nhds.2 q
  have h2 {y : Cover I M} (hy : y ∈ regular) (q : ℍ[ℝ]) :
      U (proj y) q = s y y * q * (s y y)⁻¹ := by rw [← hΦU y hy (mem_univ _), h1]
  -- the squares are a smooth section over the manifold
  have h3 : F.onCover.IsSmooth fun y => s y y * s y y := InstantonKnot.MetricBundle.isSmooth_iff.2
    fun y => by
      have h3 := (hsΦ y).self_of_nhds.1
      refine (InstantonKnot.QuaternionBundle.isSmoothAt_mul h3 h3).congr_of_eventuallyEq ?_
      filter_upwards [hsΦ y] with z hz
      exact mul_self_eq (hs z z) (hs y z) fun q => (h1 z q).symm.trans (hz.2 q)
  -- over the orbifold
  obtain ⟨f, hf, hfs⟩ := MetricBundle.exists_isSmooth_of_dense dense_regular h3
    fun w hw z hwz => mul_self_eq (hs w w) (hs z z) fun q => by
      rw [← h2 hw, hwz, h2 (lift_mem_regular_iff.1 (hwz ▸ lift_mem_regular_iff.2 hw))]
  have h4 (y : Cover I M) : f (proj y) = s y y * s y y := congrFun hfs y
  obtain ⟨K, hK, hKf⟩ := F.exists_mem_innerAutomorphisms (v := f) ⟨hf, fun x => by
    rw [← proj_lift (I := I) x, h4, norm_mul, hs, one_mul]⟩
  obtain ⟨c, hc⟩ := mul_mem hU hU
  obtain ⟨d, hd⟩ := F.innerAutomorphisms_le hK
  refine hc.ext_of_regular hd (fun y hy => LinearIsometryEquiv.ext fun q => ?_) ▸ hK
  show U (proj y) (U (proj y) q) = _
  rw [hKf, h4, h2 hy, h2 hy, mul_inv_rev]
  simp only [mul_assoc]

end FurtherProofs.Orbifold.QuaternionBundle
