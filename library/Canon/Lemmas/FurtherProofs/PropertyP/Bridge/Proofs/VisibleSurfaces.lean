/-
Surfaces whose labels have an odd product are visible.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.DoubleNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.PairGrowth
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckClosure
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.RingSpace
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.LetteredDouble
import Canon.Manifold.Orientation.Pullback

/-!
# Visible surfaces

If the necks of surfaces of genus two have a positive rate, then all surfaces of higher genus are
visible whose labels have an odd product.

## Main result

* `FurtherProofs.PropertyP.SurfaceNeck.isDiscVisible_of_odd`
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

/-- The surface of a neck of complexity two has genus two. -/
theorem SurfaceNeck.IsCopy.isOfType {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R]
    [IsManifold 𝓘(ℝ, ℂ) ∞ R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
    {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {K : SurfaceNeck} {d : R → K}
    (h : K.IsCopy α n u d) (hK : K.complexity = 2) :
    Nonempty (Manifold.Orientation 𝓘(ℝ, ℂ) R) ∧ Surface.IsOfType R 2 0 0 := by
  obtain ⟨o, -⟩ := K.exists_odd
  obtain ⟨g, hg⟩ := exists_isOfType o
  obtain rfl : g = 2 := by
    have h1 := hg.eulerCharacteristic_eq_of_compact.2
    have h2 : -AlgebraicTopology.eulerCharacteristic K = 2 := hK
    omega
  have h1 := h.isLocalDiffeomorph
  exact ⟨⟨o.comap d (h1.contMDiff.of_le (by simp)) fun r =>
    ((h1 r).mfderivToContinuousLinearEquiv (by simp)).bijective⟩,
    hg.of_homeomorph ((Equiv.ofBijective d h.bijective).toHomeomorphOfContinuousOpen
      h1.contMDiff.continuous (IsLocalDiffeomorph.isOpenMap h1)).symm⟩

/-- **Surfaces whose labels have an odd product are visible.** -/
theorem SurfaceNeck.isDiscVisible_of_odd {B : BandedSurface} {R : ℚ}
    (hB : B.neck.HasRate number R) (hR : 0 < R) (hn : ResolvesCrossings number)
    (hn' : HasFourfold number) {K' : SurfaceNeck} (hK' : 0 < K'.complexity)
    (hodd : ∃ (o : Manifold.Orientation (𝓡 2) K') (m : ℤ), Odd m ∧
      circlePairing o K'.left K'.right = m) :
    K'.IsDiscVisible ![-1 / 4, 0, 1 / 4] number (topRate R) := by
  obtain ⟨K, K₁, i, S, _, _, _, _, _, _, up, up', low, low', α, α', n, u, u', d, d', h, h', hd, hd',
    hi, hK, hc⟩ := exists_doubleNecks
  obtain ⟨⟨o⟩, hS⟩ := hd.isOfType hK
  have hC (K : SurfaceNeck) (hK : K.complexity = 2) (h : HasOddFibre K.left K.right) :=
    SurfaceNeck.hasClosure_of_hasOddFibre h hK (fun _ => SurfaceNeck.hasClosure_of_left_eq_one) hB
      hR.ne'
  obtain ⟨N, _, _, _, _, _, _, J, hJ⟩ := exists_isCircleProduct K
  obtain ⟨f, v, hf, hv, hF⟩ := hJ.exists_isTurnedFrame (K := K)
  obtain ⟨z, hz, hzJ⟩ := hJ.exists_comp_eq (I := 𝓘(ℝ, ℂ))
    (F := fun q => Complex.exp (q.2 * Complex.I))
    (((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contMDiff.comp contMDiff_snd)
    fun s t => by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨p, -, hp⟩ := hJ.exists_comp_eq contMDiff_fst fun _ _ => rfl
  exact SurfaceNeck.isDiscVisible_of_isClosing (hf := hf) hB hR hn hn' hK hJ hF hp hzJ hc
    (hi.exists_isClosing (h.hasLetteredDouble o hS hC) (h'.hasLetteredDouble o hS hC) hd hd' hc hJ
      hF hp hzJ) hK' hodd

end FurtherProofs.PropertyP
