/-
The infinite cyclic coverings of a knot complement in the 3-sphere have no homology in degrees
at least two.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Braid.AxisMonodromy
import Canon.Lemmas.Braid.BookDecomposition
import Canon.Lemmas.Braid.BookRegions
import Canon.Lemmas.Braid.ClosedBraid.TwoPow
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.SingularHomology.CyclicCoveringDecomposition
import Canon.Lemmas.SingularHomology.KnotComplement
import Mathlib.Topology.Covering.Quotient

/-!
# Infinite cyclic coverings of knot complements in the 3-sphere

A knot of the 3-sphere is isotopic to the image of a closed braid, and a closed braid may be
stabilised until its number of strands is a power of two.  The complement of a closed braid has
a book decomposition, and the loop around the axis is sent to the number of strands, up to sign,
by every homomorphism of the knot group onto the infinite cyclic group.  Hence the path
connected infinite cyclic coverings of the complement have no homology in degrees at least two.

## Main results

* `Braid.IsClosedBraid.subsingleton_singularHomology_cyclicCovering`: the path connected
  infinite cyclic coverings of the complement in the 3-sphere of a closed braid knot on a power
  of two strands have no homology in degrees at least two.
* `Knot.Link.subsingleton_singularHomology_cyclicCovering_complement`: the same for every knot
  of the 3-sphere.
-/

open Set Metric Knot
open scoped Manifold

namespace Braid

/-- The path connected infinite cyclic coverings of the complement, in the 3-sphere, of a
closed braid knot on a power of two strands have no homology in degrees at least two. -/
theorem IsClosedBraid.subsingleton_singularHomology_cyclicCovering {a : ℕ}
    {w : List (Fin (2 ^ a - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : Braid.IsClosedBraid w L) {E : Type} [TopologicalSpace E] [PathConnectedSpace E]
    [AddAction ℤ E]
    {q : E → ↥((stereoInv '' L.carrier)ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))}
    (hq : IsAddQuotientCoveringMap q ℤ) (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) := by
  obtain ⟨x, y, γN, γB, hx, hy, hγN, hγB, hmon⟩ := hL.exists_path_axis_monodromy hw
  refine CyclicCovering.subsingleton_singularHomology_of_isBookDecomposition hq
    (hL.isBookDecomposition hw) hx hy γN hγN γB hγB Nat.prime_two (e := a) hmon ?_ k hk
  -- the second homology of the complement of an embedded circle in the 3-sphere vanishes
  let γ : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨fun z => stereoInv (L.toCircle 0 z),
      continuous_stereoInv.comp (L.contMDiff_toCircle 0).continuous⟩
  have hγ : Function.Injective γ := fun z z' h =>
    L.injective_toCircle 0 (stereoInv_injective h)
  have hr : (range γ)ᶜ = (stereoInv '' L.carrier)ᶜ := by
    congr 1
    have h1 : L.carrier = range (L.toCircle 0) := by
      rw [L.carrier_eq_iUnion_range_toCircle]
      exact ciSup_unique
    rw [h1, ← range_comp]
    rfl
  have h := SingularHomology.subsingleton_singularHomology_compl_range_circle
    (ModuleCat.of ℤ ℤ) (n := 3) (Homeomorph.refl _) γ hγ (i := 2) (by omega) (by omega)
  exact (AlgebraicTopology.singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ ℤ) 2
    (Homeomorph.setCongr hr)).symm.subsingleton

end Braid

namespace Knot

namespace Link

/-- **The path connected infinite cyclic coverings of the complement of a knot in the 3-sphere
have no homology in degrees at least two.** -/
theorem subsingleton_singularHomology_cyclicCovering_complement
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {E : Type} [TopologicalSpace E] [PathConnectedSpace E] [AddAction ℤ E]
    {q : E → ↥K.complement} (hq : IsAddQuotientCoveringMap q ℤ) (k : ℕ) (hk : 2 ≤ k) :
    Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of E)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨k₀, n, β, hK, w, L, -, hL, hiso⟩ := Alexander.exists_isClosure_of_knot K
  have hn : 0 < n := by
    obtain ⟨f, -⟩ := hL
    exact (f 0).pos
  obtain ⟨a, w', L', hw', hL', hiso'⟩ := hL.exists_isotopic_two_pow hn
  have hK' : K.IsotopicB L'.toSphere := hK.trans (hiso'.symm.trans hiso).symm.toSphere
  obtain ⟨Φ, hΦ⟩ := hK'.exists_homeomorph_sphere
  have hΦ' : stereoInv '' L'.carrier = Φ '' K.carrier := by
    rw [image_carrier_eq_of_forall hΦ, carrier_toSphere]
  exact hL'.subsingleton_singularHomology_cyclicCovering hw'
    (hq.homeomorph_comp (Knot.complHomeomorph Φ hΦ')) k hk

end Link

end Knot
