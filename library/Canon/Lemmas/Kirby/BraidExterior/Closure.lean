/-
Exteriors of closed braids in the 3-sphere.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.SphereClosure
import Canon.Lemmas.Kirby.BraidExterior.Diffeomorph

/-!
# Exteriors of closed braids

* `Braid.ClosureTube`: a closure of a braid in the 3-sphere with a tube; there is one for every
  braid.
* `Braid.MarkovEquiv.sameExterior`: Markov equivalent braids have the same exteriors.
* `Braid.exists_closureTube_sameExterior`: every link exterior is that of a closed braid, with
  the same meridians.
-/

open scoped Manifold ContDiff
open Metric

namespace Braid

/-- A closure of a braid with an orientation-preserving tube of its image in the 3-sphere. -/
structure ClosureTube {n : ℕ} (β : BraidGroup n) where
  /-- The number of components. -/
  numComponents : ℕ
  /-- The closure. -/
  link : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) numComponents
  isClosure : IsClosure β link
  /-- The tube. -/
  tube : Knot.Tube link.toSphere
  preservesOrientation : tube.PreservesOrientation (Manifold.sphereOrientation 3)

/-- Every braid has a closure with a tube in the 3-sphere. -/
theorem nonempty_closureTube {n : ℕ} (β : BraidGroup n) : Nonempty (ClosureTube β) := by
  obtain ⟨m, L, hL⟩ := ClosedBraid.exists_link_isClosure β
  obtain ⟨T, hT, -⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toSphere fun _ => 0
  exact ⟨⟨m, L, hL, T, hT⟩⟩

/-- **Markov equivalent braids have the same exteriors**, with the meridians corresponding. -/
theorem MarkovEquiv.sameExterior {x y : Σ n, BraidGroup n} (h : MarkovEquiv x y)
    (C : ClosureTube x.2) (C' : ClosureTube y.2) : C.tube.SameExterior C'.tube := by
  obtain ⟨m, L, hL, T, hT⟩ := C
  obtain ⟨m', L', hL', T', hT'⟩ := C'
  obtain ⟨rfl, he⟩ := h.exists_equivalent hL hL'
  exact Knot.Tube.sameExterior_of_equivalent T T' hT hT'
    (Knot.Link.equivalent_toSphere_iff.2 he)

/-- **Every link exterior is the exterior of a closed braid**: by Alexander's theorem a link in
the 3-sphere with an orientation-preserving tube, for instance a cable, has the same exterior,
with the meridians corresponding, as the closure of some braid. -/
theorem exists_closureTube_sameExterior {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) :
    ∃ (n : ℕ) (β : BraidGroup n) (C : ClosureTube β), T.SameExterior C.tube := by
  obtain ⟨s, w, K, hK, he⟩ := exists_isClosure_toSphere_equivalent L
  obtain ⟨T', hT', -⟩ :=
    Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq K.toSphere fun _ => 0
  exact ⟨s, _, ⟨m, K, hK, T', hT'⟩,
    Knot.Tube.sameExterior_of_equivalent T T' hT hT' he.symm⟩

end Braid
