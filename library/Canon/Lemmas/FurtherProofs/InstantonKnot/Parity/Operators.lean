/-
The operators of surfaces and of a point on instanton homology keep the parity.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn

/-!
# The parity of the operators

The operators of surfaces and of a point on instanton homology have even degrees, so they keep its
even and its odd part.

## Main results

* `InstantonFloer.Admissible.OrientationData.mu_mem_parityPart`
* `InstantonFloer.Admissible.OrientationData.muPoint_mem_parityPart`
-/

open scoped Manifold ContDiff
open Set InstantonWeb

noncomputable section

namespace InstantonFloer.Admissible

/-- An operator which keeps a subspace keeps the classes of its cycles. -/
private theorem inducedEndomorphism_mem {V : Type*} [AddCommGroup V] [Module ℂ V] {D T : V →ₗ[ℂ] V}
    {S : Submodule ℂ V} (hT : ∀ v ∈ S, T v ∈ S) {x : CyclesModBoundaries D}
    (hx : x ∈ classesIn D S) : inducedEndomorphism D T x ∈ classesIn D S := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [inducedEndomorphism]
  split_ifs with h
  · exact ⟨_, hT z hz, rfl⟩
  · exact zero_mem _

namespace OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}
  {d : OrientationData a} {θ : M → ℂ} (hw : IsTransverseCurve I θ w)
  {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) {q : ZMod 2} {x : d.homology}
  (hx : x ∈ d.degreePart ε q)
include hw hε hx

/-- Forms of even degree give operators which keep the parity. -/
private theorem inducedMap_mem {k : ℕ} (hk : Even k)
    (Ω : a.CriticalClass → FrameOneForm a.atlas → (Fin k → FrameOneForm a.atlas) → ℝ → Prop) :
    d.inducedMap (d.capOperator Ω) x ∈ d.degreePart ε q := by
  refine inducedEndomorphism_mem (fun v hv => ?_) hx
  rw [← add_zero q]
  refine operatorOfMatrix_mem_supported (fun x y h => ?_) hv
  have h1 := IsParity.eq_add hw hε (x := x) (y := y) (k := k) <|
    nonempty_iff_ne_empty.2 fun h1 => h <| by
      split_ifs with h2
      · rw [eq_zero_of_isClassIntegral h1 h2.choose_spec, Complex.ofReal_zero]
      · rfl
  rwa [Int.cast_natCast, hk.natCast_zmod_two] at h1

/-- **The operators of surfaces keep the parity.** -/
theorem mu_mem_parityPart (η : M → ℂ) : d.muOfMap η x ∈ d.degreePart ε q :=
  inducedMap_mem hw hε hx even_two _

/-- **The operator of a point keeps the parity.** -/
theorem muPoint_mem_parityPart : d.muPoint x ∈ d.degreePart ε q :=
  inducedMap_mem hw hε hx (by decide) _

end OrientationData

end InstantonFloer.Admissible
