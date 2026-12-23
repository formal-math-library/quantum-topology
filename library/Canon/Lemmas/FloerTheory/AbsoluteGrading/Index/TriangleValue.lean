/-
The index of a class of triangles from its domain and the angles of its vertices.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.CrossingValue
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Index.TriangleAngles
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.QuadraticIndex

/-!
# The index of a triangle from its domain

With a push and a quartic section the index of a class of triangles is read from a domain and
angles of its vertices: the values at the pushes of the first vertex, the pair increments of the
edges, the values at the zeros, the increments of the field along the edges and the turns at the
vertices.  Every term is a sum over circles, pairs of circles or points of the surface.

## Main definitions

* `FloerTheory.AbsoluteGrading.edgeTurning`: the increments of the field along one edge.
* `FloerTheory.AbsoluteGrading.edgeBoxes`: the pair increments of the three edges.
* `FloerTheory.AbsoluteGrading.cornerTurns`: the turns at the vertices.
* `FloerTheory.AbsoluteGrading.pushValues`: the values at the pushes of the first vertex.

## Main results

* `FloerTheory.AbsoluteGrading.IsTriangleDomain.four_mul_shiftedIndex`: the index.
-/

open Set Metric Manifold3 FloerAnalysis FloerAnalysis.IND FloerAnalysis.TransverseField
  FloerAnalysis.Increment HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The increments of the ratio of the fourth power of the field to the section along the circles
between two tuples of angles. -/
def edgeTurning (I : IndexData S) (g : Fin d → Circle → S) (s t : Fin d → ℝ) : ℂ :=
  ∑ k, increment (fieldRatio I.field I.sect (g k)) (s k) (t k)

/-- The turns at the last vertex less those at the two others. -/
def cornerTurns (I : IndexData S) (a b c : Fin d → Circle → S) (O : TriangleAngles d) : ℤ :=
  ∑ k, Index.turnTerm a c I.field (a k (Circle.exp (O.endA k))) -
    ∑ k, Index.turnTerm a b I.field (a k (Circle.exp (O.startA k))) -
    ∑ k, Index.turnTerm b c I.field (b k (Circle.exp (O.startB k)))

/-- The values of a function at the pushes of the first vertex both ways. -/
def pushValues (I : IndexData S) (a : Fin d → Circle → S) (f : S → ℤ) (O : TriangleAngles d) :
    ℤ :=
  ∑ k, f (I.push I.time (a k (Circle.exp (O.startA k)))) +
    ∑ k, f (I.push (-I.time) (a k (Circle.exp (O.startA k))))

variable [RiemannSurface S] [Nonempty S]

/-- The pair increments of the three pairs of edges. -/
def edgeBoxes (I : IndexData S) (a b c : Fin d → Circle → S) (O : TriangleAngles d) : ℂ :=
  pushBox (I.push I.time) c a O.startC O.endC O.startA O.endA +
    pushBox (I.push I.time) b a O.startB O.endB O.startA O.endA +
    pushBox (I.push I.time) b c O.startB O.endB O.startC O.endC

variable {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d} {I : IndexData S}
  {W : Set S} {z : S}

/-- **The index of a class of triangles** from its domain and the angles of its vertices. -/
theorem IsTriangleDomain.four_mul_shiftedIndex [CompactSpace S]
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
    {f : S → ℤ} {O : TriangleAngles d} (h : IsTriangleDomain ψ f O) (hI : IsIndexData I W z)
    (hA : IsSystemData I W z a) (hB : IsSystemData I W z b) (hC : IsSystemData I W z c)
    (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hxW : ∀ p ∈ points x, p ∈ W) (hyW : ∀ p ∈ points y, p ∈ W) (hvW : ∀ p ∈ points v, p ∈ W)
    {F : ℤ} (hF : HasShiftedIndex z ψ F) :
    ((4 * F + 8 * f z : ℤ) : ℂ) * (2 * π * Complex.I) =
      ((4 * pushValues I a f O + ∑ q ∈ I.zeros, I.sign q * f q + 4 * cornerTurns I a b c O : ℤ) :
          ℂ) * (2 * π * Complex.I) -
        4 * edgeBoxes I a b c O +
        (edgeTurning I a O.startA O.endA + edgeTurning I c O.startC O.endC +
          edgeTurning I b O.startB O.endB) := by
  obtain ⟨u, hu, va, vc, vb, rfl, hva, hvc, hvb, hwind, ea₀, ea₁, ec₀, ec₁, eb₀, eb₁⟩ :=
    h.exists_lifts hA.family hB.family hC.family hab hbc hac
  have hpx : SymmetricProductSpace.mk (fun k => a k (Circle.exp (O.startA k))) = x := h.edgeA.start
  have hpy : SymmetricProductSpace.mk (fun k => b k (Circle.exp (O.startB k))) = y := h.edgeB.start
  have hpv : SymmetricProductSpace.mk (fun k => a k (Circle.exp (O.endA k))) = v := h.edgeA.finish
  obtain ⟨n, μ', FR, FH, sH, nR, nH, hn, hnm, hμ', hFR, hnR, hH, hHg, hFH, hnH, eμ⟩ :=
    exists_triangle_data hA.family hB.family hC.family hab hbc hac hI.field hA.im_ne_zero
      hB.im_ne_zero hC.im_ne_zero hu hpx hpy hpv
  have hwind' : ∀ w, (∀ k t, a k t ≠ w) → (∀ k t, b k t ≠ w) → (∀ k t, c k t ≠ w) →
      HasWindingAt w u (f w) := fun w h₁ h₂ h₃ =>
    hwind w (fun hm => (mem_iUnion.1 hm).elim fun k ⟨t, e⟩ => h₁ k t e)
      (fun hm => (mem_iUnion.1 hm).elim fun k ⟨t, e⟩ => h₂ k t e)
      fun hm => (mem_iUnion.1 hm).elim fun k ⟨t, e⟩ => h₃ k t e
  have hzero : ∀ q ∈ I.zeros, HasWindingAt q u (f q) := fun q hq => by
    have := zeros_off_systems hI hA hB hC q hq
    simp only [mem_union, mem_iUnion, not_or, not_exists] at this
    exact hwind' q (fun k t e => this.1 k ⟨t, e⟩) (fun k t e => this.2.1 k ⟨t, e⟩)
      fun k t e => this.2.2 k ⟨t, e⟩
  have e₁ := selfIncidence_winding_eq hI.push hA.family hB.family hC.family hA.field_ne_zero
    hB.field_ne_zero hC.field_ne_zero hu (isSmallTime_of_systems hI hA hB hC) hxW hyW hvW hpx
    hva hvc hvb hwind' hFR hnR
  have e₂ := four_mul_winding_field_triangle hA.family hB.family hC.family hI.field
    hA.field_ne_zero hB.field_ne_zero hC.field_ne_zero hI.sect hI.zero_iff hI.sign
    (zeros_off_systems hI hA hB hC) hu hva hvc hvb hzero hH hHg hFH hnH
  obtain ⟨μ, m, hμ, hm, rfl⟩ := hF
  have hmz : m = f z := (h.multiplicity z hA.basepoint_notMem hB.basepoint_notMem
    hC.basepoint_notMem m).1 hm
  rw [hμ' μ hμ, eμ, hmz]
  unfold edgeTurning edgeBoxes cornerTurns pushValues fieldRatio
  simp only [← ea₀, ← ea₁, ← ec₀, ← ec₁, ← eb₀, ← eb₁] at e₁ ⊢
  push_cast at e₁ e₂ ⊢
  linear_combination (4 : ℂ) * e₁ + e₂

end FloerTheory.AbsoluteGrading

end
