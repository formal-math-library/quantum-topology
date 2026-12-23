/-
Reduction of a ribbon element of a topological Hopf algebra modulo a power of `h`.
-/
import Canon.Hadic.RibbonElement
import Canon.Hopf.Ribbon
import Canon.Lemmas.Hadic.DrinfeldCoproduct
import Canon.Lemmas.Hopf.Ribbon

/-!
# Reduction of a ribbon element modulo `hⁿ`

Let `A` be a topological ribbon Hopf algebra over `k⟦X⟧` with universal R-matrix `R` and ribbon
element `v`.  The truncation `A / hⁿ A` is a ribbon Hopf algebra over the truncated power series, in
the algebraic sense, with the classes of `R` and `v`, and its balancing element is the class of the
balanced element of `A`.

## Main results

* `Hadic.Truncation.isRibbonElement_mk`: the class of a ribbon element is a ribbon element.
* `Hadic.Truncation.balancingElement_mk`: the balancing element of the truncation.
-/

open PowerSeries TensorProduct

namespace Hadic

namespace Truncation

variable (k : Type*) [CommRing k] (n : ℕ) {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] {Δ : A →ₐ[k⟦X⟧] completedTensor k A A}
  {ε : A →ₐ[k⟦X⟧] k⟦X⟧} {S : A →ₗ[k⟦X⟧] A} {R : completedTensor k A A} {v : A}

attribute [local instance] isAdicComplete_tensorProduct_truncatedSeries

/-- The reduction modulo `hⁿ` of a ribbon element of a topological Hopf algebra is a ribbon element
of the truncation `A / hⁿ A`, a Hopf algebra over the truncated power series. -/
theorem isRibbonElement_mk (h : IsAntipode k Δ ε S) (hv : IsRibbonElement k Δ ε S R v) :
    letI := hopfAlgebra k n h
    Hopf.IsRibbonElement (TruncatedSeries k n) (tensorMk k n A A R) (mk k A n v) := by
  let _ := hopfAlgebra k n h
  have hu : Hopf.drinfeldElement (TruncatedSeries k n) (tensorMk k n A A R) =
      mk k A n (drinfeldElement k S R) := (mk_drinfeldElement k n h R).symm
  refine Hopf.isRibbonElement_iff_central.mpr
    ⟨isUniversalRMatrix_tensorMk k n h hv.toIsUniversalRMatrix, fun x => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := mk_surjective k A n x
    rw [← map_mul, hv.central, map_mul]
  · rw [hu, ← map_mul, hv.sq, map_mul]
    rfl
  · exact congrArg (mk k A n) hv.antipode_eq
  · exact (congrArg (algebraMap k⟦X⟧ (TruncatedSeries k n)) hv.counit_eq).trans (map_one _)
  · have h1 := congrArg (tensorMk k n A A) ((hv.comm_mul_mul_comul k v).symm.trans hv.comul)
    rw [map_mul, map_mul, tensorMk_tmul] at h1
    exact (congrArg (fun t => tensorMk k n A A (Δ v) * (t * tensorMk k n A A R))
      (tensorHom_completedTensorComm k n (mk k A n) (mk k A n) R)).symm.trans h1

/-- The balancing element of the truncation `A / hⁿ A` of a topological ribbon Hopf algebra `A` is
the class of the balanced element `g`, with `g v = u`. -/
theorem balancingElement_mk (h : IsAntipode k Δ ε S) (hv : IsRibbonElement k Δ ε S R v) {g : A}
    (hg : g * v = drinfeldElement k S R) :
    letI := hopfAlgebra k n h
    Hopf.balancingElement (TruncatedSeries k n) (tensorMk k n A A R) (mk k A n v) =
      mk k A n g := by
  let _ := hopfAlgebra k n h
  have hu : Hopf.drinfeldElement (TruncatedSeries k n) (tensorMk k n A A R) =
      mk k A n (drinfeldElement k S R) := (mk_drinfeldElement k n h R).symm
  rw [Hopf.balancingElement, hu, ← hg, map_mul, mul_assoc,
    Ring.mul_inverse_cancel _ (isRibbonElement_mk k n h hv).isUnit_ribbon, mul_one]

end Truncation

end Hadic
