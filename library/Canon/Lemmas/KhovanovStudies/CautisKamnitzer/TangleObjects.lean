/-
Kernels of tangle diagrams as objects with bounded coherent cohomology.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.ElementaryRelations
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.TangleKernelInvariance

/-!
# The tangle kernels in the bounded derived category of coherent sheaves

The invariance lemmas give isomorphisms in the derived category of all modules on the charts.  As
every tangle kernel, and every convolution of two of them, has bounded coherent cohomology, these
are isomorphisms in the full subcategory `BoundedCoherentDerived`.  The relations between
elementary kernels hold for any weights of the first vectors of the two blocks, so no hypothesis on
the weights is left.

## Main definitions

* `KhovanovStudies.CautisKamnitzer.tangleObject`: the kernel of a diagram in the bounded coherent
  derived category.
* `KhovanovStudies.CautisKamnitzer.convolutionObject`: the convolution of the kernels of two diagrams
  with a common end, in that category.

## Main results

* `KhovanovStudies.CautisKamnitzer.nonempty_tangleObject_iso_of_isotopic`
* `KhovanovStudies.CautisKamnitzer.nonempty_tangleObject_stack_iso`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GradedRingDiagram
open _root_.CautisKamnitzer

namespace KhovanovStudies.CautisKamnitzer

variable (w : Fin 2 → ℤ) {N : ℕ} {u m v : List Bool}

/-- The product of the varieties at the two ends of a tangle, with blocks of `N` vectors. -/
abbrev endsDiagram (hv : v.length ≤ N) (hu : u.length ≤ N) :=
  (chartDiagram hv 2 w).prod (chartDiagram hu 2 w)

/-- The convolution of the kernels of two diagrams with a common end has bounded coherent
cohomology, whether or not the diagrams fit into the ambient space. -/
theorem isBoundedCoherent_convolution_tangleKernel (T : TangleDiagram u m)
    (T' : TangleDiagram m v) (hv : v.length ≤ N) (hm : m.length ≤ N) (hu : u.length ≤ N) :
    letI := wordOrder m.length
    isBoundedCoherent (endsDiagram w hv hu)
      (((convolution (chartDiagram hv 2 w) (chartDiagram hm 2 w) (chartDiagram hu 2 w)).obj
        (tangleKernel w T N hm hu)).obj (tangleKernel w T' N hv hm)) :=
  letI := wordOrder m.length
  isBoundedCoherent_convolution hm 2 w
    (isPolynomialLocalization_chartDiagram hv 2 w) (isPolynomialLocalization_chartDiagram hu 2 w)
    (isBoundedCoherent_tangleKernel w T hm hu) (isBoundedCoherent_tangleKernel w T' hv hm)

/-- The kernel of a diagram as an object of the bounded coherent derived category. -/
abbrev tangleObject (D : TangleDiagram u v) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    (endsDiagram w hv hu).BoundedCoherentDerived :=
  ⟨tangleKernel w D N hv hu, isBoundedCoherent_tangleKernel w D hv hu⟩

/-- The convolution of the kernel of `T` with that of `T'`, the latter applied first, as an object
of the bounded coherent derived category. -/
abbrev convolutionObject (T : TangleDiagram u m) (T' : TangleDiagram m v) (hv : v.length ≤ N)
    (hm : m.length ≤ N) (hu : u.length ≤ N) :
    (endsDiagram w hv hu).BoundedCoherentDerived :=
  ⟨_, isBoundedCoherent_convolution_tangleKernel w T T' hv hm hu⟩

/-- Isotopic diagrams have isomorphic kernels in the bounded coherent derived category, for any
weights and in every ambient space that holds both diagrams. -/
theorem nonempty_tangleObject_iso_of_isotopic {D D' : TangleDiagram u v} (h : D.Isotopic D')
    (hD : D.width ≤ N) (hD' : D'.width ≤ N) (hv : v.length ≤ N) (hu : u.length ≤ N) :
    Nonempty (tangleObject w D hv hu ≅ tangleObject w D' hv hu) :=
  (nonempty_tangleKernel_iso_of_isotopic (eventualKernelRelations (w := w)) h hD hD' hv hu).map
    fun e => (isBoundedCoherent _).isoMk e

/-- The kernel of a stack is the convolution of the kernels of its halves in the bounded coherent
derived category, for any weights and in every ambient space that holds both halves. -/
theorem nonempty_tangleObject_stack_iso (T : TangleDiagram u m) (T' : TangleDiagram m v)
    (hT : T.width ≤ N) (hT' : T'.width ≤ N) (hv : v.length ≤ N) (hm : m.length ≤ N)
    (hu : u.length ≤ N) :
    Nonempty (tangleObject w (T.stack T') hv hu ≅ convolutionObject w T T' hv hm hu) :=
  letI := wordOrder m.length
  (nonempty_tangleKernel_stack_iso (eventualKernelRelations (w := w)) T T' hT hT' hv hm hu).map
    fun e => (isBoundedCoherent _).isoMk e

end KhovanovStudies.CautisKamnitzer

end
