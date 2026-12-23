/-
The beads of signed Gauss words and the bead calculus of a link diagram.
-/
import Canon.Published3.Hennings.BeadValue
import Canon.Trisection.Proofs.Evaluation.GaussBeads

/-!
# The beads of signed Gauss words

The bead values of signed Gauss words put the first leg of the R-matrix on the upper strand, behind
the antipode at a negative crossing, and the second leg on the lower strand.  The bead calculus of a
link diagram puts the second leg on the overpassage and the first one on the underpassage, behind
the antipode at a positive crossing.  So the words of a system are the elements that the components
have in its mirror image, where the strands of every crossing change places and the signs are
reversed, as long as no half-turns are counted.

## Main results

* `Published3.Links.GaussBeads.gaussWord_eq`: the words are the elements of the components.
* `Published3.Links.GaussBeads.gaussValue_eq`: the values of the linear forms agree.
-/

namespace Published3.Links.GaussBeads

variable {k H ι : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {m : ℕ}

/-- The passages of the mirror image: the other strand is over, and no half-turns are counted. -/
def mirror (L : List (Fin m × Bool)) : List (Fin m × Bool × ℤ) :=
  L.map fun p => (p.1, !p.2, 0)

/-- The word of a component is the element that the component has in the mirror image, for the
Whitney degree `0`. -/
theorem gaussWord_eq (G : Hˣ) (ρ : ι → H × H) (ε : Fin m → Bool) (f : Fin m → ι)
    (L : List (Fin m × Bool)) :
    HandleCalculus.gaussWord k ρ ε f L =
      componentElement k G (fun j => (ρ j).1) (fun j => (ρ j).2) (fun c => !ε c) f 0
        (mirror L) := by
  have hb : HandleCalculus.gaussBead k ρ ε f = fun p : Fin m × Bool =>
      Hennings.bead k G (fun j => (ρ j).1) (fun j => (ρ j).2) (fun c => !ε c) f
        (p.1, !p.2, 0) := by
    funext ⟨c, o⟩
    cases o <;> cases h : ε c <;>
      simp [HandleCalculus.gaussBead, Hennings.bead, Hennings.antipodePow, h]
  simp [HandleCalculus.gaussWord, componentElement, Hennings.word, mirror, hb,
    Function.comp_def]

/-- The value of a system at given linear forms is the value of the mirror image at them, for the
Whitney degrees `0`. -/
theorem gaussValue_eq [Fintype ι] {n : ℕ} (G : Hˣ) (ρ : ι → H × H) (ε : Fin m → Bool)
    (L : Fin n → List (Fin m × Bool)) (μ : Fin n → H →ₗ[k] k) :
    HandleCalculus.gaussValue ρ ε L μ =
      beadValue μ G (fun j => (ρ j).1) (fun j => (ρ j).2) (fun c => !ε c) 0
        fun i => mirror (L i) := by
  simp only [HandleCalculus.gaussValue, beadValue, gaussWord_eq G, Pi.zero_apply]

end Published3.Links.GaussBeads
