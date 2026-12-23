/-
The primitive open Jacobi diagrams of a degree, in two descriptions.
-/
import Canon.Lemmas.Checks.ConnectedElements
import Canon.Lemmas.Jacobi.CompletedSymmetrization
import Canon.Lemmas.Jacobi.OneLoop.Components
import Canon.Lemmas.Links3.Jacobi.OpenBialgebra
import Canon.Published3.Jacobi.PrimitivePart

/-!
# The primitive open Jacobi diagrams of a degree

The space `Jacobi.OpenSpace.connectedSpan k n` is spanned by the connected open diagrams of degree
`n`.  Officially the primitive part `Published3.openPrimitivePart k n` consists of the elements of
degree `n` with the coproduct `1 ⊗ x + x ⊗ 1`.  Over a field of characteristic zero these are the
same elements: by Theorem 5.8.1 of Chmutov, Duzhin and Mostovoy the primitive elements are the
combinations of connected diagrams, and the part of degree `n` of such a combination only involves
connected diagrams of degree `n`.

The spaces of the proofs are also defined over the fields of odd characteristic.  There they lie in
the official ones, but these can be larger: three struts are primitive in characteristic three.

## Main results

* `Published3.Links.openPrimitivePart_eq_connectedSpan`: the spaces agree in characteristic zero.
* `Published3.Links.connectedSpan_lt_openPrimitivePart`: they differ in characteristic three.
-/

open Jacobi Jacobi.TangleSpace

namespace Published3.Links

/-- Over every field in which `2` is invertible the connected diagrams of degree `n` are primitive. -/
theorem connectedSpan_le_openPrimitivePart (k : Type*) [Field k] [Invertible (2 : k)] (n : ℕ) :
    OpenSpace.connectedSpan k n ≤ openPrimitivePart k n :=
  Submodule.span_le.mpr fun _ ⟨D, hD, hn, hx⟩ => hx ▸ ⟨Submodule.subset_span ⟨D, hn, rfl⟩,
    (OpenBialgebra.coproduct_of_connected k hD).trans (add_comm _ _)⟩

/-- **The two spaces of primitive open diagrams of degree `n` are equal.** -/
theorem openPrimitivePart_eq_connectedSpan (k : Type*) [Field k] [CharZero k]
    [Invertible (2 : k)] (n : ℕ) :
    openPrimitivePart k n = OpenSpace.connectedSpan k n := by
  have hprim (x : OpenSpace k) := Checks.ConnectedElements.mem_connectedPart_iff
    (κ := fun _ : Unit => SiteKind.asterisk) (fun _ => Or.inr rfl) (fun _ => by decide) x
  refine le_antisymm (fun x hx => ?_) (connectedSpan_le_openPrimitivePart k n)
  rw [← degreeComponent_of_mem k _ hx.1]
  have h : FurtherTheory.connectedPart k (fun _ : Unit => SiteKind.asterisk) ≤
      (OpenSpace.connectedSpan k n).comap (degreeComponent k _ n) :=
    Submodule.span_le.mpr <| by
      rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, degreeComponent_of]
      split_ifs with hn
      · exact Submodule.subset_span ⟨D, hD, hn, rfl⟩
      · exact Submodule.zero_mem _
  exact h ((hprim x).2 (hx.2.trans (add_comm _ _)))

/-- In characteristic three the connected diagrams of degree three do not span the primitive
space: the diagram of three struts is missing. -/
theorem connectedSpan_lt_openPrimitivePart [Invertible (2 : ZMod 3)] :
    OpenSpace.connectedSpan (ZMod 3) 3 < openPrimitivePart (ZMod 3) 3 := by
  refine (connectedSpan_le_openPrimitivePart (ZMod 3) 3).lt_of_ne fun h => ?_
  have h1 : of (ZMod 3) _ SmallDiagram.strut ∈
      degreePart (ZMod 3) (fun _ : Unit => SiteKind.asterisk) 1 :=
    Submodule.subset_span ⟨SmallDiagram.strut, rfl, rfl⟩
  have h3 := SetLike.pow_mem_graded 3 h1
  rw [smul_eq_mul, mul_one] at h3
  refine OpenBialgebra.strut_pow_three_notMem ?_
  refine Submodule.span_mono ?_ (h.ge ⟨h3, OpenBialgebra.comulHom_strut_pow_three⟩)
  rintro _ ⟨D, hD, -, rfl⟩
  exact ⟨D, hD, rfl⟩

end Published3.Links
