import Canon.Lemmas.Jacobi.PartSumIso
import Canon.Lemmas.Jacobi.PartSumSwap
import Canon.Lemmas.Jacobi.PartSumSTU
import Canon.Jacobi.TangleLift
import Canon.Jacobi.Operations

/-!
# The inverse of a functional on closed diagrams for the convolution product

The space of closed diagrams is a coalgebra: the coproduct of a diagram is the sum, over the ways
of splitting the set of its connected components in two, of the tensor products of the two
parts. A linear functional `W` with value `1` on the empty diagram has an inverse for the
convolution product, the sum over `k` of the `k`-fold convolution powers of `ε - W`, where `ε` is
the counit. It is written here without tensor products, as the sum of the part sums of the
function `ε - W` of diagrams.

## Main definitions and results

* `Jacobi.augSub W`: the function `ε - W` on diagrams.
* `Jacobi.convInverse W`: the inverse of `W` for the convolution product, a linear functional on
  the space of closed diagrams.
* `Jacobi.convInverse_of`: its value on the class of a diagram.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind} {R : Type*} [CommRing R] (g : TangleDiagram S → R)

/-- The sum of the part sums takes equal values on identified diagrams. -/
theorem partSeries_iso (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    {D E : TangleDiagram S} (h : Iso κ D E) : partSeries g E = partSeries g D := by
  obtain ⟨f, e, -, -⟩ := id h
  have hc : Fintype.card (E.V ⊕ E.L) = Fintype.card (D.V ⊕ D.L) :=
    (Fintype.card_congr (Equiv.sumCongr f e)).symm
  unfold partSeries
  rw [hc]
  exact Finset.sum_congr rfl fun k _ => partSum_iso g hiso k h

/-- The sum of the part sums respects the AS relation. -/
theorem partSeries_swapSlots (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (has : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), i ≠ j →
      g (D.swapSlots v i j) = - g D)
    (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (hij : i ≠ j) :
    partSeries g (D.swapSlots v i j) = - partSeries g D := by
  unfold partSeries
  change ∑ k ∈ Finset.range (Fintype.card (D.V ⊕ D.L) + 1), _ = _
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => partSum_swapSlots g hiso has k D v i j hij

/-- The sum of the part sums respects the IHX relation. -/
theorem partSeries_ihx (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (hihx : ∀ (D : TangleDiagram S) (v w : D.V)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)), v ≠ w →
      g D = g (D.ihxSwap v w 1 hD (by decide)) + g (D.ihxSwap v w 2 hD (by decide)))
    (D : TangleDiagram S) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    partSeries g D =
      partSeries g (D.ihxSwap v w 1 hD (by decide)) +
        partSeries g (D.ihxSwap v w 2 hD (by decide)) := by
  unfold partSeries
  change _ = ∑ k ∈ Finset.range (Fintype.card (D.V ⊕ D.L) + 1), _ +
    ∑ k ∈ Finset.range (Fintype.card (D.V ⊕ D.L) + 1), _
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => partSum_ihx g hiso hihx k D v w hD hvw

/-- The sum of the part sums respects the STU relation. -/
theorem partSeries_stu (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (hstu : ∀ (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) → D.legs s = l₁ ++ p :: q :: l₂ →
      g (D.fuse p q hpq) = g D - g (D.permLegs (Equiv.swap p q)))
    (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    partSeries g (D.fuse p q hpq) =
      partSeries g D - partSeries g (D.permLegs (Equiv.swap p q)) := by
  have hc : Fintype.card ((D.fuse p q hpq).V ⊕ (D.fuse p q hpq).L) =
      Fintype.card (D.V ⊕ D.L) := by
    change Fintype.card (Option D.V ⊕ {l : D.L // l ≠ q}) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_option,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 1 ≤ Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨p⟩
    omega
  unfold partSeries
  rw [hc]
  change _ = _ - ∑ k ∈ Finset.range (Fintype.card (D.V ⊕ D.L) + 1), _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => partSum_stu g hiso hstu k D s l₁ l₂ p q hpq hs hl

end TangleDiagram

open TangleDiagram

variable {R : Type*} [CommRing R]

/-- The function `ε - W` of closed diagrams, for a linear functional `W` on the space of closed
diagrams: the value of `W` on the class of the diagram, with the opposite sign, plus `1` for the
diagram without vertices and legs. -/
def augSub (W : ClosedSpace R →ₗ[R] R) (D : TangleDiagram Unit) : R :=
  (if Fintype.card D.V + Fintype.card D.L = 0 then 1 else 0) - W (TangleSpace.of R _ D)

theorem augSub_iso (W : ClosedSpace R →ₗ[R] R) (D E : TangleDiagram Unit)
    (h : Iso (fun _ : Unit => SiteKind.circle) D E) : augSub W E = augSub W D := by
  obtain ⟨f, e, -, -⟩ := id h
  unfold augSub
  rw [TangleSpace.of_iso (k := R) h, Fintype.card_congr f, Fintype.card_congr e]

theorem augSub_swapSlots (W : ClosedSpace R →ₗ[R] R) (D : TangleDiagram Unit) (v : D.V)
    (i j : Fin 3) (hij : i ≠ j) : augSub W (D.swapSlots v i j) = - augSub W D := by
  have hV : 0 < Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h1 : Fintype.card D.V + Fintype.card D.L ≠ 0 := by omega
  unfold augSub
  rw [TangleSpace.of_swapSlots (k := R) D v hij, map_neg]
  change (if Fintype.card D.V + Fintype.card D.L = 0 then (1 : R) else 0) - _ = _
  rw [if_neg h1]
  ring

theorem augSub_ihx (W : ClosedSpace R →ₗ[R] R) (D : TangleDiagram Unit) (v w : D.V)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    augSub W D =
      augSub W (D.ihxSwap v w 1 hD (by decide)) + augSub W (D.ihxSwap v w 2 hD (by decide)) := by
  have hV : 0 < Fintype.card D.V := Fintype.card_pos_iff.mpr ⟨v⟩
  have h1 : Fintype.card D.V + Fintype.card D.L ≠ 0 := by omega
  unfold augSub
  rw [TangleSpace.of_ihx (k := R) D hD hvw, map_add]
  change _ = ((if Fintype.card D.V + Fintype.card D.L = 0 then (1 : R) else 0) - _) +
    ((if Fintype.card D.V + Fintype.card D.L = 0 then (1 : R) else 0) - _)
  rw [if_neg h1]
  ring

theorem augSub_stu (W : ClosedSpace R →ₗ[R] R) (D : TangleDiagram Unit) (s : Unit)
    (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : (fun _ : Unit => SiteKind.circle) s = SiteKind.interval ∨
      (fun _ : Unit => SiteKind.circle) s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    augSub W (D.fuse p q hpq) = augSub W D - augSub W (D.permLegs (Equiv.swap p q)) := by
  have hL : 0 < Fintype.card D.L := Fintype.card_pos_iff.mpr ⟨p⟩
  have h1 : Fintype.card D.V + Fintype.card D.L ≠ 0 := by omega
  have h2 : Fintype.card (D.fuse p q hpq).V + Fintype.card (D.fuse p q hpq).L ≠ 0 := by
    have : 0 < Fintype.card (D.fuse p q hpq).V := Fintype.card_pos_iff.mpr ⟨(none : Option D.V)⟩
    omega
  unfold augSub
  rw [TangleSpace.of_stu (k := R) D hpq hs hl, map_sub, if_neg h2]
  change _ = ((if Fintype.card D.V + Fintype.card D.L = 0 then (1 : R) else 0) - _) -
    ((if Fintype.card D.V + Fintype.card D.L = 0 then (1 : R) else 0) - _)
  rw [if_neg h1]
  ring

/-- The inverse, for the convolution product, of a linear functional `W` on the space of closed
diagrams with value `1` on the empty diagram: on the class of a diagram `D` it is the sum over
`k` of the `k`-fold part sums of `ε - W`, that is, the sum over the sequences of `k` nonempty
unions of connected components that split `D` of the products of the values of `- W` on them. -/
def convInverse (W : ClosedSpace R →ₗ[R] R) : ClosedSpace R →ₗ[R] R :=
  TangleSpace.lift (partSeries (augSub W))
    (fun _ _ h => partSeries_iso _ (augSub_iso W) h)
    (fun D v i j hij => partSeries_swapSlots (κ := fun _ : Unit => SiteKind.circle) _
      (augSub_iso W) (augSub_swapSlots W) D v i j hij)
    (fun D v w hD hvw => partSeries_ihx (κ := fun _ : Unit => SiteKind.circle) _
      (augSub_iso W) (augSub_ihx W) D v w hD hvw)
    (fun D s l₁ l₂ p q hpq hs hl => partSeries_stu _ (augSub_iso W) (augSub_stu W) D s l₁ l₂ p q
      hpq hs hl)
    (fun _ _ _ h => absurd h (by simp))

/-- The value of the inverse of `W` for the convolution product on the class of a diagram. -/
theorem convInverse_of (W : ClosedSpace R →ₗ[R] R) (D : TangleDiagram Unit) :
    convInverse W (TangleSpace.of R _ D) = partSeries (augSub W) D :=
  TangleSpace.lift_of _ _ _ _ _ _ D

end Jacobi
