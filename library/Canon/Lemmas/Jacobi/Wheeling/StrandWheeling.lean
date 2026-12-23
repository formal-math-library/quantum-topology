import Canon.Lemmas.Jacobi.Wheeling.Pairing
import Canon.Lemmas.Jacobi.Wheeling.KernelIdentity
import Canon.Lemmas.Jacobi.Wheeling.Closing
import Canon.Lemmas.Jacobi.Wheeling.Bijective

/-!
# The Wheeling theorem from a map of wheels

The identity of the two kernels of the Wheeling theorem holds as soon as the diagrams on some
set of sites with a strand and two plain colours carry a map of wheels
(`Jacobi.TangleSpace.IsWheelMap`). Pairing the identity with two open diagrams gives the
multiplicativity of `χ ∘ ∂_Ω` on a strand, and closing the strand gives the Wheeling theorem for
the circle.

## Main statements

* `Jacobi.symmetrizationAt_wheelingMap_union_of_isWheelMap`: `χ ∘ ∂_Ω` carries the disjoint union
  of open diagrams to the stacking product on a strand.
* `Jacobi.wheeling_of_isWheelMap`: the Wheeling theorem, from a map of wheels.
-/

namespace Jacobi

open TangleSpace

variable {k : Type*} [Field k] [CharZero k] {S : Type} [DecidableEq S] {κ : S → SiteKind}
  [hκ : Fact (∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)]

/-- If the diagrams on some sites with a strand `z` and two plain colours carry a map of wheels,
then `χ ∘ ∂_Ω` carries the disjoint union of open diagrams to the stacking product of the
diagrams on one strand. -/
theorem symmetrizationAt_wheelingMap_union_of_isWheelMap {col : Fin 2 → S}
    (hcol : ∀ i, κ (col i) = SiteKind.asterisk) (hinj : Function.Injective col) {z : S}
    (hz : κ z = SiteKind.interval) {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ}
    (hwh : IsWheelMap k κ col hcol wh) (a b : OpenSpace k) :
    symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
        (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
        (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (wheelingMap k () (Or.inl rfl) (union k _ () (Or.inl rfl) a b))
      = stack k _ (fun _ => Or.inl rfl)
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) a))
          (symmetrizationAt k () (fun _ : Unit => SiteKind.asterisk)
            (fun _ : Unit => SiteKind.interval) (Or.inl ⟨rfl, rfl⟩)
            (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl) b)) :=
  symmetrizationAt_wheelingMap_union_of_kernel k κ
    (ne_of_interval_of_asterisk κ hz (hcol 0)) (hcol 0)
    (ne_of_interval_of_asterisk κ hz (hcol 1)) (hcol 1) hz
    (fun h => absurd (hinj h) (by decide))
    (fun d => component_kernel_mul_kernel_sub_mem hcol hinj hz hwh d) a b

/-- The Wheeling theorem, from a map of wheels on the diagrams on some sites with a strand and
two plain colours: `χ ∘ ∂_Ω` is a linear bijection from the open diagrams onto the diagrams on a
circle that carries the disjoint union to the connected sum. -/
theorem wheeling_of_isWheelMap {col : Fin 2 → S}
    (hcol : ∀ i, κ (col i) = SiteKind.asterisk) (hinj : Function.Injective col) {z : S}
    (hz : κ z = SiteKind.interval) {wh : FreeAlgebra k (Fin 2) →ₗ[k] TangleSpace k κ}
    (hwh : IsWheelMap k κ col hcol wh) :
    Function.Bijective
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) ∘ₗ
          wheelingMap k () (Or.inl rfl)) ∧
      ∀ x y : OpenSpace k,
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
            (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
            (wheelingMap k () (Or.inl rfl)
              (TangleSpace.union k _ () (Or.inl rfl) x y))
          = TangleSpace.connSum k _ () (Or.inr rfl)
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) x))
              (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
                (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
                (wheelingMap k () (Or.inl rfl) y)) :=
  ⟨symmetrizationAt_comp_wheelingMap_bijective ⟨Or.inl rfl, rfl⟩ _
      (fun t ht => absurd (Subsingleton.elim t ()) ht),
    fun a b => symmetrizationAt_eq_connSum_of_eq_stack _
      (symmetrizationAt_wheelingMap_union_of_isWheelMap hcol hinj hz hwh a b)⟩

end Jacobi
