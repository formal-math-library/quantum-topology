import Canon.Jacobi.LineClosure
import Canon.Jacobi.Algebra
import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.ComposeLaws
import Canon.Lemmas.Jacobi.TwoChords
import Canon.Lemmas.Jacobi.Wheeling.CircleInjective

/-!
# Closing the line is an isomorphism

The map `Jacobi.lineClosure` from linear Jacobi diagrams to closed diagrams is onto, since a
diagram on the circle is the closure of the same diagram on the line. Where `2` is invertible it
is one to one (Bar-Natan's Lemma 3.1): moving the first leg of a linear diagram to the end of the
line does not change its class, so cutting the circle of a closed diagram at any place gives the
same class of linear diagrams, and the cut is inverse to the closure. The closure takes the
stacking product of linear diagrams to the connected sum of closed diagrams.

## Main results

* `Jacobi.lineClosure_of`: the closure of the class of a diagram.
* `Jacobi.lineClosure_surjective`: the closure is onto.
* `Jacobi.TangleSpace.of_setLegs_rotate_line`: rotating the legs of a linear diagram does not
  change its class.
* `Jacobi.lineCut`: cutting the circle, the inverse of the closure.
* `Jacobi.lineClosure_bijective`: the closure is a bijection.
* `Jacobi.lineClosure_mul`: the closure is multiplicative.
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

variable (k : Type*) [CommRing k]

/-- The closure of the class of a linear diagram is the class of the same diagram on the
circle. -/
theorem lineClosure_of (D : TangleDiagram Unit) :
    lineClosure k (of k (fun _ : Unit => SiteKind.interval) D)
      = of k (fun _ : Unit => SiteKind.circle) D :=
  join_closure_of k D

/-- Closing the line is onto: a diagram on the circle is the closure of the same diagram on the
line. -/
theorem lineClosure_surjective : Function.Surjective (lineClosure k) := by
  intro y
  induction y using TangleSpace.induction_on with
  | h0 => exact ⟨0, map_zero _⟩
  | hof D => exact ⟨of k _ D, lineClosure_of k D⟩
  | hadd x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | hsmul r x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r • a, map_smul _ _ _⟩

/-- The closure keeps the degree. -/
theorem lineClosure_mem_degreePart {n : ℕ} {x : TangleSpace k (fun _ : Unit => SiteKind.interval)}
    (hx : x ∈ degreePart k (fun _ : Unit => SiteKind.interval) n) :
    lineClosure k x ∈ degreePart k (fun _ : Unit => SiteKind.circle) n := by
  have h : degreePart k (fun _ : Unit => SiteKind.interval) n
      ≤ (degreePart k (fun _ : Unit => SiteKind.circle) n).comap (lineClosure k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, lineClosure_of]
    exact Submodule.subset_span ⟨D, hD, rfl⟩
  exact h hx

/-- Two nested chords and two chords side by side on the line have the same closure. -/
theorem lineClosure_of_nestedChords :
    lineClosure k (of k _ nestedChords) = lineClosure k (of k _ parallelChords) := by
  rw [lineClosure_of, lineClosure_of]
  exact of_iso iso_parallelChords_nestedChords

/-- Two crossing chords and two chords side by side on the line have different closures. -/
theorem lineClosure_of_crossedChords_ne [CharZero k] :
    lineClosure k (of k _ crossedChords) ≠ lineClosure k (of k _ parallelChords) := by
  rw [lineClosure_of, lineClosure_of]
  intro h
  exact of_parallelChords_sub_of_crossedChords_ne_zero k (sub_eq_zero.mpr h.symm)

/-- Two linear chord diagrams with two chords that are identified have the same pairing of the
four legs: on a line an identification keeps the place of every leg. -/
theorem chords_eq_of_iso_line {σ τ : Equiv.Perm (Fin 4)} {h₁ : ∀ l, σ (σ l) = l}
    {h₁' : ∀ l, σ l ≠ l} {h₂ : ∀ l, τ (τ l) = l} {h₂' : ∀ l, τ l ≠ l}
    (h : Iso (fun _ : Unit => SiteKind.interval) (chords σ h₁ h₁') (chords τ h₂ h₂')) :
    σ = τ := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  change Empty ≃ Empty at f
  change Fin 4 ≃ Fin 4 at g
  have hl : [(0 : Fin 4), 1, 2, 3] = [g 0, g 1, g 2, g 3] := hlegs ()
  have hg : ∀ l : Fin 4, g l = l := by
    injection hl with e0 hl
    injection hl with e1 hl
    injection hl with e2 hl
    injection hl with e3 hl
    intro l
    fin_cases l
    · exact e0.symm
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
  have hgs : ∀ l : Fin 4, g.symm l = l := fun l => (Equiv.symm_apply_eq g).mpr (hg l).symm
  ext l
  have h2 : (Sum.inr (τ l) : Empty × Fin 3 ⊕ Fin 4) = Sum.inr (g (σ (g.symm l))) :=
    congrArg (fun G : Diagram Empty (Fin 4) => G.pair (Sum.inr l)) hgraph
  rw [hgs, hg] at h2
  exact congrArg Fin.val (Sum.inr_injective h2).symm

/-- As linear diagrams, two chords side by side and two nested chords are not identified: the
first leg is joined to the second in the one and to the last in the other. -/
theorem not_iso_line_parallelChords_nestedChords :
    ¬ Iso (fun _ : Unit => SiteKind.interval) parallelChords nestedChords := fun h =>
  absurd (congrArg (fun σ : Equiv.Perm (Fin 4) => σ 0) (chords_eq_of_iso_line h)) (by decide)

section two

variable [Invertible (2 : k)]

namespace TangleSpace

/-- Rotating the legs of a linear diagram does not change its class: by STU the first leg moves
to the end of the line at the cost of the diagrams in which it is merged into the other legs, and
by the Kirchhoff law these cancel. -/
theorem of_setLegs_rotate_line (F : TangleDiagram Unit) {l : List F.L} (hl : l.Perm (F.legs ()))
    (n : ℕ) :
    of k (fun _ : Unit => SiteKind.interval) (F.setLegs () (l.rotate n))
      = of k (fun _ : Unit => SiteKind.interval) (F.setLegs () l) := by
  have h := of_setLegs_rotate_sub_mem (k := k) (κ := fun _ : Unit => SiteKind.interval) (s := ())
    (Or.inl rfl) ⊥ (fun D t ℓ ht => absurd (Subsingleton.elim t ()) ht) F hl n
  rw [Submodule.mem_bot, sub_eq_zero] at h
  exact h.symm

/-- Diagrams that are identified on the circle have the same class on the line. -/
theorem of_line_eq_of_iso_circle {D E : TangleDiagram Unit}
    (h : Iso (fun _ : Unit => SiteKind.circle) D E) :
    of k (fun _ : Unit => SiteKind.interval) E = of k (fun _ : Unit => SiteKind.interval) D := by
  obtain ⟨f, g, hgraph, hlegs⟩ := h
  obtain ⟨n, hn⟩ : (E.legs ()).IsRotated ((D.legs ()).map g) := hlegs ()
  have hperm : ((E.legs ()).rotate n).Perm (E.legs ()) := List.rotate_perm _ n
  have h1 : of k (fun _ : Unit => SiteKind.interval) (E.setLegs () ((E.legs ()).rotate n))
      = of k (fun _ : Unit => SiteKind.interval) D := by
    refine of_iso ⟨f, g, hgraph, fun t => ?_⟩
    change (E.setLegs () ((E.legs ()).rotate n)).legs t = (D.legs t).map g
    rw [setLegs_legs_self E hperm, hn]
  rw [← h1, of_setLegs_rotate_line k E (List.Perm.refl _) n, setLegs_self]

end TangleSpace

/-- Cutting the circle: the linear map from closed diagrams to linear diagrams that sends the
class of a diagram on the circle to the class of the same diagram on the line, its legs listed
from any place of the circle. -/
def lineCut : ClosedSpace k →ₗ[k] TangleSpace k (fun _ : Unit => SiteKind.interval) :=
  lift (fun D => of k (fun _ : Unit => SiteKind.interval) D)
    (fun _ _ h => of_line_eq_of_iso_circle k h)
    (fun D v _ _ hij => of_swapSlots D v hij)
    (fun D _ _ hD hvw => of_ihx D hD hvw)
    (fun D _ _ _ _ _ hpq _ hl => of_stu D hpq (Or.inl rfl) hl)
    (fun _ _ _ hs _ => absurd hs (by simp))

/-- Cutting the circle sends the class of a diagram on the circle to the class of the same diagram
on the line. -/
theorem lineCut_of (D : TangleDiagram Unit) :
    lineCut k (of k (fun _ : Unit => SiteKind.circle) D)
      = of k (fun _ : Unit => SiteKind.interval) D := by
  rw [lineCut, lift_of]

/-- Cutting after closing gives the linear diagram back. -/
theorem lineCut_lineClosure (x : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    lineCut k (lineClosure k x) = x := by
  induction x using TangleSpace.induction_on with
  | h0 => simp
  | hof D => rw [lineClosure_of, lineCut_of]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- Closing after cutting gives the closed diagram back. -/
theorem lineClosure_lineCut (y : ClosedSpace k) : lineClosure k (lineCut k y) = y := by
  induction y using TangleSpace.induction_on with
  | h0 => simp
  | hof D => rw [lineCut_of, lineClosure_of]
  | hadd x y hx hy => rw [map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, hx]

/-- Closing the line is one to one (Bar-Natan's Lemma 3.1). -/
theorem lineClosure_injective : Function.Injective (lineClosure k) :=
  Function.LeftInverse.injective (lineCut_lineClosure k)

/-- Closing the line is a bijection from linear diagrams to closed diagrams. -/
theorem lineClosure_bijective : Function.Bijective (lineClosure k) :=
  ⟨lineClosure_injective k, lineClosure_surjective k⟩

/-- On the line, two nested chords are equal to two chords side by side. -/
theorem of_line_nestedChords :
    of k (fun _ : Unit => SiteKind.interval) nestedChords
      = of k (fun _ : Unit => SiteKind.interval) parallelChords :=
  lineClosure_injective k (lineClosure_of_nestedChords k)

/-- The closure of the empty linear diagram is the unit of the algebra of closed diagrams. -/
theorem lineClosure_one : lineClosure k 1 = 1 :=
  lineClosure_of k (empty Unit)

/-- The closure takes the stacking product of linear diagrams to the connected sum of closed
diagrams. -/
theorem lineClosure_mul (x y : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    lineClosure k (x * y) = lineClosure k x * lineClosure k y := by
  induction x using TangleSpace.induction_on with
  | h0 => rw [zero_mul, map_zero, zero_mul]
  | hof D =>
    induction y using TangleSpace.induction_on with
    | h0 => rw [mul_zero, map_zero, mul_zero]
    | hof E =>
      have h1 : (of k (fun _ : Unit => SiteKind.interval) D * of k _ E)
          = of k (fun _ : Unit => SiteKind.interval) (D.stack E) :=
        stack_of_of k _ _ D E
      rw [h1, lineClosure_of, lineClosure_of, lineClosure_of, ClosedSpace.of_mul_of]
      refine of_iso (Iso.of_same rfl (fun t => ?_) _ _ _ _ _ _ _ _)
      exact if_pos (Subsingleton.elim t ()) ▸ rfl
    | hadd a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
    | hsmul r a ha => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, ha]
  | hadd a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
  | hsmul r a ha => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, ha]

/-- The stacking product of linear diagrams is commutative. -/
theorem line_mul_comm (x y : TangleSpace k (fun _ : Unit => SiteKind.interval)) :
    x * y = y * x :=
  lineClosure_injective k (by rw [lineClosure_mul, lineClosure_mul, mul_comm])

end two

/-- On the line, two crossing chords are not equal to two chords side by side. -/
theorem of_line_crossedChords_ne [CharZero k] :
    of k (fun _ : Unit => SiteKind.interval) crossedChords
      ≠ of k (fun _ : Unit => SiteKind.interval) parallelChords :=
  fun h => lineClosure_of_crossedChords_ne k (congrArg (lineClosure k) h)

end Jacobi
