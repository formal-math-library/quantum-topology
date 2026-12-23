/-
Legendrian algebras of conormal tori for the two directions of the boundary.
-/
import Canon.Lemmas.KnotContact.BoundaryOrder.Variables
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.Coefficients
import Canon.Lemmas.NgDGA.ReversedCords
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Conormal

/-!
# Differential algebras for the two directions of the boundary

With the words read backwards, and `U / λ` and `U / μ` in place of `λ` and `μ`, a differential stays
one and stable tame isomorphic algebras stay so, in degrees at most two.  The framed knot algebra at
`-λ`, `-μ` and `U` goes to itself.

* `Supplements.isSemifree_backwards`
* `Supplements.isStableTameIsomorphic_turnWords`
* `Supplements.isStableTameIsomorphic_turnWords_differentialGen`
-/

open Braid KnotContact NgDGA
open KnotContact.Windows (IsSemifree)

noncomputable section

namespace Supplements

section Backwards

variable {R S : Type*} [CommRing R] [CommRing S] {X : Type*} {deg : X → ℕ}
  {d : X → FreeAlgebra R X}

/-- A differential stays one when its words are read backwards and the coefficients are changed. -/
theorem isSemifree_backwards (θ : R →+* S) (h : IsSemifree deg d) (h2 : ∀ x, deg x ≤ 2) :
    IsSemifree deg fun x => backwards θ (d x) := by
  have h0 (x) (hx : deg x = 0) : backwards θ (d x) = 0 := by simp [h.eq_zero x hx]
  have key (u : List X) (hu : (u.map deg).sum ≤ 1) : signedDer deg (fun x => backwards θ (d x))
      (backwards θ (u.map (FreeAlgebra.ι R)).prod) =
        backwards θ (signedDer deg d (u.map (FreeAlgebra.ι R)).prod) := by
    induction u with
    | nil =>
      have h1 : signedDer deg d 1 = 0 := twistedDer_one ..
      have h2 : signedDer deg (fun x => backwards θ (d x)) 1 = 0 := twistedDer_one ..
      simp [h1, h2]
    | cons a l ih =>
      have hl : (l.map (FreeAlgebra.ι R)).prod ∈ homog R deg (l.map deg).sum :=
        Submodule.subset_span ⟨l, rfl, rfl⟩
      simp only [List.map_cons, List.sum_cons] at hu
      rw [List.map_cons, List.prod_cons, backwards_mul, signedDer_mul, signedDer_mul, map_add,
        backwards_mul, backwards_mul, backwards_ι, signedDer_ι, signedDer_ι, ih (by omega)]
      obtain ha | ha : deg a = 0 ∨ deg a = 1 := by omega
      · simp [h.eq_zero a ha, ha]
      · rw [show (l.map deg).sum = 0 by omega] at hl
        rw [signedDer_eq_zero_of_mem_homog_zero h.eq_zero hl,
          parity_of_mem_homog (backwards_mem_homog hl)]
        simp
  refine ⟨fun x => backwards_mem_homog (h.mem_homog x), h0, fun x => ?_⟩
  have key' {p : FreeAlgebra R X} (hp : p ∈ homog R deg (deg x - 1)) :
      signedDer deg (fun x => backwards θ (d x)) (backwards θ p) =
        backwards θ (signedDer deg d p) := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨u, hu, rfl⟩ := hp
      exact key u (by have := h2 x; omega)
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul r a _ ha => simp [map_smulₛₗ, ha]
  rw [key' (h.mem_homog x), h.signedDer_eq_zero, map_zero]

end Backwards

variable {X Y : Type*} {deg : X → ℕ} {d : X → FreeAlgebra Coefficient X} {deg' : Y → ℕ}
  {d' : Y → FreeAlgebra Coefficient Y}

/-- Stable tame isomorphic algebras stay so. -/
theorem isStableTameIsomorphic_turnWords [Finite X] [Finite Y] (h2 : ∀ x, deg x ≤ 2)
    (hd : IsSemifree deg d) (h2' : ∀ y, deg' y ≤ 2) (hd' : IsSemifree deg' d')
    (h : IsStableTameIsomorphic deg d deg' d') :
    IsStableTameIsomorphic deg (fun x => turnWords (d x)) deg' fun y => turnWords (d' y) :=
  isStableTameIsomorphic_backwards _ h h2 hd.mem_homog hd.eq_zero h2' hd'.mem_homog hd'.eq_zero

/-- **The framed knot algebra** goes to itself. -/
theorem isStableTameIsomorphic_turnWords_differentialGen {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (hw : IsKnotWord n w) : IsStableTameIsomorphic Generator.degree (fun g => turnWords
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 w g))
      Generator.degree
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 w) := by
  have h (i : Fin 3) : (coefficientUnit i : Coefficient) =
      AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm (Pi.single i 1)) 1 := by
    simp [coefficientUnit]
  refine isStableTameIsomorphic_backwards_differentialGen (Units.ext ?_) (Units.ext ?_)
    (Units.ext ?_) hw <;>
  · simp only [Units.val_mul, Units.coe_map, Units.val_neg, MonoidHom.coe_coe, map_neg,
      neg_mul_neg, h, turnVariables_single, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    ext i
    fin_cases i <;> simp [turnExponents]

end Supplements
