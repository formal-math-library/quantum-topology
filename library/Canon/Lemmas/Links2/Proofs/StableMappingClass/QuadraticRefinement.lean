/-
Quadratic refinements of the symplectic form on integral vectors and on vectors modulo two.
-/
import Canon.AlgebraicTopology.Spectrum.StableStem
import Canon.Lemmas.StableMappingClass.Torelli.Unimodular.Standard
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.RefinementTransitivity

/-!
# Quadratic refinements of the symplectic form modulo two

`StableMappingClass.TorelliAbelianisation.IsRefinement q` says of a function `q` with values in
`ℤ/2` on the integral vectors of exponents that `q (x + y) = q x + q y + ω(x, y)`, for the standard
symplectic form `ω` modulo two.  The official `LinearMap.BilinForm.QuadraticRefinement` is a
quadratic form on a vector space over `ℤ/2` with a given polar form.

## Main results

* `Published2.Links.StableMappingClass.isRefinement_iff`: the functions `q` are the quadratic
  refinements of the symplectic form on the vectors modulo two, read on integral vectors.
-/

open Surface.Johnson (Homology form)
open StableMappingClass.TorelliAbelianisation

noncomputable section

namespace Published2.Links.StableMappingClass

variable {g : ℕ}

variable (g) in
/-- The vectors of exponents modulo two. -/
abbrev HomologyTwo : Type := (Fin g ⊕ Fin g) →₀ ZMod 2

variable (g) in
/-- The standard symplectic form on the vectors modulo two. -/
def formTwo : LinearMap.BilinForm (ZMod 2) (HomologyTwo g) :=
  Finsupp.linearCombination (ZMod 2) fun p => Finsupp.linearCombination (ZMod 2) fun q =>
    Matrix.J (Fin g) (ZMod 2) p q

/-- Reduction modulo two of an integral vector. -/
def reduce : Homology g →+ HomologyTwo g :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- Every vector modulo two is the reduction of an integral one. -/
theorem reduce_surjective : Function.Surjective (reduce (g := g)) :=
  Finsupp.mapRange_surjective _ (map_zero _) ZMod.intCast_surjective

/-- The form modulo two of two reductions is the reduction of the form. -/
theorem formTwo_reduce (x y : Homology g) :
    formTwo g (reduce x) (reduce y) = (form x y : ZMod 2) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' hx hx' => simp [hx, hx']
  | single p a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' hy hy' => simp [hy, hy']
    | single q b =>
      have hJ : Matrix.J (Fin g) (ZMod 2) p q = (Matrix.J (Fin g) ℤ p q : ZMod 2) := by
        rcases p with i | i <;> rcases q with j | j <;>
          simp [Matrix.J, Matrix.one_apply, apply_ite ((↑) : ℤ → ZMod 2)]
      simp [formTwo, form, reduce, hJ]

/-- A refinement only depends on the vector modulo two. -/
theorem eq_of_reduce_eq {q : Homology g → ZMod 2} (hq : IsRefinement q) {x y : Homology g}
    (h : reduce x = reduce y) : q x = q y := by
  obtain ⟨z, rfl⟩ : ∃ z : Homology g, x = y + (z + z) := by
    refine ⟨Finsupp.mapRange (· / 2) (by simp) (x - y), Finsupp.ext fun p => ?_⟩
    have h2 : ((x p - y p : ℤ) : ZMod 2) = 0 := by
      rw [Int.cast_sub, sub_eq_zero]
      exact DFunLike.congr_fun h p
    have h3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h2
    simp
    omega
  simp [hq y, hq z, _root_.StableMappingClass.Unimodular.form_self, CharTwo.add_self_eq_zero]

/-- A quadratic refinement on the vectors modulo two, read on integral vectors, is a refinement. -/
theorem isRefinement_of_quadraticRefinement (Q : (formTwo g).QuadraticRefinement) :
    IsRefinement fun x => Q.toQuadraticForm (reduce x) := by
  intro x y
  have h := LinearMap.congr_fun₂ Q.polarBilin_eq (reduce x) (reduce y)
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, formTwo_reduce, ← map_add] at h
  linear_combination h

/-- The function on the vectors modulo two of a refinement. -/
def descend (q : Homology g → ZMod 2) (v : HomologyTwo g) : ZMod 2 :=
  q (Function.surjInv reduce_surjective v)

/-- On reductions the function has the values of the refinement. -/
theorem descend_reduce {q : Homology g → ZMod 2} (hq : IsRefinement q) (x : Homology g) :
    descend q (reduce x) = q x :=
  eq_of_reduce_eq hq (Function.surjInv_eq reduce_surjective _)

/-- The function on the vectors modulo two refines the form modulo two. -/
theorem descend_add {q : Homology g → ZMod 2} (hq : IsRefinement q) (v w : HomologyTwo g) :
    descend q (v + w) = descend q v + descend q w + formTwo g v w := by
  obtain ⟨x, rfl⟩ := reduce_surjective v
  obtain ⟨y, rfl⟩ := reduce_surjective w
  rw [← map_add, descend_reduce hq, descend_reduce hq, descend_reduce hq, hq, formTwo_reduce]

/-- The function on the vectors modulo two is a quadratic form. -/
def descendForm (q : Homology g → ZMod 2) (hq : IsRefinement q) :
    QuadraticForm (ZMod 2) (HomologyTwo g) where
  toFun := descend q
  toFun_smul a v := by
    have h0 : descend q 0 = 0 := by rw [← map_zero reduce, descend_reduce hq, hq.map_zero]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by decide +revert
    · rw [zero_smul, h0, zero_mul, zero_smul]
    · rw [one_smul, one_mul, one_smul]
  exists_companion' := ⟨formTwo g, descend_add hq⟩

/-- The quadratic refinement of the form modulo two that a refinement on integral vectors gives. -/
def toQuadraticRefinement (q : Homology g → ZMod 2) (hq : IsRefinement q) :
    (formTwo g).QuadraticRefinement where
  toQuadraticForm := descendForm q hq
  polarBilin_eq := LinearMap.ext₂ fun v w => by
    have h : descend q (v + w) - descend q v - descend q w = formTwo g v w := by
      rw [descend_add hq]
      ring
    exact h

/-- **Refinements agree**: a function `q` on the integral vectors is a refinement in the sense of
`IsRefinement` exactly when it is the reduction modulo two followed by a quadratic refinement, in
the official sense, of the symplectic form on the vectors modulo two; that refinement is unique. -/
theorem isRefinement_iff {q : Homology g → ZMod 2} : IsRefinement q ↔
    ∃! Q : (formTwo g).QuadraticRefinement, ∀ x, q x = Q.toQuadraticForm (reduce x) := by
  refine ⟨fun hq => ⟨toQuadraticRefinement q hq, fun x => (descend_reduce hq x).symm,
    fun Q hQ => ?_⟩, fun ⟨Q, hQ, _⟩ => ?_⟩
  · have h : Q.toQuadraticForm = descendForm q hq := QuadraticMap.ext fun v => by
      obtain ⟨x, rfl⟩ := reduce_surjective v
      exact (hQ x).symm.trans (descend_reduce hq x).symm
    cases Q
    cases h
    rfl
  · obtain rfl : q = _ := funext hQ
    exact isRefinement_of_quadraticRefinement Q

end Published2.Links.StableMappingClass
