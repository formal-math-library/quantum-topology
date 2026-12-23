/-
Lemmas only: a label read at two points is a difference of the ends without periodic domains.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Rigid

/-!
# The potential of a label

On a diagram with one basepoint whose periodic domains vanish, the difference of the
multiplicities of a class at two points off the circles depends only on the ends of the class.
So it is the difference of one function of the generators at the two ends.

## Main results

* `FloerTheory.SignedRectangles.jump_eq_of_periodic_null`: it depends only on the ends.
* `FloerTheory.SignedRectangles.exists_labelPotential`: the function.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold

noncomputable section

namespace FloerTheory.SignedRectangles

variable (D : PointedDiagram) [Subsingleton (Fin D.k)]
  (hnull : ∀ f : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
    (Manifold3.circleSet D.upper) (range D.w) f →
      ∀ p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper, f p = 0)
  (i₀ : Fin D.k) {P Q : D.Surface} (hP : P ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
  (hQ : Q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
include hnull i₀ hP hQ

/-- Two classes with the same ends have the same difference of multiplicities at two points. -/
theorem jump_eq_of_periodic_null {x y : D.Generator}
    {φ φ' : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
    {a b a' b' : ℤ} (ha : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) P φ a)
    (hb : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) Q φ b)
    (ha' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) P φ' a')
    (hb' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) Q φ' b') :
    a - b = a' - b' := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨f', hf'⟩ := exists_isDomain φ'
  rw [(hf P hP a).1 ha, (hf Q hQ b).1 hb, (hf' P hP a').1 ha', (hf' Q hQ b').1 hb',
    D.domain_eq_add_of_periodic_null hnull i₀ hf hf' hP,
    D.domain_eq_add_of_periodic_null hnull i₀ hf hf' hQ]
  ring

/-- **The potential**: the difference of the multiplicities at two points of any class is the
difference of one function at its ends. -/
theorem exists_labelPotential :
    ∃ φ₀ : D.Generator → ℤ, ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (a b : ℤ),
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) P φ a →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) Q φ b →
        a - b = φ₀ y - φ₀ x := by
  classical
  let r : Setoid D.Generator :=
    ⟨fun x y => Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1),
      ⟨fun x => ⟨(WhitneyPath.classEquiv x.2 x.2).symm (Path.Homotopic.Quotient.refl _)⟩,
        fun {x y} ⟨φ⟩ => ⟨(exists_inverse_class D.isCurveFamily_lower D.isCurveFamily_upper
          D.crosses x.2 y.2 φ).choose⟩,
        fun ⟨φ⟩ ⟨ψ⟩ => ⟨juxtapose φ ψ⟩⟩⟩
  let rep : D.Generator → D.Generator := fun x => (Quotient.mk r x).out
  have ψ := fun x => (r.symm (Quotient.exact (Quotient.out_eq (Quotient.mk r x))) :
    r x (rep x)).some
  obtain ⟨hPa, hPb⟩ := notMem_of_mem_offCurves hP
  obtain ⟨hQa, hQb⟩ := notMem_of_mem_offCurves hQ
  choose A hA using fun x => CLS.exists_hasClassMultiplicity hPa hPb (ψ x)
  choose B hB using fun x => CLS.exists_hasClassMultiplicity hQa hQb (ψ x)
  refine ⟨fun x => -(A x - B x), fun x y φ a b ha hb => ?_⟩
  have he : rep y = rep x := congrArg Quotient.out (Quotient.sound (s := r) ⟨φ⟩).symm
  suffices ∀ z (χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1)
      (a' b' : ℤ), z = rep x →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) P χ a' →
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) Q χ b' →
      A x - B x = (a + a') - (b + b') by
    have := this (rep y) (ψ y) _ _ he (hA y) (hB y)
    linarith
  rintro z χ a' b' rfl ha' hb'
  exact jump_eq_of_periodic_null D hnull i₀ hP hQ (hA x) (hB x)
    (isClassMultiplicity_juxtapose hP x.2 y.2 (rep x).2 ha ha')
    (isClassMultiplicity_juxtapose hQ x.2 y.2 (rep x).2 hb hb')

end FloerTheory.SignedRectangles

end
