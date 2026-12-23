/-
The classes of two points of a configuration of the plane are Arnold's classes.
-/
import Canon.Lemmas.Braid.Arnold.Cohomology

/-!
# Arnold's classes in the proof of the presentation of the cohomology of configurations

The proof of Arnold's theorem works with the class `ConfigurationSpace.pairClass R n i j` of the
direction of `z_i - z_j`, over any commutative ring `R`, and with the class
`Braid.ArnoldAlgebra.symClass p` of an unordered pair `p`.  Both are the official class
`Braid.arnoldClass i j`:

* `Published3.Links.pairClass_int_eq_arnoldClass`: over the integers, `pairClass` is `arnoldClass`;
* `Published3.Links.mk_eq_pairClass_of_arnoldClass`: over any ring it is the image of `arnoldClass`
  under the change of coefficients from the integers;
* `Published3.Links.symClass_eq_arnoldClass`: the class of an unordered pair is `arnoldClass`.
-/

open AlgebraicTopology ConfigurationSpace

namespace Published3.Links

/-- Over the integers, the class of the direction of the difference of two points of a
configuration is Arnold's class of the two points; both are zero for a point and itself. -/
theorem pairClass_int_eq_arnoldClass {n : ℕ} (i j : Fin n) :
    pairClass ℤ n i j = Braid.arnoldClass i j :=
  (Braid.arnoldClass_eq_pairClass i j).symm

/-- The class of an unordered pair of different points is Arnold's class of the two points, in
either order. -/
theorem symClass_eq_arnoldClass {n : ℕ} {i j : Fin n} (h : ¬ s(i, j).IsDiag) :
    Braid.ArnoldAlgebra.symClass ⟨s(i, j), h⟩ = Braid.arnoldClass i j :=
  (Braid.arnoldClass_eq_pairClass i j).symm

section Coefficients

universe w

variable {R : Type w} [CommRing R] {X : Type} [TopologicalSpace X]

/-- The coboundary commutes with the change of coefficients from the integers. -/
private theorem singularCoboundary_intCast (k : ℕ) (φ : singularCochain X ℤ k) :
    singularCoboundary R X R k (fun σ => (φ σ : R)) =
      fun σ => ((singularCoboundary ℤ X ℤ k φ σ : ℤ) : R) := by
  funext σ
  simp [singularCoboundary]

/-- Integral cocycles of one class have images of one class over every ring. -/
private theorem mk_eq_mk_of_intCast {φ φ' : singularCocyclesB ℤ X ℤ 1}
    {ψ ψ' : singularCocyclesB R X R 1}
    (h : (Submodule.Quotient.mk φ : singularCohomologyB ℤ X ℤ 1) = Submodule.Quotient.mk φ')
    (hψ : ∀ σ, ψ.1 σ = (φ.1 σ : R)) (hψ' : ∀ σ, ψ'.1 σ = (φ'.1 σ : R)) :
    (Submodule.Quotient.mk ψ : singularCohomologyB R X R 1) = Submodule.Quotient.mk ψ' := by
  have h' := (Submodule.Quotient.eq
    ((singularCoboundariesB ℤ X ℤ 1).submoduleOf (singularCocyclesB ℤ X ℤ 1))).1 h
  obtain ⟨η, hη⟩ : φ.1 - φ'.1 ∈ LinearMap.range (singularCoboundary ℤ X ℤ 0) := h'
  refine (Submodule.Quotient.eq
    ((singularCoboundariesB R X R 1).submoduleOf (singularCocyclesB R X R 1))).2
      ⟨fun σ => (η σ : R), ?_⟩
  rw [singularCoboundary_intCast, hη]
  funext σ
  simp [hψ, hψ']

/-- **Change of coefficients.**  Over every commutative ring `R`, the class of the direction of
the difference of two points is the image of Arnold's integral class: if the integral cocycle `φ`
represents Arnold's class, then the cocycle with the values of `φ`, read in `R`, represents the
class over `R`. -/
theorem mk_eq_pairClass_of_arnoldClass {n : ℕ} (i j : Fin n)
    {φ : singularCocyclesB ℤ (Tuples n) ℤ 1} {ψ : singularCocyclesB R (Tuples n) R 1}
    (hφ : Submodule.Quotient.mk φ = Braid.arnoldClass i j) (hψ : ∀ σ, ψ.1 σ = (φ.1 σ : R)) :
    Submodule.Quotient.mk ψ = pairClass R n i j := by
  rw [← pairClass_int_eq_arnoldClass] at hφ
  rcases eq_or_ne i j with rfl | h
  · rw [pairClass_self] at hφ ⊢
    exact mk_eq_mk_of_intCast (φ' := 0) (ψ' := 0) hφ hψ fun σ => by simp
  · rw [pairClass_of_ne _ n h] at hφ ⊢
    obtain ⟨c, hc⟩ := singularCohomologyB.exists_mk_eq (circleGenerator ℤ)
    have hmem : (fun σ => (c.1 σ : R)) ∈ singularCocyclesB R Circle R 1 := by
      have h0 : singularCoboundary ℤ Circle ℤ 1 c.1 = 0 := c.2
      rw [singularCocyclesB, LinearMap.mem_ker, singularCoboundary_intCast, h0]
      funext σ
      simp
    have hc' : Submodule.Quotient.mk ⟨_, hmem⟩ = circleGenerator R := by
      refine (singularCohomologyOneCircle R R).injective ?_
      rw [singularCohomologyOneCircle_circleGenerator, singularCohomologyOneCircle_mk]
      have h1 := singularCohomologyOneCircle_circleGenerator ℤ
      rw [← hc, singularCohomologyOneCircle_mk] at h1
      simp [h1]
    rw [directionClass, ← hc, singularCohomologyB.map_mk] at hφ
    rw [directionClass, ← hc', singularCohomologyB.map_mk]
    exact mk_eq_mk_of_intCast hφ hψ fun σ => rfl

end Coefficients

end Published3.Links
