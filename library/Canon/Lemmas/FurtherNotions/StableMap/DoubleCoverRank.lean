import Canon.Lemmas.FurtherNotions.StableMap.DoubleCover
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# The rank of a double cover

## Main results

* `FurtherNotions.StableMap.finrank_doubleCover`: a double cover of the projective line is finite and
  flat of rank two.
* `FurtherNotions.StableMap.connectedSpace_doubleCover`: it is connected if it is ramified.
-/

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped QuadraticAlgebra

namespace FurtherNotions.StableMap

section Algebra

variable {P : Type u} [CommRing P]

/-- The spectrum of the algebra with a square root is connected unless the element is a unit. -/
theorem connectedSpace_sqrt [IsDomain P] {b : P} (hb : ¬IsUnit b) :
    ConnectedSpace (PrimeSpectrum (SqrtAlgebra P b)) := by
  have : PreconnectedSpace (PrimeSpectrum (SqrtAlgebra P b)) := by
    refine preconnectedSpace_iff_clopen.2 fun s hs => ?_
    obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.1 hs
    have h1 : e.re * e.re + b * e.im * e.im = e.re := by simpa using congrArg QuadraticAlgebra.re he
    have h2 : e.re * e.im + e.im * e.re = e.im := by simpa using congrArg QuadraticAlgebra.im he
    have h3 : e.im * (2 * e.re - 1) = 0 := by linear_combination h2
    obtain h3 | h3 := mul_eq_zero.1 h3
    · rw [h3, mul_zero, add_zero, ← sub_eq_zero, ← mul_sub_one] at h1
      obtain h1 | h1 := mul_eq_zero.1 h1
      · rw [show e = 0 from QuadraticAlgebra.ext h1 h3, PrimeSpectrum.basicOpen_zero]
        exact .inl rfl
      · rw [show e = 1 from QuadraticAlgebra.ext (sub_eq_zero.1 h1) h3, PrimeSpectrum.basicOpen_one]
        exact .inr rfl
    · refine (hb (.of_mul_eq_one (4 * e.im ^ 2) ?_)).elim
      linear_combination 4 * h1 - (2 * e.re - 1) * h3
  exact { toNonempty := inferInstance }

/-- The algebra with a square root of a polynomial is free of rank two over the functions on the
affine line. -/
theorem nonempty_basis_sqrt (b : P[X]) :
    letI := (MvPolynomial.aeval (R := P) fun _ : Fin 1 =>
      algebraMap P[X] (SqrtAlgebra P[X] b) X).toRingHom.toAlgebra
    Nonempty (Module.Basis (Fin 2) (MvPolynomial (Fin 1) P) (SqrtAlgebra P[X] b)) := by
  let f : MvPolynomial (Fin 1) P →ₐ[P] SqrtAlgebra P[X] b :=
    MvPolynomial.aeval fun _ => algebraMap P[X] _ X
  let := f.toRingHom.toAlgebra
  let e := MvPolynomial.uniqueAlgEquiv P (Fin 1)
  have hf : f.comp e.symm.toAlgHom = IsScalarTower.toAlgHom P P[X] _ :=
    Polynomial.algHom_ext (by simp [e, f])
  refine ⟨(QuadraticAlgebra.basis b 0).mapCoeffs e.symm.toRingEquiv fun c x => ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def]
  exact congrArg (· * x) (DFunLike.congr_fun hf c)

end Algebra

/-- The inverse image of a neighbourhood of the generic point along a flat map is dense. -/
theorem dense_preimage_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] {η : Y}
    (hη : IsGenericPoint η Set.univ) {V : Y.Opens} (hV : η ∈ V) : Dense (f ⁻¹ᵁ V : Set X) := by
  intro x
  obtain ⟨x', hx, rfl⟩ := Flat.generalizingMap f (hη.specializes (Set.mem_univ (f x)))
  exact closure_mono (Set.singleton_subset_iff.2 (show x' ∈ f ⁻¹ᵁ V from hV)) hx.mem_closure

section Line

variable {k : Type u} [CommRing k]

/-- The double cover of the affine line is finite, flat and of rank two. -/
theorem isFinite_flat_linePoint (b : k[X]) :
    IsFinite (linePoint k (algebraMap k[X] (SqrtAlgebra k[X] b) X)) ∧
      Flat (linePoint k (algebraMap k[X] (SqrtAlgebra k[X] b) X)) ∧
      ∀ [Nontrivial k] y, (linePoint k (algebraMap k[X] (SqrtAlgebra k[X] b) X)).finrank y = 2 := by
  let := (MvPolynomial.aeval (R := k) fun _ : Fin 1 =>
    algebraMap k[X] (SqrtAlgebra k[X] b) X).toRingHom.toAlgebra
  obtain ⟨B⟩ := nonempty_basis_sqrt b
  have := Module.Finite.of_basis B
  have := Module.Free.of_basis B
  refine ⟨(IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance),
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance), fun y => ?_⟩
  refine (Scheme.Hom.finrank_SpecMap_algebraMap _ (SqrtAlgebra k[X] b) y).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact Module.finrank_eq_card_basis B

variable {m : ℕ} {b : k[X]} (hb : b.natDegree ≤ 2 * m)

set_option backward.isDefEq.respectTransparency.types false in
instance : IsFinite (doubleCover k hb).toLine :=
  (doubleCover k hb).toLine_of_linePoint _ fun _ => (isFinite_flat_linePoint _).1

set_option backward.isDefEq.respectTransparency.types false in
instance : Flat (doubleCover k hb).toLine :=
  (doubleCover k hb).toLine_of_linePoint _ fun _ => (isFinite_flat_linePoint _).2.1

/-- The double cover has rank two. -/
theorem finrank_doubleCover [Nontrivial k] (y : (projectiveLine k).left) :
    (doubleCover k hb).toLine.finrank y = 2 := by
  obtain ⟨i, z, rfl⟩ : ∃ i z, projectiveLine.chart k i z = y := by
    simpa [← SetLike.mem_coe] using (projectiveLine.iSup_opensRange_chart k).ge (Set.mem_univ y)
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ ((doubleCover k hb).isPullback_chart i).flip]
  exact (isFinite_flat_linePoint _).2.2 z

/-- A ramified double cover of the line is connected. -/
theorem connectedSpace_doubleCover [IsDomain k] (hm : 0 < m) :
    ConnectedSpace (doubleCover k hb).glued := by
  obtain ⟨i, hi⟩ : ∃ i, ¬IsUnit (![b, b.reflect (2 * m)] i) := by
    by_contra! h
    obtain ⟨r, hr, rfl⟩ := isUnit_iff.1 (h 0)
    have h1 : IsUnit (C r * X ^ (2 * m) : k[X]) := reflect_C r (2 * m) ▸ h 1
    exact not_isUnit_X ((isUnit_pow_iff (by lia)).1 (isUnit_of_mul_isUnit_right h1))
  let D := doubleCover k hb
  have h : ConnectedSpace (Spec (.of (D.A i))) := connectedSpace_sqrt hi
  have : PreconnectedSpace D.glued := (D.denseRange_chart (injective_res k hb) i).preconnectedSpace
    (D.chart i).continuous
  exact { toNonempty := h.toNonempty.map (D.chart i) }

end Line

end FurtherNotions.StableMap
