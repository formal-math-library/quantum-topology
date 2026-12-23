/-
The cohomology with signs over the integers determines that over every commutative ring.
-/
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.SupportedExtension
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Complex

/-!
# Cohomology with signs over other rings

If the common points of two subsets are finite in number and the signed numbers between them lower
the degree by one, then the complex with signs over a commutative ring comes from a complex of free
abelian groups.  So pairs with the same cohomology over the integers have the same cohomology over
every commutative ring.

## Main definition

* `SeidelSmith.LowersDegree`: the signed numbers lower the degree by one.

## Main results

* `SeidelSmith.LowersDegree.comp_self`: the square of the differential is zero over every ring.
* `SeidelSmith.LowersDegree.nonempty_signedCohomology_equiv`: the cohomology over every ring.
-/

open Set HeegaardFloer EmbeddedKahler FurtherNotions.SignedKnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d d' : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d' → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ X'] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {deg : X → ℤ} {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) X'} {Tα' Tβ' : Set X'} {deg' : X' → ℤ}

/-- The entries of the differential over a ring. -/
theorem signedDifferential_single_apply [Finite ↥(Tα ∩ Tβ)] (R : Type*) [CommRing R]
    (o : CoherentOrientation {J} Tα Tβ) (x y : ↥(Tα ∩ Tβ)) :
    signedDifferential R o J (Finsupp.single y 1) x =
      (o.signedCount J x y (fun _ => True) : R) := by
  have := Fintype.ofFinite ↥(Tα ∩ Tβ)
  classical
  simp [signedDifferential, finsum_eq_sum_of_fintype, Finsupp.single_apply]

/-- The cohomology with signs as cycles modulo boundaries. -/
theorem nonempty_signedCohomology_equiv_supportedHomology (R : Type*) [CommRing R]
    (o : CoherentOrientation {J} Tα Tβ) (deg : X → ℤ) (k : ℤ) :
    Nonempty (SignedCohomology R o J deg k ≃ₗ[R] Finsupp.supportedHomology
      (signedDifferential R o J) {x | deg x = k} {x | deg x = k + -1}) :=
  ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ (inf_comm _ _)) (by
    ext x
    simp [Submodule.mem_map, sub_eq_add_neg])⟩

/-- The common points of two subsets are finite in number, and a signed number between them that is
not zero leads from a point to one whose degree is smaller by one. -/
structure LowersDegree (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (Tα Tβ : Set X) (deg : X → ℤ) :
    Prop where
  finite_inter : (Tα ∩ Tβ).Finite
  degree_eq (o : CoherentOrientation {J} Tα Tβ) (x y : ↥(Tα ∩ Tβ)) :
    o.signedCount J x y (fun _ => True) ≠ 0 → deg x = deg y + 1

namespace LowersDegree

variable (h : LowersDegree J Tα Tβ deg) (h' : LowersDegree J' Tα' Tβ' deg')
  {o : CoherentOrientation {J} Tα Tβ} {o' : CoherentOrientation {J'} Tα' Tβ'}
include h

/-- The differential over the integers makes the pieces of the given degrees a complex. -/
theorem isComplex (ho : signedDifferential ℤ o J ∘ₗ signedDifferential ℤ o J = 0) :
    IsComplex (signedDifferential ℤ o J)
      (fun i => Finsupp.supported ℤ ℤ {x : ↥(Tα ∩ Tβ) | deg x = i}) (-1) where
  map_mem i j hij v hv := by
    have := h.finite_inter.to_subtype
    refine mem_of_mem_supported (p := (Finsupp.supported ℤ ℤ _).comap (signedDifferential ℤ o J))
      (fun y hy => (Finsupp.mem_supported' ℤ _).2 fun x hx => ?_) hv
    rw [signedDifferential_single_apply]
    by_contra hne
    have h1 := h.degree_eq o x y fun h0 => hne (by rw [h0, Int.cast_zero])
    exact hx (h1.trans (by rw [mem_ofPred.1 hy, hij]; ring))
  sq i v _ := LinearMap.congr_fun ho v

/-- The entries over a ring are those over the integers. -/
theorem signedDifferential_apply (R : Type*) [CommRing R] (x y : ↥(Tα ∩ Tβ)) :
    signedDifferential R o J (Finsupp.single x 1) y =
      algebraMap ℤ R (signedDifferential ℤ o J (Finsupp.single x 1) y) := by
  have := h.finite_inter.to_subtype
  simp [signedDifferential_single_apply]

/-- **The square of the differential is zero over every ring** if it is over the integers. -/
theorem comp_self (ho : signedDifferential ℤ o J ∘ₗ signedDifferential ℤ o J = 0) (R : Type*)
    [CommRing R] : signedDifferential R o J ∘ₗ signedDifferential R o J = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  exact (supportedExtension (h.isComplex ho) (h.signedDifferential_apply R)).isComplex.sq _ _
    (Finsupp.single_mem_supported R 1 (show x ∈ {y : ↥(Tα ∩ Tβ) | deg y = deg x} from rfl))

/-- The cohomology over the integers is finitely generated. -/
theorem finite_signedCohomology (o : CoherentOrientation {J} Tα Tβ) (k : ℤ) :
    Module.Finite ℤ (SignedCohomology ℤ o J deg k) := by
  have := h.finite_inter.to_subtype
  exact Module.Finite.quotient ℤ (M := ↥(Finsupp.supported ℤ ℤ {x : ↥(Tα ∩ Tβ) | deg x = k} ⊓
    LinearMap.ker (signedDifferential ℤ o J))) _

include h'

/-- **The cohomology over every ring** is that of another pair, if it is over the integers. -/
theorem nonempty_signedCohomology_equiv
    (ho : signedDifferential ℤ o J ∘ₗ signedDifferential ℤ o J = 0)
    (ho' : signedDifferential ℤ o' J' ∘ₗ signedDifferential ℤ o' J' = 0)
    (H : ∀ k, Nonempty (SignedCohomology ℤ o J deg k ≃ₗ[ℤ] SignedCohomology ℤ o' J' deg' k))
    (R : Type*) [CommRing R] (k : ℤ) :
    Nonempty (SignedCohomology R o J deg k ≃ₗ[R] SignedCohomology R o' J' deg' k) := by
  have := h.finite_inter.to_subtype
  have := h'.finite_inter.to_subtype
  have key := fun i => (nonempty_signedCohomology_equiv_supportedHomology ℤ o deg i).map2
    (fun e₁ e₂ => (e₁.symm.trans (H i).some).trans e₂)
    (nonempty_signedCohomology_equiv_supportedHomology ℤ o' deg' i)
  obtain ⟨e⟩ := nonempty_supportedHomology_linearEquiv (fun _ => toFinite _) (fun _ => toFinite _)
    (h.isComplex ho) (h'.isComplex ho') (h.signedDifferential_apply R)
    (h'.signedDifferential_apply R) key k
  exact (nonempty_signedCohomology_equiv_supportedHomology R o deg k).map2
    (fun e₁ e₂ => (e₁.trans e).trans e₂.symm)
    (nonempty_signedCohomology_equiv_supportedHomology R o' deg' k)

end LowersDegree

end SeidelSmith
