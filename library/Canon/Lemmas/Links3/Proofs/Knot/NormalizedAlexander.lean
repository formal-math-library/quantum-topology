import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Lemmas.Knot.TubeExistenceCompact

/-!
# Normalised Alexander polynomials of knots

`Canon.IsNormalizedAlexanderPolynomialIn Y K` speaks of a subset `K` of a space `Y` and of a loop in
the complement whose class generates the abelianised fundamental group;
`Alexander.IsNormalizedAlexanderPolynomial C` speaks of a path connected space `C` and of a
surjection of its fundamental group onto `ℤ` whose kernel is the commutator subgroup.  On the
complement of a knot in an oriented integral homology 3-sphere, the case of the sources, they agree.

## Main results

* `isNormalizedAlexanderPolynomial_compl_iff`: the exact relation for any subset
  of any space.
* `isNormalizedAlexanderPolynomialIn_iff`: the two notions agree for knots in
  oriented integral homology 3-spheres.
-/

open Set
open scoped Manifold ContDiff LaurentPolynomial

namespace Published3.Links.NormalizedAlexander

/-- A space with an Alexander polynomial has infinite abelianised fundamental group. -/
theorem infinite_abelianization_of_isAlexanderPolynomial {C : Type*} [TopologicalSpace C]
    {Δ : ℤ[T;T⁻¹]} (h : Alexander.IsAlexanderPolynomial C Δ) (x : C) :
    Infinite (Abelianization (FundamentalGroup C x)) := by
  obtain ⟨φ, hφ, -⟩ := h.forall_basepoint x
  refine Infinite.of_surjective (Abelianization.lift φ) fun a => ?_
  obtain ⟨g, rfl⟩ := hφ a
  exact ⟨Abelianization.of g, Abelianization.lift_apply_of φ g⟩

/-- A Laurent polynomial is the normalised Alexander polynomial of the complement of `K`, in the
sense of `Alexander.IsNormalizedAlexanderPolynomial`, exactly when it is one of `K` in the sense of
`Canon.IsNormalizedAlexanderPolynomialIn` and the complement is path connected with infinite
abelianised fundamental groups. -/
theorem isNormalizedAlexanderPolynomial_compl_iff {Y : Type*} [TopologicalSpace Y] (K : Set Y)
    (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsNormalizedAlexanderPolynomial {y : Y // y ∉ K} Δ ↔
      Canon.IsNormalizedAlexanderPolynomialIn Y K Δ ∧ PathConnectedSpace {y : Y // y ∉ K} ∧
        ∀ x : {y : Y // y ∉ K}, Infinite (Abelianization (FundamentalGroup _ x)) := by
  refine ⟨fun h => ⟨h.toOther (Homeomorph.refl _), h.1.1,
    infinite_abelianization_of_isAlexanderPolynomial h.1⟩, ?_⟩
  rintro ⟨h, hC, hinf⟩
  exact .ofOther (Homeomorph.refl _) hinf h

/-- For a knot in an oriented integral homology 3-sphere the normalised Alexander polynomial in the
sense of `Canon.IsNormalizedAlexanderPolynomialIn` is that of the complement in the sense of
`Alexander.IsNormalizedAlexanderPolynomial`. -/
theorem isNormalizedAlexanderPolynomialIn_iff {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (K : Knot.Link (𝓡 3) M 1) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsNormalizedAlexanderPolynomialIn M K.carrier Δ ↔
      Alexander.IsNormalizedAlexanderPolynomial K.complement Δ := by
  refine ⟨fun h => ?_, fun h => h.toOther (Homeomorph.refl _)⟩
  have := hM.2.2.1
  obtain ⟨T, hT⟩ := K.exists_tube_of_compactSpace o
  have hK : range (K 0) = K.carrier :=
    ((iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)).symm
  have hτ : Canon.IsOrientedTube (Canon.OrientedHomologySphere.ofData M o hM).orientation
      K.carrier (T.circleTube 0) := hK ▸ T.isOrientedTube_circleTube hT 0
  have h' := Casson.isNormalizedAlexanderPolynomial_link hτ h
  have e : hτ.link.complement = K.complement :=
    TopologicalSpace.Opens.ext (congrArg compl hτ.carrier_link)
  exact e ▸ h'

end Published3.Links.NormalizedAlexander
