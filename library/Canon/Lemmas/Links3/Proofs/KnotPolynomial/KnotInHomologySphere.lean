import Canon.Bridge.Proofs.Alexander.Normalized
import Canon.Lemmas.Knot.TubeExistenceCompact
import Canon.Lemmas.Manifold3.SurgeryInfiniteExterior
import Canon.Manifold3.HomologySphere

/-!
# Alexander polynomials of knots in homology spheres

`Canon.IsAlexanderPolynomialIn` takes a loop in the complement of a knot whose class generates the
first homology, `Alexander.IsAlexanderPolynomial` a surjection of the group of the complement onto
`ℤ` with the commutator subgroup as kernel.  The second adds exactly that the complement is path
connected with infinite first homology; so for a knot in an oriented integral homology sphere they
single out the same polynomials.
-/

open Knot Set
open scoped ContDiff LaurentPolynomial Manifold

namespace Published3.Links

/-- An Alexander polynomial of the complement of a set is one of the set in the sense of the proofs,
the complement being path connected with infinite first homology. -/
theorem isAlexanderPolynomial_compl_iff {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    {Δ : ℤ[T;T⁻¹]} :
    Alexander.IsAlexanderPolynomial ↥Kᶜ Δ ↔ PathConnectedSpace ↥Kᶜ ∧
      (∀ x, Infinite (Abelianization (FundamentalGroup ↥Kᶜ x))) ∧
        Canon.IsAlexanderPolynomialIn Y K Δ := by
  constructor
  · intro h
    have := h.1
    refine ⟨h.1, fun y => ?_, h.toOther (Homeomorph.refl _)⟩
    obtain ⟨-, x, φ, hφ, -, -⟩ := h
    have hx : Infinite (Abelianization (FundamentalGroup ↥Kᶜ x)) :=
      Infinite.of_surjective (Abelianization.lift φ) fun a => by
        obtain ⟨g, rfl⟩ := hφ a
        exact ⟨Abelianization.of g, Abelianization.lift_apply_of φ g⟩
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath x y)).abelianizationCongr.toEquiv.infinite_iff.1 hx
  · rintro ⟨hK, hinf, x, t, ht, hΔ⟩
    have := hinf x
    obtain ⟨φ, hφ, hker, hφt⟩ :=
      Alexander.exists_ker_eq_commutator ht fun n => Alexander.eq_zero_of_zpow_eq_one ht
    exact ⟨hK, x, φ, hφ, hker,
      (Alexander.isOrderB_module_iff_isGroupAlexanderPolynomial φ hφ hker t hφt Δ).2 hΔ⟩

/-- For a knot in an oriented integral homology sphere, the Alexander polynomials of the proofs are
those of the complement of the knot. -/
theorem isAlexanderPolynomialIn_carrier_iff {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (hY : Manifold3.IsIntegralHomologySphere (𝓡 3) Y) (o : Manifold.Orientation (𝓡 3) Y)
    (K : Link (𝓡 3) Y 1) (Δ : ℤ[T;T⁻¹]) :
    Canon.IsAlexanderPolynomialIn Y K.carrier Δ ↔
      Alexander.IsAlexanderPolynomial K.complement Δ := by
  obtain ⟨h3, h2, hc, hb, hconn, hsub⟩ := hY
  have := hc
  have := hconn
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Y
  obtain ⟨T⟩ := K.nonempty_tube_of_compactSpace o
  have hK : K.carrier = range (K 0) :=
    (iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)
  have hpc : PathConnectedSpace ↥K.carrierᶜ := by
    rw [hK]
    exact isPathConnected_iff_pathConnectedSpace.1 (T.isPathConnected_compl_range 0)
  have hinf : ∀ x, Infinite (Abelianization (FundamentalGroup ↥K.carrierᶜ x)) := by
    rw [hK]
    exact T.infinite_abelianization_compl_range
      ⟨h3, h2, hc, hb, hconn, Finite.of_subsingleton⟩ o 0
  refine Iff.trans ?_ isAlexanderPolynomial_compl_iff.symm
  exact ⟨fun h => ⟨hpc, hinf, h⟩, fun h => h.2.2⟩

end Published3.Links
