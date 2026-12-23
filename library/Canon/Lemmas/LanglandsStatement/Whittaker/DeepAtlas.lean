import Canon.Lemmas.LanglandsStatement.Whittaker.SectionAtlas
import Canon.Lemmas.LanglandsStatement.Whittaker.SliceDimension

/-!
# Bundles with a deep torus bundle

If the lines of the positive roots of a torus bundle have no sections, the bundles of a Borel
subgroup with this torus bundle have no automorphisms, and they form an affine space.

## Main results

* `BunUnipotent.IsFreeExtension.isIso`: free extensions without variables.
* `LanglandsStatement.BunUnipotentPoint.exists_isInitial`: the affine space of bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
open BunUnipotent

namespace BunUnipotent

/-- A free extension without variables is an isomorphism. -/
theorem IsFreeExtension.isIso {k : Type u} [CommRing k] {A B : CommAlgCat.{u} k} {j : A ⟶ B}
    {x : Fin 0 → B} (h : IsFreeExtension j x) : IsIso j := by
  obtain ⟨i, ⟨hi, -⟩, -⟩ := h A (𝟙 A) Fin.elim0
  exact ⟨i, hi, (h B j x).unique ⟨by rw [reassoc_of% hi], fun t => t.elim0⟩
    ⟨Category.comp_id j, fun t => t.elim0⟩⟩

end BunUnipotent

namespace LanglandsStatement.BunUnipotentPoint

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X}

/-- **The bundles with a deep torus bundle form an affine space.** -/
theorem exists_isInitial (hG : IsReductive k H)
    (hF : ∀ β ∈ P.positiveRoots, ∀ s : Γ(F.associatedBundle (FDComod.character k β), ⊤), s = 0)
    {d : ℤ} (hd : (BunFixedTorus.toBase (P := P) (C := X) (F := F)).IsSmoothOfDimension d) :
    ∃ (n : ℕ) (a₀ : BunUnipotentPoint P X F), (n : ℤ) = d ∧
      a₀.borel.algebra = CommAlgCat.of k (MvPolynomial (Fin n) k) ∧
        Nonempty (Limits.IsInitial a₀) := by
  obtain ⟨n, N, a₀, hN, ha₀, hpairs⟩ := exists_sectionAtlas hG F
  obtain rfl : N = 0 := hN.trans (finsum_mem_eq_zero_of_forall_eq_zero fun β hβ => by
    have : Subsingleton ((Scheme.Modules.sectionsFunctor X.hom).obj
        (F.associatedBundle (FDComod.character k β))) :=
      ⟨fun s t => (hF β hβ s).trans (hF β hβ t).symm⟩
    exact Module.finrank_zero_of_subsingleton)
  refine ⟨n, a₀, ?_, ha₀, ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : Fin n → a₀.borel.algebra,
        Function.Bijective (MvPolynomial.aeval (R := k) y) := by
      rw [ha₀]
      exact ⟨MvPolynomial.X, by rw [MvPolynomial.aeval_X_left]; exact Function.bijective_id⟩
    simpa using (eq_sub_of_isSmoothOfDimension (y := y) hy hpairs hd).symm
  · choose b m₁ m₀ x hx hu using hpairs
    have (a : BunUnipotentPoint P X F) : IsIso (m₁ a) := by
      have : IsIso ((toAlgebra P X F).map (m₁ a)) := (hx a).isIso
      have := isStronglyCocartesian (m₁ a)
      exact Functor.IsStronglyCocartesian.isIso_of_base_isIso (toAlgebra P X F)
        ((toAlgebra P X F).map (m₁ a)) (m₁ a)
    refine ⟨.ofUniqueHom (fun a => m₀ a ≫ inv (m₁ a)) fun a f => ?_⟩
    obtain ⟨t, ⟨h₁, h₀⟩, -⟩ := hu a (𝟙 a) f
    rw [← h₀, IsIso.eq_inv_of_hom_inv_id h₁]

end LanglandsStatement.BunUnipotentPoint

end
