import Canon.ClassicalLanglands.CoadjointComodule
import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.LanglandsSpectral.LS.ClosedDescent
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpConical

/-!
# The nilpotent cone is cut out by invariant polynomials

A subset of the singularities of an algebra is closed when its points with values in fields are
those functionals which, read on the Lie algebra through a fixed linear map to the classes of
degree two, kill the invariant polynomials of positive degree.  With this criterion on the members
of an atlas the global nilpotent cone is closed.

## Main results

* `LanglandsSpectral.exists_functionalPoint_eq`: every point is the point of a functional.
* `LanglandsSpectral.isClosed_of_invariants`: the criterion.
* `LanglandsSpectral.isClosed_nilpotentSupport_of_atlas`: the cone.
-/

universe u

open CategoryTheory SSet Simplicial Opposite DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.Prestack HopfAlgebra

noncomputable section

namespace LanglandsSpectral

section Algebras

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}

/-- A point of the singularities with values in a domain is the point of a functional. -/
theorem exists_functionalPoint_eq [Fact (IsSemifree R)] {K : Type u} [CommRing K] [IsDomain K]
    (φ : SingularityRing R →+* K) :
    ∃ Λ : singularityFunctionals (φ.comp (algebraMap (CommDGAlgCat.zeroHomology R) _)),
      (∀ ξ, Λ.1 ξ = φ (SymmetricAlgebra.ι _ _ ξ)) ∧
        functionalPoint _ Λ = ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ := by
  refine ⟨⟨φ.toAddMonoidHom.comp (SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R)
    (DegreeTwoClass R)).toAddMonoidHom, fun r ξ => ?_⟩, fun _ => rfl, ?_⟩
  · show φ (SymmetricAlgebra.ι _ _ (r • ξ)) = _
    rw [map_smul, Algebra.smul_def, map_mul]
    rfl
  let : Algebra (CommDGAlgCat.zeroHomology R) K := (φ.comp (algebraMap _ _)).toAlgebra
  let ψ : SingularityRing R →ₐ[CommDGAlgCat.zeroHomology R] K :=
    { φ with commutes' := fun _ => rfl }
  refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
  show SymmetricAlgebra.lift _ x = 0 ↔ ψ x = 0
  refine iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun (SymmetricAlgebra.algHom_ext
    (LinearMap.ext fun ξ => ?_) : _ = ψ) x))
  exact SymmetricAlgebra.lift_ι_apply _ ξ

end Algebras

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **A locus cut out by invariant polynomials is closed.**  `L` reads the Lie algebra in the
classes of degree two. -/
theorem isClosed_of_invariants {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    (L : PointDerivation k H →+ DegreeTwoClass R)
    (hL : ∀ (c : k) ξ, L (c • ξ) = algebraMap k (CommDGAlgCat.zeroHomology R) c • L ξ)
    {N : Set (PrimeSpectrum (SingularityRing R))}
    (hN : ∀ {K : Type u} [Field K] [Algebra k K] (ev : CommDGAlgCat.zeroHomology R →ₐ[k] K)
      (Λ : singularityFunctionals (ev : CommDGAlgCat.zeroHomology R →+* K))
      (l : PointDerivation k H →ₗ[k] K), (∀ ξ, l ξ = Λ.1 (L ξ)) →
        (functionalPoint _ Λ ∈ N ↔ ∀ n : ℕ, 0 < n →
          ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
            (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
              SymmetricAlgebra.lift l f = 0)) :
    IsClosed N := by
  let : Algebra k (SingularityRing R) := ((algebraMap (CommDGAlgCat.zeroHomology R) _).comp
    (algebraMap k (CommDGAlgCat.zeroHomology R))).toAlgebra
  let L' : PointDerivation k H →ₗ[k] SingularityRing R :=
    { toFun := fun ξ => SymmetricAlgebra.ι _ _ (L ξ)
      map_add' := fun ξ η => by rw [map_add, map_add]
      map_smul' := fun c ξ => by
        rw [hL, map_smul, RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
        rfl }
  let F : Set (SingularityRing R) := {x | ∃ n : ℕ, 0 < n ∧
    ∃ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
      (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) ∧
        SymmetricAlgebra.lift L' f = x}
  suffices h : ∀ {K : Type u} [Field K] (φ : SingularityRing R →+* K),
      (⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩ : PrimeSpectrum (SingularityRing R)) ∈ N ↔
        ∀ x ∈ F, φ x = 0 by
    suffices h' : N = PrimeSpectrum.zeroLocus F from h' ▸ PrimeSpectrum.isClosed_zeroLocus F
    refine Set.ext fun p => ?_
    have hp := h (algebraMap (SingularityRing R) p.asIdeal.ResidueField)
    rw [show (⟨_, RingHom.ker_isPrime (algebraMap (SingularityRing R) p.asIdeal.ResidueField)⟩ :
      PrimeSpectrum (SingularityRing R)) = p from
        PrimeSpectrum.ext (Ideal.ker_algebraMap_residueField _)] at hp
    rw [hp, PrimeSpectrum.mem_zeroLocus, Set.subset_def]
    exact forall₂_congr fun _ _ => Ideal.algebraMap_residueField_eq_zero
  intro K _ φ
  let : Algebra k K := (φ.comp (algebraMap k (SingularityRing R))).toAlgebra
  let ψ : SingularityRing R →ₐ[k] K := { φ with commutes' := fun _ => rfl }
  let ev : CommDGAlgCat.zeroHomology R →ₐ[k] K :=
    { φ.comp (algebraMap _ _) with commutes' := fun _ => rfl }
  obtain ⟨Λ, hΛ, hp⟩ := exists_functionalPoint_eq φ
  let l := ψ.toLinearMap ∘ₗ L'
  have e : SymmetricAlgebra.lift l = ψ.comp (SymmetricAlgebra.lift L') :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => (SymmetricAlgebra.lift_ι_apply l ξ).trans
      (congrArg ψ (SymmetricAlgebra.lift_ι_apply L' ξ)).symm)
  rw [← hp]
  refine (hN ev Λ l fun ξ => (hΛ (L ξ)).symm).trans
    ⟨fun h x ⟨n, hn, f, hf, hinv, hx⟩ => hx ▸ (DFunLike.congr_fun e f).symm.trans
      (h n hn f hf hinv),
    fun h n hn f hf hinv => (DFunLike.congr_fun e f).trans (h _ ⟨n, hn, f, hf, hinv, rfl⟩)⟩

/-- **The global nilpotent cone is closed** when on the members of an atlas it is cut out by
invariant polynomials. -/
theorem isClosed_nilpotentSupport_of_atlas [IsAlgClosed k] [CharZero k]
    [Algebra.FiniteType k H]
    (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj}
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hLS : IsQuasiSmoothStack (LanglandsStatement.localSystems X Z))
    {ι : Type (u + 1)}
    (u : ι → (smoothPoints (LanglandsStatement.localSystems X Z) : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k)
      (LanglandsStatement.localSystems X Z).proj
      fun i => (dgPoints.point (LanglandsStatement.localSystems X Z)).app _ (u i).1)
    (L : ∀ i, PointDerivation k H →+ DegreeTwoClass
      (algebraOf ((smoothPoints.algebra (LanglandsStatement.localSystems X Z)).app _ (u i))).1)
    (hL : ∀ i (c : k) ξ, L i (c • ξ) = algebraMap k (CommDGAlgCat.zeroHomology
      (algebraOf ((smoothPoints.algebra (LanglandsStatement.localSystems X Z)).app _ (u i))).1)
        c • L i ξ)
    (hmem : ∀ i {K : Type u} [Field K] [Algebra k K] (ev : CommDGAlgCat.zeroHomology
      (algebraOf ((smoothPoints.algebra (LanglandsStatement.localSystems X Z)).app _ (u i))).1
        →ₐ[k] K) (Λ : singularityFunctionals (ev : _ →+* K))
      (l : PointDerivation k H →ₗ[k] K), (∀ ξ, l ξ = Λ.1 (L i ξ)) →
        (functionalPoint _ Λ ∈ LanglandsStatement.nilpotentSupport X H η (u i) ↔
          ∀ n : ℕ, 0 < n →
            ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
              (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
                SymmetricAlgebra.lift l f = 0))
    (y : (smoothPoints (LanglandsStatement.localSystems X Z) : SSet.{u + 1}) _⦋0⦌) :
    IsClosed (LanglandsStatement.nilpotentSupport X H η y) :=
  isClosed_supportCondition_of_atlas hT hLS u hsurj
    (fun i => isClosed_of_invariants (L i) (hL i) (hmem i)) y

end LanglandsSpectral

end
