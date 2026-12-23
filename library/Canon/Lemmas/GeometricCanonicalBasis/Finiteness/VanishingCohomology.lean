/-
The cohomology of smooth curves modulo sections is locally constant.
-/
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.BoundaryCohomology
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.CurveComplex
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.FiniteCohomology
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LineBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.LocallyConstantCohomology
import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.VanishingSums
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence

/-!
# The cohomology of smooth curves modulo sections

Let `V` be an integrally closed domain with algebraically closed field of fractions and let `C` be a
smooth curve over `V` with disjoint sections. We consider the cohomology of the curve with
coefficients in the functions to a finite group that vanish on the sections, as a presheaf on the
pro-étale site of the spectrum of `V`.

## Main results

* `isLocallyConstantPresheaf_curve`: for groups killed by a prime number that is invertible on `V`
  it looks like locally constant functions with values in finite groups.
* `exists_subsingleton_curve`: it is zero in large degrees.
-/

universe u v

open CategoryTheory Opposite AlgebraicGeometry StatementNotions.EtaleCohomology TensorProduct
  Algebra.TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

section Point

variable {k : Type u} [CommRing k] (J : UnitsResolution.{u, v} k) {K : Type u} [Field K]
  [IsAlgClosed K] [Algebra k K] {N : ℕ} (hN : (N : K) ≠ 0) (ι : Type u) [Finite ι]

include hN

/-- Finite products of copies of an algebraically closed field have no cohomology in positive
degrees. -/
theorem hasClassesLE_one_pi {n : ℤ} (hn : 0 ≤ n) :
    HasClassesLE (J.torsionComplex N) n 1 (.of k (ι → K)) := by
  have hN0 : N ≠ 0 := fun h ↦ hN (by rw [h, Nat.cast_zero])
  have h := hasClassesLE_one_iff.2 (isExactAt_torsionComplex J (S := .of k K) hN0 hN.isUnit hn)
  have := Fintype.ofFinite ι
  have h' := HasClassesLE.pi (J.isFlasque_torsionComplex N) fun _ : ι ↦ h
  rwa [Finset.prod_const_one] at h'

/-- Finite products of copies of an algebraically closed field have finite cohomology. -/
theorem exists_hasClassesLE_pi (n : ℤ) :
    ∃ m, HasClassesLE (J.torsionComplex N) n m (.of k (ι → K)) := by
  have : NeZero N := ⟨fun h ↦ hN (by rw [h, Nat.cast_zero])⟩
  have := Fintype.ofFinite ι
  match n with
  | .ofNat n => exact ⟨1, hasClassesLE_one_pi J hN ι (by simp)⟩
  | .negSucc 0 =>
    obtain ⟨m, hm⟩ := exists_hasClassesLE_zero J K (N := N)
    exact ⟨_, .pi (J.isFlasque_torsionComplex N) fun _ : ι ↦ hm⟩
  | .negSucc (n + 1) => exact ⟨1, hasClassesLE_one_iff.2 fun _ _ ↦ ⟨0, rfl⟩⟩

end Point

section Curve

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] [IsAlgClosed k] {V : Type u} [CommRing V] [IsDomain V]
  [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] [Algebra k V] {C : Type u} [CommRing C]
  [Algebra V C] (hC : IsLocallyEtaleOverLine V C) {r : ℕ} {s : C →ₐ[V] (Fin r → V)}
  (hs : Function.Surjective s) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)

include hC hs hℓ

/-- The cohomology of a smooth curve with coefficients in `ℤ / ℓ`, modulo disjoint sections, looks
like locally constant functions on the base with values in finite groups. These groups are zero in
large degrees. -/
theorem isLocallyConstantPresheaf_zmod :
    (∀ n, IsLocallyConstantPresheaf (fractionPoint V) ((proEtBaseChange (specAlgebraMap C V)).op ⋙
      (abelianCohomology (Spec (.of C)) n).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (vanishingSheaf (Set.range (PrimeSpectrum.comap s.toRingHom)) (ZMod ℓ))))) ∧
    ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → Subsingleton (((proEtBaseChange (specAlgebraMap C V)).op ⋙
      (abelianCohomology (Spec (.of C)) n).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (vanishingSheaf (Set.range (PrimeSpectrum.comap s.toRingHom)) (ZMod ℓ)))).obj
          (op (fractionPoint V))) := by
  let K := FractionRing V
  have hℓV : IsUnit (ℓ : V) := by simpa using hℓ.isUnit.map (algebraMap k V)
  have hℓK : (ℓ : K) ≠ 0 := by simpa using (hℓV.map (algebraMap V K)).ne_zero
  have hℓC : IsUnit (ℓ : C) := by simpa using hℓV.map (algebraMap V C)
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  obtain ⟨J₀⟩ := exists_unitsResolution k
  let J := J₀.restrictScalars V
  let : Algebra C (Fin r → V) := s.toRingHom.toAlgebra
  have : IsScalarTower V C (Fin r → V) := .of_algebraMap_eq fun v ↦ (s.commutes v).symm
  let T := (J.torsionComplex ℓ).cone (tensorAlgebraMap V C (Fin r → V))
  have hG := J.isFlasque_torsionComplex ℓ
  have hT (n : ℤ) : IsFlasque (T.X n) := ((hG (n + 1)).tensorRight _).prod ((hG n).tensorRight _)
  let e : CommAlgCat.of V (ULift.{u} (Fin r) → K) ≅ .of V (K ⊗[V] (Fin r → V)) :=
    CommAlgCat.isoMk ((AlgEquiv.piCongrLeft V (fun _ ↦ K) Equiv.ulift).trans
      (Algebra.TensorProduct.piScalarRight V V K (Fin r)).symm)
  have h₁ := exists_hasClassesLE_curve J hℓK (hC.baseChange K)
  have h₂ (n : ℤ) : ∃ m, HasClassesLE T n m (.of V K) := by
    obtain ⟨m, hm⟩ := h₁.1 (n + 1)
    obtain ⟨m', hm'⟩ := exists_hasClassesLE_pi J hℓK (ULift.{u} (Fin r)) n
    exact ⟨_, HasClassesLE.cone (G := J.torsionComplex ℓ) _ hm (hm'.of_iso e)⟩
  obtain ⟨n₀, hn₀⟩ := h₁.2
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k ℓ
  have hk : (primitiveRoots ℓ k).Nonempty := ⟨ζ, (mem_primitiveRoots (NeZero.pos ℓ)).2 hζ⟩
  let l : Additive (rootsOfUnity ℓ k) ≃+ ZMod ℓ := addEquivOfAddCyclicCardEq
    ((HasEnoughRootsOfUnity.natCard_rootsOfUnity k ℓ).trans (Nat.card_zmod ℓ).symm)
  refine ⟨fun n ↦ ?_, max n₀ 0 + 2, fun n hn ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := exists_isClassMapAt_proEtBaseChange J (R' := Fin r → V) hk
      ((algebraMap V C).comp (algebraMap k V)) l hs hℓC (n := n - 2) (m := n) (by omega)
    obtain ⟨m, hm⟩ := h₂ (n - 2)
    exact isLocallyConstantPresheaf_of_isClassMapAt hT
      (fun B _ _ _ ↦ isEquivAt_cone_tensorRight J₀ hℓ hC _ B) hγ hm
  · obtain ⟨γ, hγ⟩ := exists_isClassMapAt_proEtBaseChange J (R' := Fin r → V) hk
      ((algebraMap V C).comp (algebraMap k V)) l hs hℓC (n := n - 2) (m := n) (by omega)
    exact subsingleton_of_isClassMapAt (hγ _ (inferInstanceAs (IsAffine (Spec (.of K)))))
      (hasClassesLE_one_iff.1 (HasClassesLE.cone (G := J.torsionComplex ℓ) (m := 1) (m' := 1) _
        (hn₀ _ (by omega)) ((hasClassesLE_one_pi J hℓK (ULift.{u} (Fin r)) (by omega)).of_iso e)))

variable (M : Type) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DiscreteTopology M] [Finite M] (hM : ∀ x : M, ℓ • x = 0)

include hM

/-- The cohomology of a smooth curve with coefficients in a finite group, modulo disjoint sections,
looks like locally constant functions on the base with values in finite groups. -/
theorem isLocallyConstantPresheaf_curve (n : ℤ) :
    IsLocallyConstantPresheaf (fractionPoint V) ((proEtBaseChange (specAlgebraMap C V)).op ⋙
      (abelianCohomology (Spec (.of C)) n).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (vanishingSheaf (Set.range (PrimeSpectrum.comap s.toRingHom)) M))) :=
  isLocallyConstantPresheaf_vanishingSheaf hM ((isLocallyConstantPresheaf_zmod hC hs hℓ).1 n)

/-- The cohomology of the generic fibre vanishes in large degrees. -/
theorem exists_subsingleton_curve :
    ∃ n₀ : ℤ, ∀ n, n₀ ≤ n → Subsingleton (((proEtBaseChange (specAlgebraMap C V)).op ⋙
      (abelianCohomology (Spec (.of C)) n).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj
        (vanishingSheaf (Set.range (PrimeSpectrum.comap s.toRingHom)) M))).obj
          (op (fractionPoint V))) := by
  obtain ⟨n₀, h⟩ := (isLocallyConstantPresheaf_zmod hC hs hℓ).2
  exact ⟨n₀, fun n hn ↦ subsingleton_vanishingSheaf hM (h n hn)⟩

end Curve

end ComparisonTheorems.GeometricCanonicalBasis
