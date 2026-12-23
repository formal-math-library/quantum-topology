/-
Rigidity of the cohomology of roots of unity under extensions of algebraically closed fields.
-/
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.AffineSpace

/-!
# Rigidity

Let `K` be an algebraically closed extension of an algebraically closed field `k`. Then `D` and
`D ⊗ K` have the same cohomology of roots of unity, for every algebra `D` over `k`. A class on
`D ⊗ K` is defined on `D ⊗ R` for a smooth algebra `R` over `k`. By smooth base change it is
constant on the strict localisation of `R` at a point, and this localisation has a homomorphism to
`K` over `R`.

## Main results

* `isTorsionEquiv_includeLeft_of_field`: rigidity.
* `isTorsionEquiv_includeRight_of_field`: the same for algebras over `K` and an extension of `K`.
-/

universe u v

open CategoryTheory Limits TensorProduct StatementNotions StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft includeRight)

namespace StatementNotions.EtaleCohomology

/-- A torsion class that vanishes over a filtered colimit vanishes over one of the algebras. -/
theorem FlasqueComplex.exists_isTorsionBoundary_of_ind {k A A' : Type u} [CommRing k] [CommRing A]
    [CommRing A'] [Algebra k A'] [Algebra A A'] (J : FlasqueComplex.{u, v} k)
    {P : ObjectProperty (CommAlgCat.{u} A)} {C : Type u} [CommRing C] [Algebra A C]
    (hC : ObjectProperty.ind.{u} P (.of A C)) {n N : ℕ} {x : J.obj n A'}
    (h : J.IsTorsionBoundary N n (J.map n (includeLeft : A' →ₐ[k] A' ⊗[A] C) x)) :
    ∃ E : CommAlgCat.{u} A, P E ∧ Nonempty (E →ₐ[A] C) ∧
      J.IsTorsionBoundary N n (J.map n (includeLeft : A' →ₐ[k] A' ⊗[A] E) x) := by
  obtain ⟨I, _, _, D, hD⟩ := hC
  let T {E E' : CommAlgCat.{u} A} (f : E ⟶ E') : A' ⊗[A] E →ₐ[k] A' ⊗[A] E' :=
    (Algebra.TensorProduct.map (AlgHom.id A' A') f.hom).restrictScalars k
  have hT {E E' E'' : CommAlgCat.{u} A} (f : E ⟶ E') (g : E' ⟶ E'') :
      T (f ≫ g) = (T g).comp (T f) :=
    congr_arg (AlgHom.restrictScalars k) (Algebra.TensorProduct.map_id_comp _ _)
  have hT' {E E' : CommAlgCat.{u} A} (f : E ⟶ E') {n : ℕ} (x : J.obj n A') :
      J.map n (T f) (J.map n includeLeft x) = J.map n includeLeft x := by
    rw [← J.map_comp]
    exact congr_arg (fun φ => J.map n φ x) (AlgHom.ext fun a => by simp [T])
  have key {n : ℕ} {i : I} {x : J.obj n (A' ⊗[A] D.diag.obj i)}
      (hx : J.map n (T (D.ι.app i)) x = 0) :
      ∃ (j : I) (f : i ⟶ j), J.map n (T (D.diag.map f)) x = 0 := by
    have := (J.isFlasque n).preservesFilteredColimits
    have h := isColimitOfPreserves (baseChange k A A' ⋙ J.X n) D.isColimit
    obtain ⟨j, f, hf⟩ := (IsColimit.eq_iff' h x 0).1 (hx.trans (map_zero _).symm)
    exact ⟨j, f, hf.trans (map_zero _)⟩
  cases n with
  | zero =>
    obtain ⟨i⟩ := IsFiltered.nonempty (C := I)
    obtain ⟨j, f, hf⟩ := key (i := i) ((hT' _ x).trans h)
    exact ⟨_, hD j, ⟨(D.ι.app j).hom⟩, (hT' _ x).symm.trans hf⟩
  | succ n =>
    obtain ⟨y, hNy, hy⟩ := h
    have := (J.isFlasque n).preservesFilteredColimits
    obtain ⟨i, y, rfl⟩ : ∃ (i : I) (z : J.obj n (A' ⊗[A] D.diag.obj i)),
        J.map n (T (D.ι.app i)) z = y :=
      Concrete.isColimit_exists_rep _
        (isColimitOfPreserves (baseChange k A A' ⋙ J.X n) D.isColimit) y
    obtain ⟨j, f, hf⟩ := key (x := N • y) (by rw [map_nsmul, hNy])
    obtain ⟨l, g, hg⟩ := key (x := J.d n _ y - J.map (n + 1) includeLeft x)
      (by rw [map_sub, ← J.d_map, hT']; exact sub_eq_zero.2 hy)
    obtain ⟨m, a, b, hab⟩ := IsFiltered.span f g
    refine ⟨_, hD m, ⟨(D.ι.app m).hom⟩, J.map n (T (D.diag.map (f ≫ a))) y, ?_, ?_⟩
    · rw [← map_nsmul, D.diag.map_comp, hT, J.map_comp, hf, map_zero]
    · have h := congr_arg (J.map (n + 1) (T (D.diag.map b))) hg
      rw [map_zero, ← J.map_comp, ← hT, ← D.diag.map_comp, ← hab, map_sub, hT', sub_eq_zero] at h
      rw [J.d_map, h]

end StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Nontrivial algebras of finite type over an algebraically closed field have points. -/
theorem exists_algHom_of_finiteType (k E : Type*) [Field k] [IsAlgClosed k] [CommRing E]
    [Nontrivial E] [Algebra k E] [Algebra.FiniteType k E] : Nonempty (E →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal E
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (E ⧸ m)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (E ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m)⟩

/-- Domains of finite type over a perfect field are generically smooth. -/
theorem exists_smooth_away (k R : Type*) [Field k] [PerfectField k] [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] :
    ∃ f : R, f ≠ 0 ∧ Algebra.Smooth k (Localization.Away f) := by
  have : Algebra.FinitePresentation k R := .of_finiteType.1 inferInstance
  have : Algebra.EssFiniteType k (FractionRing R) := .comp k R (FractionRing R)
  have : Algebra.IsSmoothAt k (⊥ : Ideal R) := by
    have : IsFractionRing R (Localization.AtPrime (⊥ : Ideal R)) := by
      simpa [Ideal.primeCompl_bot] using
        Localization.isLocalization (M := (⊥ : Ideal R).primeCompl)
    exact .of_equiv
      ((FractionRing.algEquiv R (Localization.AtPrime (⊥ : Ideal R))).restrictScalars k)
  exact Algebra.IsSmoothAt.exists_notMem_smooth k (⊥ : Ideal R)

/-- **Rigidity**: extension of scalars from an algebraically closed field to another one does not
change the cohomology of roots of unity. -/
theorem isTorsionEquiv_includeLeft_of_field {k : Type u} [Field k] [IsAlgClosed k]
    (J : UnitsResolution.{u, v} k) {N : ℕ} (hN : (N : k) ≠ 0) (K D : Type u) [Field K]
    [IsAlgClosed K] [Algebra k K] [CommRing D] [Algebra k D] :
    J.IsTorsionEquiv N (includeLeft : D →ₐ[k] D ⊗[k] K) where
  injective n x hNx hx h := by
    have hK (A : CommAlgCat.{u} k) :
        ObjectProperty.ind.{u} (fun A : CommAlgCat.{u} k => Algebra.FiniteType k A) A :=
      ⟨ReducedPoints.FGSubalgebra A, inferInstance, inferInstance,
        ⟨_, _, ReducedPoints.isColimitCocone A⟩, ReducedPoints.finiteType_diagram A⟩
    obtain ⟨E, hE, ⟨f⟩, h⟩ := J.exists_isTorsionBoundary_of_ind (hK _) h
    have : Algebra.FiniteType k E := hE
    have : Nontrivial E := f.toRingHom.domain_nontrivial
    obtain ⟨η⟩ := exists_algHom_of_finiteType k E
    have h := h.map (Algebra.TensorProduct.lift (AlgHom.id k D) ((Algebra.ofId k D).comp η)
      fun _ _ => .all _ _)
    rwa [← J.map_comp, Algebra.TensorProduct.lift_comp_includeLeft, J.map_id] at h
  surjective n y hNy hy := by
    obtain ⟨R, x, hR, hNx, hx, rfl⟩ := exists_subalgebra_torsion_cocycle J.toFlasqueComplex hNy hy
    have := R.fg_iff_finiteType.1 hR
    obtain ⟨f, hf, _⟩ := exists_smooth_away k R
    let R' := Localization.Away f
    have hfK : IsUnit (algebraMap R K f) := .mk0 _ (by simpa using hf)
    let : Algebra R' K := (IsLocalization.Away.lift (S := R') f hfK).toAlgebra
    have : IsScalarTower R R' K :=
      .of_algebraMap_eq fun r => (IsLocalization.Away.lift_eq f hfK r).symm
    have : IsScalarTower k R' K := .to₁₃₄ k R R' K
    have : Nontrivial R' := (algebraMap R' K).domain_nontrivial
    obtain ⟨η⟩ := exists_algHom_of_finiteType k R'
    have := RingHom.ker_isPrime η.toRingHom
    obtain ⟨S, _, _, hS, -⟩ := exists_isStrictLocalization (RingHom.ker η.toRingHom)
    have := hS.isLocalRing
    have := hS.hasEtaleSections
    have := weaklyEtale_of_ind_etaleAlgebras hS.ind_etaleAlgebras
    let : Algebra k S := ((algebraMap R' S).comp (algebraMap k R')).toAlgebra
    have : IsScalarTower k R' S := .of_algebraMap_eq' rfl
    obtain ⟨w, hNw, hw, h⟩ := (isTorsionEquiv_includeLeft_of_isLocalHom J hN D R' S).surjective n
      (J.map n (Algebra.TensorProduct.map (AlgHom.id k D) ((IsScalarTower.toAlgHom k R' S).comp
        (IsScalarTower.toAlgHom k R R'))) x)
      (by rw [← map_nsmul, hNx, map_zero]) (by rw [J.d_map, hx, map_zero])
    have hK : Function.Injective (algebraMap R' K) :=
      (IsLocalization.lift_injective_iff _).2 fun a b =>
        (IsLocalization.injective R' (powers_le_nonZeroDivisors_of_noZeroDivisors hf)).eq_iff.trans
          (FaithfulSMul.algebraMap_injective R K).eq_iff.symm
    have : Nontrivial (K ⊗[R'] S) :=
      (Algebra.TensorProduct.includeRight_injective (A := K) (B := S) hK).nontrivial
    have : Module.Free K (K ⊗[R'] S) := Module.Free.of_divisionRing K _
    have : Module.FaithfullyFlat K (K ⊗[R'] S) := inferInstance
    obtain ⟨g⟩ := WeaklyEtale.nonempty_algHom K (K ⊗[R'] S)
    let s : S →ₐ[R'] K := (g.restrictScalars R').comp includeRight
    refine ⟨w, hNw, hw, ?_⟩
    have h' := h.map (Algebra.TensorProduct.map (AlgHom.id k D) (s.restrictScalars k))
    have h₁ : (s.restrictScalars k).comp ((IsScalarTower.toAlgHom k R' S).comp
        (IsScalarTower.toAlgHom k R R')) = R.val := AlgHom.ext fun r => by
      refine (s.commutes (algebraMap R R' r)).trans ?_
      exact (IsScalarTower.algebraMap_apply R R' K r).symm
    rwa [map_sub, ← J.map_comp, ← J.map_comp, ← Algebra.TensorProduct.map_comp, h₁,
      AlgHom.id_comp, Algebra.TensorProduct.map_comp_includeLeft, AlgHom.comp_id] at h'

/-- **Rigidity** for algebras over an algebraically closed field `K`. -/
theorem isTorsionEquiv_includeRight_of_field {k : Type u} [CommRing k]
    (J : UnitsResolution.{u, v} k) {K : Type u} [Field K] [IsAlgClosed K] [Algebra k K] {N : ℕ}
    (hN : (N : K) ≠ 0) (K' D : Type u) [Field K'] [IsAlgClosed K'] [Algebra K K'] [Algebra k K']
    [IsScalarTower k K K'] [CommRing D] [Algebra K D] [Algebra k D] [IsScalarTower k K D] :
    J.IsTorsionEquiv N ((includeRight : D →ₐ[K] K' ⊗[K] D).restrictScalars k) := by
  have h := (FlasqueComplex.isTorsionEquiv_algEquiv (Algebra.TensorProduct.comm K D K')).comp
    (isTorsionEquiv_includeLeft_of_field (J.restrictScalars K) hN K' D)
  rw [show (Algebra.TensorProduct.comm K D K').toAlgHom.comp includeLeft = includeRight from
    AlgHom.ext fun d => by simp] at h
  exact FlasqueComplex.isTorsionEquiv_restrictScalars_iff.1 h

end ComparisonTheorems.GeometricCanonicalBasis
