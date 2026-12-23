/-
Reductions of positive degree to parabolic subgroups.
-/
import Canon.Lemmas.AffineGroup.AdjointDeterminant.Reductive
import Canon.Lemmas.FurtherNotions.Ramanathan.PointReduction
import Canon.Lemmas.FurtherNotions.Ramanathan.TorsorPoint
import Canon.Lemmas.FurtherNotions.Semistable.DestabilisingRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.ChartFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.TrivialCocycles

/-!
# Reductions of positive degree

Let `E` be a bundle under a connected reductive group on a smooth projective curve over an
algebraically closed field of characteristic zero.  If the adjoint bundle of `E` has a subbundle of
positive degree, then `E` has a reduction to a parabolic subgroup whose adjoint bundle is such a
subbundle.

## Main results

* `FurtherNotions.Ramanathan.exists_reduction_of_algHom`
* `FurtherNotions.Ramanathan.exists_reduction_of_subalgebra`
* `FurtherNotions.Ramanathan.exists_reduction_of_bundleDegree_pos`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry CurveField HopfAlgebra Module TensorProduct
open ClassicalLanglands.BunG ClassicalLanglands.Picard
open LanglandsSpectral (TorsorMapAlong)
open SatakeTheory.CoarseFunctor SatakeTheory.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

/-- The functions on a chart of a curve do not form a field. -/
theorem ClassicalLanglands.Picard.TwoChartCurve.not_isField₀ {k : Type u} [Field k]
    (C : TwoChartCurve k) : ¬ IsField C.A₀ := fun h ↦ by
  let _ := (Polynomial.aeval C.t : Polynomial k →ₐ[k] C.A₀).toRingHom.toAlgebra
  have : Module.Finite (Polynomial k) C.A₀ := C.finite₀
  refine Polynomial.not_isField k (isField_of_isIntegral_of_isField (S := C.A₀) ?_ h)
  exact transcendental_iff_injective.1 C.transcendental₀

namespace FurtherNotions.Ramanathan

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- A connected reductive group has a representation with a non-degenerate trace form. -/
theorem exists_forall_trace_eq_zero (hH : IsReductive k H) : ∃ M : FDComod.{u, u} k H,
    ∀ x, (∀ y, LinearMap.trace k M (M.lieAction x * M.lieAction y) = 0) → x = 0 := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  exact ⟨M, fun x hx ↦ hH.eq_zero_of_forall_traceForm hφ hM
    (fun ξ ↦ hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax) hx⟩

variable {K F Λ : Type u} [Field K] [Algebra k K] [IsAlgClosed K] [Field F] [Algebra k F]
  [Algebra K F] [IsScalarTower k K F] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {C : TwoChartCurve k} [IsDedekindDomain (K ⊗[k] C.A₀)] [IsDedekindDomain (K ⊗[k] C.A₁)]

/-- **Reductions at a point of the torsor.** Every point of a bundle over the field of functions is
a point of a reduction to any given parabolic subgroup. -/
theorem exists_reduction_of_algHom (hH : IsReductive k H) (P : BorelTorus k H Λ) (l : Λ →+ ℤ)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ)
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {i : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of K)).asOver (Spec (.of k))} [IsOpenImmersion i.left]
    {q₀ : (Spec (.of T.P₀)).asOver (Spec (.of k)) ⟶ E.tot}
    (hq₀ : q₀ ≫ E.proj = algHomEquivSpec (IsScalarTower.toAlgHom k (K ⊗[k] C.A₀) T.P₀) ≫ i)
    (p : (T.generic ψ).A →ₐ[F] F) :
    ∃ (Z : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction P.torus) l))).asOver
        (Spec (.of k))) (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction P.torus) l)) Z E)
      (z : (Spec (.of F)).asOver (Spec (.of k)) ⟶ Z.tot),
      z ≫ w.hom = algHomEquivSpec ((p.restrictScalars k).comp (T.genericHom₀ ψ).toAlgHom) ≫ q₀ := by
  let φ := (ψ.comp (C.res₀ K)).restrictScalars k
  let _ : Algebra (K ⊗[k] C.A₀) F := φ.toRingHom.toAlgebra
  have : IsScalarTower k (K ⊗[k] C.A₀) F := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have hφ : Function.Injective φ := hψ.injective.comp (C.res₀_injective K)
  have : FaithfulSMul (K ⊗[k] C.A₀) F := (faithfulSMul_iff_algebraMap_injective _ F).2 hφ
  have : IsFractionRing (K ⊗[k] C.A₀) F := .of_field _ F hψ.exists_eq_div₀
  let p₀ : T.P₀.A →ₐ[K ⊗[k] C.A₀] F :=
    { (p.restrictScalars k).comp (T.genericHom₀ ψ).toAlgHom with
      commutes' := fun a ↦ (congrArg p ((T.genericHom₀ ψ).map_algebraMap a)).trans (p.commutes _) }
  have : Algebra.FinitePresentation k H := .of_finiteType.1 ‹_›
  have := T.P₀.isTorsor.finitePresentation
  have hA : ¬ IsField (K ⊗[k] C.A₀) := (C.baseChange K).not_isField₀
  exact exists_reduction_of_point hH P l hA hq₀ p₀

/-- **Reductions given by Lie subalgebras.** Let `q` be a Lie subalgebra of the fibre of the adjoint
bundle at the generic point, read in the Lie algebra of the group at a point `p`, such that the
elements orthogonal to `q` for a trace form lie in `q` and are nilpotent.  Then `q` is the fibre of
the adjoint bundle of a reduction to a parabolic subgroup. -/
theorem exists_reduction_of_subalgebra (hH : IsReductive k H) (P : BorelTorus k H Λ)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ)
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {i : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of K)).asOver (Spec (.of k))} [IsOpenImmersion i.left]
    {q₀ : (Spec (.of T.P₀)).asOver (Spec (.of k)) ⟶ E.tot}
    (hq₀ : q₀ ≫ E.proj = algHomEquivSpec (IsScalarTower.toAlgHom k (K ⊗[k] C.A₀) T.P₀) ≫ i) {d : ℕ}
    (b : Basis (Fin d) k (PointDerivation k H)) (p : (T.generic ψ).A →ₐ[F] F) {V : Type*}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {f : F ⊗[k] PointDerivation k H →ₗ⁅F⁆ Module.End F V}
    (hf : ∀ x, (∀ y, LinearMap.trace F V (f x * f y) = 0) → x = 0)
    {q : LieSubalgebra F (F ⊗[k] PointDerivation k H)}
    (hq : ∀ x, (∀ y ∈ q, LinearMap.trace F V (f x * f y) = 0) → x ∈ q ∧ IsNilpotent (f x)) :
    ∃ (l : Λ →+ ℤ)
      (Z : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction P.torus) l))).asOver
        (Spec (.of k))) (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction P.torus) l)) Z E)
      (p' : (T.generic ψ).A →ₐ[F] F) (z : (Spec (.of F)).asOver (Spec (.of k)) ⟶ Z.tot),
      z ≫ w.hom = algHomEquivSpec ((p'.restrictScalars k).comp (T.genericHom₀ ψ).toAlgHom) ≫ q₀ ∧
      ∀ a, (T.generic ψ).lieValue p b a ∈ q ↔ (T.generic ψ).lieValue p' b a ∈ LinearMap.range
        ((PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
          (attractorIdeal (innerAction P.torus) l))).toLinearMap.baseChange F) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := hψ.isCurveField
  obtain ⟨p', l, hl⟩ := (T.generic ψ).exists_lieValue_mem_iff p b hH P hf hq
  obtain ⟨Z, w, z, hz⟩ := exists_reduction_of_algHom hH P l hψ hq₀ p'
  exact ⟨l, Z, w, p', z, hz, hl⟩

/-- **Reductions of positive degree.** If the adjoint bundle of a bundle on a curve has a subbundle
of positive degree, then it has one that comes from a reduction to a parabolic subgroup, namely
that of the sections with values in the Lie algebra of this subgroup. -/
theorem exists_reduction_of_bundleDegree_pos (hH : IsReductive k H) (P : BorelTorus k H Λ)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {T : TwoChartTorsor H C K} {ψ : K ⊗[k] C.A →ₐ[K] F} (hψ : TwoChartCurve.IsFunctionField ψ)
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of K)).asOver (Spec (.of k)))}
    {i : (Spec (.of (K ⊗[k] C.A₀))).asOver (Spec (.of k)) ⟶
      X ⊗ (Spec (.of K)).asOver (Spec (.of k))} [IsOpenImmersion i.left]
    {q₀ : (Spec (.of T.P₀)).asOver (Spec (.of k)) ⟶ E.tot}
    (hq₀ : q₀ ≫ E.proj = algHomEquivSpec (IsScalarTower.toAlgHom k (K ⊗[k] C.A₀) T.P₀) ≫ i) {d : ℕ}
    (b : Basis (Fin d) k (PointDerivation k H)) {W₀ : Submodule F (T.Fibre ψ (adjointCoeff b))}
    (h₀ : 0 < bundleDegree (restrict (T.lattice ψ (adjointCoeff b)) W₀)) :
    ∃ (l : Λ →+ ℤ)
      (Z : SchemeTorsor ((Spec (.of (H ⧸ attractorIdeal (innerAction P.torus) l))).asOver
        (Spec (.of k))) (X ⊗ (Spec (.of K)).asOver (Spec (.of k))))
      (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction P.torus) l)) Z E)
      (p : (T.generic ψ).A →ₐ[F] F) (z : (Spec (.of F)).asOver (Spec (.of k)) ⟶ Z.tot)
      (W : Submodule F (T.Fibre ψ (adjointCoeff b))),
      z ≫ w.hom = algHomEquivSpec ((p.restrictScalars k).comp (T.genericHom₀ ψ).toAlgHom) ≫ q₀ ∧
      (∀ a, a ∈ W ↔ (T.generic ψ).lieValue p b a ∈ LinearMap.range
        ((PointDerivation.map (Bialgebra.Quotient.mkBialgHom (R := k)
          (attractorIdeal (innerAction P.torus) l))).toLinearMap.baseChange F)) ∧
      0 < bundleDegree (restrict (T.lattice ψ (adjointCoeff b)) W) := by
  have := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have := hψ.isCurveField
  obtain ⟨M, hM⟩ := exists_forall_trace_eq_zero hH
  -- the torsor has a point over the function field
  obtain ⟨p⟩ := CurveTorsor.exists_algHom_of_forall_cocycle (K := F) (T.generic ψ).isTorsor
    fun _ S hS hc h1 ↦ exists_mul_comp_eq K hH S hS hc h1
  have hdet : (Matrix.of (adjointCoeff b)).det = 1 := by
    have h1 : Matrix.of (adjointCoeff b) = ((antipodeAlgHom k H).mapMatrix
        (Matrix.of (FDComod.coeff (adjointComodule k H) b))).transpose := rfl
    rw [h1, Matrix.det_transpose, ← AlgHom.map_det]
    exact (congrArg _ (hH.det_coeff_adjointComodule b)).trans (map_one _)
  obtain ⟨f, hf⟩ := LieHom.exists_baseChange M.lieAction F
  obtain ⟨q, W, hW, hdeg, hq⟩ :=
    FurtherNotions.Semistable.exists_destabilising_subalgebra hψ p b hdet hM hf h₀
  obtain ⟨l, Z, w, p', z, hz, hl⟩ := exists_reduction_of_subalgebra hH P hψ hq₀ b p (f := f)
    (fun x hx ↦ by
      have h := LieHom.mem_span_of_forall_trace_eq_zero hf (W := Set.univ) fun y _ ↦ hx (1 ⊗ₜ y)
      refine (Submodule.mem_bot F).1 (Submodule.span_le.2 ?_ h)
      rintro _ ⟨z, hz, rfl⟩
      exact (congrArg _ (hM z fun y ↦ hz y trivial)).trans (tmul_zero _ _)) hq
  exact ⟨l, Z, w, p', z, W, hz, fun a ↦ (hW a).trans (hl a), hdeg⟩

end FurtherNotions.Ramanathan
