import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ParabolicReduction
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionSections

/-!
# Nilpotency by reductions to parabolic subgroups

A horizontal coadjoint section of a bundle with connection over a field is nilpotent exactly when,
over an extension of the field, it restricts to zero on a compatible reduction to a parabolic
subgroup.  For `GL₂` the functional of the entry below the diagonal is nonzero, nilpotent and
zero on the Lie algebra of the upper triangular Borel subgroup.

## Main results

* `LanglandsTheory.isNilpotentSection_iff_exists_reductionSections_eq_zero`
* `LanglandsTheory.exists_functional_zero_on_borel_glTwo`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra TensorProduct
open ClassicalLanglands hiding associatedBundle
open LanglandsSpectral

namespace LanglandsTheory

/-- **Nilpotency is vanishing on a reduction to a parabolic subgroup.** -/
theorem isNilpotentSection_iff_exists_reductionSections_eq_zero {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H)) :
    A.IsNilpotentSection s ↔
      ∃ (B : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
        (_ : IsField B.toBunPoint.algebra) (m : A ⟶ B) (H' : Type u) (_ : CommRing H')
        (_ : HopfAlgebra k H') (_ : Algebra.FiniteType k H') (π : H →ₐc[k] H'), IsParabolic π ∧
        ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
            (X ⊗ (algSpec (CommRingCat.of k)).obj (op B.toBunPoint.algebra)))
          (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q B.toBunPoint.torsor)
          (hc : w.IsCompatible c' B.connection),
          reductionSections B c' w hc ⟨_, pullbackSection_mem_horizontalSections m _ s⟩ = 0 := by
  refine ⟨fun hs => ?_, ?_⟩
  · obtain ⟨B, hB, m, H', i₁, i₂, π, hπ, Q, c', w, hc, hzero⟩ :=
      exists_parabolic_reduction_extension hH A hA s hs
    have : Algebra.FiniteType k H' := .of_surjective (π : H →ₐ[k] H') hπ.1
    exact ⟨B, hB, m, H', i₁, i₂, inferInstance, π, hπ, Q, c', w, hc,
      (reductionSections_eq_zero_iff B c' w hc _).2 hzero⟩
  · rintro ⟨B, hB, m, H', _, _, _, π, hπ, Q, c', w, hc, hzero⟩
    exact isNilpotentSection_of_pullback hA hB m s _ rfl
      (isNilpotentSection_of_reductionSections_eq_zero B c' w hc hH hπ hzero)

section GLTwo

open HopfAlgebra.GLTwoBorelTorus HopfPoint WithConv
open scoped TensorProduct

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

/-- The functional of the entry below the diagonal. -/
abbrev lowerForm : Module.Dual k (PointDerivation k (G k)) :=
  LinearMap.applyₗ ((1 : k) ⊗ₜ[k] GLTwo.x 1 0) ∘ₗ PointDerivation.toForm k (G k)

/-- The entry below the diagonal is nilpotent: a point of the torus doubles it. -/
theorem isNilpotentCoadjoint_lowerForm :
    IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] lowerForm k) := by
  intro n hn f hf hinv
  let s : Multiplicative (ℤ × ℤ) →* k :=
    { toFun := fun p => (2 : k) ^ p.toAdd.2
      map_one' := by simp
      map_mul' := fun p q => by simp [zpow_add₀ (two_ne_zero (α := k))] }
  let g : WithConv (G k →ₐ[k] k) := toConv ((glTwo k).torusPoint s)
  let v := coadjointValue ((1 : k) ⊗ₜ[k] lowerForm k)
  have hv : v ∘ₗ lieAdjointRepresentation k (G k) g = (2 : k) • v := LinearMap.ext fun ξ => by
    change entry 1 0 (lieAdjointRepresentation k (G k) g ξ) • (1 : k) =
      (2 : k) * (entry 1 0 ξ • (1 : k))
    simp only [smul_eq_mul, mul_one]
    rw [lieAdjointRepresentation_apply, entry_adjoint]
    simp [s, e]
  have h : (SymmetricAlgebra.lift v).comp (adjointOnPolynomials g) =
      SymmetricAlgebra.lift (v ∘ₗ lieAdjointRepresentation k (G k) g) :=
    SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp [adjointOnPolynomials])
  have h' := congrArg (fun φ : SymmetricAlgebra k (PointDerivation k (G k)) →ₐ[k] k => φ f) h
  simp only [AlgHom.comp_apply, adjointOnPolynomials_eq_self hinv g, hv,
    SymmetricAlgebra.lift_smul_of_mem_range_ι_pow (2 : k) v hf, smul_eq_mul] at h'
  have h2 : (2 : k) ^ n ≠ 1 := by
    have : (2 ^ n : ℕ) ≠ 1 := (Nat.one_lt_two_pow hn.ne').ne'
    exact_mod_cast this
  have h0 : ((2 : k) ^ n - 1) * SymmetricAlgebra.lift v f = 0 := by
    rw [sub_mul, one_mul, ← h', sub_self]
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 h2)

/-- **A nonzero nilpotent functional of `GL₂` that is zero on a Borel subgroup.** -/
theorem exists_functional_zero_on_borel_glTwo :
    ∃ φ : Module.Dual k (PointDerivation k (G k)), φ ≠ 0 ∧
      IsNilpotentCoadjoint ((1 : k) ⊗ₜ[k] φ) ∧
      ∃ (H' : Type) (_ : CommRing H') (_ : HopfAlgebra k H') (π : G k →ₐc[k] H'),
        IsParabolic π ∧ RingHom.ker (π : G k →ₐ[k] H') = (glTwo k).borel ∧
          ∀ ξ : PointDerivation k H', φ (PointDerivation.map π ξ) = 0 := by
  refine ⟨lowerForm k, fun h => ?_, isNilpotentCoadjoint_lowerForm k, ?_⟩
  · have h1 := LinearMap.congr_fun h (unitTangent 1 0)
    change entry 1 0 (unitTangent (k := k) 1 0) = 0 at h1
    simp [entry_unitTangent] at h1
  have : ((glTwo k).borel).IsHopfIdeal k := (glTwo k).isBorel.1.1.1
  refine ⟨_, inferInstance, inferInstance, Bialgebra.Quotient.mkBialgHom (glTwo k).borel,
    ⟨Ideal.Quotient.mk_surjective, _, (glTwo k).isBorel, (Ideal.mk_ker).le⟩, Ideal.mk_ker,
    fun ξ => ?_⟩
  have hx : Bialgebra.Quotient.mkBialgHom (R := k) (glTwo k).borel
      ((1 : k) ⊗ₜ[k] GLTwo.x 1 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span rfl))
  change PointDerivation.toForm k _ ξ (Bialgebra.Quotient.mkBialgHom (R := k) (glTwo k).borel
    ((1 : k) ⊗ₜ[k] GLTwo.x 1 0)) = 0
  rw [hx, map_zero]

end GLTwo

end LanglandsTheory

end
