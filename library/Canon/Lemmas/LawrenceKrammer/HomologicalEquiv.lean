import Canon.Lemmas.Braid.DiscMotion.BraidGroupHom
import Canon.Lemmas.Braid.Homological.Leray.FreeRank
import Canon.Lemmas.Braid.Homological.Rel.KrammerCell
import Canon.Lemmas.LawrenceKrammer.KrammerBasis
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Modules isomorphic to the homological Lawrence–Krammer representation

Let `F` be a field over the ring `Λ = ℤ[q^{±1}, t^{±1}]` into which `Λ` embeds. A representation of
Artin's braid group on a vector space over `F` of dimension `n (n - 1) / 2` that has a non-zero
Krammer vector, with the images of `q` and `t` as parameters, is isomorphic to the extension of
scalars to `F` of the homological Lawrence–Krammer representation
(`LawrenceKrammer.KrammerVector.exists_equiv_coverHomology`). The field `F` need not be the field
of fractions of `Λ`: this is the form in which the homological representation is identified with
representations defined over larger fields, such as those of quantum groups.
-/

open TensorProduct

namespace LawrenceKrammer

/-- In a field into which the ring of Laurent polynomials embeds, some valuation has valuation one
at `q` and less than one at `t`. -/
theorem exists_valuationSubring_of_injective {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    (hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)) :
    ∃ A : ValuationSubring F,
      A.valuation (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)))) = 1 ∧
      A.valuation (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) < 1 := by
  let φ : MvPolynomial (Fin 2) ℤ →+* F :=
    (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F).comp
      (MvPolynomial.eval₂Hom (Int.castRingHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
        ![MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
          MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))])
  let _ : Algebra (MvPolynomial (Fin 2) ℤ) F := φ.toAlgebra
  have hφ : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ) F) :=
    hinj.comp eval₂Hom_of_injective
  have : (RingHom.ker (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ))).IsPrime := RingHom.ker_isPrime _
  obtain ⟨A, hlt, heq⟩ := exists_valuationSubring_of_isPrime hφ
    (RingHom.ker (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)))
  have h0 := heq (MvPolynomial.X 0) (by simp [RingHom.mem_ker])
  have h1 := hlt (MvPolynomial.X 1) (by simp [RingHom.mem_ker])
  rw [RingHom.algebraMap_toAlgebra] at h0 h1
  simp only [φ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero,
    Matrix.cons_val_one] at h0 h1
  exact ⟨A, h0, h1⟩

namespace KrammerVector

variable {n : ℕ} {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
  {W : Type*} [AddCommGroup W] [Module F W]

/-- A basis of the homology with coefficients in any field over the Laurent polynomials, in which
the half twists have the Lawrence–Krammer matrices. -/
theorem exists_basis_coverHomology
    (hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F)) :
    ∃ v : Module.Basis (Pair n) F
        (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
          Braid.coverHomology (Braid.standardPunctures n) 2),
      ∀ i : Fin (n - 1),
        LinearMap.toMatrix v v ((Braid.coverHomologyRep (Braid.standardPunctures n) 2
            (QuotientGroup.mk (Braid.halfTwist n i))).val.baseChange F) =
          genMatrix
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
            (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i := by
  obtain ⟨v, hv⟩ : ∃ v : Module.Basis (Pair n)
      (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
      (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))
        ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
          Braid.coverHomology (Braid.standardPunctures n) 2),
      ∀ i : Fin (n - 1),
        LinearMap.toMatrix v v ((Braid.coverHomologyRep (Braid.standardPunctures n) 2
            (QuotientGroup.mk (Braid.halfTwist n i))).val.baseChange
              (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))) =
          genMatrix
            (algebraMap _ _
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
            (algebraMap _ _
              (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i := by
    obtain ⟨hfree, hrank⟩ := Braid.Leray.free_rank_coverHomology_standardPunctures n
    rcases Nat.lt_or_ge n 2 with h1 | h2
    · exact Braid.exists_basis_toMatrix_halfTwist_eq_of_le_one 2 _ (by omega) hrank
    · obtain ⟨f, -, hσ⟩ := Braid.exists_braidGroup_hom_surjective n
      obtain ⟨y, hy, h⟩ := Braid.LKCover.exists_krammerVector_standard
        (FractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)))) h2 f hσ
      exact Braid.exists_basis_toMatrix_halfTwist_eq f hrank hσ hy h
  let Λ := MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))
  let K := FractionRing Λ
  let ψ : K →+* F := IsFractionRing.lift hinj
  let _ : Algebra K F := ψ.toAlgebra
  have : IsScalarTower Λ K F :=
    IsScalarTower.of_algebraMap_eq fun x => (IsFractionRing.lift_algebraMap hinj x).symm
  let H := Braid.coverHomology (Braid.standardPunctures n) 2
  let e := AlgebraTensorModule.cancelBaseChange Λ K F F H
  refine ⟨(v.baseChange F).map e, fun i => ?_⟩
  set g := (Braid.coverHomologyRep (Braid.standardPunctures n) 2
      (QuotientGroup.mk (Braid.halfTwist n i))).val with hg
  have he : ∀ z, e (((g.baseChange K).baseChange F) z) = g.baseChange F (e z) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul d h =>
        simp only [e, LinearMap.baseChange_tmul]
        rw [AlgebraTensorModule.cancelBaseChange_tmul, AlgebraTensorModule.cancelBaseChange_tmul,
          LinearMap.baseChange_tmul]
      | add w w' hw hw' => simp only [TensorProduct.tmul_add, map_add, hw, hw']
    | add z z' hz hz' => simp only [map_add, hz, hz']
  have h : LinearMap.toMatrix ((v.baseChange F).map e) ((v.baseChange F).map e) (g.baseChange F) =
      LinearMap.toMatrix (v.baseChange F) (v.baseChange F) ((g.baseChange K).baseChange F) := by
    ext a b
    simp [LinearMap.toMatrix_apply, ← he]
  have hbc : LinearMap.toMatrix (v.baseChange F) (v.baseChange F) ((g.baseChange K).baseChange F) =
      (LinearMap.toMatrix v v (g.baseChange K)).map (algebraMap K F) := by
    ext a b
    simp only [LinearMap.toMatrix_apply, Matrix.map_apply, Module.Basis.baseChange_apply]
    erw [LinearMap.baseChange_tmul, Module.Basis.baseChange_repr_tmul]
    exact (Algebra.algebraMap_eq_smul_one _).symm
  rw [h, hbc, hv i, genMatrix_map, ← IsScalarTower.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- **The universal property of the homological representation.** A representation of Artin's
braid group on a space of dimension `n (n - 1) / 2` with a non-zero Krammer vector is isomorphic,
over any field into which the Laurent polynomials embed, to the homological Lawrence–Krammer
representation, pulled back along a homomorphism that sends each Artin generator to the class of
its half twist. -/
theorem exists_equiv_coverHomology [Module.Finite F W]
    (hinj : Function.Injective (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F))
    (f : Braid.BraidGroup n →* Braid.DiscBraidGroup (Braid.standardPunctures n))
    (hf : ∀ i, f (Braid.BraidGroup.σ i) = QuotientGroup.mk (Braid.halfTwist n i))
    (ρ : Braid.BraidGroup n →* (Module.End F W)ˣ) {S : ℕ → (Module.End F W)ˣ}
    (hS : ∀ i : Fin (n - 1), S i = ρ (Braid.BraidGroup.σ i)) {y : W} (hy : y ≠ 0)
    (h : KrammerVector
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) S y n)
    (hW : Module.finrank F W = Fintype.card (Pair n)) :
    ∃ Φ : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))]
          Braid.coverHomology (Braid.standardPunctures n) 2 ≃ₗ[F] W,
      ∀ (g : Braid.BraidGroup n) (x),
        Φ ((Braid.coverHomologyRep (Braid.standardPunctures n) 2 (f g)).val.baseChange F x) =
          (ρ g).val (Φ x) := by
  obtain ⟨A, hq, ht⟩ := exists_valuationSubring_of_injective hinj
  have ht0 : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) ≠ 0 :=
    (((Group.isUnit _).map _).map _).ne_zero
  obtain ⟨b, -, hb⟩ := h.exists_basis_toMatrix_eq A hq ht ht0 hy hW
  obtain ⟨v, hv⟩ := exists_basis_coverHomology (n := n) hinj
  refine ⟨v.equiv b (Equiv.refl _), fun g => ?_⟩
  let α : Braid.BraidGroup n →* (Module.End F W)ˣ :=
    (Units.map (LinearEquiv.conjRingEquiv (v.equiv b (Equiv.refl _))).toMonoidHom).comp
      ((Braid.coverHomologyRepBaseChange (Braid.standardPunctures n) 2 F).comp f)
  have key : α = ρ := by
    refine Braid.BraidGroup.hom_ext fun i => Units.ext ?_
    apply (LinearMap.toMatrix b b).injective
    rw [← hS i, hb i, ← hv i, ← hf i]
    ext a c
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    show b.repr (v.equiv b (Equiv.refl _) (LinearMap.baseChange F
      (Braid.coverHomologyRep (Braid.standardPunctures n) 2 (f (Braid.BraidGroup.σ i))).val
      ((v.equiv b (Equiv.refl _)).symm (b c)))) a = _
    simp [Module.Basis.equiv]
  intro x
  have hx := LinearMap.congr_fun (congrArg Units.val (DFunLike.congr_fun key g))
    (v.equiv b (Equiv.refl _) x)
  change v.equiv b (Equiv.refl _) (LinearMap.baseChange F
      (Braid.coverHomologyRep (Braid.standardPunctures n) 2 (f g)).val
      ((v.equiv b (Equiv.refl _)).symm (v.equiv b (Equiv.refl _) x))) = _ at hx
  rwa [LinearEquiv.symm_apply_apply] at hx

end KrammerVector

end LawrenceKrammer
