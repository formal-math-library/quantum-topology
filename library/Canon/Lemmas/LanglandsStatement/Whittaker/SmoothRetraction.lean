import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame.Coordinates
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Smooth.Kaehler

/-!
# Smooth algebras are retracts of algebras étale over polynomial algebras

Let `C` be smooth over `A` with generators `x₁, …, x_N`.  Their differentials give a split
surjection `C^N → Ω[C⁄A]` with kernel `K`.  In the symmetric algebra `T` of `K`, with `wᵢ` the
projection of the `i`-th unit vector to `K`, the differentials of the `xᵢ + wᵢ` are a basis
along the zero section, so `T` becomes étale over `A[z₁, …, z_N]` once an element that is `1` on
the zero section is inverted, and the zero section makes `C` a retract of the result.

## Main results

* `Algebra.FormallyEtale.of_bijective_mapBaseChange`: formal étaleness from differentials.
* `Algebra.Smooth.exists_etale_retraction`: the retraction.
* `DerivedGeometry.exists_coordinateSystem_retraction`: over a base ring, one with coordinates.
-/

noncomputable section

universe u

open KaehlerDifferential MvPolynomial TensorProduct

namespace Algebra

/-- A map out of `S` into a formally smooth `R`-algebra that is bijective on differentials over
`R` is formally étale. -/
theorem FormallyEtale.of_bijective_mapBaseChange (R S T : Type u) [CommRing R] [CommRing S]
    [CommRing T] [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [FormallySmooth R T] (h : Function.Bijective (mapBaseChange R S T)) : FormallyEtale S T := by
  refine ⟨subsingleton_of_forall_eq 0 fun ω => ?_, subsingleton_of_forall_eq 0 fun c => ?_⟩
  · obtain ⟨ω', rfl⟩ := KaehlerDifferential.map_surjective R S T ω
    exact (exact_mapBaseChange_map R S T ω').2 (h.2 ω')
  · have hδ : H1Cotangent.δ R S T c = 0 :=
      h.1 (((H1Cotangent.exact_δ_mapBaseChange R S T).apply_apply_eq_zero c).trans
        (map_zero _).symm)
    obtain ⟨c', rfl⟩ := (H1Cotangent.exact_map_δ R S T c).1 hδ
    rw [Subsingleton.elim c' 0, map_zero]

variable {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] {N : ℕ}

/-- Differentials of a quotient of a polynomial algebra are spanned by those of the variables. -/
theorem surjective_linearCombination_D_of_surjective {f : MvPolynomial (Fin N) A →ₐ[A] C}
    (hf : Function.Surjective f) :
    Function.Surjective (Fintype.linearCombination C fun j => D A C (f (X j))) := by
  refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
  rw [← KaehlerDifferential.span_range_derivation A C, Submodule.span_le]
  rintro _ ⟨c, rfl⟩
  obtain ⟨q, rfl⟩ := hf c
  induction q using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add q q' hq hq' => simpa using Submodule.add_mem _ hq hq'
  | mul_X q j hq =>
    simp only [map_mul, Derivation.leibniz, SetLike.mem_coe]
    exact add_mem (Submodule.smul_mem _ _ ⟨Pi.single j 1, by simp⟩) (Submodule.smul_mem _ _ hq)

variable [Smooth A C]

/-- **The normal space of generators.** Generators of a smooth algebra extend to coordinates of a
vector bundle over it, up to first order along the zero section. -/
theorem exists_normal_space (f : MvPolynomial (Fin N) A →ₐ[A] C) (hf : Function.Surjective f) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra A T) (_ : Algebra C T) (_ : IsScalarTower A C T)
      (_ : Smooth A T) (r : T →ₐ[C] C) (φ : MvPolynomial (Fin N) A →ₐ[A] T)
      (δ : T →ₗ[A] (Fin N → C)), (∀ t t', δ (t * t') = r t • δ t' + r t' • δ t) ∧
        (∀ j, δ (φ (X j)) = Pi.single j 1) ∧
        ∀ M : Submodule T Ω[T⁄A], (∀ j, D A T (φ (X j)) ∈ M) →
          (∀ t : T, r t = 0 → ∀ ω : Ω[T⁄A], t • ω ∈ M) → M = ⊤ := by
  classical
  let p := Fintype.linearCombination C fun j => D A C (f (X j))
  have hp : Function.Surjective p := surjective_linearCombination_D_of_surjective hf
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  have hs' : ∀ ω, p (s ω) = ω := LinearMap.congr_fun hs
  let q : (Fin N → C) →ₗ[C] (Fin N → C) := LinearMap.id - s.comp p
  let Q : Fin N → Fin N → C := fun i => q (Pi.single i 1)
  have hpe : ∀ i, p (Pi.single i 1) = D A C (f (X i)) := fun i => by simp [p]
  have hpQ : ∀ i, p (Q i) = 0 := fun i => by simp [Q, q, map_sub, hs']
  have hQ : ∀ i, (∑ j, Q i j • Q j) = Q i := fun i => by
    have hqq : q (Q i) = Q i := by simp [q, hpQ]
    conv_rhs => rw [← hqq, pi_eq_sum_univ' (Q i)]
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun j _ => rfl
  let L : Fin N → MvPolynomial (Fin N) C := fun i => X i - ∑ j, Q i j • X j
  let J := Ideal.span (Set.range L)
  let T := MvPolynomial (Fin N) C ⧸ J
  let mk : MvPolynomial (Fin N) C →ₐ[C] T := Ideal.Quotient.mkₐ C J
  let w : Fin N → T := fun i => mk (X i)
  have hw : ∀ i, w i = ∑ j, Q i j • w j := fun i => by
    have h : mk (L i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Set.mem_range_self i))
    simpa [L, w, sub_eq_zero] using h
  let σ₀ : MvPolynomial (Fin N) C →ₐ[C] MvPolynomial (Fin N) C :=
    aeval fun i => ∑ j, Q i j • X j
  have hσ₀ : J ≤ RingHom.ker σ₀ := by
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [L, σ₀, SetLike.mem_coe, RingHom.mem_ker, map_sub, map_sum, map_smul, aeval_X,
      sub_eq_zero, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • X l) (by simpa using (congrFun (hQ i) l).symm)
  let σ : T →ₐ[C] MvPolynomial (Fin N) C := Ideal.Quotient.liftₐ J σ₀ fun a ha => hσ₀ ha
  have hσw : ∀ i, σ (w i) = ∑ j, Q i j • X j := fun i => aeval_X (R := C) _ i
  have hσ : mk.comp σ = AlgHom.id C T := Ideal.Quotient.algHom_ext (R₁ := C)
    (MvPolynomial.algHom_ext fun i => by
      show mk (σ (w i)) = w i
      rw [hσw, map_sum, hw i]
      simp [w])
  have : FormallySmooth C T := FormallySmooth.of_comp_surjective fun B _ _ I hI g => by
    obtain ⟨g', hg'⟩ := FormallySmooth.comp_surjective C (MvPolynomial (Fin N) C) I hI (g.comp mk)
    exact ⟨g'.comp σ, by rw [← AlgHom.comp_assoc, hg', AlgHom.comp_assoc, hσ, AlgHom.comp_id]⟩
  have : FinitePresentation C T :=
    FinitePresentation.quotient (Submodule.fg_span (Set.finite_range L))
  have : Smooth C T := ⟨inferInstance, inferInstance⟩
  have : Smooth A T := Smooth.comp A C T
  let r : T →ₐ[C] C := (aeval fun _ => (0 : C)).comp σ
  have hrw : ∀ i, r (w i) = 0 := fun i => by simp [r, hσw]
  let x : Fin N → T := fun j => algebraMap C T (f (X j))
  let e : T →ₗ[C] (Fin N → C) := LinearMap.pi fun l =>
    (((aeval fun _ => (0 : C)) : MvPolynomial (Fin N) C →ₐ[C] C).toLinearMap.comp
      (pderiv l).toLinearMap).comp σ.toLinearMap
  have he : ∀ i, e (w i) = Q i := fun i => funext fun l => by
    simp [e, hσw, pderiv_X, Pi.single_apply]
  have hec : ∀ c, e (algebraMap C T c) = 0 := fun c => funext fun l => by simp [e]
  have hel : ∀ t t', e (t * t') = r t • e t' + r t' • e t := fun t t' => funext fun l => by
    simp [e, r, Derivation.leibniz]
  refine ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, r,
    aeval fun j => x j + w j,
    ((s.restrictScalars A).comp (D A C).toLinearMap).comp (r.toLinearMap.restrictScalars A) +
      e.restrictScalars A, fun t t' => ?_, fun j => ?_, fun M hv hI => ?_⟩
  · simp [hel, Derivation.leibniz]
    abel
  · simp [x, hrw, he, hec, hpe, Q, q]
  · simp only [aeval_X, map_add] at hv
    have hw' : ∀ i, D A T (w i) ∈ M := fun i => by
      have h₀ : ∑ j, Q i j • D A T (x j) = 0 := by
        have := congrArg (KaehlerDifferential.map A A C T) (hpQ i)
        simpa [p, Fintype.linearCombination_apply, x] using this
      have h₁ : D A T (w i) = ∑ j, Q i j • (D A T (x j) + D A T (w j)) +
          ∑ j, w j • D A T (algebraMap C T (Q i j)) := by
        conv_lhs => rw [hw i]
        simp only [Algebra.smul_def (Q i _) (w _), map_sum, Derivation.leibniz, smul_add,
          Finset.sum_add_distrib, h₀, zero_add, algebraMap_smul]
      rw [h₁]
      refine add_mem (Submodule.sum_mem _ fun j _ => ?_) (Submodule.sum_mem _ fun j _ => ?_)
      · rw [← algebraMap_smul T (Q i j)]
        exact M.smul_mem _ (hv j)
      · exact hI _ (hrw j) _
    have hc : ∀ c, D A T (algebraMap C T c) ∈ M := fun c => by
      obtain ⟨z, hz⟩ := hp (D A C c)
      rw [← KaehlerDifferential.map_D A A C T, ← hz]
      simp only [p, Fintype.linearCombination_apply, map_sum, map_smul, map_D]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [← algebraMap_smul T (z j)]
      exact M.smul_mem _ (by simpa [x] using sub_mem (hv j) (hw' j))
    refine top_le_iff.1 ?_
    rw [← KaehlerDifferential.span_range_derivation A T, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mkₐ_surjective C J t
    induction P using MvPolynomial.induction_on with
    | C c => exact hc c
    | add P P' hP hP' => simpa using Submodule.add_mem _ hP hP'
    | mul_X P j hP =>
      simp only [map_mul, Derivation.leibniz, SetLike.mem_coe]
      exact add_mem (M.smul_mem _ (hw' j)) (M.smul_mem _ hP)

/-- **A smooth algebra is a retract of one étale over a polynomial algebra.** -/
theorem Smooth.exists_etale_retraction (A C : Type u) [CommRing A] [CommRing C] [Algebra A C]
    [Smooth A C] :
    ∃ (N : ℕ) (C₂ : Type u) (_ : CommRing C₂) (_ : Algebra A C₂)
      (_ : Algebra (MvPolynomial (Fin N) A) C₂)
      (_ : IsScalarTower A (MvPolynomial (Fin N) A) C₂)
      (_ : Etale (MvPolynomial (Fin N) A) C₂) (i : C →ₐ[A] C₂) (r : C₂ →ₐ[A] C),
      r.comp i = AlgHom.id A C := by
  classical
  obtain ⟨N, f, hf, -⟩ := FinitePresentation.out (R := A) (A := C)
  obtain ⟨T, _, _, _, _, _, r, φ, δ, hδ, hδe, hM⟩ := exists_normal_space f hf
  let Ψ : (Fin N → T) →ₗ[T] Ω[T⁄A] := Fintype.linearCombination T fun j => D A T (φ (X j))
  let I := RingHom.ker r
  obtain ⟨a, ha, haΨ⟩ : ∃ a, r a = 1 ∧ ∀ ω, a • ω ∈ LinearMap.range Ψ := by
    have htop : LinearMap.range Ψ ⊔ I • (⊤ : Submodule T Ω[T⁄A]) = ⊤ := hM _
      (fun j => Submodule.mem_sup_left ⟨Pi.single j 1, by simp [Ψ]⟩)
      fun t ht ω => Submodule.mem_sup_right
        (Submodule.smul_mem_smul (RingHom.mem_ker.2 ht) Submodule.mem_top)
    have hle : (⊤ : Submodule T (Ω[T⁄A] ⧸ LinearMap.range Ψ)) ≤ I • ⊤ := by
      conv_lhs => rw [← (LinearMap.range Ψ).range_mkQ, LinearMap.range_eq_map, ← htop]
      rw [Submodule.map_sup, Submodule.map_smul'', Submodule.mkQ_map_self, bot_sup_eq]
      exact Submodule.smul_mono le_rfl le_top
    obtain ⟨a, ha, haM⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I ⊤
      Module.Finite.fg_top hle
    refine ⟨a, by simpa [I, sub_eq_zero] using ha, fun ω => ?_⟩
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
    exact haM _ Submodule.mem_top
  obtain ⟨Θ, hΘ⟩ := Module.projective_lifting_property Ψ.rangeRestrict
    ((a • LinearMap.id).codRestrict _ haΨ) Ψ.surjective_rangeRestrict
  have hΨΘ : ∀ ω, Ψ (Θ ω) = a • ω := fun ω => congrArg Subtype.val (LinearMap.congr_fun hΘ ω)
  let M := LinearMap.toMatrix' (Θ.comp Ψ)
  have hdet : r M.det = 1 := by
    let := r.toRingHom.toAlgebra
    have : IsScalarTower A T C := IsScalarTower.of_algebraMap_eq fun c => by
      show algebraMap A C c = r (algebraMap A T c)
      rw [IsScalarTower.algebraMap_apply A C T, r.commutes]; rfl
    let d : Derivation A T (Fin N → C) := Derivation.mk' δ hδ
    have h : ∀ z : Fin N → T, d.liftKaehlerDifferential (Ψ z) = fun l => r (z l) := fun z => by
      simp only [Ψ, Fintype.linearCombination_apply, map_sum, map_smul,
        Derivation.liftKaehlerDifferential_comp_D, d, Derivation.coe_mk', hδe]
      funext l
      simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    have hM : r.toRingHom.mapMatrix M = 1 := by
      ext l j
      have := congrFun (congrArg d.liftKaehlerDifferential (hΨΘ (Ψ (Pi.single j 1)))) l
      rw [map_smul, h, h] at this
      simpa [M, LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply, Algebra.smul_def,
        RingHom.algebraMap_toAlgebra, ha, apply_ite] using this
    exact (r.toRingHom.map_det M).trans (by rw [hM, Matrix.det_one])
  have hdetΨ : ∀ z, Matrix.toLin' M.adjugate (Θ (Ψ z)) = M.det • z := fun z => by
    have h : Θ (Ψ z) = Matrix.toLin' M z := by simp [M]
    rw [h, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, Matrix.adjugate_mul]
    simp
  let g := a * M.det
  let C₂ := Localization.Away g
  let := (((IsScalarTower.toAlgHom A T C₂).comp φ).toRingHom).toAlgebra
  let P := MvPolynomial (Fin N) A
  have hg : IsUnit (algebraMap T C₂ g) := IsLocalization.Away.algebraMap_isUnit g
  have : IsScalarTower A P C₂ := IsScalarTower.of_algebraMap_eq fun c =>
    (((IsScalarTower.toAlgHom A T C₂).comp φ).commutes c).symm
  have : Etale T C₂ := Etale.of_isLocalizationAway g
  have : Smooth A C₂ := Smooth.comp A T C₂
  have hB : IsBaseChange C₂ (KaehlerDifferential.map A A T C₂) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A T C₂
  let B := (mvPolynomialBasis A (Fin N)).baseChange C₂
  have hbij : Function.Bijective (mapBaseChange A P C₂) := by
    let Ψ₂ : (Fin N → C₂) →ₗ[C₂] Ω[C₂⁄A] :=
      (mapBaseChange A P C₂).comp B.equivFun.symm.toLinearMap
    have hΨ₂ : ∀ z : Fin N → T, Ψ₂ (fun j => algebraMap T C₂ (z j)) =
        KaehlerDifferential.map A A T C₂ (Ψ z) := fun z => by
      simp only [Ψ₂, Ψ, B, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.equivFun_symm_apply, map_sum, map_smul, Fintype.linearCombination_apply,
        Module.Basis.baseChange_apply, mvPolynomialBasis_apply, map_D]
      exact Finset.sum_congr rfl fun j _ => by
        rw [algebraMap_smul, mapBaseChange_tmul, one_smul, map_D]; rfl
    let Θ₂ : Ω[C₂⁄A] →ₗ[C₂] (Fin N → C₂) := hB.lift
      (((Algebra.linearMap T C₂).compLeft (Fin N)).comp ((Matrix.toLin' M.adjugate).comp Θ))
    have hΘ₂ : Θ₂.comp Ψ₂ = algebraMap T C₂ M.det • LinearMap.id := by
      refine (Pi.basisFun C₂ (Fin N)).ext fun j => ?_
      have he : (Pi.single j 1 : Fin N → C₂) = fun l =>
          algebraMap T C₂ ((Pi.single j 1 : Fin N → T) l) := by
        funext l; simp only [Pi.single_apply, apply_ite (algebraMap T C₂), map_one, map_zero]
      rw [Pi.basisFun_apply, he, LinearMap.comp_apply, hΨ₂]
      simp only [Θ₂, hB.lift_eq, LinearMap.comp_apply, hdetΨ]
      funext l; simp [Algebra.smul_def]
    rw [map_mul] at hg
    have hdetu : IsUnit (algebraMap T C₂ M.det) := isUnit_of_mul_isUnit_right hg
    have hau : IsUnit (algebraMap T C₂ a) := isUnit_of_mul_isUnit_left hg
    have hΨ₂b : Function.Bijective Ψ₂ := by
      refine ⟨Function.Injective.of_comp (f := Θ₂) fun z z' hz => funext fun l => ?_, ?_⟩
      · have h := (LinearMap.congr_fun hΘ₂ z).symm.trans (hz.trans (LinearMap.congr_fun hΘ₂ z'))
        exact hdetu.mul_left_cancel (by simpa [Algebra.smul_def] using congrFun h l)
      refine LinearMap.range_eq_top.1 (top_le_iff.1 ?_)
      intro ω _
      induction ω using hB.inductionOn with
      | zero => exact zero_mem _
      | tmul ω =>
        obtain ⟨b, hb⟩ := hau.exists_left_inv
        refine ⟨b • fun j => algebraMap T C₂ (Θ ω j), ?_⟩
        rw [map_smul, hΨ₂, hΨΘ, map_smul, ← algebraMap_smul C₂ a, smul_smul, hb, one_smul]
      | smul c _ h => exact Submodule.smul_mem _ c (h trivial)
      | add _ _ h h' => exact add_mem (h trivial) (h' trivial)
    convert hΨ₂b.comp B.equivFun.bijective using 1
    ext; simp [Ψ₂]
  have := FormallyEtale.of_bijective_mapBaseChange A P C₂ hbij
  have : FinitePresentation P C₂ :=
    FinitePresentation.of_restrict_scalars_finitePresentation A P C₂
  let r₂ : C₂ →+* C := IsLocalization.Away.lift g (g := r.toRingHom)
    (by simp [g, ha, hdet])
  have hr₂ : ∀ t, r₂ (algebraMap T C₂ t) = r t := fun t => IsLocalization.Away.lift_eq g _ t
  refine ⟨N, C₂, inferInstance, inferInstance, inferInstance, inferInstance, ⟨inferInstance,
    inferInstance⟩, (IsScalarTower.toAlgHom A T C₂).comp (IsScalarTower.toAlgHom A C T),
    { r₂ with commutes' := fun c => ?_ }, AlgHom.ext fun c => ?_⟩
  · show r₂ (algebraMap A C₂ c) = _
    rw [IsScalarTower.algebraMap_apply A T C₂, hr₂, IsScalarTower.algebraMap_apply A C T,
      r.commutes]; rfl
  · show r₂ (algebraMap T C₂ (algebraMap C T c)) = c
    rw [hr₂, r.commutes]; rfl

end Algebra

namespace DerivedGeometry

/-- **A smooth algebra is a retract of a smooth algebra with coordinates.** -/
theorem exists_coordinateSystem_retraction (k C : Type u) [CommRing k] [CommRing C] [Algebra k C]
    [Algebra.Smooth k C] :
    ∃ (N : ℕ) (C₂ : Type u) (_ : CommRing C₂) (_ : Algebra k C₂) (_ : Algebra.Smooth k C₂)
      (i : C →ₐ[k] C₂) (r : C₂ →ₐ[k] C),
      r.comp i = AlgHom.id k C ∧ Nonempty (CoordinateSystem k C₂ (Fin N)) := by
  obtain ⟨N, C₂, _, _, _, _, _, i, r, h⟩ := Algebra.Smooth.exists_etale_retraction k C
  have : Algebra.Smooth k (MvPolynomial (Fin N) k) :=
    ⟨inferInstance, inferInstance⟩
  let c : CoordinateSystem k (MvPolynomial (Fin N) k) (Fin N) :=
    ⟨X, mvPolynomialBasis k (Fin N), mvPolynomialBasis_apply k (Fin N)⟩
  exact ⟨N, C₂, inferInstance, inferInstance, Algebra.Smooth.comp k (MvPolynomial (Fin N) k) C₂,
    i, r, h, ⟨c.ofFormallyEtale C₂⟩⟩

end DerivedGeometry

end
