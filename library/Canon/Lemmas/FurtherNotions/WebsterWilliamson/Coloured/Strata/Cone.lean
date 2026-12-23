import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ConeRing
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Line
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Scaling

/-!
# The cohomology of families of linear equations

Let linear equations with coefficients in an algebra `P` be given. If the unknowns are some of the
coordinates near a point at which they vanish, the scheme that the equations define near this point
has the same cohomology of roots of unity as its fibre, which is `Spec P`.

## Main result

* `isTorsionEquiv_coneUnit`
-/

universe u v

open TensorProduct IsLocalRing ComparisonTheorems.GeometricCanonicalBasis StatementNotions
open AlgebraicGeometry StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft includeRight)

noncomputable section

namespace FurtherNotions.WebsterWilliamson

/-- Let the compositions of three maps with their neighbours be equivalences. Then the first map is
one. -/
theorem isTorsionEquiv_of_comp_comp {k : Type u} [CommRing k] {J : FlasqueComplex.{u, v} k} {N : ℕ}
    {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U] [Algebra k R]
    [Algebra k S] [Algebra k T] [Algebra k U] {f : R →ₐ[k] S} {g : S →ₐ[k] T} {h : T →ₐ[k] U}
    (h₁ : J.IsTorsionEquiv N (g.comp f)) (h₂ : J.IsTorsionEquiv N (h.comp g)) :
    J.IsTorsionEquiv N f := by
  refine .of_comp_left (g := g) ⟨fun n x hNx hx h' ↦ ?_, fun n y hNy hy ↦ ?_⟩ h₁
  · refine h₂.injective n x hNx hx ?_
    rw [J.map_comp]
    exact h'.map h
  · obtain ⟨x, hNx, hx, h'⟩ := h₁.surjective n y hNy hy
    refine ⟨J.map n f x, by rw [← map_nsmul, hNx, map_zero], by rw [J.d_map, hx, map_zero], ?_⟩
    rwa [← J.map_comp]

section

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- Let an element `t` of `C` kill the kernel of `R → R'`. If `R'` and its restriction to the
subscheme where `t` vanishes have the same cohomology, then so have `R` and its restriction. -/
theorem isTorsionEquiv_includeLeft_of_smul_eq_zero {C B R R' : Type u} [CommRing C] [CommRing B]
    [CommRing R] [CommRing R'] [Algebra k R] [Algebra k R'] [Algebra C B] [Algebra C R]
    [Algebra C R'] [Algebra R R'] [IsScalarTower C R R'] [IsScalarTower k R R']
    [SMulCommClass C k R] [SMulCommClass C k R'] (hB : Function.Surjective (algebraMap C B))
    (hR : Function.Surjective (algebraMap R R')) {t : C} (ht : ∀ c, algebraMap C B c = 0 → t ∣ c)
    (h : ∀ r : R, algebraMap R R' r = 0 → t • r = 0)
    (h' : J.IsTorsionEquiv N (includeLeft : R' →ₐ[k] R' ⊗[C] B)) :
    J.IsTorsionEquiv N (includeLeft : R →ₐ[k] R ⊗[C] B) := by
  refine J.isTorsionEquiv_of_mul_eq_zero hN (R := R) (A := R ⊗[C] B) (B := R') ?_ hR ?_ ?_
  · exact Algebra.TensorProduct.includeLeft_surjective k R hB
  · intro a b ha hb
    have ha' : (1 : B) ⊗ₜ[C] a = 0 :=
      (congr_arg (Algebra.TensorProduct.comm C R B) ha).trans (map_zero _)
    have hI : (RingHom.ker (algebraMap C B)).map (algebraMap C R) ≤ .span {algebraMap C R t} :=
      Ideal.map_le_iff_le_comap.2 fun c hc ↦
        Ideal.mem_span_singleton.2 (map_dvd (algebraMap C R) (ht c hc))
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (hI (mem_map_of_one_tmul_eq_zero hB ha'))
    rw [mul_right_comm, ← Algebra.smul_def, h b hb, zero_mul]
  · let e : R' ⊗[R] (R ⊗[C] B) ≃ₐ[R] R' ⊗[C] B :=
      (Algebra.TensorProduct.cancelBaseChange C R R R' B)
    refine .of_algEquiv h' .refl (e.symm.restrictScalars k) (AlgHom.ext fun r ↦ ?_)
    refine (e.symm_apply_eq.2 ?_).symm
    exact ((Algebra.TensorProduct.cancelBaseChange_tmul ..).trans (by rw [one_smul]; rfl)).symm

end

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) {P : Type u} [CommRing P] [Algebra k P] {ι : Type*} {τ : Type u} [Fintype τ]
  (a : ι → τ → P)

section

variable {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

omit [IsAlgClosed k] in
/-- Identities induce equivalences. -/
theorem isTorsionEquiv_coneMap_of_eq_id {φ : B →ₐ[k] B} (h : φ = .id k B) (y : τ → B) :
    J.IsTorsionEquiv N (coneMap a φ y) := by
  subst h
  have h : coneMap a (.id k B) y = AlgHom.id k (ConeRing (k := k) a y) := by
    refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun x ↦ ?_)
    exact congr_arg (Ideal.Quotient.mk _) congr($(Algebra.TensorProduct.map_id) x)
  exact h ▸ FlasqueComplex.isTorsionEquiv_algEquiv .refl

include hN

/-- Smooth base change for quotients by linear equations. -/
theorem isTorsionEquiv_coneMap_of_weaklyEtale [IsLocalRing B] [HasEtaleSections B] [IsLocalRing C]
    [HasEtaleSections C] (φ : B →ₐ[k] C) [IsLocalHom φ.toRingHom] {t : C}
    (h : WeaklyEtale (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom φ.toRingHom t))))
    (y : τ → B) :
    J.IsTorsionEquiv N (coneMap a φ y) := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq fun c ↦ (φ.commutes c).symm
  let := (Polynomial.eval₂RingHom φ.toRingHom t).toAlgebra
  have : IsScalarTower B (Polynomial B) C :=
    .of_algebraMap_eq fun b ↦ (Polynomial.eval₂_C φ.toRingHom t).symm
  have : Algebra.WeaklyEtale (Polynomial B) C := (weaklyEtale_SpecMap_iff _ _).1 h
  have : IsLocalHom (algebraMap B C) := ‹IsLocalHom φ.toRingHom›
  have : Algebra.Smooth B (Polynomial B) := ⟨inferInstance, inferInstance⟩
  exact isTorsionEquiv_coneMap J hN a (Polynomial B) y

/-- Multiplication of the unknowns with an element does not change whether the restriction to the
subscheme where the element vanishes is an equivalence. -/
theorem isTorsionEquiv_coneMap_of_eq_mul [Algebra C B] [IsScalarTower k C B]
    (hB : Function.Surjective (algebraMap C B)) {t : C} (ht : ∀ c, algebraMap C B c = 0 → t ∣ c)
    {y z : τ → C} (hz : ∀ j, z j = t * y j)
    (h : J.IsTorsionEquiv N (coneMap a (IsScalarTower.toAlgHom k C B) y)) :
    J.IsTorsionEquiv N (coneMap a (IsScalarTower.toAlgHom k C B) z) := by
  let R := ConeRing (k := k) a z
  let R' := ConeRing (k := k) a y
  have hz' (i) : ∑ j, z j ⊗ₜ[k] a i j = t • ∑ j, y j ⊗ₜ[k] a i j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hz, smul_tmul', smul_eq_mul]
  have hzy : coneIdeal (k := k) a z ≤ coneIdeal (k := k) a y := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    change ∑ j, z j ⊗ₜ[k] a i j ∈ coneIdeal (k := k) a y
    exact hz' i ▸ Submodule.smul_of_tower_mem _ t (Ideal.subset_span ⟨i, rfl⟩)
  have hyz (x : C ⊗[k] P) (hx : x ∈ coneIdeal (k := k) a y) : t • x ∈ coneIdeal (k := k) a z := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Ideal.subset_span ⟨i, hz' i⟩
    | zero => rw [smul_zero]; exact zero_mem _
    | add x x' _ _ h h' => rw [smul_add]; exact add_mem h h'
    | smul b x _ h => rw [smul_comm]; exact Submodule.smul_mem _ b h
  let := (Ideal.Quotient.factor hzy).toAlgebra
  have : @IsScalarTower C R R' Algebra.toSMul _ Algebra.toSMul := .of_algebraMap_eq fun c ↦ rfl
  have : @IsScalarTower k R R' Algebra.toSMul _ Algebra.toSMul := .of_algebraMap_eq fun c ↦ rfl
  obtain ⟨e, he⟩ := exists_coneMap_eq (k := k) a (B := C) (C := B) z
  obtain ⟨e', he'⟩ := exists_coneMap_eq (k := k) a (B := C) (C := B) y
  refine .of_algEquiv (isTorsionEquiv_includeLeft_of_smul_eq_zero J hN (C := C) (B := B) (R := R)
    (R' := R') hB (Ideal.Quotient.factor_surjective hzy) ht ?_ ?_) .refl e
      (AlgHom.ext fun d ↦ (he d).symm)
  · rintro r hr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hyz x (Ideal.Quotient.eq_zero_iff_mem.1 hr))
  · refine .of_comp_left (FlasqueComplex.isTorsionEquiv_algEquiv e') ?_
    convert h
    exact AlgHom.ext he'

/-- If the unknowns vanish, the equations are trivial. -/
theorem isTorsionEquiv_coneUnit_of_eq_zero [IsLocalRing B] [HasEtaleSections B] (S : Type u)
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] [Algebra S B] [IsScalarTower k S B]
    [Algebra.WeaklyEtale S B] {y : τ → B} (hy : ∀ j, y j = 0) :
    J.IsTorsionEquiv N (coneUnit (k := k) a y) := by
  have h₀ : coneIdeal (k := k) a y = ⊥ := by
    refine eq_bot_iff.2 (Ideal.span_le.2 ?_)
    rintro _ ⟨i, rfl⟩
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hy, zero_tmul]
  let e : B ⊗[k] P ≃ₐ[k] ConeRing (k := k) a y := .ofBijective (Ideal.Quotient.mkₐ k _)
    ⟨(RingHom.injective_iff_ker_eq_bot _).2 ((Ideal.mk_ker).trans h₀), Ideal.Quotient.mk_surjective⟩
  exact .of_algEquiv (isTorsionEquiv_includeLeft_of_isLocalHom J hN (A := k) P S B) .refl
    ((Algebra.TensorProduct.comm k P B).trans e) (AlgHom.ext fun p ↦ rfl)

/-- Let `φ` be a section of the restriction to a closed subscheme where an element `t` vanishes. If
`φ` is an equivalence for the unknowns `y`, the equations for the multiples `t * φ y` have the same
cohomology as their coefficients. -/
theorem isTorsionEquiv_coneUnit_of_eq_mul [IsLocalRing B] [HasEtaleSections B] (S : Type u)
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] [Algebra S B] [IsScalarTower k S B]
    [Algebra.WeaklyEtale S B] [Algebra C B] [IsScalarTower k C B] {φ : B →ₐ[k] C}
    (hφ : ∀ b, algebraMap C B (φ b) = b) {t : C} (ht₀ : algebraMap C B t = 0)
    (ht : ∀ c, algebraMap C B c = 0 → t ∣ c) {y : τ → B} {z : τ → C} (hz : ∀ j, z j = t * φ (y j))
    (h : J.IsTorsionEquiv N (coneMap a φ y)) : J.IsTorsionEquiv N (coneUnit (k := k) a z) := by
  have h₁ : J.IsTorsionEquiv N (coneMap a (IsScalarTower.toAlgHom k C B) (φ ∘ y)) := by
    refine .of_comp_right h ?_
    rw [coneMap_comp_coneMap]
    exact isTorsionEquiv_coneMap_of_eq_id J a (AlgHom.ext hφ) y
  have h₂ := isTorsionEquiv_coneMap_of_eq_mul J hN a (fun b ↦ ⟨φ b, hφ b⟩) ht hz h₁
  refine .of_comp_left h₂ ?_
  rw [coneMap_comp_coneUnit]
  refine isTorsionEquiv_coneUnit_of_eq_zero J hN a S fun j ↦ ?_
  rw [Function.comp_apply, hz, map_mul]
  exact (congr_arg (· * _) ht₀).trans (zero_mul _)

end

open MvPolynomial in
/-- The maximal ideal is generated by the functions of the coordinates that vanish at the point. -/
theorem apply_mem_of_forall {σ B C : Type u} [CommRing B] [Algebra k B] [IsLocalRing B]
    [Algebra (MvPolynomial σ k) B] [IsScalarTower k (MvPolynomial σ k) B]
    [Algebra.WeaklyEtale (MvPolynomial σ k) B] (ρ : B →ₐ[k] k) [CommRing C] [Algebra k C]
    (φ : B →ₐ[k] C) (Q : Ideal C) (h : ∀ i, φ (algebraMap (MvPolynomial σ k) B (X i)) -
      algebraMap k C (ρ (algebraMap (MvPolynomial σ k) B (X i))) ∈ Q) {b : B} (hb : ¬ IsUnit b) :
    φ b ∈ Q := by
  let ε : MvPolynomial σ k →ₐ[k] k := ρ.comp (IsScalarTower.toAlgHom k _ B)
  let := ε.toRingHom.toAlgebra
  have hε : Function.Surjective ε := fun c ↦ ⟨algebraMap k _ c, ε.commutes c⟩
  obtain ⟨q, hq⟩ := exists_algHom_of_surjective (A := MvPolynomial σ k) (K := k) (B := B) hε
    fun s hs ↦ hs.map ρ
  have := IsLocalHom.of_surjective q.toRingHom fun c ↦ (hε c).imp' (algebraMap _ B) fun s hs ↦
    (q.commutes s).trans hs
  have hI : (RingHom.ker ε).map (algebraMap (MvPolynomial σ k) B) ≤ Q.comap φ := by
    refine Ideal.map_le_iff_le_comap.2 fun s hs ↦ (Ideal.Quotient.eq_zero_iff_mem (I := Q)).1 ?_
    have h₁ : ((Ideal.Quotient.mkₐ k Q).comp φ).comp (IsScalarTower.toAlgHom k _ B) =
        (Algebra.ofId k (C ⧸ Q)).comp ε :=
      MvPolynomial.algHom_ext fun i ↦ Ideal.Quotient.eq.2 (h i)
    exact congr($h₁ s).trans ((congr_arg (algebraMap k (C ⧸ Q)) hs).trans (map_zero _))
  refine hI (hq b (by_contra fun hb' ↦ hb ?_))
  exact (isUnit_map_iff q.toRingHom b).1 (isUnit_iff_ne_zero.2 hb')

open MvPolynomial in
include hN in
/-- **The cohomology of a family of linear equations** near a point where the unknowns vanish, if
they are among étale coordinates, is that of its fibre. -/
theorem isTorsionEquiv_coneUnit {σ : Type u} [Finite σ] {B : Type u} [CommRing B] [Algebra k B]
    [IsLocalRing B] [HasEtaleSections B] [Algebra (MvPolynomial (σ ⊕ τ) k) B]
    [IsScalarTower k (MvPolynomial (σ ⊕ τ) k) B] [Algebra.WeaklyEtale (MvPolynomial (σ ⊕ τ) k) B]
    (ρ : B →ₐ[k] k) {y : τ → B} (hy : ∀ j, algebraMap (MvPolynomial (σ ⊕ τ) k) B (X (.inr j)) = y j)
    (hρ : ∀ j, ρ (y j) = 0) : J.IsTorsionEquiv N (coneUnit (k := k) a y) := by
  obtain ⟨C, _, _, q, hC, hq, hq'⟩ := exists_strictLine B
  have := hC.isLocalRing
  have := hC.hasEtaleSections
  have hC' := weaklyEtale_of_ind_etaleAlgebras hC.ind_etaleAlgebras
  let t : C := algebraMap (Polynomial B) C Polynomial.X
  let : Algebra k C := ((algebraMap (Polynomial B) C).comp
    (Polynomial.C.comp (algebraMap k B))).toAlgebra
  let φ : B →ₐ[k] C :=
    { (algebraMap (Polynomial B) C).comp Polynomial.C with commutes' := fun _ ↦ rfl }
  have hqφ (b : B) : q (φ b) = b := (hq _).trans Polynomial.coeff_C_zero
  let q' : C →ₐ[k] B := { q with commutes' := fun c ↦ hqφ (algebraMap k B c) }
  have hqt : q' t = 0 := (hq _).trans Polynomial.coeff_X_zero
  have hφ : IsLocalHom φ.toRingHom := ⟨fun b hb ↦ hqφ b ▸ hb.map q⟩
  -- the map that multiplies the unknowns with `t`
  obtain ⟨h, hh⟩ := exists_algHom_of_weaklyEtale (S := MvPolynomial (σ ⊕ τ) k) ρ (ρ.comp q')
    (σ := aeval (Sum.elim (fun i ↦ φ (algebraMap (MvPolynomial (σ ⊕ τ) k) B (X (.inl i))))
      fun j ↦ t * φ (y j))) (MvPolynomial.algHom_ext fun i ↦ by
        rw [AlgHom.comp_apply, aeval_X, AlgHom.comp_apply]
        obtain i | j := i
        · exact congr_arg ρ (hqφ _)
        · refine (congr_arg ρ ((map_mul q' _ _).trans (by rw [hqt, zero_mul]))).trans ?_
          exact (map_zero ρ).trans ((hρ j).symm.trans (congr_arg ρ (hy j).symm)))
  have hh₁ (i : σ) : h (algebraMap (MvPolynomial (σ ⊕ τ) k) B (X (.inl i))) =
      φ (algebraMap (MvPolynomial (σ ⊕ τ) k) B (X (.inl i))) :=
    congr($hh _).trans (aeval_X ..)
  have hh₂ (j : τ) : h (y j) = t * φ (y j) :=
    (congr_arg h (hy j).symm).trans (congr($hh (X (.inr j))).trans (aeval_X ..))
  have hφt : Polynomial.eval₂RingHom φ.toRingHom t = algebraMap (Polynomial B) C :=
    Polynomial.ringHom_ext' (RingHom.ext fun b ↦ Polynomial.eval₂_C ..) (Polynomial.eval₂_X ..)
  have hW := (weaklyEtale_SpecMap_iff (Polynomial B) C).2 hC'
  have h₁ : J.IsTorsionEquiv N (coneUnit (k := k) a (h ∘ y)) := by
    have : Algebra.Smooth k (MvPolynomial (σ ⊕ τ) k) := ⟨inferInstance, inferInstance⟩
    let := q'.toRingHom.toAlgebra
    have : IsScalarTower k C B := .of_algebraMap_eq fun c ↦ (q'.commutes c).symm
    exact isTorsionEquiv_coneUnit_of_eq_mul J hN a (MvPolynomial (σ ⊕ τ) k) hqφ hqt hq' hh₂
      (isTorsionEquiv_coneMap_of_weaklyEtale J hN a φ (t := t) (hφt ▸ hW) y)
  -- a point where `t` is a unit
  obtain ⟨Q, _, hQ, hQ'⟩ := exists_isPrime_strictLine (B := B) (C := C) fun b hb ↦ hqφ b ▸ hb.map q
  obtain ⟨D, _, _, hD, hD'⟩ := exists_isStrictLocalization Q
  have := hD.isLocalRing
  have := hD.hasEtaleSections
  have hW' := (weaklyEtale_SpecMap_iff C D).2
    (weaklyEtale_of_ind_etaleAlgebras hD.ind_etaleAlgebras)
  let : Algebra k D := ((algebraMap C D).comp (algebraMap k C)).toAlgebra
  have : IsScalarTower k C D := .of_algebraMap_eq fun _ ↦ rfl
  let i := IsScalarTower.toAlgHom k C D
  have hφQ (b : B) (hb : ρ b = 0) : φ b ∈ Q := hQ' b fun hb' ↦ not_isUnit_zero (hb ▸ hb'.map ρ)
  have hhQ (x) : h (algebraMap (MvPolynomial (σ ⊕ τ) k) B (X x)) -
      algebraMap k C (ρ (algebraMap (MvPolynomial (σ ⊕ τ) k) B (X x))) ∈ Q := by
    obtain x | j := x
    · rw [hh₁]
      refine (map_sub φ _ (algebraMap k B _)) ▸ hφQ _ ?_
      rw [map_sub, ρ.commutes]
      exact sub_self _
    · rw [hy, hρ, map_zero, sub_zero, hh₂]
      exact Q.mul_mem_left _ (hφQ _ (hρ j))
  have : IsLocalHom (i.comp h).toRingHom := ⟨fun b hb ↦ by_contra fun hb' ↦
    (hD' (h b)).1 hb (apply_mem_of_forall ρ h Q hhQ hb')⟩
  let u := ((hD' t).2 hQ).unit
  have h₂ : J.IsTorsionEquiv N (coneMap a (i.comp h) y) := by
    refine isTorsionEquiv_coneMap_of_weaklyEtale J hN a (i.comp h) (t := u.1) ?_ y
    refine weaklyEtale_eval₂RingHom_of_eq_mul (R := k) (σ := σ) (τ := τ)
      (f := (i.comp φ).toRingHom) ?_ ?_ ?_ ?_
    · have hiφ : Polynomial.eval₂RingHom (i.comp φ).toRingHom u.1 =
          (algebraMap C D).comp (algebraMap (Polynomial B) C) :=
        Polynomial.ringHom_ext' (RingHom.ext fun b ↦ Polynomial.eval₂_C ..) (Polynomial.eval₂_X ..)
      rw [hiφ, CommRingCat.ofHom_comp, Spec.map_comp]
      infer_instance
    · intro r
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      exact ((i.comp h).commutes r).trans ((i.comp φ).commutes r).symm
    · exact fun x ↦ congr_arg i (hh₁ x)
    · intro j
      rw [hy]
      exact (congr_arg i (hh₂ j)).trans (map_mul i _ _)
  refine isTorsionEquiv_of_comp_comp (g := coneMap a h y) (h := coneMap a i (h ∘ y)) ?_ ?_
  · rwa [coneMap_comp_coneUnit]
  · rwa [coneMap_comp_coneMap]

end FurtherNotions.WebsterWilliamson
