import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.RingHom.Smooth
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree

/-!
# Lifts of smooth algebras

Let `I` be an ideal of a ring `R`. A standard smooth algebra over `R ⧸ I` is a quotient `C ⧸ I C` of
a standard smooth algebra `C` over `R`. So a smooth scheme over a closed subscheme is, locally, the
inverse image of the subscheme in a smooth scheme over the whole scheme.

## Main results

* `RefinedNotions.exists_isStandardSmooth_lift`: standard smooth algebras.
* `RefinedNotions.exists_smooth_lift`: smooth schemes.
-/

open Algebra MvPolynomial

namespace RefinedNotions

/-- A standard smooth algebra over a quotient lifts to one over the ring. -/
theorem exists_isStandardSmooth_lift {R S : Type} [CommRing R] [CommRing S] (I : Ideal R)
    [Algebra (R ⧸ I) S] [IsStandardSmooth (R ⧸ I) S] :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R C) (f : C →+* S), IsStandardSmooth R C ∧
      f.comp (algebraMap R C) = (algebraMap (R ⧸ I) S).comp (Ideal.Quotient.mk I) ∧
      Function.Surjective f ∧ RingHom.ker f = I.map (algebraMap R C) := by
  classical
  obtain ⟨ι, σ, _, _, ⟨P⟩⟩ := ‹IsStandardSmooth (R ⧸ I) S›.out
  cases nonempty_fintype σ
  let π : MvPolynomial ι R →+* MvPolynomial ι (R ⧸ I) := MvPolynomial.map (Ideal.Quotient.mk I)
  have hπ : Function.Surjective π := map_surjective _ Ideal.Quotient.mk_surjective
  choose r hr using fun j ↦ hπ (P.relation j)
  let A := MvPolynomial ι R ⧸ Ideal.span (Set.range r)
  let P₀ : PreSubmersivePresentation R A ι σ := .naive P.map P.map_inj
  let ψ : MvPolynomial ι R →+* S := (aeval P.val).toRingHom.comp π
  have hψ : Ideal.span (Set.range r) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact (congrArg (aeval P.val) (hr j)).trans (P.aeval_val_relation j)
  let f₀ : A →+* S := Ideal.Quotient.lift _ ψ hψ
  have hf₀ : f₀ P₀.jacobian = P.jacobian := by
    rw [PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,
      PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
    have h : π.mapMatrix P₀.jacobiMatrix = P.jacobiMatrix := Matrix.ext fun i j ↦ by
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, PreSubmersivePresentation.jacobiMatrix_naive,
        PreSubmersivePresentation.jacobiMatrix_apply, ← hr]
      exact (pderiv_map ..).symm
    rw [← h, ← RingHom.map_det]
    exact (P.algebraMap_apply _).symm
  let C := Localization.Away P₀.jacobian
  have hu : IsUnit (f₀ P₀.jacobian) := hf₀ ▸ P.jacobian_isUnit
  let f : C →+* S := IsLocalization.Away.lift P₀.jacobian hu
  have hf (a : A) : f (algebraMap A C a) = f₀ a := IsLocalization.Away.lift_eq ..
  have hC : IsStandardSmooth R C := by
    let Q : PreSubmersivePresentation A C Unit Unit := .localizationAway C P₀.jacobian
    refine SubmersivePresentation.isStandardSmooth { Q.comp P₀ with jacobian_isUnit := ?_ }
    refine (PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian Q P₀).symm ▸ ?_
    rw [PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit _).mul (IsLocalization.Away.algebraMap_isUnit _)
  have h₀ (x : R) : f (algebraMap R C x) = algebraMap (R ⧸ I) S (Ideal.Quotient.mk I x) :=
    (hf (algebraMap R A x)).trans ((congrArg (aeval P.val) (map_C _ x)).trans (aeval_C ..))
  refine ⟨C, inferInstance, inferInstance, f, hC, RingHom.ext h₀, ?_, ?_⟩
  · intro s
    obtain ⟨p, rfl⟩ := P.aeval_val_surjective s
    obtain ⟨q, rfl⟩ := hπ p
    exact ⟨algebraMap A C (Ideal.Quotient.mk _ q), hf _⟩
  · refine le_antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj P₀.jacobian x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective a
      have h₁ : π q ∈ P.ker := by
        rw [P.ker_eq_ker_aeval_val]
        refine (hf (Ideal.Quotient.mk _ q)).symm.trans ?_
        rw [← ha, map_mul, hx, zero_mul]
      have h₂ : q ∈ Ideal.span (Set.range r) ⊔ I.map MvPolynomial.C := by
        have h : (Ideal.span (Set.range r)).map π = P.ker := by
          rw [Ideal.map_span, ← Set.range_comp, ← P.span_range_relation_eq_ker]
          exact congrArg (Ideal.span <| Set.range ·) (funext hr)
        rw [← h, ← Ideal.mem_comap, Ideal.comap_map_of_surjective π hπ, ← RingHom.ker_eq_comap_bot,
          MvPolynomial.ker_map, Ideal.mk_ker] at h₁
        exact h₁
      have h₃ : Ideal.Quotient.mk _ q ∈ I.map (algebraMap R A) := by
        obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 h₂
        rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 hb, zero_add]
        have h := Ideal.mem_map_of_mem (Ideal.Quotient.mk (Ideal.span (Set.range r))) hc
        rwa [Ideal.map_map] at h
      have h₄ := Ideal.mem_map_of_mem (algebraMap A C) h₃
      rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq, ← ha] at h₄
      exact (Ideal.mul_unit_mem_iff_mem _ ((IsLocalization.Away.algebraMap_isUnit _).pow n)).1 h₄
    · refine Ideal.map_le_iff_le_comap.2 fun x hx ↦ (h₀ x).trans ?_
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]

variable {k B₀ B : Type} [Field k] [CommRing B₀] [CommRing B] [Algebra k B₀] [Algebra k B]

/-- Finitely many elements generate the unit ideal, if some of them generate it modulo an ideal and
the others are in the ideal. -/
theorem exists_finset_span_eq_top {I : Ideal B} {s : Set (B ⧸ I)} (hs : Ideal.span s = ⊤) :
    ∃ t : Finset B, Ideal.span (t : Set B) = ⊤ ∧ ∀ b ∈ t, b ∈ I ∨ Ideal.Quotient.mk I b ∈ s := by
  have h : Ideal.span (I ∪ Ideal.Quotient.mk I ⁻¹' s) = ⊤ := by
    rw [← Set.image_preimage_eq s Ideal.Quotient.mk_surjective, ← Ideal.map_span,
      Ideal.eq_top_iff_one, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hs
    obtain ⟨c, hc, h⟩ := hs
    rw [Ideal.eq_top_iff_one, ← sub_add_cancel 1 c]
    exact add_mem (Ideal.subset_span (.inl (Ideal.Quotient.eq.1 h.symm)))
      (Ideal.span_mono Set.subset_union_right hc)
  obtain ⟨t, ht, h'⟩ := Submodule.mem_span_finite_of_mem_span ((Ideal.eq_top_iff_one _).1 h)
  exact ⟨t, (Ideal.eq_top_iff_one _).2 h', fun b hb ↦ ht hb⟩

/-- The localization of a quotient as a quotient of the localization. -/
noncomputable def localizationQuotient (I : Ideal B) (b : B) :
    (Localization.Away b ⧸ I.map (Algebra.algHom k B (Localization.Away b))) ≃ₐ[k]
      Localization.Away (Ideal.Quotient.mk I b) :=
  let f : Localization.Away b →ₐ[k] Localization.Away (Ideal.Quotient.mk I b) :=
    Localization.awayMapₐ (Ideal.Quotient.mkₐ k I) b
  have hf : Function.Surjective f := Localization.awayMap_surjective_iff.2 fun a ↦ by
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨c, 0, by simp⟩
  have h : I.map (Algebra.algHom k B (Localization.Away b)) = RingHom.ker f := by
    have h := IsLocalization.ker_map (S := Localization.Away b)
      (Localization.Away (Ideal.Quotient.mk I b)) (Ideal.Quotient.mk I) (Submonoid.map_powers _ b)
    rw [Ideal.mk_ker] at h
    exact h.symm
  (Ideal.quotientEquivAlgOfEq k h).trans (Ideal.quotientKerAlgEquivOfSurjective hf)

/-- The quotient of the localization as an algebra over the quotient. -/
theorem localizationQuotient_quotientMap (I : Ideal B) (b : B) (c : B ⧸ I) :
    localizationQuotient (k := k) I b (Ideal.quotientMapₐ _
      (Algebra.algHom k B (Localization.Away b)) Ideal.le_comap_map c) = algebraMap _ _ c := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact IsLocalization.map_eq (S := Localization.Away b)
    (Submonoid.map_le_iff_le_comap.1 (Submonoid.map_powers (Ideal.Quotient.mk I) b).le) c

/-- Let a closed subscheme of the spectrum of `B` be smooth over one of the spectrum of `B₀`. The
spectrum of `B` has a cover by affine open subschemes such that the closed subscheme has no points
there, or is the inverse image in a smooth scheme over the spectrum of `B₀`. -/
theorem exists_smooth_lift [FiniteType k B₀] {I₀ : Ideal B₀} {I : Ideal B} [FiniteType k B]
    {x : B₀ ⧸ I₀ →ₐ[k] B ⧸ I} (hx : x.toRingHom.FormallySmooth) :
    ∃ s : Finset B, Ideal.span (s : Set B) = ⊤ ∧ ∀ b ∈ s, b ∈ I ∨
      ∃ (D : Type) (_ : CommRing D) (_ : Algebra k D) (u : B₀ →ₐ[k] D) (e : (D ⧸ I₀.map u) ≃ₐ[k]
        Localization.Away b ⧸ I.map (Algebra.algHom k B (Localization.Away b))),
        u.toRingHom.Smooth ∧ e.toAlgHom.comp (Ideal.quotientMapₐ _ u Ideal.le_comap_map) =
          (Ideal.quotientMapₐ _ (Algebra.algHom k B _) Ideal.le_comap_map).comp x := by
  let : Algebra (B₀ ⧸ I₀) (B ⧸ I) := x.toRingHom.toAlgebra
  have : IsScalarTower k (B₀ ⧸ I₀) (B ⧸ I) := .of_algebraMap_eq fun c ↦ (x.commutes c).symm
  have : Algebra.FormallySmooth (B₀ ⧸ I₀) (B ⧸ I) := hx
  have : IsNoetherianRing B₀ := FiniteType.isNoetherianRing k B₀
  have : FiniteType k (B ⧸ I) :=
    .of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType (B₀ ⧸ I₀) (B ⧸ I) := .of_restrictScalars_finiteType k _ _
  have : Algebra.Smooth (B₀ ⧸ I₀) (B ⧸ I) :=
    ⟨inferInstance, FinitePresentation.of_finiteType.1 inferInstance⟩
  obtain ⟨s, hs, h⟩ := Smooth.exists_span_eq_top_isStandardSmooth (B₀ ⧸ I₀) (B ⧸ I)
  obtain ⟨t, ht, h'⟩ := exists_finset_span_eq_top hs
  refine ⟨t, ht, fun b hb ↦ (h' b hb).imp_right fun hb' ↦ ?_⟩
  have := h _ hb'
  obtain ⟨D, _, _, f, hD, h₁, h₂, h₃⟩ :=
    exists_isStandardSmooth_lift (S := Localization.Away (Ideal.Quotient.mk I b)) I₀
  let : Algebra k D := ((algebraMap B₀ D).comp (algebraMap k B₀)).toAlgebra
  have : IsScalarTower k B₀ D := .of_algebraMap_eq fun _ ↦ rfl
  let u := Algebra.algHom k B₀ D
  let f' : D →ₐ[k] Localization.Away (Ideal.Quotient.mk I b) := ⟨f, fun c ↦ by
    refine congr($h₁ (algebraMap k B₀ c)).trans ?_
    exact (congrArg (algebraMap (B ⧸ I) _) (x.commutes c)).trans
      (IsScalarTower.algebraMap_apply k (B ⧸ I) _ c).symm⟩
  let e₁ : (D ⧸ I₀.map u) ≃ₐ[k] _ := (Ideal.quotientEquivAlgOfEq k h₃.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f') h₂)
  refine ⟨D, inferInstance, inferInstance, u, e₁.trans (localizationQuotient I b).symm, ?_, ?_⟩
  · exact RingHom.smooth_algebraMap.2 inferInstance
  · refine Ideal.Quotient.algHom_ext _ (AlgHom.ext fun c ↦ ?_)
    exact (AlgEquiv.symm_apply_eq (localizationQuotient I b)).2
      (congr($h₁ c).trans (localizationQuotient_quotientMap I b _).symm)

end RefinedNotions
