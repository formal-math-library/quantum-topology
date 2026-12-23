import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Clopen
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.LocallyConstant
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.SectionCohomology

/-!
# Cohomology modules with locally constant reduction

Let `K` be a complex of sheaves of modules over the functions with values in a ring of integers. We
suppose that the cohomology of the sections of `K` is complete and that a long exact sequence
connects it with locally constant presheaves, the cohomology of the reduction of `K`. Then the
cohomology modules have the properties that lead to bases.

## Main definitions

* `ReductionSequence K q ϖ N N'`: the part of a long exact sequence at the cohomology in degree `q`.
* `cohomologyValue K q ψ`: the value of cohomology classes at a generic point.

## Main results

* `ReductionSequence.isAdicFamily`: the properties of the cohomology modules.
* `ReductionSequence.exists_eq_add_smul`: all elements of the fibre are values modulo `ϖ`.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)}

section Clopen

variable {S : Scheme.{u}} {U : S.ProEt} {W : U.left.Opens} (hW : IsClosed (W : Set U.left))

include hW in
/-- An open and closed subscheme of an affine scheme is affine. -/
theorem isAffine_proEtOpen (hU : IsAffine U.left) : IsAffine (proEtOpen U W).left := by
  have : IsAffineHom (proEtOpenι U W).left :=
    isAffineHom_of_isInducing W.ι W.ι.isOpenEmbedding.isInducing (by rwa [Scheme.Opens.range_ι])
  exact isAffine_of_isAffineHom (proEtOpenι U W).left

set_option backward.isDefEq.respectTransparency false in
/-- A morphism with image in an open subset factors over this subset. -/
theorem exists_comp_proEtOpenι {T : S.ProEt} (f : T ⟶ U) (hf : Set.range f.left ⊆ W) :
    ∃ g : T ⟶ proEtOpen U W, g ≫ proEtOpenι U W = f := by
  have hf' : Set.range f.left ⊆ Set.range W.ι := by rwa [Scheme.Opens.range_ι]
  refine ⟨MorphismProperty.Over.homMk (IsOpenImmersion.lift W.ι f.left hf') ?_,
    MorphismProperty.Over.Hom.ext (IsOpenImmersion.lift_fac W.ι _ hf')⟩
  exact (IsOpenImmersion.lift_fac_assoc W.ι _ hf' U.hom).trans (Over.w f.hom)

variable {M : SheafOfModules.{u + 1} (subringSheaf O S)}

/-- A section over an open and closed subset is extended by zero. -/
theorem exists_sectionRestrict_eq (a : SectionModule M (proEtOpen U W)) :
    ∃ s : SectionModule M U, sectionRestrict M (proEtOpenι U W) s = a ∧
      sectionRestrict M (proEtOpenι U (closedCompl hW)) s = 0 :=
  exists_map_eq_of_isClosed hW M.isSheaf a

/-- A section is zero if it is zero over an open and closed subset and over its complement. -/
theorem sectionModule_eq_zero {s : SectionModule M U}
    (h : sectionRestrict M (proEtOpenι U W) s = 0)
    (h' : sectionRestrict M (proEtOpenι U (closedCompl hW)) s = 0) : s = 0 :=
  eq_zero_of_isClosed hW M.isSheaf h h'

variable (K : CochainComplex (SheafOfModules.{u + 1} (subringSheaf O S)) ℤ) (q : ℤ)

include hW

/-- Cohomology classes over open and closed subsets are restrictions. -/
theorem surjective_cohomologyRestrict :
    Function.Surjective (cohomologyRestrict K q (proEtOpenι U W)) := by
  intro t
  obtain ⟨z, rfl⟩ := surjective_cohomologyClass _ _ _ t
  obtain ⟨s, hs, hs'⟩ := exists_sectionRestrict_eq hW z.1
  refine ⟨cohomologyClass K q U ⟨s, ?_⟩, ?_⟩
  · refine sectionModule_eq_zero hW ?_ ?_
    · rw [sectionRestrict_sectionMap, hs]
      exact z.2
    · rw [sectionRestrict_sectionMap, hs', map_zero]
  · exact congrArg (cohomologyClass K q _) (Subtype.ext hs)

variable {K q}

/-- A cohomology class that vanishes on an open and closed subset is killed by the characteristic
function of this subset. -/
theorem smul_eq_zero_of_cohomologyRestrict {e : subringSections O S (op U)}
    (he : ∀ x ∈ W, e.1.down.1 x = 1) (he' : ∀ x ∉ W, e.1.down.1 x = 0) {t : SectionCohomology K q U}
    (ht : cohomologyRestrict K q (proEtOpenι U W) t = 0) : e • t = 0 := by
  obtain ⟨z, rfl⟩ := surjective_cohomologyClass _ _ _ t
  obtain ⟨w, hw⟩ := (cohomologyClass_eq_zero_iff _).1 ht
  obtain ⟨w', hw', hw''⟩ := exists_sectionRestrict_eq hW w
  have h₁ : subringRestrict O (proEtOpenι U W) e = 1 :=
    Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ he _ x.2)))
  have h₀ : subringRestrict O (proEtOpenι U (closedCompl hW)) e = 0 :=
    Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ he' _ x.2)))
  rw [← map_smul, cohomologyClass_eq_zero_iff]
  refine ⟨w', sub_eq_zero.1 (sectionModule_eq_zero hW ?_ ?_)⟩
  · rw [map_sub, sectionRestrict_sectionMap, hw', hw, sub_eq_zero]
    refine Eq.trans ?_ (map_smulₛₗ (sectionRestrict (K.X q) (proEtOpenι U W)) e z.1).symm
    rw [h₁, one_smul]
    rfl
  · rw [map_sub, sectionRestrict_sectionMap, hw'', map_zero, zero_sub, neg_eq_zero]
    refine (map_smulₛₗ (sectionRestrict (K.X q) _) e z.1).trans ?_
    rw [h₀, zero_smul]

end Clopen

section Reduction

variable {S : Scheme.{u}} (K : CochainComplex (SheafOfModules.{u + 1} (subringSheaf O S)) ℤ) (q : ℤ)

/-- The part of a long exact sequence that connects the cohomology of `K`, multiplied with `ϖ`, with
two presheaves. -/
structure ReductionSequence (ϖ : O) (N N' : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}) where
  /-- The cohomology as a presheaf. -/
  H : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}
  /-- The comparison of the cohomology. -/
  toH (U : S.ProEt) : SectionCohomology K q U →+ H.obj (op U)
  toH_restrict {U U' : S.ProEt} (g : U' ⟶ U) (t : SectionCohomology K q U) :
    toH U' (cohomologyRestrict K q g t) = H.map g.op (toH U t)
  bijective_toH {U : S.ProEt} (hU : IsAffine U.left) : Function.Bijective (toH U)
  /-- The connecting homomorphism. -/
  δ : N ⟶ H
  /-- The reduction. -/
  ι : H ⟶ N'
  /-- The multiplication with `ϖ`. -/
  μ : H ⟶ H
  μ_toH {U : S.ProEt} (t : SectionCohomology K q U) : μ.app (op U) (toH U t) = toH U (ϖ • t)
  exact_δ {U : S.ProEt} (hU : IsAffine U.left) :
    Function.Exact (δ.app (op U)) (μ.app (op U))
  exact_ι {U : S.ProEt} (hU : IsAffine U.left) :
    Function.Exact (μ.app (op U)) (ι.app (op U))

namespace ReductionSequence

variable {K q} {ϖ : O} {N N' : S.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
  (D : ReductionSequence K q ϖ N N') {U : S.ProEt} (hU : IsAffine U.left)

/-- The reduction of cohomology classes. -/
def reduction (U : S.ProEt) : SectionCohomology K q U →+ N'.obj (op U) :=
  (D.ι.app (op U)).hom.comp (D.toH U)

/-- Reduction commutes with restriction. -/
theorem reduction_restrict {U' : S.ProEt} (g : U' ⟶ U) (t : SectionCohomology K q U) :
    D.reduction U' (cohomologyRestrict K q g t) = N'.map g.op (D.reduction U t) :=
  (congrArg _ (D.toH_restrict g t)).trans (NatTrans.naturality_apply D.ι g.op _)

include hU

/-- The kernel of the reduction. -/
theorem reduction_eq_zero_iff (t : SectionCohomology K q U) :
    D.reduction U t = 0 ↔ ∃ s, t = ϖ • s := by
  refine (D.exact_ι hU _).trans ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨D.toH U s, ?_⟩⟩
  · obtain ⟨s, rfl⟩ := (D.bijective_toH hU).2 y
    exact ⟨s, (D.bijective_toH hU).1 (by rw [← hy, D.μ_toH])⟩
  · rw [D.μ_toH, hs]

/-- The classes killed by the uniformizer. -/
theorem smul_eq_zero_iff (t : SectionCohomology K q U) :
    ϖ • t = 0 ↔ ∃ y, D.δ.app (op U) y = D.toH U t := by
  rw [← map_eq_zero_iff (D.toH U) (D.bijective_toH hU).1, ← D.μ_toH]
  exact D.exact_δ hU _

end ReductionSequence

end Reduction

section Value

variable {V : Type u} [CommRing V] [IsDomain V]
  {K : CochainComplex (SheafOfModules.{u + 1} (subringSheaf O (Spec (.of V)))) ℤ} {q : ℤ}
  {U : (Spec (.of V)).ProEt}

omit [IsDomain V] in
variable (V) in
/-- The generic point is affine. -/
theorem isAffine_fractionPoint : IsAffine (fractionPoint V).left :=
  inferInstanceAs (IsAffine (Spec _))

/-- Functions on the generic point are constant. -/
theorem subringRestrict_eq_constantSubring (ψ : fractionPoint V ⟶ U)
    (f : subringSections O (Spec (.of V)) (op U)) :
    subringRestrict O ψ f = constantSubring O (op (fractionPoint V)) (valueAt O ψ f) :=
  Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦
    congrArg (fun y ↦ f.1.down.1 (ψ.left y)) (Subsingleton.elim (α := PrimeSpectrum _) x ⊥))))

variable (K q) in
/-- The value of a cohomology class at the generic point. -/
def cohomologyValue (ψ : fractionPoint V ⟶ U) : SectionCohomology K q U →ₛₗ[valueAt O ψ]
    SectionCohomology K q (fractionPoint V) where
  toFun := cohomologyRestrict K q ψ
  map_add' := map_add _
  map_smul' f t := by
    rw [map_smulₛₗ, subringRestrict_eq_constantSubring]
    rfl

/-- Open and closed subsets give idempotents. -/
theorem exists_mem_idempotentsAt {W : U.left.Opens} (hW : IsClosed (W : Set U.left))
    {ψ : fractionPoint V ⟶ U} (hψ : Set.range ψ.left ⊆ W) : ∃ e ∈ idempotentsAt (valueAt O) ψ,
      (∀ ψ' : fractionPoint V ⟶ U, valueAt O ψ' e = 1 → Set.range ψ'.left ⊆ W) ∧
        ∀ t : SectionCohomology K q U, cohomologyRestrict K q (proEtOpenι U W) t = 0 →
          e • t = 0 := by
  obtain ⟨e, he, h₁, h₀⟩ := exists_isIdempotentElem_of_isClosed hW O
  refine ⟨e, ⟨he, Subtype.ext (h₁ _ (hψ ⟨_, rfl⟩))⟩, fun ψ' h ↦ ?_, fun t ht ↦
    smul_eq_zero_of_cohomologyRestrict hW h₁ h₀ ht⟩
  rintro _ ⟨x, rfl⟩
  by_contra hx
  have := (h₀ _ hx).symm.trans ((congrArg (fun y ↦ e.1.down.1 (ψ'.left y))
    (Subsingleton.elim (α := PrimeSpectrum _) x ⊥)).trans (congrArg Subtype.val h))
  exact zero_ne_one this

variable {ϖ : O} {N N' : (Spec (.of V)).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}

/-- The cohomology modules form an adic family if the two neighbours in the long exact sequence are
locally constant. -/
theorem ReductionSequence.isAdicFamily (D : ReductionSequence K q ϖ N N')
    (hN : IsLocallyConstantPresheaf (fractionPoint V) N)
    (hN' : IsLocallyConstantPresheaf (fractionPoint V) N')
    (hK : ∀ U, HasAdicSums (constantSubring O (op U) ϖ) (SectionCohomology K q U))
    (hU : IsAffine U.left) :
    IsAdicFamily (constantSubring O (op U)) ϖ (cohomologyValue K q (U := U)) where
  hasAdicSums := hK U
  hasAdicSums₀ := hK (fractionPoint V)
  exists_smul_eq' {ψ t y} h := by
    have hΩ := isAffine_fractionPoint V
    obtain ⟨W, hW, hψ, h'⟩ := hN'.exists_map_eq_zero hU (ψ := ψ) (t := D.reduction U t) (by
      rw [← D.reduction_restrict]
      exact (D.reduction_eq_zero_iff hΩ _).2 ⟨y, h⟩)
    rw [← D.reduction_restrict, D.reduction_eq_zero_iff (isAffine_proEtOpen hW hU)] at h'
    obtain ⟨s, hs⟩ := h'
    obtain ⟨s, rfl⟩ := surjective_cohomologyRestrict hW K q s
    obtain ⟨e, he, -, h'⟩ := exists_mem_idempotentsAt (K := K) (q := q) hW hψ
    refine ⟨e, he, e • s, ?_⟩
    have := h' (t - constantSubring O (op U) ϖ • s) (by
      rw [map_sub, hs, sub_eq_zero, map_smulₛₗ]
      rfl)
    rwa [smul_sub, sub_eq_zero, smul_comm] at this
  exists_ne' {ψ t} h := by
    have hΩ := isAffine_fractionPoint V
    obtain ⟨W, hW, hψ, h'⟩ := hN'.exists_map_ne_zero hU (ψ := ψ) (t := D.reduction U t) (by
      rw [← D.reduction_restrict, Ne, D.reduction_eq_zero_iff hΩ]
      exact fun ⟨y, hy⟩ ↦ h y hy)
    obtain ⟨e, he, he', -⟩ := exists_mem_idempotentsAt (K := K) (q := q) hW hψ
    refine ⟨e, he, fun ψ' hψ' y hy ↦ h' ψ' (he' ψ' hψ') ?_⟩
    rw [← D.reduction_restrict]
    exact (D.reduction_eq_zero_iff hΩ _).2 ⟨y, hy⟩
  exists_torsion ψ := by
    have hΩ := isAffine_fractionPoint V
    have := hN.finite
    choose z hz using hN.surjective hU ψ
    obtain ⟨e, he, h⟩ := exists_idempotent_forall (ev := valueAt O) (ψ := ψ)
      (P := fun (y : {y : N.obj (op (fractionPoint V)) × N.obj (op (fractionPoint V)) //
        y.1 ≠ y.2}) ψ' ↦ N.map ψ'.op (z y.1.1 - z y.1.2) ≠ 0) fun y ↦ by
          obtain ⟨W, hW, hψ, h'⟩ := hN.exists_map_ne_zero hU (ψ := ψ) (t := z y.1.1 - z y.1.2)
            (by rw [map_sub, hz, hz, sub_ne_zero]; exact y.2)
          obtain ⟨e, he, he', -⟩ := exists_mem_idempotentsAt (K := K) (q := q) hW hψ
          exact ⟨e, he, fun ψ' hψ' ↦ h' ψ' (he' ψ' hψ')⟩
    choose τ hτ using fun y ↦ (D.bijective_toH hU).2 (D.δ.app (op U) (z y))
    obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin (N.obj (op (fractionPoint V)))
    refine ⟨e, he, n, fun k ↦ τ (i.symm k), fun k ↦ (D.smul_eq_zero_iff hU _).2 ⟨_, (hτ _).symm⟩,
      fun ψ' hψ' y hy ↦ ?_⟩
    obtain ⟨x, hx⟩ := (D.smul_eq_zero_iff hΩ y).1 hy
    have h₁ : Function.Injective fun x ↦ N.map ψ'.op (z x) := fun x x' h' ↦ by
      by_contra h₂
      exact h ψ' hψ' ⟨(x, x'), h₂⟩ (by rw [map_sub, sub_eq_zero]; exact h')
    obtain ⟨x, rfl⟩ := Finite.surjective_of_injective h₁ x
    refine ⟨i x, (D.bijective_toH hΩ).1 ?_⟩
    refine (D.toH_restrict ψ' _).trans ((congrArg (fun x ↦ D.H.map ψ'.op (D.toH U (τ x)))
      (i.symm_apply_apply x)).trans ?_)
    rw [hτ, ← hx]
    exact (NatTrans.naturality_apply D.δ ψ'.op _).symm

/-- Idempotents give open and closed subsets. -/
theorem exists_isClosed_of_mem_idempotentsAt {ψ : fractionPoint V ⟶ U}
    {e : subringSections O (Spec (.of V)) (op U)} (he : e ∈ idempotentsAt (valueAt O) ψ) :
    ∃ W : U.left.Opens, IsClosed (W : Set U.left) ∧ Set.range ψ.left ⊆ W ∧
      subringRestrict O (proEtOpenι U W) e = 1 := by
  let f := e.1.down.1
  have hf (x : U.left) : f x = 0 ∨ f x = 1 := IsIdempotentElem.iff_eq_zero_or_one.1
    (congrArg (fun e : subringSections O (Spec (.of V)) (op U) ↦ e.1.down.1 x) he.1)
  have h : {x | f x = 1} = {x | f x = 0}ᶜ := Set.ext fun x ↦
    ⟨fun h h' ↦ zero_ne_one (h'.symm.trans h), (hf x).resolve_left⟩
  refine ⟨⟨{x | f x = 1}, h ▸ (isClosed_singleton.preimage f.continuous).isOpen_compl⟩,
    isClosed_singleton.preimage f.continuous, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (congrArg (fun y ↦ f (ψ.left y)) (Subsingleton.elim (α := PrimeSpectrum _) x ⊥)).trans
      (congrArg Subtype.val he.2)
  · exact Subtype.ext (ULift.down_injective (Subtype.ext (ContinuousMap.ext fun x ↦ x.2)))

variable [IsNoetherianRing O]

/-- All elements of the fibre are values modulo `ϖ`. -/
theorem ReductionSequence.exists_eq_add_smul (D : ReductionSequence K q ϖ N N')
    (hN' : IsLocallyConstantPresheaf (fractionPoint V) N') (hU : IsAffine U.left)
    {q' : ℤ} {N'' : (Spec (.of V)).ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1}}
    (D' : ReductionSequence K q' ϖ N' N'')
    (h : ∀ {U : (Spec (.of V)).ProEt}, IsAffine U.left →
      Function.Exact (D.ι.app (op U)) (D'.δ.app (op U)))
    (hR : IsFunctionRing (constantSubring O (op U)) (valueAt (U := U) O) ϖ)
    (hK : IsAdicFamily (constantSubring O (op U)) ϖ (cohomologyValue K q' (U := U)))
    [Module.Finite O (SectionCohomology K q' (fractionPoint V))] (ψ : fractionPoint V ⟶ U)
    (y : SectionCohomology K q (fractionPoint V)) : ∃ t z, cohomologyValue K q ψ t = y + ϖ • z := by
  have hΩ := isAffine_fractionPoint V
  obtain ⟨m, hm⟩ := exists_torsion_exponent (F := SectionCohomology K q' (fractionPoint V)) ϖ
  obtain ⟨u, hu⟩ := hN'.surjective hU ψ (D.reduction _ y)
  obtain ⟨τ, hτ⟩ := (D'.bijective_toH hU).2 (D'.δ.app (op U) u)
  have h₁ : cohomologyValue K q' ψ τ = 0 := by
    refine (D'.bijective_toH hΩ).1 ((D'.toH_restrict ψ τ).trans ?_)
    rw [hτ, map_zero]
    exact (NatTrans.naturality_apply D'.δ ψ.op u).symm.trans ((h hΩ _).2 ⟨_, hu.symm⟩)
  obtain ⟨e, he, h₂⟩ := hK.exists_smul_eq_zero hR hm h₁ ((D'.smul_eq_zero_iff hU τ).2 ⟨u, hτ.symm⟩)
  obtain ⟨W, hW, hψ, h₃⟩ := exists_isClosed_of_mem_idempotentsAt he
  have hW' := isAffine_proEtOpen hW hU
  have h₄ : cohomologyRestrict K q' (proEtOpenι U W) τ = 0 := by
    have h₄ := map_smulₛₗ (cohomologyRestrict K q' (proEtOpenι U W)) e τ
    rwa [h₂, h₃, one_smul, map_zero, eq_comm] at h₄
  obtain ⟨x, hx⟩ := (h hW' (N'.map (proEtOpenι U W).op u)).1 (by
    refine (NatTrans.naturality_apply D'.δ _ u).trans ?_
    rw [← hτ, ← D'.toH_restrict, h₄, map_zero])
  obtain ⟨t, rfl⟩ := (D.bijective_toH hW').2 x
  obtain ⟨t, rfl⟩ := surjective_cohomologyRestrict hW K q t
  obtain ⟨g, rfl⟩ := exists_comp_proEtOpenι ψ hψ
  obtain ⟨z, hz⟩ := (D.reduction_eq_zero_iff hΩ (cohomologyValue K q _ t - y)).1 (by
    rw [map_sub, sub_eq_zero, ← hu]
    refine (D.reduction_restrict _ t).trans ?_
    rw [op_comp, N'.map_comp]
    exact congrArg (N'.map g.op) ((D.reduction_restrict _ t).symm.trans hx))
  exact ⟨t, z, eq_add_of_sub_eq' hz⟩

end Value

end ComparisonTheorems.GeometricCanonicalBasis
