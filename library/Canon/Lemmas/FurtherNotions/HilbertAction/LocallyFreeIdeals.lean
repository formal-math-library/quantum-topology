import Canon.Lemmas.FurtherNotions.HilbertAction.SmoothCharts
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPolynomial.Localization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Ideals with locally free quotients

The quotient of `A[y, x]` by an ideal is locally free of rank `n` exactly if near every point of the
spectrum of `A` some `n` monomials are a basis.  Ideals glue along open covers of the spectrum.

## Main definitions and results

* `Supplements.HilbertKTheory.IsOfColength n I`: the quotient by `I` is locally free of rank `n`.
* `Supplements.HilbertKTheory.isOfColength_iff_finrank`: the case of a field.
* `Supplements.HilbertKTheory.isOfColength_iff`: the bases of monomials.
* `Supplements.HilbertKTheory.IsOfColength.map`: change of the coefficients.
* `Supplements.HilbertKTheory.exists_ideal_map_eq`: the gluing of ideals.
-/

noncomputable section

universe u

open MvPolynomial

namespace Supplements.HilbertKTheory

theorem map_mon {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (m : ℕ × ℕ) :
    MvPolynomial.map φ (mon R m) = mon R' m := by
  simp [mon]

theorem map_map_ideal {A A' A'' : Type*} [CommRing A] [CommRing A'] [CommRing A''] (φ : A →+* A')
    (ψ : A' →+* A'') (I : Ideal (MvPolynomial (Fin 2) A)) :
    (I.map (MvPolynomial.map φ)).map (MvPolynomial.map ψ) = I.map (MvPolynomial.map (ψ.comp φ)) :=
  (Ideal.map_map _ _).trans (congrArg (Ideal.map · I) (RingHom.ext fun x => map_map φ ψ x))

/-! ### Bases of monomials -/

section Basis

variable {R R' : Type*} [CommRing R] [CommRing R'] {B : Finset (ℕ × ℕ)}
  {I : Ideal (MvPolynomial (Fin 2) R)}

theorem hasMonomialBasis_iff_bijective : HasMonomialBasis B I ↔ Function.Bijective
    (Finsupp.linearCombination R fun b : B => Ideal.Quotient.mk I (mon R b)) := by
  rw [Function.bijective_iff_existsUnique, HasMonomialBasis, Ideal.Quotient.mk_surjective.forall]
  refine forall_congr' fun f => ?_
  rw [Finsupp.equivFunOnFinite.existsUnique_congr_left]
  refine existsUnique_congr fun c => ?_
  rw [← Ideal.Quotient.eq, map_sum, eq_comm, Finsupp.linearCombination_apply,
    Finsupp.sum_fintype _ _ fun b : B => zero_smul R (Ideal.Quotient.mk I (mon R b))]
  rfl

/-- The basis of the quotient. -/
def HasMonomialBasis.basis (h : HasMonomialBasis B I) :
    Module.Basis B R (MvPolynomial (Fin 2) R ⧸ I) :=
  .ofRepr (LinearEquiv.ofBijective _ (hasMonomialBasis_iff_bijective.1 h)).symm

/-- Change of the coefficients keeps bases of monomials. -/
theorem HasMonomialBasis.map (φ : R →+* R') (h : HasMonomialBasis B I) :
    HasMonomialBasis B (I.map (MvPolynomial.map φ)) := by
  obtain ⟨c, hb, hm, hc⟩ := exists_coeff_of_ideals (M := {B}) (I := fun _ => I)
    (fun C => by rwa [Finset.mem_singleton.1 C.2]) fun _ _ _ => le_rfl
  let β : ({B} : Finset (Finset (ℕ × ℕ))) := ⟨B, Finset.mem_singleton_self B⟩
  obtain ⟨J, hJ, hJm⟩ := exists_ideal_of_coeff (B := B) (c := fun m b => φ (c β m b))
    (fun b b' => by rw [hb β, apply_ite φ, map_one, map_zero])
    fun m e b' => by
      rw [hm β β le_rfl, map_sum]
      exact Finset.sum_congr rfl fun b _ => map_mul φ _ _
  have hφ (m : ℕ × ℕ) : MvPolynomial.map φ (mon R m - ∑ b : B, c β m b • mon R b) =
      mon R' m - ∑ b : B, φ (c β m b) • mon R' b := by
    simp only [map_sub, map_sum, smul_eq_C_mul, map_mul, map_C, map_mon]
  have h1 : I.map (MvPolynomial.map φ) = J := le_antisymm
    (Ideal.map_le_iff_le_comap.2 (le_of_forall_sub_mem h (hc β) fun m => by
      rw [Ideal.mem_comap, hφ]
      exact hJm m))
    (le_of_forall_sub_mem hJ hJm fun m => hφ m ▸ Ideal.mem_map_of_mem _ (hc β m))
  exact h1 ▸ hJ

end Basis

/-! ### Localisation -/

section Localisation

variable {A : Type*} [CommRing A]

attribute [local instance] algebraMvPolynomial

section Module

variable (S : Submonoid A) (A' : Type*) [CommRing A'] [Algebra A A'] [IsLocalization S A']
  (I : Ideal (MvPolynomial (Fin 2) A))

/-- The quotient over a localisation of `A` is a localisation. -/
theorem exists_isLocalizedModule : ∃ f : (MvPolynomial (Fin 2) A ⧸ I) →ₗ[A]
    (MvPolynomial (Fin 2) A' ⧸ I.map (MvPolynomial.map (algebraMap A A'))), IsLocalizedModule S f ∧
      ∀ p, f (Ideal.Quotient.mk I p) =
        Ideal.Quotient.mk _ (MvPolynomial.map (algebraMap A A') p) := by
  have h : IsScalarTower A (MvPolynomial (Fin 2) A ⧸ I) (MvPolynomial (Fin 2) A' ⧸
      I.map (algebraMap (MvPolynomial (Fin 2) A) (MvPolynomial (Fin 2) A'))) :=
    ⟨fun a x y => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine congrArg (Ideal.Quotient.mk _) (?_ : MvPolynomial.map (algebraMap A A') (a • p) * q =
        a • (MvPolynomial.map (algebraMap A A') p * q))
      rw [smul_eq_C_mul, map_mul, map_C, mul_assoc, ← smul_eq_C_mul, algebraMap_smul]⟩
  have h' : Algebra.algebraMapSubmonoid (MvPolynomial (Fin 2) A ⧸ I) S =
      Algebra.algebraMapSubmonoid (MvPolynomial (Fin 2) A ⧸ I)
        (S.map (C : A →+* MvPolynomial (Fin 2) A)) :=
    (Submonoid.map_map _ _ _).symm
  have hloc : IsLocalizedModule S (IsScalarTower.toAlgHom A (MvPolynomial (Fin 2) A ⧸ I)
      (MvPolynomial (Fin 2) A' ⧸ I.map (algebraMap (MvPolynomial (Fin 2) A)
        (MvPolynomial (Fin 2) A')))).toLinearMap :=
    isLocalizedModule_iff_isLocalization.2 (h' ▸ inferInstance)
  exact ⟨_, hloc, fun _ => rfl⟩

theorem hasMonomialBasis_map_iff {B : Finset (ℕ × ℕ)} :
    HasMonomialBasis B (I.map (MvPolynomial.map (algebraMap A A'))) ↔
      Function.Bijective (LocalizedModule.map S
        (Finsupp.linearCombination A fun b : B => Ideal.Quotient.mk I (mon A b))) := by
  obtain ⟨f, hf, hfm⟩ := exists_isLocalizedModule S A' I
  have h : (fun b : B => Ideal.Quotient.mk _ (mon A' b)) =
      f ∘ fun b : B => Ideal.Quotient.mk I (mon A b) :=
    funext fun b => by rw [Function.comp_apply, hfm, map_mon]
  rw [← IsLocalizedModule.map_bijective_iff_localizedModuleMap_bijective
    (Finsupp.mapRange.linearMap (Algebra.linearMap A A')) f, hasMonomialBasis_iff_bijective, h,
    IsLocalizedModule.map_linearCombination S A' f]
  rfl

end Module

theorem map_mem_map_iff {a : A} {I : Ideal (MvPolynomial (Fin 2) A)}
    {x : MvPolynomial (Fin 2) A} : MvPolynomial.map (algebraMap A (Localization.Away a)) x ∈
      I.map (MvPolynomial.map (algebraMap A (Localization.Away a))) ↔ ∃ k : ℕ, a ^ k • x ∈ I := by
  refine (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((Submonoid.powers a).map (C (σ := Fin 2))) (MvPolynomial (Fin 2) (Localization.Away a))
      I x).trans ?_
  simp [Submonoid.mem_powers_iff, smul_eq_C_mul]

/-- Powers of `a` are common denominators. -/
theorem exists_mul_eq_map {a : A} (y : MvPolynomial (Fin 2) (Localization.Away a)) :
    ∃ (k : ℕ) (x : MvPolynomial (Fin 2) A),
      C (algebraMap A (Localization.Away a) a ^ k) * y = MvPolynomial.map (algebraMap A _) x := by
  obtain ⟨⟨x, _, _, ⟨k, rfl⟩, rfl⟩, hx⟩ :=
    IsLocalization.surj ((Submonoid.powers a).map (C (σ := Fin 2))) y
  refine ⟨k, x, (mul_comm _ _).trans (Eq.trans ?_ hx)⟩
  rw [← map_pow, ← map_C]
  rfl

end Localisation

/-- A member of a cover that contains a given point. -/
theorem exists_notMem_of_span_eq_top {A : Type*} [CommRing A] {t : Set A} (ht : Ideal.span t = ⊤)
    (p : PrimeSpectrum A) : ∃ a ∈ t, a ∉ p.asIdeal := by
  by_contra! h
  exact p.isPrime.ne_top (top_le_iff.1 (ht ▸ Ideal.span_le.2 h))

/-- A property that holds near every point holds on a finite cover. -/
theorem exists_finset_span_eq_top {A : Type*} [CommRing A] {P : A → Prop}
    (h : ∀ p : PrimeSpectrum A, ∃ a ∉ p.asIdeal, P a) :
    ∃ t : Finset A, Ideal.span (t : Set A) = ⊤ ∧ ∀ a ∈ t, P a := by
  have h1 : Ideal.span {a | P a} = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨a, ha, hP⟩ := h ⟨𝔪, h𝔪.isPrime⟩
    exact ha (hle (Ideal.subset_span hP))
  obtain ⟨t, ht, ht'⟩ := (Ideal.span_eq_top_iff_finite _).1 h1
  exact ⟨t, ht', ht⟩

/-! ### Locally free quotients -/

/-- The quotient by the ideal is locally free of rank `n`. -/
def IsOfColength {A : Type*} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin 2) A)) : Prop :=
  Module.Finite A (MvPolynomial (Fin 2) A ⧸ I) ∧ Module.Projective A (MvPolynomial (Fin 2) A ⧸ I) ∧
    ∀ p, Module.rankAtStalk (R := A) (MvPolynomial (Fin 2) A ⧸ I) p = n

/-- Over a field the quotient has the dimension `n`. -/
theorem isOfColength_iff_finrank {K : Type*} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin 2) K)} : IsOfColength n I ↔
      Module.Finite K (MvPolynomial (Fin 2) K ⧸ I) ∧
        Module.finrank K (MvPolynomial (Fin 2) K ⧸ I) = n := by
  rw [IsOfColength, Module.rankAtStalk_eq_finrank_of_free]
  exact and_congr_right fun _ => ⟨fun h => h.2 ⊥, fun h => ⟨inferInstance, fun _ => h⟩⟩

section Colength

variable {A : Type u} [CommRing A] {n : ℕ} {I : Ideal (MvPolynomial (Fin 2) A)}

theorem exists_hasMonomialBasis_away (h : IsOfColength n I) (p : PrimeSpectrum A) :
    ∃ a ∉ p.asIdeal, ∃ B : Finset (ℕ × ℕ), B.card = n ∧
      HasMonomialBasis B (I.map (MvPolynomial.map (algebraMap A (Localization.Away a)))) := by
  obtain ⟨_, _, hn⟩ := h
  let Q := MvPolynomial (Fin 2) A ⧸ I
  let R := Localization.AtPrime p.asIdeal
  let P := LocalizedModule p.asIdeal.primeCompl Q
  have : Module.FinitePresentation A Q := Module.finitePresentation_of_projective A Q
  let ι : Q →ₗ[A] P := LocalizedModule.mkLinearMap p.asIdeal.primeCompl Q
  let v : ULift.{u} (ℕ × ℕ) → P := fun m => ι (Ideal.Quotient.mk I (mon A m.down))
  have hv : Submodule.span R (Set.range v) = ⊤ := by
    have h1 : Submodule.span A (Set.range fun m => Ideal.Quotient.mk I (mon A m)) = ⊤ := by
      have h2 := congrArg (Submodule.map (Ideal.Quotient.mkₐ A I).toLinearMap)
        (basisMonomials (Fin 2) A).span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
        LinearMap.range_eq_top.2 Ideal.Quotient.mk_surjective] at h2
      rw [eq_top_iff, ← h2, Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      refine Submodule.subset_span ⟨(s 0, s 1), ?_⟩
      rw [Function.comp_apply, coe_basisMonomials]
      exact congrArg (Ideal.Quotient.mk I) (monomial_eq_mon s).symm
    have h2 : v = (ι ∘ fun m => Ideal.Quotient.mk I (mon A m)) ∘ Equiv.ulift := rfl
    rw [h2, Equiv.ulift.surjective.range_comp, Set.range_comp]
    exact span_eq_top_of_isLocalizedModule R p.asIdeal.primeCompl ι h1
  obtain ⟨κ, a, b, hb⟩ := Module.exists_basis_of_span_of_flat v hv
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite κ
  have hinj : Function.Injective fun i => (a i).down := fun i j hij =>
    b.injective (by rw [hb, hb, ULift.down_injective hij])
  let B : Finset (ℕ × ℕ) := Finset.univ.map ⟨_, hinj⟩
  let e : κ ≃ B := (Equiv.ofInjective _ hinj).trans (Equiv.subtypeEquivRight fun m => by simp [B])
  have hbij : Function.Bijective
      (Finsupp.linearCombination R (ι ∘ fun m : B => Ideal.Quotient.mk I (mon A m))) := by
    have h1 : ι ∘ (fun m : B => Ideal.Quotient.mk I (mon A m)) = b.reindex e := funext fun m => by
      obtain ⟨i, rfl⟩ := e.surjective m
      rw [Module.Basis.reindex_apply, e.symm_apply_apply, hb]
      rfl
    rw [h1, ← Module.Basis.coe_repr_symm]
    exact (b.reindex e).repr.symm.bijective
  obtain ⟨g, hg, h⟩ := Module.FinitePresentation.exists_notMem_bijective
    (Finsupp.linearCombination A fun m : B => Ideal.Quotient.mk I (mon A m)) p.asIdeal
    (Finsupp.mapRange.linearMap (Algebra.linearMap A R)) ι (by
      rw [IsLocalizedModule.map_linearCombination p.asIdeal.primeCompl R ι]
      exact hbij)
  refine ⟨g, hg, B, ?_, (hasMonomialBasis_map_iff (Submonoid.powers g) _ I).2 h⟩
  rw [Finset.card_map, Finset.card_univ, ← hn p]
  exact (Module.finrank_eq_card_basis b).symm

theorem isOfColength_of_hasMonomialBasis (h : ∀ p : PrimeSpectrum A, ∃ a ∉ p.asIdeal,
    ∃ B : Finset (ℕ × ℕ), B.card = n ∧
      HasMonomialBasis B (I.map (MvPolynomial.map (algebraMap A (Localization.Away a))))) :
    IsOfColength n I := by
  obtain ⟨t, ht, h⟩ := exists_finset_span_eq_top h
  choose B hB hI using fun a : (t : Set A) => h a.1 a.2
  let R (a : (t : Set A)) := Localization.Away a.1
  choose f hf hfm using fun a : (t : Set A) =>
    exists_isLocalizedModule (Submonoid.powers a.1) (R a) I
  have hfree (a : (t : Set A)) : Module.Free (R a)
      (MvPolynomial (Fin 2) (R a) ⧸ I.map (MvPolynomial.map (algebraMap A (R a)))) :=
    .of_basis (hI a).basis
  have hfin (a : (t : Set A)) : Module.Finite (R a)
      (MvPolynomial (Fin 2) (R a) ⧸ I.map (MvPolynomial.map (algebraMap A (R a)))) :=
    .of_basis (hI a).basis
  have hfp : Module.FinitePresentation A (MvPolynomial (Fin 2) A ⧸ I) :=
    .of_localizationSpan' (Rₚ := R) _ ht f fun a => Module.finitePresentation_of_projective _ _
  have hflat : Module.Flat A (MvPolynomial (Fin 2) A ⧸ I) :=
    Module.flat_of_isLocalized_span A _ _ ht _ f fun a =>
      have := IsLocalization.flat (R a) (Submonoid.powers a.1)
      Module.Flat.trans A (R a) _
  refine ⟨inferInstance, Module.Flat.projective_of_finitePresentation, fun p => ?_⟩
  obtain ⟨a, ha, hp⟩ := exists_notMem_of_span_eq_top ht p
  lift a to (t : Set A) using ha
  obtain ⟨q, hq⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (R a))) := by
    rw [PrimeSpectrum.localization_away_comap_range (R a) a.1]
    exact hp
  have := q.nontrivial
  rw [← hq, ← Module.rankAtStalk_isBaseChange
    (IsLocalizedModule.isBaseChange (Submonoid.powers a.1) (R a) (f a)),
    Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Module.finrank_eq_card_basis (hI a).basis, ← hB a]
  simp

/-- **The quotient is locally free of rank `n`** exactly if near every point some `n` monomials are
a basis. -/
theorem isOfColength_iff : IsOfColength n I ↔ ∀ p : PrimeSpectrum A, ∃ a ∉ p.asIdeal,
    ∃ B : Finset (ℕ × ℕ), B.card = n ∧
      HasMonomialBasis B (I.map (MvPolynomial.map (algebraMap A (Localization.Away a)))) :=
  ⟨exists_hasMonomialBasis_away, isOfColength_of_hasMonomialBasis⟩

theorem HasMonomialBasis.isOfColength {B : Finset (ℕ × ℕ)} (h : HasMonomialBasis B I) :
    IsOfColength B.card I :=
  isOfColength_iff.2 fun p => ⟨1, p.isPrime.one_notMem, B, rfl, h.map _⟩

/-- Change of the coefficients keeps locally free quotients. -/
theorem IsOfColength.map {A' : Type*} [CommRing A'] (h : IsOfColength n I) (φ : A →+* A') :
    IsOfColength n (I.map (MvPolynomial.map φ)) := by
  rw [isOfColength_iff] at h ⊢
  intro p
  obtain ⟨a, ha, B, hB, hI⟩ := h (p.comap φ)
  refine ⟨φ a, ha, B, hB, ?_⟩
  have h1 := hI.map (IsLocalization.Away.map (Localization.Away a) (Localization.Away (φ a)) φ a)
  rwa [map_map_ideal, IsLocalization.Away.map, IsLocalization.map_comp, ← map_map_ideal] at h1

end Colength

/-! ### Gluing -/

section Glue

variable {A : Type u} [CommRing A]

/-- Ideals can be compared locally. -/
theorem le_of_map_le {t : Set A} (ht : Ideal.span t = ⊤) {I J : Ideal (MvPolynomial (Fin 2) A)}
    (h : ∀ a ∈ t, I.map (MvPolynomial.map (algebraMap A (Localization.Away a))) ≤
      J.map (MvPolynomial.map (algebraMap A (Localization.Away a)))) : I ≤ J := fun x hx =>
  Submodule.mem_of_span_eq_top_of_smul_pow_mem (J.restrictScalars A) t ht x fun a =>
    map_mem_map_iff.1 (h a a.2 (Ideal.mem_map_of_mem _ hx))

/-- If two ideals agree on the intersection of two open sets, then a polynomial in one of them has a
multiple in the other. -/
theorem exists_pow_smul_mem {a b : A} {I : Ideal (MvPolynomial (Fin 2) (Localization.Away a))}
    {J : Ideal (MvPolynomial (Fin 2) (Localization.Away b))}
    (h : ∀ (R : Type u) [CommRing R] (α : Localization.Away a →+* R)
      (β : Localization.Away b →+* R), α.comp (algebraMap A _) = β.comp (algebraMap A _) →
        I.map (MvPolynomial.map α) = J.map (MvPolynomial.map β))
    {x : MvPolynomial (Fin 2) A} (hx : MvPolynomial.map (algebraMap A _) x ∈ I) :
    ∃ k : ℕ, a ^ k • x ∈ J.comap (MvPolynomial.map (algebraMap A _)) := by
  let r := algebraMap A (Localization.Away b) a
  have hu : IsUnit ((algebraMap (Localization.Away b) (Localization.Away r)).comp
      (algebraMap A (Localization.Away b)) a) :=
    IsLocalization.Away.algebraMap_isUnit r
  have h1 := Ideal.mem_map_of_mem (MvPolynomial.map (IsLocalization.Away.lift a hu)) hx
  rw [h _ _ _ (IsLocalization.Away.lift_comp a hu), map_map, IsLocalization.Away.lift_comp,
    ← map_map] at h1
  obtain ⟨k, hk⟩ := map_mem_map_iff.1 h1
  refine ⟨k, ?_⟩
  rw [Ideal.mem_comap, smul_eq_C_mul, map_mul, map_C, map_pow, ← smul_eq_C_mul]
  exact hk

/-- **Ideals glue** if they agree on the intersections of the open sets. -/
theorem exists_ideal_map_eq {t : Finset A}
    (J : ∀ a : t, Ideal (MvPolynomial (Fin 2) (Localization.Away a.1)))
    (h : ∀ (a b : t) (R : Type u) [CommRing R] (α : Localization.Away a.1 →+* R)
      (β : Localization.Away b.1 →+* R), α.comp (algebraMap A _) = β.comp (algebraMap A _) →
        (J a).map (MvPolynomial.map α) = (J b).map (MvPolynomial.map β)) :
    ∃ I : Ideal (MvPolynomial (Fin 2) A),
      ∀ a : t, I.map (MvPolynomial.map (algebraMap A (Localization.Away a.1))) = J a := by
  classical
  refine ⟨⨅ a : t, (J a).comap (MvPolynomial.map (algebraMap A _)), fun a => le_antisymm
    (Ideal.map_le_iff_le_comap.2 (iInf_le _ a)) fun y hy => ?_⟩
  obtain ⟨k, x, hx⟩ := exists_mul_eq_map y
  choose m hm using fun b => exists_pow_smul_mem (h a b) (hx ▸ (J a).mul_mem_left _ hy)
  have hI : a.1 ^ (∑ b, m b) • x ∈ ⨅ b : t, (J b).comap (MvPolynomial.map (algebraMap A _)) := by
    rw [Ideal.mem_iInf]
    intro b
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ b), pow_add, mul_smul]
    exact Submodule.smul_of_tower_mem _ _ (hm b)
  have h1 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap A (Localization.Away a.1))) hI
  rw [smul_eq_C_mul, map_mul, map_C, ← hx, ← mul_assoc, ← map_mul, map_pow, ← pow_add] at h1
  exact (Ideal.unit_mul_mem_iff_mem _
    (((IsLocalization.Away.algebraMap_isUnit a.1).pow _).map _)).1 h1

end Glue

end Supplements.HilbertKTheory

end
