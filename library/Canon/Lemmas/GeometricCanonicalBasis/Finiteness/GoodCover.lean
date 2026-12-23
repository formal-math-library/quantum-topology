import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.EtaleSections

/-!
# Covers adapted to an open subscheme

Let `W` be a quasi-compact open subscheme of a scheme `X`. The pro-étale site of `X` has enough
affine objects over which all étale covers split and that either lie over `W`, or have no proper
open subset that contains their points outside `W`. A section that is zero near these points is zero
on the objects of the second kind. So extensions by zero can be computed on such objects.

## Main results

* `exists_weaklyEtale_prod`: the covers for affine schemes.
* `exists_disjointUnion_of_isOpenImmersion`, `mem_topology_of_isOpenImmersion`: the covers in the
  pro-étale site.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry StatementNotions

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section Rings

variable {C : Type u} [CommRing C]

/-- The elements of a ring that are `1` modulo an ideal. -/
def oneAdd (I : Ideal C) : Submonoid C := Submonoid.comap (Ideal.Quotient.mk I) ⊥

/-- An element is `1` modulo an ideal if and only if its difference to `1` lies in the ideal. -/
theorem mem_oneAdd {I : Ideal C} {x : C} : x ∈ oneAdd I ↔ x - 1 ∈ I := by
  rw [oneAdd, Submonoid.mem_comap, Submonoid.mem_bot, ← Ideal.Quotient.eq, map_one]

/-- If all étale covers of a ring split, then the ring maps onto its localisation at the elements
that are `1` modulo an ideal. -/
theorem surjective_algebraMap_oneAdd [HasEtaleSections C] (I : Ideal C) :
    Function.Surjective (algebraMap C (Localization (oneAdd I))) := fun x ↦ by
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (oneAdd I) x
  obtain ⟨e, he, ⟨t, ht⟩, h2⟩ := exists_isIdempotentElem_dvd (add_sub_cancel s.1 1)
  have h3 : e ∈ oneAdd I := by
    rw [mem_oneAdd, ← neg_sub, neg_mem_iff]
    refine I.mem_of_dvd h2 ?_
    rw [← neg_sub, neg_mem_iff]
    exact mem_oneAdd.1 s.2
  have h1 : algebraMap C (Localization (oneAdd I)) e = 1 :=
    (IsLocalization.map_units (Localization (oneAdd I)) (⟨e, h3⟩ : oneAdd I)).mul_left_cancel
      (by rw [mul_one, ← map_mul, he.eq])
  refine ⟨a * t, (IsLocalization.eq_mk'_iff_mul_eq).2 ?_⟩
  rw [← map_mul, mul_assoc, mul_comm t, ← ht, map_mul, h1, mul_one]

/-- If all étale covers of a ring split, then so do those of its localisation at the elements that
are `1` modulo an ideal. -/
instance hasEtaleSections_oneAdd [HasEtaleSections C] (I : Ideal C) :
    HasEtaleSections (Localization (oneAdd I)) :=
  have : Algebra.IsIntegral C (Localization (oneAdd I)) :=
    .of_surjective (Algebra.ofId C _) (surjective_algebraMap_oneAdd I)
  hasEtaleSections_of_isIntegral C _

/-- An ideal lies in the Jacobson radical of the localisation at the elements that are `1` modulo
it. -/
theorem map_oneAdd_le_jacobson (I : Ideal C) :
    I.map (algebraMap C (Localization (oneAdd I))) ≤ Ideal.jacobson ⊥ := fun x hx ↦ by
  refine Ideal.mem_jacobson_bot.2 fun y ↦ ?_
  obtain ⟨⟨a, s⟩, h⟩ := (IsLocalization.mem_map_algebraMap_iff (oneAdd I) _).1
    (Ideal.mul_mem_right y _ hx)
  have h1 : a.1 + s.1 ∈ oneAdd I := mem_oneAdd.2 (by
    rw [add_sub_assoc]
    exact add_mem a.2 (mem_oneAdd.1 s.2))
  refine isUnit_of_mul_isUnit_left (y := algebraMap C (Localization (oneAdd I)) s) ?_
  rw [add_mul, one_mul, h, ← map_add]
  exact IsLocalization.map_units _ (⟨_, h1⟩ : oneAdd I)

/-- Let `I` be a finitely generated ideal of a ring `R`. There are weakly étale `R`-algebras `D₁`
and `D₂` over which all étale covers split and whose spectra cover that of `R`, such that `I` lies
in the Jacobson radical of `D₁` and generates the unit ideal of `D₂`. -/
theorem exists_weaklyEtale_prod (R : Type u) [CommRing R] {I : Ideal R} (hI : I.FG) :
    ∃ (D₁ D₂ : Type u) (_ : CommRing D₁) (_ : CommRing D₂) (_ : Algebra R D₁) (_ : Algebra R D₂),
      HasEtaleSections D₁ ∧ HasEtaleSections D₂ ∧ Algebra.WeaklyEtale R D₁ ∧
      Algebra.WeaklyEtale R D₂ ∧ I.map (algebraMap R D₁) ≤ Ideal.jacobson ⊥ ∧
      I.map (algebraMap R D₂) = ⊤ ∧ ∀ p, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R D₁)) ∨
        p ∈ Set.range (PrimeSpectrum.comap (algebraMap R D₂)) := by
  obtain ⟨n, f, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hI
  set I := Ideal.span (Set.range f) with hI'
  obtain ⟨D, _, _, _, _, hD⟩ := exists_hasEtaleSections R
  have := weaklyEtale_of_ind_etaleAlgebras hD
  let D₁ := Localization (oneAdd (I.map (algebraMap R D)))
  have : Algebra.WeaklyEtale D D₁ := WeaklyEtale.of_isLocalization (oneAdd (I.map (algebraMap R D)))
  have : IsScalarTower R D D₁ := inferInstance
  have : Algebra.WeaklyEtale R D₁ := .trans R D D₁
  let R' := ∀ i, Localization.Away (f i)
  have (i : Fin n) : Algebra.Etale R (Localization.Away (f i)) := .of_isLocalizationAway (f i)
  have : Algebra.Etale R R' := inferInstance
  obtain ⟨D₂, _, _, _, _, hD₂⟩ := exists_hasEtaleSections R'
  have := weaklyEtale_of_ind_etaleAlgebras hD₂
  let : Algebra R D₂ := ((algebraMap R' D₂).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' D₂ := .of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.WeaklyEtale R D₂ := .trans R R' D₂
  refine ⟨D₁, D₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, ?_, fun p ↦ ?_⟩
  · rw [IsScalarTower.algebraMap_eq R D D₁, ← Ideal.map_map]
    exact map_oneAdd_le_jacobson _
  · have h1 : I.map (algebraMap R R') = ⊤ := by
      classical
      refine (Ideal.eq_top_iff_one _).2 ?_
      have h2 : (1 : R') = ∑ i, Pi.single i (IsLocalization.Away.invSelf (f i)) *
          algebraMap R R' (f i) := by
        refine funext fun j ↦ ?_
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · rw [Pi.mul_apply, Pi.single_eq_same, mul_comm, Pi.algebraMap_apply,
            IsLocalization.Away.mul_invSelf, Pi.one_apply]
        · intro i _ hij
          rw [Pi.mul_apply, Pi.single_eq_of_ne' hij, zero_mul]
        · exact fun h ↦ absurd (Finset.mem_univ j) h
      rw [h2]
      exact sum_mem fun i _ ↦ Ideal.mul_mem_left _ _
        (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨i, rfl⟩))
    rw [IsScalarTower.algebraMap_eq R R' D₂, ← Ideal.map_map, h1, Ideal.map_top]
  · by_cases hp : I ≤ p.asIdeal
    · obtain ⟨q, rfl⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := D) p
      have h1 : q ∈ Set.range (PrimeSpectrum.comap (algebraMap D D₁)) := by
        rw [PrimeSpectrum.localization_comap_range D₁ (oneAdd (I.map (algebraMap R D)))]
        refine Set.disjoint_left.2 fun s hs hsq ↦ q.2.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
        rw [← sub_sub_cancel s 1]
        exact sub_mem hsq (Ideal.map_le_iff_le_comap.2 hp (mem_oneAdd.1 hs))
      obtain ⟨q, rfl⟩ := h1
      refine .inl ⟨q, ?_⟩
      rw [← PrimeSpectrum.comap_comp_apply, ← IsScalarTower.algebraMap_eq]
    · obtain ⟨i, hi⟩ : ∃ i, f i ∉ p.asIdeal := by
        by_contra! h
        exact hp (Ideal.span_le.2 (Set.range_subset_iff.2 h))
      have h1 : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away (f i)))) := by
        rwa [PrimeSpectrum.localization_away_comap_range (Localization.Away (f i)) (f i)]
      obtain ⟨q, rfl⟩ := h1
      obtain ⟨r, hr⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (B := D₂)
        (PrimeSpectrum.comap (Pi.evalRingHom (fun i ↦ Localization.Away (f i)) i) q)
      refine .inr ⟨r, ?_⟩
      rw [IsScalarTower.algebraMap_eq R R' D₂, PrimeSpectrum.comap_comp_apply, hr,
        ← PrimeSpectrum.comap_comp_apply]
      rfl

end Rings

section Schemes

variable {W X : Scheme.{u}} (j : W ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

/-- The map of a disjoint union is surjective if its members are jointly surjective. -/
theorem surjective_disjointUnionDesc {ι : Type*} [Small.{u} ι] {V : ι → X.ProEt} {U : X.ProEt}
    (f : ∀ i, V i ⟶ U) (h : ∀ x, ∃ i y, (f i).left y = x) :
    Surjective (disjointUnionDesc V f).left := ⟨fun x ↦ by
  obtain ⟨i, y, hy⟩ := h x
  refine ⟨Sigma.ι (fun i ↦ (V i).left) i y, Eq.trans ?_ hy⟩
  exact (Scheme.Hom.comp_apply _ _ _).symm.trans
    (congrArg (fun f : (V i).left ⟶ U.left ↦ f y) (Sigma.ι_desc _ _))⟩

/-- The complement of a quasi-compact open subscheme in an affine scheme is given by finitely many
equations. -/
theorem exists_fg_zeroLocus {R : CommRingCat.{u}} (f : Spec R ⟶ X) :
    ∃ I : Ideal R, I.FG ∧ (PrimeSpectrum.zeroLocus (I : Set R))ᶜ = f ⁻¹' Set.range j := by
  refine PrimeSpectrum.isCompact_isOpen_iff_ideal.1 ⟨?_, ?_⟩
  · have h : Set.range (pullback.snd j f) = f ⁻¹' Set.range j :=
      IsOpenImmersion.range_pullbackSnd j f
    rw [← h]
    exact isCompact_range (pullback.snd j f).continuous
  · exact j.isOpenEmbedding.isOpen_range.preimage f.continuous

/-- An open set that contains the zeros of an ideal in the Jacobson radical is the whole
spectrum. -/
theorem eq_univ_of_zeroLocus_subset {R : Type*} [CommRing R] {I : Ideal R}
    (hI : I ≤ Ideal.jacobson ⊥) {O : Set (PrimeSpectrum R)} (hO : IsOpen O)
    (h : PrimeSpectrum.zeroLocus I ⊆ O) : O = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨m, hm, hx⟩ := x.asIdeal.exists_le_maximal x.2.ne_top
  exact ((PrimeSpectrum.le_iff_specializes x ⟨m, hm.isPrime⟩).1 hx).mem_open hO
    (h (hI.trans (sInf_le ⟨bot_le, hm⟩)))

set_option backward.isDefEq.respectTransparency.types false in
/-- Weakly étale algebras over the functions on an affine object of the pro-étale site are objects
of this site. -/
theorem exists_proEt_hom {U : X.ProEt} (hU : IsAffine U.left) (D : Type u) [CommRing D]
    [Algebra Γ(U.left, ⊤) D] [Algebra.WeaklyEtale Γ(U.left, ⊤) D] :
    ∃ (V : X.ProEt) (q : V ⟶ U) (e : V.left ≅ Spec (.of D)), ∀ x, q.left x =
      U.left.isoSpec.inv (PrimeSpectrum.comap (algebraMap Γ(U.left, ⊤) D) (e.hom x)) := by
  let f := Spec.map (CommRingCat.ofHom (algebraMap Γ(U.left, ⊤) D))
  have : WeaklyEtale f := (weaklyEtale_SpecMap_iff _ _).2 inferInstance
  let q : Scheme.ProEt.mk ((f ≫ U.left.isoSpec.inv) ≫ U.hom) ⟶ U :=
    MorphismProperty.Over.homMk (f ≫ U.left.isoSpec.inv) rfl
  exact ⟨_, q, Iso.refl _, fun _ ↦ rfl⟩

/-- Every affine object `U` of the pro-étale site is covered by two affine objects over which all
étale covers split: no proper open subset of the first contains its points outside a given
quasi-compact open subscheme of `X`, and the second lies over this subscheme. -/
theorem exists_disjointUnion_of_isOpenImmersion {U : X.ProEt} (hU : IsAffine U.left) :
    ∃ (V : Fin 2 → X.ProEt) (f : ∀ i, V i ⟶ U), (∀ i, IsAffine (V i).left) ∧
      (∀ i, HasEtaleSections Γ((V i).left, ⊤)) ∧
      (∀ O : (V 0).left.Opens, (∀ x, (V 0).hom x ∉ Set.range j → x ∈ O) → O = ⊤) ∧
      Set.range (V 1).hom ⊆ Set.range j ∧ Surjective (disjointUnionDesc V f).left := by
  obtain ⟨I, hI, h⟩ := exists_fg_zeroLocus j (U.left.isoSpec.inv ≫ U.hom)
  obtain ⟨D₁, D₂, _, _, _, _, _, _, _, _, h1, h2, h3⟩ := exists_weaklyEtale_prod Γ(U.left, ⊤) hI
  obtain ⟨V₁, q₁, e₁, hq₁⟩ := exists_proEt_hom hU D₁
  obtain ⟨V₂, q₂, e₂, hq₂⟩ := exists_proEt_hom hU D₂
  have hV₁ : IsAffine V₁.left := .of_isIso e₁.hom
  have hV₂ : IsAffine V₂.left := .of_isIso e₂.hom
  have h4 {V : X.ProEt} (q : V ⟶ U) {x : V.left} {y : PrimeSpectrum Γ(U.left, ⊤)}
      (hxy : q.left x = U.left.isoSpec.inv y) : V.hom x ∈ Set.range j ↔ ¬ I ≤ y.asIdeal := by
    have h5 : q.left ≫ U.hom = V.hom := Over.w q.hom
    have h6 : V.hom x = U.hom (U.left.isoSpec.inv y) :=
      (congrArg (fun f : V.left ⟶ X ↦ f x) h5.symm).trans (congrArg U.hom hxy)
    exact (iff_of_eq (congrArg (· ∈ Set.range j) h6)).trans (Set.ext_iff.1 h y).symm
  have h5 (O : V₁.left.Opens) (hO : ∀ x, V₁.hom x ∉ Set.range j → x ∈ O) : O = ⊤ := by
    have h6 (x) : e₁.hom (e₁.inv x) = x :=
      congrArg (fun f : Spec (.of D₁) ⟶ Spec (.of D₁) ↦ f x) e₁.inv_hom_id
    have h7 (x) : e₁.inv (e₁.hom x) = x := congrArg (fun f : V₁.left ⟶ V₁.left ↦ f x) e₁.hom_inv_id
    have h8 := eq_univ_of_zeroLocus_subset h1 (O.2.preimage e₁.inv.continuous) fun x hx ↦
      hO (e₁.inv x) fun h ↦ (h4 q₁ (hq₁ _)).1 h ((Ideal.map_le_iff_le_comap.1 hx).trans_eq
        (congrArg (fun x : PrimeSpectrum D₁ ↦ x.asIdeal.comap (algebraMap _ D₁)) (h6 x).symm))
    refine top_le_iff.1 fun x _ ↦ ?_
    have h9 : e₁.inv (e₁.hom x) ∈ O := h8.ge (Set.mem_univ (e₁.hom x))
    rwa [h7] at h9
  have h6 (x) : V₂.hom x ∈ Set.range j := (h4 q₂ (hq₂ x)).2 fun h ↦
    (e₂.hom x).2.ne_top (top_le_iff.1 (h2.symm.trans_le (Ideal.map_le_iff_le_comap.2 h)))
  refine ⟨![V₁, V₂], Fin.cons q₁ (Fin.cons q₂ finZeroElim), ?_, ?_, h5, Set.range_subset_iff.2 h6,
    surjective_disjointUnionDesc _ fun x ↦ ?_⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hV₁, hV₂⟩
  · rw [Fin.forall_fin_two]
    exact ⟨hasEtaleSections_of_ringEquiv
      ((Scheme.ΓSpecIso (.of D₁)).symm ≪≫ Scheme.Γ.mapIso e₁.op).commRingCatIsoToRingEquiv,
      hasEtaleSections_of_ringEquiv
      ((Scheme.ΓSpecIso (.of D₂)).symm ≪≫ Scheme.Γ.mapIso e₂.op).commRingCatIsoToRingEquiv⟩
  · obtain ⟨p, rfl⟩ : ∃ p, U.left.isoSpec.inv p = x := ⟨U.left.isoSpec.hom x,
      congrArg (fun f : U.left ⟶ U.left ↦ f x) U.left.isoSpec.hom_inv_id⟩
    obtain ⟨q, rfl⟩ | ⟨q, rfl⟩ := h3 p
    · refine ⟨0, e₁.inv q, (hq₁ _).trans (congrArg (fun x ↦ U.left.isoSpec.inv
        (PrimeSpectrum.comap (algebraMap _ D₁) x)) ?_)⟩
      exact congrArg (fun f : Spec (.of D₁) ⟶ Spec (.of D₁) ↦ f q) e₁.inv_hom_id
    · refine ⟨1, e₂.inv q, (hq₂ _).trans (congrArg (fun x ↦ U.left.isoSpec.inv
        (PrimeSpectrum.comap (algebraMap _ D₂) x)) ?_)⟩
      exact congrArg (fun f : Spec (.of D₂) ⟶ Spec (.of D₂) ↦ f q) e₂.inv_hom_id

/-- Let a quasi-compact open subscheme of `X` be given. A sieve on an object of the pro-étale site
is covering if it contains the maps from the affine objects over which all étale covers split and
that lie over the subscheme or have no proper open subset that contains their points outside it. -/
theorem mem_topology_of_isOpenImmersion {U : X.ProEt} {S : Sieve U}
    (h : ∀ (V : X.ProEt) (f : V ⟶ U), IsAffine V.left → HasEtaleSections Γ(V.left, ⊤) →
      (Set.range V.hom ⊆ Set.range j ∨
        ∀ O : V.left.Opens, (∀ x, V.hom x ∉ Set.range j → x ∈ O) → O = ⊤) → S f) :
    S ∈ Scheme.ProEt.topology X U := by
  refine mem_topology_of_forall_affine fun U' g hU' ↦ ?_
  obtain ⟨V, f, hV, h1, h2, h3, _⟩ := exists_disjointUnion_of_isOpenImmersion j hU'
  refine (Scheme.ProEt.topology X).transitive
    (generate_singleton_mem (disjointUnionDesc V f) hU' (isAffine_disjointUnion hV)) _ ?_
  rintro Y _ ⟨_, a, _, ⟨⟩, rfl⟩
  rw [Sieve.pullback_comp]
  refine (Scheme.ProEt.topology X).pullback_stable a
    ((Scheme.ProEt.topology X).superset_covering ?_ (generate_disjointUnionι_mem V))
  rw [Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  rw [Sieve.pullback_apply, disjointUnionι_desc]
  refine h _ _ (hV i) (h1 i) ?_
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  exacts [.inr h2, .inl h3]

end Schemes

end ComparisonTheorems.GeometricCanonicalBasis
