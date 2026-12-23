import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.GenericQuasiFinite
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Topology.KrullDimension

/-!
# Charts quasi-finite over affine space

If the fibre through the generic point of an integral scheme over a base has dimension at most
`r`, a non-empty affine open maps quasi-finitely to `r`-dimensional affine space over the base.
The transcendence degree of the generic point over its image is bounded by that dimension.

See more: Stacks Project, Tag 02NX.

## Main results

* `LanglandsTheory.trdeg_le_of_topologicalKrullDim_fibre_le`
* `LanglandsTheory.exists_locallyQuasiFinite_affineSpace`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Topology

noncomputable section

namespace LanglandsTheory

/-- **The transcendence degree at a prime is bounded by the dimension of its fibre.** -/
theorem trdeg_le_of_topologicalKrullDim_fibre_le {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.FiniteType A B] (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    [Q.LiesOver P] {r : ℕ}
    (h : topologicalKrullDim (PrimeSpectrum.comap (algebraMap A B) ⁻¹' {⟨P, ‹_›⟩}) ≤ r) :
    Algebra.trdeg (A ⧸ P) (B ⧸ Q) ≤ r := by
  have hinj : Function.Injective (algebraMap (A ⧸ P) (B ⧸ Q)) :=
    Ideal.quotientMap_injective' (Q.over_def P).ge
  have : FaithfulSMul (A ⧸ P) (B ⧸ Q) := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.FiniteType (A ⧸ P) (B ⧸ Q) := .of_restrictScalars_finiteType A _ _
  let M : Submonoid (B ⧸ Q) := Algebra.algebraMapSubmonoid (B ⧸ Q) (nonZeroDivisors (A ⧸ P))
  have hM : M ≤ nonZeroDivisors (B ⧸ Q) :=
    Submonoid.map_le_of_le_comap _ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  let K := FractionRing (A ⧸ P)
  let L := Localization M
  have : IsDomain L := IsLocalization.isDomain_localization hM
  let : Algebra K L := localizationAlgebra (nonZeroDivisors (A ⧸ P)) (B ⧸ Q)
  have : IsScalarTower (A ⧸ P) K L := .of_algebraMap_eq' (by
    rw [RingHom.algebraMap_toAlgebra, IsLocalization.map_comp]
    rfl)
  have hpush : Algebra.IsPushout (A ⧸ P) K (B ⧸ Q) L :=
    (Algebra.isPushout_of_isLocalization (nonZeroDivisors (A ⧸ P)) K (B ⧸ Q) L).symm
  have : Algebra.FiniteType K L :=
    Algebra.FiniteType.equiv (Algebra.FiniteType.baseChange (R := A ⧸ P) (A := B ⧸ Q) K)
      (Algebra.IsPushout.equiv (A ⧸ P) K (B ⧸ Q) L)
  have hL : Algebra.trdeg (A ⧸ P) (B ⧸ Q) ≤ Algebra.trdeg K L := by
    refine (trdeg_le_of_injective (IsScalarTower.toAlgHom (A ⧸ P) (B ⧸ Q) L)
      (IsLocalization.injective L hM)).trans ?_
    have : FaithfulSMul K L := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have : Algebra.IsAlgebraic (A ⧸ P) K := IsLocalization.isAlgebraic _ (nonZeroDivisors (A ⧸ P))
    rw [← trdeg_add_eq (A ⧸ P) K (A := L), trdeg_eq_zero, zero_add]
  obtain ⟨n, hn, hn'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim K (A := L)
  refine hL.trans (hn.trans_le (Nat.cast_le.2 ?_))
  let e : PrimeSpectrum L → PrimeSpectrum.comap (algebraMap A B) ⁻¹' {(⟨P, ‹_›⟩ : PrimeSpectrum A)} :=
    fun p => ⟨PrimeSpectrum.comap (Ideal.Quotient.mk Q) (PrimeSpectrum.comap (algebraMap (B ⧸ Q) L) p), by
      refine PrimeSpectrum.ext (le_antisymm (fun a ha => ?_) fun a ha => ?_)
      · by_contra ha'
        refine p.2.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (IsLocalization.map_units L
          (⟨_, Ideal.Quotient.mk P a, mem_nonZeroDivisors_of_ne_zero
            fun h => ha' (Ideal.Quotient.eq_zero_iff_mem.1 h), rfl⟩ : M)))
      · change algebraMap (B ⧸ Q) L (algebraMap A (B ⧸ Q) a) ∈ p.asIdeal
        rw [IsScalarTower.algebraMap_apply A (A ⧸ P) (B ⧸ Q), Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, map_zero]
        exact zero_mem _⟩
  have he : IsInducing e := by
    refine IsInducing.of_comp (g := Subtype.val) ?_ continuous_subtype_val ?_
    · exact Continuous.subtype_mk (by fun_prop) _
    · exact ((PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _
        Ideal.Quotient.mk_surjective).isInducing.comp
          (PrimeSpectrum.localization_comap_isEmbedding L M).isInducing)
  have := (he.topologicalKrullDim_le).trans h
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hn'] at this
  exact_mod_cast this

/-- A map between affine schemes and sections with quasi-finite evaluation give a quasi-finite map
to affine space. -/
theorem locallyQuasiFinite_homOfVector {X S : Scheme.{u}} [IsAffine X] [IsAffine S] {n : Type u}
    (f : X ⟶ S) (v : n → Γ(X, ⊤))
    (h : (MvPolynomial.eval₂Hom f.appTop.hom v).QuasiFinite) :
    LocallyQuasiFinite (AffineSpace.homOfVector f v) := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyQuasiFinite)]
  refine RingHom.QuasiFinite.of_comp
    (g := MvPolynomial.eval₂Hom (𝔸(n; S) ↘ S).appTop.hom (AffineSpace.coord S)) ?_
  convert h using 1
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]
  · rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
    exact AffineSpace.homOfVector_appTop_coord f v i

/-- The fibres of a map of affine opens on spectra embed in the fibres of the map. -/
theorem topologicalKrullDim_comap_preimage_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V)
    (q : PrimeSpectrum Γ(X, U)) :
    topologicalKrullDim (PrimeSpectrum.comap (f.appLE V U e).hom ⁻¹'
        {PrimeSpectrum.comap (f.appLE V U e).hom q}) ≤
      topologicalKrullDim (f ⁻¹' {f (hU.fromSpec q)}) := by
  have hcomm := IsAffineOpen.SpecMap_appLE_fromSpec f hV hU e
  have h₁ : ∀ p : Spec Γ(X, U), f (hU.fromSpec p) = hV.fromSpec (Spec.map (f.appLE V U e) p) :=
    fun p => congr($hcomm.symm p)
  let i : PrimeSpectrum.comap (f.appLE V U e).hom ⁻¹' {PrimeSpectrum.comap (f.appLE V U e).hom q} →
      f ⁻¹' {f (hU.fromSpec q)} := fun p => ⟨hU.fromSpec p.1,
    (h₁ p.1).trans ((congrArg (fun z => hV.fromSpec z) p.2).trans (h₁ q).symm)⟩
  exact IsInducing.topologicalKrullDim_le (f := i) (.of_comp (g := Subtype.val)
    ((hU.fromSpec.continuous.comp continuous_subtype_val).subtype_mk _)
    continuous_subtype_val (hU.fromSpec.isOpenEmbedding.isInducing.comp .subtypeVal))

/-- **A non-empty open quasi-finite over affine space**: an integral scheme over a base whose
fibre through the generic point has dimension at most `r` has a non-empty affine open with a
quasi-finite map to `r`-dimensional affine space over the base. -/
theorem exists_locallyQuasiFinite_affineSpace {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y)
    [LocallyOfFiniteType f] {r : ℕ}
    (h : topologicalKrullDim (f ⁻¹' {f (genericPoint X)}) ≤ r) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (U : Set X).Nonempty ∧
      ∃ ψ : U.toScheme ⟶ 𝔸(ULift.{u} (Fin r); Y),
        LocallyQuasiFinite ψ ∧ ψ ≫ 𝔸(ULift.{u} (Fin r); Y) ↘ Y = U.ι ≫ f := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := f (genericPoint X)) (by simp)
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V)
    (x := genericPoint X) hyV
  let φ := (f.appLE V U hUV).hom
  let : Algebra Γ(Y, V) Γ(X, U) := φ.toAlgebra
  have hft : φ.FiniteType := LocallyOfFiniteType.finiteType_appLE f hV hU hUV
  have : Algebra.FiniteType Γ(Y, V) Γ(X, U) := hft
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  let P : Ideal Γ(Y, V) := (⊥ : Ideal Γ(X, U)).comap φ
  have : (⊥ : Ideal Γ(X, U)).LiesOver P := ⟨rfl⟩
  have htr : Algebra.trdeg (Γ(Y, V) ⧸ P) (Γ(X, U) ⧸ (⊥ : Ideal Γ(X, U))) ≤ r := by
    refine trdeg_le_of_topologicalKrullDim_fibre_le P ⊥ ?_
    have hbot : hU.fromSpec (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(X, U)) = genericPoint X :=
      (congrArg (fun z => hU.fromSpec z) (genericPoint_eq_bot_of_affine Γ(X, U)).symm).trans
        (genericPoint_eq_of_isOpenImmersion _)
    have h' := topologicalKrullDim_comap_preimage_le f hU hV hUV ⟨⊥, Ideal.isPrime_bot⟩
    rw [hbot] at h'
    exact h'.trans h
  obtain ⟨g, hg, x, hqf⟩ := exists_quasiFinite_aeval_of_trdeg_le P (⊥ : Ideal Γ(X, U)) htr
  have hg0 : g ≠ 0 := fun h => hg (by simp [h])
  have hU' : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hle : X.basicOpen g ≤ f ⁻¹ᵁ V := (X.basicOpen_le g).trans hUV
  have := hU.isLocalization_basicOpen g
  have : IsAffine V.toScheme := hV
  have : IsAffine (X.basicOpen g).toScheme := hU'
  let res := (X.presheaf.map (homOfLE (X.basicOpen_le g)).op).hom
  let top := (X.basicOpen g).topIso.inv.hom
  let v : ULift.{u} (Fin r) → Γ((X.basicOpen g).toScheme, ⊤) := fun i => top (res (x i.down))
  let ψ' : (X.basicOpen g).toScheme ⟶ 𝔸(ULift.{u} (Fin r); V.toScheme) :=
    AffineSpace.homOfVector (f.resLE V (X.basicOpen g) hle) v
  refine ⟨X.basicOpen g, hU', ?_, ψ' ≫ AffineSpace.map _ V.ι, ?_, ?_⟩
  · rw [Set.nonempty_iff_ne_empty, Ne, ← TopologicalSpace.Opens.coe_bot, SetLike.coe_set_eq,
      basicOpen_eq_bot_iff]
    exact hg0
  · have : IsOpenImmersion (AffineSpace.map (ULift.{u} (Fin r)) V.ι) :=
      MorphismProperty.of_isPullback (AffineSpace.isPullback_map V.ι).flip inferInstance
    let e₀ := RingEquiv.quotientBot Γ(X, U)
    have hpow : Submonoid.powers (Ideal.Quotient.mk (⊥ : Ideal Γ(X, U)) g) ≤
        (Submonoid.powers g).comap e₀.toRingHom := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, by simp [e₀]⟩
    let ℓ : Localization.Away (Ideal.Quotient.mk (⊥ : Ideal Γ(X, U)) g) →+*
        Γ((X.basicOpen g).toScheme, ⊤) :=
      top.comp (IsLocalization.map Γ(X, X.basicOpen g) e₀.toRingHom hpow)
    have hℓ : Function.Surjective ℓ := by
      refine ((X.basicOpen g).topIso.commRingCatIsoToRingEquiv.symm.surjective).comp fun z => ?_
      obtain ⟨b, ⟨_, n, rfl⟩, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) z
      exact ⟨IsLocalization.mk' _ (Ideal.Quotient.mk _ b)
        (⟨Ideal.Quotient.mk _ g ^ n, n, rfl⟩ :
          Submonoid.powers (Ideal.Quotient.mk (⊥ : Ideal Γ(X, U)) g)), by
        rw [IsLocalization.map_mk']; congr 2⟩
    have hv : LocallyQuasiFinite ψ' := by
      refine locallyQuasiFinite_homOfVector _ v (RingHom.QuasiFinite.of_comp
        (g := (MvPolynomial.map V.topIso.inv.hom).comp
          (MvPolynomial.rename (R := Γ(Y, V)) ULift.up.{u}).toRingHom) ?_)
      convert (RingHom.QuasiFinite.of_finite (RingHom.Finite.of_surjective ℓ hℓ)).comp hqf using 1
      refine MvPolynomial.ringHom_ext (fun c => ?_) fun i => ?_
      · have hres : (f.resLE V (X.basicOpen g) hle).appTop (V.topIso.inv c) = top (res (φ c)) := by
          have h2 : V.topIso.inv ≫ (f.resLE V (X.basicOpen g) hle).appTop =
              (f.appLE V U hUV ≫ X.presheaf.map (homOfLE (X.basicOpen_le g)).op) ≫
                (X.basicOpen g).topIso.inv :=
            (congrArg (V.topIso.inv ≫ ·) (Scheme.Hom.resLE_app_top ..)).trans
              ((Iso.inv_hom_id_assoc V.topIso _).trans (congrArg (· ≫ (X.basicOpen g).topIso.inv)
                (Scheme.Hom.appLE_map f hUV (homOfLE (X.basicOpen_le g)).op).symm))
          exact congr($h2 c)
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_C, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C, MvPolynomial.aeval_C,
          ℓ, IsLocalization.map_eq]
        exact hres
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          MvPolynomial.rename_X, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.aeval_X,
          ℓ, IsLocalization.map_eq]
        rfl
    infer_instance
  · rw [Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over_assoc,
      Scheme.Hom.resLE_comp_ι]

end LanglandsTheory

end
