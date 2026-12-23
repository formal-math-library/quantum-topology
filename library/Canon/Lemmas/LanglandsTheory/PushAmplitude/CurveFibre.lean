import Canon.Lemmas.ClassicalLanglands.Picard.Descent.UniqueExtension
import Canon.Lemmas.LanglandsTheory.FibreDimension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.LabelExtension
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Canon.Lemmas.RingTheory.DimensionOfTangent

/-!
# A rational fibre of a dominant map to a curve

An affine variety with a point of a smooth projective curve that comes from no rational point at
its generic point has, inside any non-empty open, a closed subvariety over one rational point of
the curve of dimension one less.

See more: Stacks Project, Tag 00OY.

## Main results

* `LanglandsTheory.exists_isPrime_ringKrullDim_quotient_eq`: a component of full dimension;
* `LanglandsTheory.exists_rational_fibre`: the fibre.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
open ClassicalLanglands.CurveBridge

namespace LanglandsTheory

/-- A ring of finite dimension has a prime whose quotient has the same dimension. -/
theorem exists_isPrime_ringKrullDim_quotient_eq {R : Type*} [CommRing R] {d : ℕ}
    (hd : ringKrullDim R = d) : ∃ Q : Ideal R, Q.IsPrime ∧ ringKrullDim (R ⧸ Q) = d := by
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 hd.ge
  let Q := l.head.asIdeal
  refine ⟨Q, l.head.2, le_antisymm
    (hd ▸ ringKrullDim_le_of_surjective _ Ideal.Quotient.mk_surjective) ?_⟩
  have hle : ∀ i, Q ≤ (l i).asIdeal := fun i => l.monotone (Fin.zero_le i)
  have hker : ∀ i, RingHom.ker (Ideal.Quotient.mk Q) ≤ (l i).asIdeal := fun i =>
    Ideal.mk_ker.le.trans (hle i)
  let f : Fin (l.length + 1) → PrimeSpectrum (R ⧸ Q) := fun i =>
    ⟨(l i).asIdeal.map (Ideal.Quotient.mk Q),
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (hker i)⟩
  have hcomap : ∀ i, (f i).asIdeal.comap (Ideal.Quotient.mk Q) = (l i).asIdeal := fun i =>
    (Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective _).trans (sup_eq_left.2 (hker i))
  refine Order.le_krullDim_iff.2 ⟨LTSeries.mk l.length f (Fin.strictMono_iff_lt_succ.2 fun i => ?_),
    hl⟩
  have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
  refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun h => hlt.ne ?_
  rw [← hcomap, ← hcomap i.succ]
  exact congrArg (fun q => (PrimeSpectrum.asIdeal q).comap (Ideal.Quotient.mk Q)) h

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A closed subvariety over one rational point.**  For a point of the curve over a domain of
finite type of dimension `e`, not from a rational point at the generic point, and `g ≠ 0`, some
algebra of finite type under the domain has the point constant, `g` invertible, dimension at
least `e - 1` and no more rational points than the domain. -/
theorem exists_rational_fibre {A : CommAlgCat.{u} k} [IsDomain A] [Algebra.FiniteType k A]
    (p : testScheme A ⟶ X)
    (hp : ∀ x : testScheme (CommAlgCat.of k k) ⟶ X,
      testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (FractionRing A))) ≫ p ≠
        testHom (CommAlgCat.ofHom (Algebra.ofId k (FractionRing A))) ≫ x)
    {g : A} (hg : g ≠ 0) {e : ℕ} (he : ringKrullDim A = e) :
    ∃ (B : CommAlgCat.{u} k) (ι : A ⟶ B) (x : testScheme (CommAlgCat.of k k) ⟶ X) (n : ℕ),
      IsDomain B ∧ Algebra.FiniteType k B ∧ IsUnit (ι.hom g) ∧ e ≤ n + 1 ∧ ringKrullDim B = n ∧
        testHom ι ≫ p = testHom (CommAlgCat.ofHom (Algebra.ofId k B)) ≫ x ∧
        ∀ z z' : B ⟶ CommAlgCat.of k k, ι ≫ z = ι ≫ z' → z = z' := by
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  have := isIntegral_of_connected X.hom
  let p' : Spec (CommRingCat.of A) ⟶ X.left := p.left
  -- the generic point goes to the generic point
  have hgen : p' ⟨⊥, Ideal.isPrime_bot⟩ = genericPoint X.left := by
    let q := testHom (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A (FractionRing A))) ≫ p
    have hz := eq_genericPoint_of_not_constant (K := FractionRing A) q hp
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (FractionRing A))
    refine Eq.trans (congrArg p' (PrimeSpectrum.ext ?_)) hz
    exact ((RingHom.injective_iff_ker_eq_bot _).1
      (IsFractionRing.injective A (FractionRing A))).symm
  obtain ⟨V, hV, hη, hsm⟩ := exists_standardSmooth_chart X.hom (genericPoint X.left)
  let O := Γ(X.left, V)
  let _ : Algebra k O := (constants X.hom V).toAlgebra
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  have hj : hV.fromSpec ≫ X.hom = Spec.map (CommRingCat.ofHom (algebraMap k O)) := by
    rw [← (isAffineOpen_top (Spec (.of k))).SpecMap_appLE_fromSpec X.hom hV le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have : Algebra.IsStandardSmooth k O :=
    Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth 1
  have hOdim : ringKrullDim O = (1 : ℕ) :=
    Algebra.ringKrullDim_eq_of_isStandardSmoothOfRelativeDimension k 1
  -- a basic open over the chart
  obtain ⟨h, hh, hsub⟩ : ∃ h : A, h ≠ 0 ∧
      (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum A)) ⊆ p' ⁻¹' (V : Set X.left) := by
    obtain ⟨_, ⟨h, rfl⟩, hmem, hsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A) ∈ p' ⁻¹' (V : Set X.left) from
          (congrArg (fun z => z ∈ (V : Set X.left)) hgen).mpr hη)
        (V.isOpen.preimage p'.continuous)
    exact ⟨h, fun h0 => hmem (h0 ▸ Submodule.zero_mem _), hsub⟩
  have hhg : h * g ≠ 0 := mul_ne_zero hh hg
  let C := Localization.Away (h * g)
  have hle : Submonoid.powers (h * g) ≤ nonZeroDivisors A :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hhg
  have : IsDomain C := IsLocalization.isDomain_localization hle
  have : Algebra.FiniteType k C := (inferInstance : Algebra.FiniteType k A).trans inferInstance
  let loc : CommRingCat.of A ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap A C)
  let q : Spec (CommRingCat.of C) ⟶ X.left := Spec.map loc ≫ p'
  have hrange : Set.range q ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨z, rfl⟩
    rw [hV.range_fromSpec]
    refine hsub (show h ∉ ((Spec.map loc) z).asIdeal from fun hz => z.2.ne_top ?_)
    exact Ideal.eq_top_of_isUnit_mem _ hz (isUnit_of_mul_isUnit_left
      ((map_mul (algebraMap A C) h g) ▸ IsLocalization.Away.algebraMap_isUnit (h * g)))
  let φ : O ⟶ CommRingCat.of C := Spec.preimage (IsOpenImmersion.lift hV.fromSpec q hrange)
  have hφ : Spec.map φ ≫ hV.fromSpec = q :=
    (congrArg (· ≫ hV.fromSpec) (Spec.map_preimage _)).trans (IsOpenImmersion.lift_fac _ _ _)
  have hφk : φ.hom.comp (algebraMap k O) = algebraMap k C := by
    have h1 : Spec.map φ ≫ hV.fromSpec ≫ X.hom = Spec.map loc ≫ (testScheme A).hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ X.hom) hφ)).trans
        ((Category.assoc _ _ _).trans (congrArg (Spec.map loc ≫ ·) (Over.w p)))
    rw [hj] at h1
    refine (congrArg CommRingCat.Hom.hom (Spec.map_injective
      (a₁ := CommRingCat.ofHom (algebraMap k O) ≫ φ)
      (a₂ := CommRingCat.ofHom (algebraMap k A) ≫ loc)
      ((Spec.map_comp _ φ).trans (h1.trans (Spec.map_comp _ loc).symm)))).trans ?_
    exact (IsScalarTower.algebraMap_eq k A C).symm
  have hinj : Function.Injective φ.hom := by
    refine (RingHom.injective_iff_ker_eq_bot _).2 ?_
    have h1 : hV.fromSpec (PrimeSpectrum.comap φ.hom ⟨⊥, Ideal.isPrime_bot⟩) =
        hV.fromSpec (⊥ : PrimeSpectrum O) := by
      have hgO : hV.fromSpec (⊥ : PrimeSpectrum O) = genericPoint X.left := by
        have h2 := hV.primeIdealOf_genericPoint
        rw [genericPoint_eq_bot_of_affine] at h2
        rw [← h2, hV.fromSpec_primeIdealOf]
      refine (congrArg (fun f => f (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum C)) hφ).trans
        ((congrArg p' (PrimeSpectrum.ext ?_)).trans (hgen.trans hgO.symm))
      exact (RingHom.injective_iff_ker_eq_bot _).1
        (IsLocalization.injective (Localization.Away (h * g)) hle)
    exact congrArg PrimeSpectrum.asIdeal (hV.fromSpec.isOpenEmbedding.injective h1)
  let _ : Algebra O C := φ.hom.toAlgebra
  have : IsScalarTower k O C := .of_algebraMap_eq' hφk.symm
  have : FaithfulSMul O C := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : Algebra.FiniteType O C := .of_restrictScalars_finiteType k O C
  obtain ⟨g₀, hg₀, d, htr, hfib⟩ := exists_forall_ringKrullDim_fibre_eq (A := O) (B := C) k
  have hed : e = 1 + d := by
    obtain ⟨a, ha, ha'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := O)
    obtain ⟨b, hb, hb'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := C)
    obtain rfl : a = 1 := by exact_mod_cast ha'.symm.trans hOdim
    obtain rfl : b = e := by
      have hCA : ringKrullDim C = ringKrullDim A := ringKrullDim_away (k := k) A hhg
      exact_mod_cast hb'.symm.trans (hCA.trans he)
    have := trdeg_add_eq k O (A := C)
    rw [ha, hb, htr] at this
    exact_mod_cast this.symm
  obtain ⟨s, hs⟩ := Picard.exists_algHom_ne_zero (k := k) hg₀
  let I : Ideal C := (RingHom.ker s).map (algebraMap O C)
  obtain ⟨Q, hQ, hQdim⟩ := exists_isPrime_ringKrullDim_quotient_eq (hfib s hs)
  let B := (C ⧸ I) ⧸ Q
  let π : C →ₐ[k] B := (Ideal.Quotient.mkₐ k Q).comp (Ideal.Quotient.mkₐ k I)
  have hπ : Function.Surjective π :=
    Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have hsπ : π.toRingHom.comp φ.hom = (algebraMap k B).comp s.toRingHom := RingHom.ext fun o => by
    have h1 : Ideal.Quotient.mk I (φ.hom o) = Ideal.Quotient.mk I (algebraMap k C (s o)) :=
      Ideal.Quotient.eq.2 (by
        rw [← hφk, RingHom.comp_apply, ← map_sub]
        exact Ideal.mem_map_of_mem _ (RingHom.mem_ker.2 (by simp)))
    exact (congrArg (Ideal.Quotient.mk Q) h1).trans (AlgHom.commutes π _)
  let r : Spec (CommRingCat.of k) ⟶ X.left :=
    Spec.map (CommRingCat.ofHom s.toRingHom) ≫ hV.fromSpec
  have hr : r ≫ X.hom = (testScheme (CommAlgCat.of k k)).hom := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hj).trans
      ((Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)))
    exact CommRingCat.hom_ext s.comp_algebraMap
  refine ⟨CommAlgCat.of k B, CommAlgCat.ofHom (π.comp (IsScalarTower.toAlgHom k A C)),
    Over.homMk r hr, d, inferInstanceAs (IsDomain ((C ⧸ I) ⧸ Q)),
    (inferInstance : Algebra.FiniteType k C).of_surjective π hπ, ?_, by omega, hQdim,
    Over.OverMorphism.ext ?_, fun z z' hzz => ?_⟩
  · refine IsUnit.map π ?_
    exact isUnit_of_mul_isUnit_right
      ((map_mul (algebraMap A C) h g) ▸ IsLocalization.Away.algebraMap_isUnit (h * g))
  · let π' : CommRingCat.of C ⟶ CommRingCat.of B := CommRingCat.ofHom π.toRingHom
    refine ((congrArg (· ≫ p') (Spec.map_comp loc π')).trans ((Category.assoc _ _ _).trans
      (congrArg (Spec.map π' ≫ ·) hφ.symm))).trans ((Category.assoc _ _ _).symm.trans ?_)
    refine (congrArg (· ≫ hV.fromSpec) ?_).trans (Category.assoc _ _ _)
    refine (Spec.map_comp φ π').symm.trans ((congrArg Spec.map (CommRingCat.hom_ext hsπ)).trans ?_)
    exact Spec.map_comp (CommRingCat.ofHom s.toRingHom) (CommRingCat.ofHom (algebraMap k B))
  · refine CommAlgCat.hom_ext ((AlgHom.cancel_right hπ).1 ?_)
    exact IsLocalization.algHom_ext (Submonoid.powers (h * g))
      (congrArg CommAlgCat.Hom.hom hzz)

end LanglandsTheory

end
