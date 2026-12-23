/-
The dimension of images of affine varieties and of the schemes of jets.
-/
import Canon.DerivedGeometry.DifferentialOperatorSheaf
import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.LanglandsSatake.SmoothOfDimension
import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Topology
import Canon.Lemmas.LanglandsSatake.Graph.JetDimension
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection
import Canon.Lemmas.RingTheory.AffineDimension.Differentials

/-!
# The dimension of images of jets

The closure of the image of the spectrum of an affine domain in a scheme locally of finite type
over a field has at most the dimension of the domain; for the jets of order `m` of a smooth
connected group this is `m` times the rank of the differentials.

## Main results

* `LanglandsSatake.topologicalKrullDim_closure_range_le`: images.
* `LanglandsSatake.ringKrullDim_jetAlgebra`: the jets.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace PrimeSpectrum

namespace LanglandsSatake

attribute [local instance] DerivedGeometry.sectionsAlgebra

/-- **The closure of the image of an affine variety has at most its dimension.** -/
theorem topologicalKrullDim_closure_range_le {k : Type u} [Field k]
    {Y : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Y.hom] {B : Type u} [CommRing B]
    [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (f : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B))) ⟶ Y) :
    topologicalKrullDim ↥(closure (Set.range f.left.base)) ≤ ringKrullDim B := by
  let X : Over (Spec (CommRingCat.of k)) :=
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k B)))
  let g : X.left ⟶ Y.left := f.left
  let η : X.left := (⊥ : PrimeSpectrum B)
  have hgen : ∀ x, η ⤳ x := fun x => (PrimeSpectrum.le_iff_specializes _ _).1 bot_le
  have hW : closure (Set.range g.base) ⊆ closure {g.base η} := by
    refine closure_minimal ?_ isClosed_closure
    rintro _ ⟨x, rfl⟩
    exact ((hgen x).map g.continuous).mem_closure
  refine (topologicalKrullDim_mono hW).trans ?_
  obtain ⟨V, hV, hηV, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : Y.left.Opens))
    (x := g.base η) trivial
  refine (AlgebraicGeometry.topologicalKrullDim_le_inter_of_isOpen Y.hom isClosed_closure
    isIrreducible_singleton.closure V.2 ⟨_, subset_closure rfl, hηV⟩).trans ?_
  obtain ⟨U, hU, hηU, hUV⟩ := exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ V) hηV
  have hA : Algebra.FiniteType k Γ(Y.left, V) :=
    RingHom.FiniteType.comp (Y.hom.finiteType_appLE (isAffineOpen_top _) hV _)
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have : LocallyOfFiniteType X.hom := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k B)))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  have hB : Algebra.FiniteType k Γ(X.left, U) :=
    RingHom.FiniteType.comp (X.hom.finiteType_appLE (isAffineOpen_top _) hU _)
      (RingHom.FiniteType.of_surjective _
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  have : Nonempty (U : Scheme) := ⟨⟨η, hηU⟩⟩
  have : IsDomain Γ(X.left, U) :=
    haveI : IsIntegral X.left := inferInstanceAs (IsIntegral (Spec (CommRingCat.of B)))
    IsIntegral.component_integral U
  let f' : X ⟶ Y := f
  let φ : Γ(Y.left, V) →ₐ[k] Γ(X.left, U) :=
    { (f'.left.appLE V U hUV).hom with
      commutes' := fun c => by
        change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ Y.hom.appLE ⊤ V _ ≫
          f'.left.appLE V U hUV).hom c = _
        erw [Scheme.Hom.appLE_comp_appLE]
        simp only [Over.w f']
        rfl }
  let p : Ideal Γ(Y.left, V) := RingHom.ker φ
  have : Algebra.FiniteType k (Γ(Y.left, V) ⧸ p) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k p) Ideal.Quotient.mk_surjective
  have : p.IsPrime := RingHom.ker_isPrime φ
  -- the generic point goes to the kernel
  have hη : g.base η = hV.fromSpec ⟨p, ‹_›⟩ := by
    obtain ⟨z, hz⟩ := hU.range_fromSpec.ge hηU
    have h : hU.fromSpec (⊥ : PrimeSpectrum Γ(X.left, U)) ⤳ hU.fromSpec z :=
      ((PrimeSpectrum.le_iff_specializes (⊥ : PrimeSpectrum Γ(X.left, U)) z).1 bot_le).map
        hU.fromSpec.continuous
    rw [hz] at h
    have he : hU.fromSpec (⊥ : PrimeSpectrum Γ(X.left, U)) = η := (h.antisymm (hgen _)).eq
    rw [← he]
    exact (congrArg (fun q => q.base (⊥ : PrimeSpectrum Γ(X.left, U)))
      (hV.SpecMap_appLE_fromSpec g hU hUV)).symm
  have hsub : closure {g.base η} ∩ V ⊆ hV.fromSpec '' zeroLocus (p : Set Γ(Y.left, V)) := by
    rintro _ ⟨hx, hxV⟩
    obtain ⟨y, rfl⟩ := hV.range_fromSpec.ge hxV
    refine ⟨y, ?_, rfl⟩
    rw [hη, ← specializes_iff_mem_closure] at hx
    exact (PrimeSpectrum.le_iff_specializes (⟨p, ‹_›⟩ : PrimeSpectrum Γ(Y.left, V)) y).2
      (hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.1 hx)
  refine (topologicalKrullDim_mono hsub).trans
    (((hV.fromSpec.isOpenEmbedding.isEmbedding.homeomorphImage
      (zeroLocus (p : Set Γ(Y.left, V)))).isHomeomorph.topologicalKrullDim_eq).ge.trans ?_)
  refine (topologicalKrullDim_zeroLocus p).trans_le ?_
  obtain ⟨m, hm, hm'⟩ :=
    Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := Γ(Y.left, V) ⧸ p)
  obtain ⟨n, hn, hn'⟩ :=
    Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := Γ(X.left, U))
  have hmn : m ≤ n := by
    have := trdeg_le_of_injective (Ideal.kerLiftAlg φ) (Ideal.kerLiftAlg_injective φ)
    rw [hm, hn] at this
    exact_mod_cast this
  calc ringKrullDim (Γ(Y.left, V) ⧸ p) = (m : WithBot ℕ∞) := hm'
    _ ≤ n := by exact_mod_cast hmn
    _ = topologicalKrullDim (PrimeSpectrum Γ(X.left, U)) := by
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hn']
    _ ≤ topologicalKrullDim (Spec (CommRingCat.of B)) :=
        hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le
    _ = ringKrullDim B := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim B

/-- **The dimension of the jets of a smooth connected group.** -/
theorem ringKrullDim_jetAlgebra (k H : Type u) [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [IsDomain H] [HopfAlgebra k H] [Algebra.Smooth k H] (m : ℕ) :
    ringKrullDim (JetAlgebra k H m) = (jetsDimension k H m : ℕ) := by
  have hd : ringKrullDim H = (Module.finrank H (Ω[H⁄k]) : ℕ) := by
    rw [Algebra.FiniteType.natCast_finrank_kaehlerDifferential k (A := H),
      IsLocalization.finrank_eq (R := H) (FractionRing H) (nonZeroDivisors H) le_rfl,
      IsLocalizedModule.finrank_eq (nonZeroDivisors H)
        (KaehlerDifferential.map k k H (FractionRing H)) le_rfl]
  have hs : Smooth (Spec.map (CommRingCat.ofHom (algebraMap k H))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
    exact RingHom.smooth_algebraMap.2 inferInstance
  have : IrreducibleSpace (Spec (CommRingCat.of H)) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum H))
  have h := smoothOfRelativeDimension_affineJetScheme
    (smoothOfRelativeDimension_of_dimension (m := Module.finrank H (Ω[H⁄k]))
      (Spec.map (CommRingCat.ofHom (algebraMap k H)))
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim H).trans hd)) m
  have := JetAlgebra.isDomain_of_smooth k H m
  have : Nonempty (affineJetScheme k H m).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum (JetAlgebra k H m)))
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have : SmoothOfRelativeDimension (jetsDimension k H m) (affineJetScheme k H m).hom := h
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (affineJetScheme k H m).hom _

end LanglandsSatake

end
