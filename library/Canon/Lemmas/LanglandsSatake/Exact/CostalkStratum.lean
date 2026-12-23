import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.PointClosure
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.AdaptedSupport
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.PointComparison
import Canon.Lemmas.ClassicalLanglands.SixOperations.ProjectionDimension
import Mathlib.Topology.KrullDimension

/-!
# A smooth piece of a closed set in the closure of one of finitely many sets

A non-empty closed set of a smooth variety, the closure of the union of finitely many sets, meets
some open in an irreducible smooth subvariety contained in the closure of one of the sets, of
dimension at most that of this closure.

## Main results

* `LanglandsSatake.exists_smooth_stratum`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace
open ClassicalLanglands ClassicalLanglands.ProperComparison

namespace LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k]

/-- On an irreducible smooth scheme the dimension is constant. -/
theorem exists_top_le_dimensionLocus (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IrreducibleSpace X.left] : ∃ (U : X.left.Opens) (n : ℕ), IsAffineOpen U ∧
      (U : Set X.left).Nonempty ∧ Nonempty (CoordinateSystem k Γ(X.left, U) (Fin n)) ∧
      ⊤ ≤ dimensionLocus X n := by
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  refine ⟨U, n, hU, ⟨x, hxU⟩, ⟨c⟩, fun y _ => ?_⟩
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have hxn := le_dimensionLocus_of_coordinateSystem hU c hxU
  have hy : y ∈ ⨆ m, dimensionLocus X m :=
    (iSup_dimensionLocus X).ge trivial
  obtain ⟨m, hm⟩ := Opens.mem_iSup.1 hy
  obtain ⟨z, hz⟩ := nonempty_preirreducible_inter (dimensionLocus X n).isOpen
    (dimensionLocus X m).isOpen ⟨x, hxn⟩ ⟨y, hm⟩
  by_contra hyn
  have hne : n ≠ m := fun e => hyn (e ▸ hm)
  exact (pairwise_disjoint_dimensionLocus X hne).le hz

variable [CharZero k]

/-- An irreducible smooth scheme of dimension `n` mapped by an embedding into a set has `n` at most
the dimension of this set. -/
theorem natCast_le_topologicalKrullDim_of_isEmbedding (X : Over (Spec (CommRingCat.of k)))
    [Smooth X.hom] [IrreducibleSpace X.left] {U : X.left.Opens} (hU : IsAffineOpen U)
    (hne : (U : Set X.left).Nonempty) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    {Y : Type u} [TopologicalSpace Y] {f : X.left → Y} (hf : Topology.IsEmbedding f) {F : Set Y}
    (hF : Set.range f ⊆ F) : (n : WithBot ℕ∞) ≤ topologicalKrullDim F := by
  have : IsIntegral X.left := isIntegral_of_smooth
  have : Nonempty U := hne.to_subtype
  have : Nonempty U.toScheme := hne.to_subtype
  have : IsDomain Γ(X.left, U) := inferInstance
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : Algebra.FiniteType k Γ(X.left, U) := inferInstance
  rw [← c.ringKrullDim_eq, ← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  have hind : Topology.IsInducing fun y : U => (⟨f y.1, hF ⟨y.1, rfl⟩⟩ : F) :=
    (hf.isInducing.comp Topology.IsInducing.subtypeVal).codRestrict fun y => hF ⟨y.1, rfl⟩
  exact (hind.comp hU.isoSpec.inv.homeomorph.isInducing).topologicalKrullDim_le

/-- **A smooth piece in the closure of one of finitely many sets.** -/
theorem exists_smooth_stratum {X : SmoothVariety k} (Z : Closeds X.obj.left)
    (hne : (Z : Set X.obj.left).Nonempty) {ι : Type*} [Finite ι] (B : ι → Set X.obj.left)
    (hB : (Z : Set X.obj.left) = closure (⋃ i, B i)) :
    ∃ (S : SmoothVariety k) (l : S ⟶ X) (U : X.obj.left.Opens) (i : ι) (n : ℕ),
      IsImmersion (toSchemeHom l) ∧ IrreducibleSpace S.obj.left ∧
      Set.range (toSchemeHom l) = (Z : Set X.obj.left) ∩ U ∧
      ⊤ ≤ dimensionLocus S.obj n ∧ Set.range (toSchemeHom l) ⊆ closure (B i) ∧
      (n : WithBot ℕ∞) ≤ topologicalKrullDim (closure (B i)) := by
  let J := Scheme.IdealSheafData.vanishingIdeal Z
  have hred : IsReduced J.subscheme := Scheme.isReduced_subscheme_vanishingIdeal Z
  have hrange : Set.range J.subschemeι = (Z : Set X.obj.left) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  let f : J.subscheme ⟶ Spec (CommRingCat.of k) := J.subschemeι ≫ X.obj.hom
  have : LocallyOfFiniteType f := inferInstance
  have : IsLocallyNoetherian J.subscheme := LocallyOfFiniteType.isLocallyNoetherian f
  have : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have hSm : Smooth (f.smoothLocus.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq f.smoothLocus.ι f,
      Scheme.Opens.ι_preimage_self]
  obtain ⟨_, z₀, rfl⟩ := hrange.symm ▸ hne
  have : Nonempty J.subscheme := ⟨z₀⟩
  obtain ⟨s₀, hs₀⟩ := f.dense_smoothLocus_of_perfectField.nonempty
  let C : f.smoothLocus.toScheme.Opens := ⟨irreducibleComponent ⟨s₀, hs₀⟩,
    Scheme.isOpen_of_mem_irreducibleComponents_of_smooth (f.smoothLocus.ι ≫ f)
      (irreducibleComponent_mem_irreducibleComponents _)⟩
  let O : J.subscheme.Opens := f.smoothLocus.ι ''ᵁ C
  have hOirr : IrreducibleSpace O.toScheme := isIrreducible_iff_irreducibleSpace.1
    (isIrreducible_irreducibleComponent.image _ f.smoothLocus.ι.continuous.continuousOn)
  have hOle : O ≤ f.smoothLocus := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hsmooth : Smooth (O.ι ≫ f) := by
    rw [← Scheme.homOfLE_ι_assoc _ hOle]
    infer_instance
  let S : SmoothVariety k := ⟨Over.mk (O.ι ≫ f), hsmooth,
    inferInstanceAs (IsSeparated (O.ι ≫ f)), inferInstanceAs (QuasiCompact (O.ι ≫ f))⟩
  let l : S ⟶ X := ObjectProperty.homMk
    (Over.homMk (O.ι ≫ J.subschemeι) (Category.assoc _ _ _))
  have himm : IsImmersion (toSchemeHom l) := inferInstanceAs (IsImmersion (O.ι ≫ J.subschemeι))
  have : IrreducibleSpace S.obj.left := hOirr
  obtain ⟨U, hU, hUO⟩ := J.subschemeι.isEmbedding.isInducing.isOpen_iff.1 O.isOpen
  have hl : Set.range (toSchemeHom l) = (Z : Set X.obj.left) ∩ U := by
    show Set.range (O.ι ≫ J.subschemeι) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, ← hUO,
      Set.image_preimage_eq_inter_range, hrange, Set.inter_comm]
  have hirr : IsIrreducible (Set.range (toSchemeHom l)) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (toSchemeHom l).continuous.continuousOn
  obtain ⟨i, hi⟩ : ∃ i, Set.range (toSchemeHom l) ⊆ closure (B i) := by
    have := Fintype.ofFinite ι
    classical
    obtain ⟨t, ht, hlt⟩ := isIrreducible_iff_sUnion_isClosed.1 hirr
      (Finset.univ.image fun i => closure (B i))
      (fun t ht => by obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact isClosed_closure)
      (by
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.sUnion_range,
          ← closure_iUnion_of_finite, ← hB, hl]
        exact Set.inter_subset_left)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
    exact ⟨i, hlt⟩
  have : Smooth S.obj.hom := hsmooth
  obtain ⟨V, n, hV, hVne, ⟨c⟩, hn⟩ := exists_top_le_dimensionLocus S.obj
  exact ⟨S, l, ⟨U, hU⟩, i, n, himm, inferInstance, hl, hn, hi,
    natCast_le_topologicalKrullDim_of_isEmbedding S.obj hV hVne c (toSchemeHom l).isEmbedding hi⟩

end LanglandsSatake

end
