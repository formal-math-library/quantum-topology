import Canon.ClassicalLanglands.DModule.InverseImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.ComponentShiftRefinement
import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.LanglandsSatake.Exact.CostalkSupport
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.DerivedPullback
import Canon.Lemmas.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.LanglandsSatake.ExternalProduct.Exact

/-!
# Extraordinary inverse images of external products along a map times the identity

Let `f : X ⟶ Y` be a map of smooth schemes and `T` a third one. On a part of `X ⨯ T` over parts
of `X` and of `T` the shift of `(f × 1)^!` is that of `f^!`, and `- ⊠ B` restricted there only
depends on the restriction to the part of `X`. As the cohomology of `L(f × 1)^* (M ⊠ B)` is
`H^i Lf^* M ⊠ B`, a module `N` with `f^! M = N` gives `(f × 1)^! (M ⊠ B) = N ⊠ B`.

## Main results

* `LanglandsSatake.nonempty_shriekPullback_prod_map_externalProduct_iso_of_degree`
* `LanglandsSatake.nonempty_shriekPullback_prod_map_externalProduct_iso`
-/

noncomputable section

universe w u v₁ v₂ v₃ u₁ u₂ u₃ t

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedGeometry ClassicalLanglands
  DerivedCategory

namespace LanglandsSatake

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

section Local

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] {B : Type u₂} [Category.{v₂} B] [Abelian B]
  {C : Type u₃} [Category.{v₃} C] [Abelian C] (G : A ⥤ C) [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] (R : A ⥤ B) [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- An exact functor killing what an exact functor `R` kills inverts what `R` inverts. -/
theorem isIso_map_of_isZero_map (h : ∀ L : A, IsZero (R.obj L) → IsZero (G.obj L)) {K K' : A}
    (f : K ⟶ K') [IsIso (R.map f)] : IsIso (G.map f) := by
  have hk : IsZero (kernel (G.map f)) := (h _ ((isZero_kernel_of_mono (R.map f)).of_iso
    (PreservesKernel.iso R f))).of_iso (PreservesKernel.iso G f).symm
  have hc : IsZero (cokernel (G.map f)) := (h _ ((isZero_cokernel_of_epi (R.map f)).of_iso
    (PreservesCokernel.iso R f))).of_iso (PreservesCokernel.iso G f).symm
  have := Preadditive.mono_of_isZero_kernel _ hk
  have := Preadditive.epi_of_isZero_cokernel _ hc
  exact isIso_of_mono_of_epi _

variable {R}

/-- An exact functor killing what `R` kills takes equal values on objects with equal images under
`R`, if `R` has a fully faithful right adjoint. -/
theorem nonempty_map_iso_of_map_iso {J : B ⥤ A} (adj : R ⊣ J) [∀ N, IsIso (adj.counit.app N)]
    (h : ∀ L : A, IsZero (R.obj L) → IsZero (G.obj L)) {K K' : A} (e : R.obj K ≅ R.obj K') :
    Nonempty (G.obj K ≅ G.obj K') := by
  have hu (L : A) : IsIso (G.map (adj.unit.app L)) := by
    have : IsIso (R.map (adj.unit.app L) ≫ adj.counit.app (R.obj L)) := by
      rw [adj.left_triangle_components L]
      exact inferInstanceAs (IsIso (𝟙 (R.obj L)))
    have : IsIso (R.map (adj.unit.app L)) :=
      IsIso.of_isIso_comp_right _ (adj.counit.app (R.obj L))
    exact isIso_map_of_isZero_map G R h _
  exact ⟨@asIso _ _ _ _ _ (hu K) ≪≫ (J ⋙ G).mapIso e ≪≫ (@asIso _ _ _ _ _ (hu K')).symm⟩

end Local

/-- The cohomology of a componentwise shift on an open inside one part. -/
theorem nonempty_restrict_homology_componentShift_iso {X : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} [CompactSpace X] {ι : Type t}
    {W : ι → Opens X} (hdisj : Pairwise fun i j => W i ⊓ W j = ⊥) (hcov : ⨆ i, W i = ⊤)
    [HasDerivedCategory.{w} (SheafOfModules.{u} R)] (d : ι → ℤ) (i : ι) {D : Opens X}
    (h : D ≤ W i) (n : ℤ) (A : DerivedCategory (SheafOfModules.{u} R)) :
    Nonempty ((restrictModules D R).obj
        ((homologyFunctor _ n).obj ((componentShift R hdisj hcov d).obj A)) ≅
      (restrictModules D R).obj ((homologyFunctor _ (d i + n)).obj A)) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u} (restrictSheafRing D R))
  exact ⟨(((restrictModules D R).mapDerivedHomologyIso n).app _).symm ≪≫
    (homologyFunctor _ n).mapIso ((componentShiftRestrictIso hdisj hcov d i h).app A) ≪≫
    ((homologyFunctor _ 0).shiftIso (d i) n (d i + n) rfl).app _ ≪≫
    ((restrictModules D R).mapDerivedHomologyIso (d i + n)).app A⟩

variable {k : Type u} [Field k] [CharZero k] {X Y T : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth T.hom]

/-- Over an open of `X` where `L` vanishes so does `L ⊠ B`. -/
theorem isZero_restrictModules_externalProduct
    {L : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (B : SheafOfModules.{u} (differentialOperatorSheaf T)) {W : X.left.Opens}
    {D : (X ⨯ T).left.Opens} (hD : D ≤ (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W)
    (hL : IsZero ((restrictModules W (differentialOperatorSheaf X)).obj L)) :
    IsZero ((restrictModules D (differentialOperatorSheaf (X ⨯ T))).obj
      (((externalProduct X T).obj L).obj B)) :=
  isZero_restrictModules_of_isZeroOn <| isZeroOn_externalProduct (T := Set.univ)
    W.isOpen.isClosed_compl isClosed_univ
    (fun V hV O hO => isZeroOn_of_isZero_restrictModules hL O
      (hO.trans fun y hy => not_not.1 (Set.disjoint_left.1 hV hy)))
    (fun V hV O hO => by
      refine subsingleton_of_forall_eq (0 : dSections B O) fun s => ?_
      exact dSections_ext_nhds fun z hz => (Set.disjoint_left.1 hV (hO hz) trivial).elim)
    D (Set.disjoint_left.2 fun z hz hz' => hz'.1 (hD hz))

/-- Over an open of `X`, `K ⊠ B` depends only on the restriction of `K`. -/
theorem nonempty_restrictModules_externalProduct_iso
    {K K' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (B : SheafOfModules.{u} (differentialOperatorSheaf T)) {W : X.left.Opens}
    {D : (X ⨯ T).left.Opens} (hD : D ≤ (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W)
    (e : (restrictModules W (differentialOperatorSheaf X)).obj K ≅
      (restrictModules W (differentialOperatorSheaf X)).obj K') :
    Nonempty ((restrictModules D (differentialOperatorSheaf (X ⨯ T))).obj
        (((externalProduct X T).obj K).obj B) ≅
      (restrictModules D (differentialOperatorSheaf (X ⨯ T))).obj
        (((externalProduct X T).obj K').obj B)) :=
  nonempty_map_iso_of_map_iso
    ((externalProduct X T).flip.obj B ⋙ restrictModules D (differentialOperatorSheaf (X ⨯ T)))
    (restrictModulesAdjunction W (differentialOperatorSheaf X))
    (fun _ hL => isZero_restrictModules_externalProduct B hD hL) e

variable [Smooth Y.hom] [QuasiCompact X.hom] [Smooth (X ⨯ T).hom] [Smooth (Y ⨯ T).hom]
  [QuasiCompact (X ⨯ T).hom]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (f : X ⟶ Y)

omit [CharZero k] [Smooth X.hom] [Smooth T.hom] [Smooth Y.hom] [QuasiCompact X.hom]
  [Smooth (X ⨯ T).hom] [Smooth (Y ⨯ T).hom] [QuasiCompact (X ⨯ T).hom]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- Over parts of the factors of dimensions `(n, m)` and `t` the dimensions of `f × 1` are
`(n + t, m + t)`. -/
theorem inf_le_dimensionPairLocus_prod_map (p : ℕ × ℕ) (t : ℕ) :
    (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ dimensionPairLocus f p ⊓
        (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T t ≤
      dimensionPairLocus (prod.map f (𝟙 T)) (p.1 + t, p.2 + t) := by
  rintro z ⟨⟨hn, hm⟩, ht⟩
  refine ⟨mem_dimensionLocus_prod hn ht, mem_dimensionLocus_prod ?_ ?_⟩
  · have h := congrArg (fun g : X ⨯ T ⟶ Y => g.left z) (prod.map_fst f (𝟙 T))
    exact Eq.mpr (congrArg (· ∈ dimensionLocus Y p.2) h) hm
  · have h := congrArg (fun g : X ⨯ T ⟶ T => g.left z)
      ((prod.map_snd f (𝟙 T)).trans (Category.comp_id _))
    exact Eq.mpr (congrArg (· ∈ dimensionLocus T t) h) ht

/-- **`(f × 1)^! (M ⊠ B) = f^! M ⊠ B` when `f^! M` is a module in degree `r`.** -/
theorem nonempty_shriekPullback_prod_map_externalProduct_iso_of_degree (r : ℤ)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (B : SheafOfModules.{u} (differentialOperatorSheaf T))
    (e : (shriekPullback f).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ r).obj N) :
    Nonempty ((shriekPullback (prod.map f (𝟙 T))).obj
        ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B)) ≅
      (singleFunctor _ r).obj (((externalProduct X T).obj N).obj B)) := by
  have : CompactSpace X.left := compactSpace_of_quasiCompact X
  have : CompactSpace (X ⨯ T).left := compactSpace_of_quasiCompact (X ⨯ T)
  let W := dimensionPairLocus f
  let D : {i : (ℕ × ℕ) × ℕ // (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W i.1 ⊓
      (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T i.2 ≠ ⊥} → (X ⨯ T).left.Opens := fun i =>
    (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W i.1.1 ⊓
      (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T i.1.2
  let S := (shriekPullback (prod.map f (𝟙 T))).obj
    ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B))
  have hdisj₀ : Pairwise fun i j : (ℕ × ℕ) × ℕ =>
      ((prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W i.1 ⊓
        (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T i.2) ⊓
      ((prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W j.1 ⊓
        (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T j.2) = ⊥ :=
    pairwise_disjoint_inf (W := fun i => (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W i)
      (V := fun i => (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T i)
      (fun i j h => eq_bot_iff.2 fun z hz =>
        ((pairwise_disjoint_dimensionPairLocus f h).le hz).elim)
      (fun i j h => eq_bot_iff.2 fun z hz =>
        ((pairwise_disjoint_dimensionLocus T h).le hz).elim)
  have hcov₀ : ⨆ i : (ℕ × ℕ) × ℕ, (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W i.1 ⊓
      (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T i.2 = ⊤ :=
    iSup_inf_eq_top (W := fun i => (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W i)
      (V := fun i => (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T i)
      (eq_top_iff.2 fun z _ => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1
          ((iSup_dimensionPairLocus f).ge (trivial : (prod.fst : X ⨯ T ⟶ X).left z ∈ ⊤))
        exact Opens.mem_iSup.2 ⟨i, hi⟩)
      (eq_top_iff.2 fun z _ => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1
          ((iSup_dimensionLocus T).ge (trivial : (prod.snd : X ⨯ T ⟶ T).left z ∈ ⊤))
        exact Opens.mem_iSup.2 ⟨i, hi⟩)
  have := finite_nonempty_of_cover hdisj₀ hcov₀
  -- on every part the cohomology of `(f × 1)^! (M ⊠ B)` is that of `f^! M`, times `B`
  have key (n : ℤ) (i) : Nonempty ((restrictModules (D i) _).obj ((homologyFunctor _ n).obj S) ≅
      (restrictModules (D i) _).obj (((externalProduct X T).obj
        ((homologyFunctor _ n).obj ((singleFunctor _ r).obj N))).obj B)) := by
    obtain ⟨⟨p, t⟩, _⟩ := i
    obtain ⟨a⟩ := nonempty_restrict_homology_componentShift_iso
      (R := differentialOperatorSheaf (X ⨯ T))
      (pairwise_disjoint_dimensionPairLocus (prod.map f (𝟙 T))) (iSup_dimensionPairLocus _)
      (fun q => (q.1 : ℤ) - q.2) _ (inf_le_dimensionPairLocus_prod_map f p t) n
      ((derivedInverseImage (prod.map f (𝟙 T))).obj
        ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B)))
    obtain ⟨b⟩ := nonempty_restrict_homology_componentShift_iso
      (R := differentialOperatorSheaf X) (pairwise_disjoint_dimensionPairLocus f)
      (iSup_dimensionPairLocus f) (fun q => (q.1 : ℤ) - q.2) p (le_refl (W p)) n
      ((derivedInverseImage f).obj ((singleFunctor _ 0).obj M))
    obtain ⟨c⟩ := nonempty_homology_derivedInverseImage_externalProduct f B M (((p.1 + t : ℕ) : ℤ) - (p.2 + t : ℕ) + n)
    have hd : ((p.1 + t : ℕ) : ℤ) - (p.2 + t : ℕ) + n = (p.1 : ℤ) - p.2 + n := by
      push_cast; ring
    obtain ⟨g⟩ := nonempty_restrictModules_externalProduct_iso B
      (D := (prod.fst : X ⨯ T ⟶ X).left ⁻¹ᵁ W p ⊓
        (prod.snd : X ⨯ T ⟶ T).left ⁻¹ᵁ dimensionLocus T t) inf_le_left
      (b.symm ≪≫ (restrictModules (W p) (differentialOperatorSheaf X)).mapIso
        ((homologyFunctor _ n).mapIso e))
    exact ⟨a ≪≫ (restrictModules _ _).mapIso (c ≪≫ eqToIso (by rw [hd])) ≪≫ g⟩
  have hne (n : ℤ) (hn : n ≠ r) : IsZero ((homologyFunctor _ n).obj S) := by
    refine isZero_of_forall_isZero_restrictModules
      (D := D) (iSup_nonempty_parts hcov₀) fun i => ?_
    obtain ⟨a⟩ := key n i
    refine IsZero.of_iso ?_ a
    refine Functor.map_isZero _ (((externalProduct X T).flip.obj B).map_isZero ?_)
    rcases lt_or_gt_of_ne hn with hn | hn
    · exact isZero_of_isGE ((singleFunctor _ r).obj N) r n hn
    · exact isZero_of_isLE ((singleFunctor _ r).obj N) r n hn
  have : S.IsGE r := (isGE_iff _ _).2 fun n hn => hne n hn.ne
  have : S.IsLE r := (isLE_iff _ _).2 fun n hn => hne n hn.ne'
  obtain ⟨s⟩ := nonempty_iso_single_homology S r
  exact ⟨s ≪≫ (singleFunctor _ r).mapIso
    ((restrictSplitFamily (R := differentialOperatorSheaf (X ⨯ T)) (W := D)
        (fun _ _ h => hdisj₀ fun e => h (Subtype.ext e)) (iSup_nonempty_parts hcov₀)).glueIso
        (fun i => (key r i).some) ≪≫
      ((externalProduct X T).flip.obj B).mapIso
        ((singleFunctorCompHomologyFunctorIso _ r).app N))⟩

/-- **`(f × 1)^! (M ⊠ B) = f^! M ⊠ B` when `f^! M` is a module.** -/
theorem nonempty_shriekPullback_prod_map_externalProduct_iso
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (B : SheafOfModules.{u} (differentialOperatorSheaf T))
    (e : (shriekPullback f).obj ((singleFunctor _ 0).obj M) ≅ (singleFunctor _ 0).obj N) :
    Nonempty ((shriekPullback (prod.map f (𝟙 T))).obj
        ((singleFunctor _ 0).obj (((externalProduct Y T).obj M).obj B)) ≅
      (singleFunctor _ 0).obj (((externalProduct X T).obj N).obj B)) :=
  nonempty_shriekPullback_prod_map_externalProduct_iso_of_degree f 0 B e

end LanglandsSatake

end
