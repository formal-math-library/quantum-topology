import Canon.DerivedGeometry.SchemePoints
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.QuasiAffine

/-!
# The points on which finitely many functions generate the unit ideal

For finitely many elements of an algebra with smooth localisations, the maps out of the algebra
that send them to generators of the unit ideal are the points of a smooth quasi-affine scheme:
the union of their basic opens.

See more: Stacks Project, Tag 01P6.

## Main results

* `LanglandsSpectral.exists_scheme_unitLocus`: the scheme and its points.
* `LanglandsSpectral.unitLocusPointsIso`: functors with these points are those of the scheme.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k]

/-- A map of algebras lands in the union of basic opens exactly when the values generate the unit
ideal. -/
theorem range_comap_subset_iSup_basicOpen_iff {A R : Type u} [CommRing A] [CommRing R] {ι : Type*}
    (f : ι → A) (x : A →+* R) :
    Set.range (PrimeSpectrum.comap x) ⊆ ((⨆ i, PrimeSpectrum.basicOpen (f i) : Opens _) : Set _) ↔
      Ideal.span (Set.range fun i => x (f i)) = ⊤ := by
  rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff, eq_top_iff]
  refine ⟨fun h q _ => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h ⟨q, rfl⟩)
    exact Opens.mem_iSup.2 ⟨i, hi⟩
  · rintro h _ ⟨q, rfl⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (h (show q ∈ (⊤ : Opens _) from trivial))
    exact Opens.mem_iSup.2 ⟨i, hi⟩

/-- **The union of finitely many smooth basic opens**, with its points. -/
theorem exists_scheme_unitLocus (A : CommAlgCat.{u} k) {ι : Type*} [Finite ι] (f : ι → A)
    (hf : ∀ i, Algebra.Smooth k (Localization.Away (f i))) :
    ∃ X : Over (Spec (CommRingCat.of k)),
      IsSeparated X.hom ∧ Smooth X.hom ∧ X.left.IsQuasiAffine ∧
      ∃ e : ∀ R : CommAlgCat.{u} k, ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj R ≃
          {x : A ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤},
        (∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (p),
          (e S (((Scheme.schemePoints (CommRingCat.of k)).obj X).map g p)).1 = (e R p).1 ≫ g) ∧
        ∀ (R : CommAlgCat.{u} k)
          (x : {x : A ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤}),
          IsOpenImmersion (Spec.map (CommRingCat.ofHom x.1.hom.toRingHom)) →
          IsOpenImmersion ((e R).symm x).left := by
  let T : Over (Spec (CommRingCat.of k)) := (algSpec (CommRingCat.of k)).obj (op A)
  let U : (Spec (CommRingCat.of A)).Opens := ⨆ i, PrimeSpectrum.basicOpen (f i)
  have hU : IsCompact (U : Set (Spec (CommRingCat.of A))) := by
    rw [show (U : Set (Spec (CommRingCat.of A))) =
        ⋃ i, (PrimeSpectrum.basicOpen (f i) : Set (PrimeSpectrum A)) from
      Opens.coe_iSup _]
    exact isCompact_iUnion fun i => PrimeSpectrum.isCompact_basicOpen _
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.1 hU
  let X : Over (Spec (CommRingCat.of k)) :=
    Over.mk (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))
  have : CompactSpace X.left := ‹CompactSpace U.toScheme›
  let incl : X ⟶ T := Over.homMk U.ι
  have hsm : Smooth X.hom := by
    let σ := fun i => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f i))))
    have hσ : ∀ i, Set.range (σ i) = (PrimeSpectrum.basicOpen (f i) : Set (PrimeSpectrum A)) :=
      fun i => PrimeSpectrum.localization_away_comap_range _ (f i)
    have hle : ∀ i, Set.range (σ i) ⊆ Set.range U.ι := fun i => by
      rw [Scheme.Opens.range_ι, hσ]
      exact SetLike.coe_subset_coe.2 (le_iSup (fun j => PrimeSpectrum.basicOpen (f j)) i)
    let c := fun i => IsOpenImmersion.lift U.ι (σ i) (hle i)
    have hc : ∀ i, c i ≫ U.ι = σ i := fun i => IsOpenImmersion.lift_fac _ _ _
    have hoi : ∀ i, IsOpenImmersion (c i) := fun i => by
      have : IsOpenImmersion (c i ≫ U.ι) := by
        rw [hc]
        exact IsOpenImmersion.of_isLocalization (f i)
      exact IsOpenImmersion.of_comp (c i) U.ι
    have key : ∀ i, Smooth (c i ≫ U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k A))) :=
      fun i => by
      rw [← Category.assoc (c i), hc, ← Spec.map_comp,
        HasRingHomProperty.Spec_iff (P := @Smooth), ← CommRingCat.ofHom_comp,
        CommRingCat.hom_ofHom, ← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
      exact hf i
    let 𝒰 : U.toScheme.OpenCover := Scheme.Cover.mkOfCovers ι _ c
      (fun x => by
        obtain ⟨i, hi⟩ := Opens.mem_iSup.1 x.2
        obtain ⟨y, hy⟩ := (hσ i).ge hi
        refine ⟨i, y, U.ι.isOpenEmbedding.injective ?_⟩
        rw [← Scheme.Hom.comp_apply, hc]
        exact hy) hoi
    have : IsZariskiLocalAtSource @Smooth :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
    refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 fun i => ?_
    exact key i
  refine ⟨X, inferInstanceAs
    (IsSeparated (U.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)))), hsm,
    Scheme.IsQuasiAffine.of_isImmersion U.ι, ?_⟩
  let pre := fun {R : CommAlgCat.{u} k} (m : (algSpec (CommRingCat.of k)).obj (op R) ⟶ T) =>
    ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage m).unop
  have hpre : ∀ {R : CommAlgCat.{u} k} (m : (algSpec (CommRingCat.of k)).obj (op R) ⟶ T),
      (algSpec (CommRingCat.of k)).map (pre m).op = m := fun m => by
    change (algSpec _).map ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage m) = m
    exact Functor.FullyFaithful.map_preimage _ _
  have hmem : ∀ {R : CommAlgCat.{u} k} (x : A ⟶ R),
      Ideal.span (Set.range fun i => x.hom (f i)) = ⊤ ↔
        Set.range ((algSpec (CommRingCat.of k)).map x.op).left ⊆ Set.range U.ι := fun x => by
    change _ ↔ Set.range (Spec.map (CommRingCat.ofHom x.hom.toRingHom)) ⊆ Set.range U.ι
    rw [Scheme.Opens.range_ι]
    exact (range_comap_subset_iSup_basicOpen_iff f x.hom.toRingHom).symm
  let toPoint := fun {R : CommAlgCat.{u} k}
      (x : {x : A ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤}) =>
    (Over.homMk (IsOpenImmersion.lift U.ι _ ((hmem x.1).1 x.2))
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans (Over.w _)) :
      (algSpec (CommRingCat.of k)).obj (op R) ⟶ X)
  refine ⟨fun R =>
    { toFun := fun p => ⟨pre (p ≫ incl), (hmem _).2 <| by
        rw [hpre]
        rintro _ ⟨q, rfl⟩
        exact ⟨_, rfl⟩⟩
      invFun := toPoint
      left_inv := fun p => Over.OverMorphism.ext <| (cancel_mono U.ι).1 <|
        (IsOpenImmersion.lift_fac _ _ _).trans (congrArg CommaMorphism.left (hpre (p ≫ incl)))
      right_inv := fun x => Subtype.ext <| Quiver.Hom.op_inj <|
        (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective <| (hpre _).trans <|
          Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι _ _) },
    fun {R S} g p => Quiver.Hom.op_inj <|
      (algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective <| ?_, fun R x hx => ?_⟩
  · refine (hpre _).trans ?_
    rw [op_comp, Functor.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ (hpre (p ≫ incl)).symm)
  · have : IsOpenImmersion ((toPoint x).left ≫ U.ι) := by
      rw [show (toPoint x).left ≫ U.ι = ((algSpec (CommRingCat.of k)).map x.1.op).left from
        IsOpenImmersion.lift_fac _ _ _]
      exact hx
    exact IsOpenImmersion.of_comp (toPoint x).left U.ι

/-- A functor with the points of the unit locus is that of a scheme with these points. -/
def unitLocusPointsIso {A₀ : CommAlgCat.{u} k} {ι : Type*} (f : ι → A₀)
    {F : CommAlgCat.{u} k ⥤ Type u}
    (e : ∀ R : CommAlgCat.{u} k,
      F.obj R ≃ {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤})
    (he : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (x : F.obj R),
      (e S (F.map g x)).1 = (e R x).1 ≫ g)
    {X : Over (Spec (CommRingCat.of k))}
    (eX : ∀ R : CommAlgCat.{u} k, ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj R ≃
      {x : A₀ ⟶ R // Ideal.span (Set.range fun i => x.hom (f i)) = ⊤})
    (heX : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (p),
      (eX S (((Scheme.schemePoints (CommRingCat.of k)).obj X).map g p)).1 = (eX R p).1 ≫ g) :
    F ≅ (Scheme.schemePoints (CommRingCat.of k)).obj X :=
  NatIso.ofComponents (fun R => ((e R).trans (eX R).symm).toIso) fun {R S} g => by
    ext x
    change (eX S).symm (e S (F.map g x)) = _
    refine (eX S).injective (Subtype.ext ?_)
    rw [Equiv.apply_symm_apply]
    change _ = ((eX S) (((Scheme.schemePoints (CommRingCat.of k)).obj X).map g
      ((eX R).symm (e R x)))).1
    rw [he, heX, Equiv.apply_symm_apply]

end LanglandsSpectral

end
