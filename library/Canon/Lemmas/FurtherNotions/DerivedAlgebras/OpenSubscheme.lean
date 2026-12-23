import Canon.DerivedGeometry.SchemeAlmostFiniteType
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.ProperPushforward.AffineCoverRefinement
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.OpenPart
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Opens
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.LanglandsSpectral.ICN.PartLaft
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Open subschemes of schemes almost of finite type

Over a Noetherian `ℚ`-algebra, every Zariski open of a scheme almost of finite type is one: finitely
many affine opens cover it, since the rings of components are Noetherian, and an open of the
underlying scheme underlies it.

## Main results

* `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.subprestack`: Zariski opens.
* `DerivedGeometry.Prestack.IsSchemeAlmostFiniteType.exists_open`: opens of the underlying scheme.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry

noncomputable section

/-- An initial vertex of a full simplicial subset stays one inside a larger one. -/
theorem InfinityCat.isStronglyInitial_fullSubcomplex_preimage {X : SSet.{u}} {P Q : Set (X _⦋0⦌)}
    {x : X _⦋0⦌} {hx : x ∈ (fullSubcomplex X Q).obj (op ⦋0⦌)}
    (hi : IsStronglyInitial (X := (fullSubcomplex X Q : SSet.{u})) ⟨x, hx⟩)
    {hx' : x ∈ (fullSubcomplex X P).obj (op ⦋0⦌)}
    {hx'' : ⟨x, hx'⟩ ∈ (fullSubcomplex (fullSubcomplex X P : SSet.{u})
      ((fullSubcomplex X P).ι.app _ ⁻¹' Q)).obj (op ⦋0⦌)} :
    IsStronglyInitial (X := (fullSubcomplex (fullSubcomplex X P : SSet.{u})
      ((fullSubcomplex X P).ι.app _ ⁻¹' Q) : SSet.{u})) ⟨⟨x, hx'⟩, hx''⟩ := by
  intro n σ hσ
  let i := (fullSubcomplex X P).ι
  let j := (fullSubcomplex (fullSubcomplex X P : SSet.{u}) (i.app _ ⁻¹' Q)).ι
  have hm : ∀ v, (σ ≫ j ≫ i).app _ v ∈ Q := fun v =>
    (vertex_mem_fullSubcomplex_iff _).1 (σ.app _ v).2
  obtain ⟨τ, hτ⟩ := hi n (SSet.Subcomplex.lift (σ ≫ j ≫ i) (range_le_fullSubcomplex _ hm))
    (Subtype.ext (congrArg (fun z => (j ≫ i).app _ z) hσ))
  obtain ⟨τ', hτ'⟩ := DerivedGeometry.AffineOpens.exists_extension_of_mem (σ ≫ j)
    (τ ≫ (fullSubcomplex X Q).ι) (by
      rw [← Category.assoc, hτ, SSet.Subcomplex.lift_ι, Category.assoc])
  exact DerivedGeometry.AffineOpens.exists_extension_of_mem σ τ' hτ'

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Z : Prestack k}
  {P : Set (Z.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Z.proj P)

include hP in
/-- Finitely many affine opens cover an open of a prestack with such a cover, if the algebras of its
affine opens are almost of finite type. -/
theorem hasFiniteAffineOpenCover_subprestack
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k)
      (Z.subprestack fun _ _ a => hP.mem_of_edge a).proj := by
  obtain ⟨κ, _, Q, hQ, hc⟩ := exists_affineCover_of_isZariskiOpen
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hfin hcov hP
  choose y hy using fun i => (hQ i).2.1
  let i := (InfinityCat.fullSubcomplex Z.points P).ι
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨n, fun j => i.app _ ⁻¹' Q (e.symm j), fun j =>
    ⟨(hQ _).1.preimage (animatedAlgebras.piZero k) i, ⟨⟨(y (e.symm j)).1, ?_⟩, ?_⟩,
      isStronglyInitial_fullSubcomplex_preimage (hy (e.symm j))⟩, fun x hx => ?_⟩
  · exact (vertex_mem_fullSubcomplex_iff _).2
      ((hQ _).2.2 ((vertex_mem_fullSubcomplex_iff _).1 (y (e.symm j)).2))
  · exact (vertex_mem_fullSubcomplex_iff _).2
      ((vertex_mem_fullSubcomplex_iff _).1 (y (e.symm j)).2)
  · obtain ⟨j, hj⟩ := hc x.1 ((vertex_mem_fullSubcomplex_iff _).1 x.2) hx
    exact ⟨e j, (congrArg (fun l => x ∈ i.app _ ⁻¹' Q l) (e.symm_apply_apply j)).mpr hj⟩

/-- **Zariski opens of schemes almost of finite type are schemes almost of finite type**, when the
algebras of the affine opens are almost of finite type. -/
theorem IsSchemeAlmostFiniteType.subprestack (hZ : Z.IsSchemeAlmostFiniteType)
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y)) :
    (Z.subprestack fun _ _ a => hP.mem_of_edge a).IsSchemeAlmostFiniteType := by
  obtain ⟨⟨hd, hcov⟩, hlaft, X₀, e, he, hsep⟩ := hZ
  obtain ⟨s, hsv, hs, hfull, hsurj⟩ := exists_pointFunction_extends he
  obtain ⟨U, rfl⟩ := exists_eq_pointLocus hs hfull hsurj hP
  obtain ⟨e', he', -⟩ := exists_isUnderlyingMap_subprestack he (fun _ _ a => hP.mem_of_edge a)
    (U := U) fun v => by
      rw [← range_classicalPointFunction he, ← hsv]
      rfl
  exact ⟨⟨isDerivedStack_pointLocus hd hs U, hasFiniteAffineOpenCover_subprestack hP hfin hcov⟩,
    LanglandsSpectral.isLocallyAlmostOfFiniteType_part (fun _ _ a => hP.mem_of_edge a) hlaft hP,
    _, e', he', inferInstanceAs (IsSeparated (U.ι ≫ X₀.hom))⟩

/-- **Every open of the underlying scheme underlies a scheme almost of finite type.** -/
theorem IsSchemeAlmostFiniteType.exists_open (hZ : Z.IsSchemeAlmostFiniteType)
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    {X₀ : Over (AlgebraicGeometry.Spec (CommRingCat.of k))}
    {e : (classicalPoints Z.obj).left ⟶ schemePointsNerve X₀} (he : IsUnderlyingScheme Z.obj X₀ e)
    (U : X₀.left.Opens) :
    ∃ (Y : Prestack k) (i : Y ⟶ Z)
      (e' : (classicalPoints Y.obj).left ⟶ schemePointsNerve (Over.mk (U.ι ≫ X₀.hom))),
      Y.IsSchemeAlmostFiniteType ∧ IsUnderlyingScheme Y.obj _ e' ∧
        IsUnderlyingMap i.hom e' e (openInclusion U) := by
  obtain ⟨s, hsv, hs, -⟩ := exists_pointFunction_extends he
  have hP := isZariskiOpen_pointLocus hs U
  obtain ⟨e', he', hi⟩ := exists_isUnderlyingMap_subprestack he (fun _ _ a => hP.mem_of_edge a)
    (U := U) fun v => by
      rw [← range_classicalPointFunction he, ← hsv]
      rfl
  exact ⟨_, _, e', hZ.subprestack hP hfin, he', hi⟩

end DerivedGeometry.Prestack
