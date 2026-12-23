import Canon.Lemmas.LanglandsTheory.SegalLocal.NestedDisc
import Canon.Lemmas.LanglandsStatement.Hecke.NodeDisc
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.LanglandsStatement.SatakeFunctor.ChainPoint
import Canon.Lemmas.LanglandsSpectral.HK.Segal.Density

/-!
# Gluing along restrictions of punctured discs

Let `q` be some of the points `s` over an algebra.  The disc around `s` punctured at `q` and the
disc around `q` have gluing charts in the disc around `s` and meet in the punctured disc around
`q`.  So torsors on them with a common restriction there come from one on the disc around `s`, and
maps of torsors on a punctured disc are determined where all its points are punctured.

## Main results

* `LanglandsTheory.hasGlueCharts_discRestrict`
* `LanglandsTheory.isPullback_discRestrict`
* `LanglandsTheory.mapOver_eq_of_puncture`
* `LanglandsTheory.exists_glued_discRestrict`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement AlgebraicGeometry.SchemeTorsor
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k} {s q p : Finset (testScheme R ⟶ X)}

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The change of test scheme of an identity changes nothing. -/
theorem testMap_testHom_id : testMap (X := X) (testHom (𝟙 R)) = 𝟙 _ := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (pullback.lift_snd _ _ _).trans ?_
    rw [PuncturedDiscData.testHom_id, Over.id_left, Category.comp_id, Category.id_comp]

omit [IsAlgClosed k] in
/-- The ideal of the graphs of more points is smaller. -/
theorem graphsIdeal_le_of_discHom
    (f : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶
      ⟨R, q, ∅, Finset.empty_subset q⟩) (hf : f.map = 𝟙 R) :
    graphsIdeal (fun x : {x // x ∈ s} => x.1) ≤ graphsIdeal fun x : {x // x ∈ q} => x.1 := by
  have h := (PuncturedDiscData.isSubtuple f).comap_graphsIdeal_le
  rw [hf, testMap_testHom_id, Scheme.IdealSheafData.comap_id] at h
  exact h

/-- Restriction of punctured discs in the inclusion of the larger disc. -/
theorem functionsTestHom_nested {D D' : PuncturedDiscData X} (f : D ⟶ D')
    {i : Spec (discRing D.tuple) ⟶ pullback X.hom (testScheme D.algebra).hom}
    (hi : IsDiscInclusion D.tuple i)
    {i' : Spec (discRing D'.tuple) ⟶ pullback X.hom (testScheme D'.algebra).hom}
    (hi' : IsDiscInclusion D'.tuple i') :
    (functionsTestHom X f).left ≫ (PuncturedDiscData.toDisc hi).left =
      (PuncturedDiscData.toDisc hi').left ≫ Spec.map (PuncturedDiscData.isSubtuple f).discMap :=
  IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map (PuncturedDiscData.isSubtuple f).discMap)
    (hi.isAffineOpen_puncturedAt (I := {p // p ∈ D.points}) D.puncturedLabels)
    (hi'.isAffineOpen_puncturedAt (I := {p // p ∈ D'.points}) D'.puncturedLabels)
    (PuncturedDiscData.puncturedAt_le f)

/-- With the points and the algebra unchanged, restriction of punctured discs is the inclusion of
their affine schemes in the disc. -/
theorem functionsTestHom_samePoints {hp : p ⊆ s} {hq : q ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩) (hf : f.map = 𝟙 R)
    {i : Spec (discRing (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple) ⟶
      pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple i) :
    functionsTestHom X f ≫ PuncturedDiscData.toDisc hi =
      PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi := by
  refine Over.OverMorphism.ext ((functionsTestHom_nested f hi hi).trans ?_)
  rw [(PuncturedDiscData.isSubtuple f).discMap_id
    (by rw [hf]; exact PuncturedDiscData.testHom_id R), Spec.map_id]
  exact Category.comp_id _

section Charts

variable {hq : q ⊆ s}
  (fU : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩)
  (fq : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶
    ⟨R, q, ∅, Finset.empty_subset q⟩)

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The punctured points of a disc are those of the smaller disc. -/
theorem range_puncturedLabels :
    Set.range (fun x : {x // x ∈ q} => (⟨x.1, hq x.2⟩ : {x // x ∈ s})) =
      Set.range (Subtype.val : (⟨R, s, q, hq⟩ : PuncturedDiscData X).puncturedLabels →
        {x // x ∈ s}) := by
  ext ⟨x, hx⟩
  constructor
  · rintro ⟨⟨y, hy⟩, e⟩
    obtain rfl : y = x := congrArg Subtype.val e
    exact ⟨⟨⟨y, hx⟩, hy⟩, rfl⟩
  · rintro ⟨⟨⟨y, hy⟩, h⟩, e⟩
    obtain rfl : y = x := congrArg Subtype.val e
    exact ⟨⟨y, h⟩, rfl⟩

/-- The range of the disc punctured at some of the points. -/
theorem opensRange_toDisc_punctured (hq : q ⊆ s)
    {i : Spec (discRing (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X).tuple) ⟶
      pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X).tuple i) :
    (PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi).left.opensRange =
      i ⁻¹ᵁ graphsComplementOpens
        (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple := by
  rw [PuncturedDiscData.opensRange_toDisc]
  refine Eq.trans ?_ (hi.preimage_graphsComplementOpens
    (fun x : {x // x ∈ q} => (⟨x.1, hq x.2⟩ : {x // x ∈ s}))).symm
  exact congrArg (puncturedAt _) range_puncturedLabels.symm

/-- The range of the disc punctured at all its points. -/
theorem opensRange_toDisc_univ
    {i : Spec (discRing (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple) ⟶
      pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple i) :
    (PuncturedDiscData.toDisc
        (D := (⟨R, q, q, subset_rfl⟩ : PuncturedDiscData X)) hi).left.opensRange =
      puncturedAt (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple
        (Set.range id) := by
  rw [PuncturedDiscData.opensRange_toDisc]
  exact congrArg (puncturedAt _)
    (Set.ext fun r => ⟨fun _ => ⟨r, rfl⟩, fun _ => ⟨⟨r, r.2⟩, rfl⟩⟩)

/-- Restricted discs in one disc: the data to compare them. -/
theorem exists_discInclusions (hfq : fq.map = 𝟙 R) :
    ∃ (i : Spec (discRing (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X).tuple) ⟶
        pullback X.hom (testScheme R).hom)
      (_ : IsDiscInclusion (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X).tuple i),
      IsDiscInclusion (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple
        (Spec.map (PuncturedDiscData.isSubtuple fq).discMap ≫ i) := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve
    (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X).tuple
  obtain ⟨iq, hiq⟩ := exists_isDiscInclusion_of_curve
    (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple
  refine ⟨i, hi, ?_⟩
  rwa [hi.discMap_comp (PuncturedDiscData.isSubtuple fq) hiq, hfq, testMap_testHom_id,
    Category.comp_id]

/-- **The disc punctured at some points and the disc of these points have gluing charts.** -/
theorem hasGlueCharts_discRestrict (hfU : fU.map = 𝟙 R) (hfq : fq.map = 𝟙 R) :
    HasGlueCharts (functionsTestHom X fU) (functionsTestHom X fq) := by
  obtain ⟨i, hi, hi'⟩ := exists_discInclusions fq hfq
  have hU := functionsTestHom_samePoints (X := X) fU hfU hi
  have hg : functionsTestHom X fq ≫ PuncturedDiscData.toDisc hi = PuncturedDiscData.toDisc hi' ≫
      nestedDiscHom (Spec.map (PuncturedDiscData.isSubtuple fq).discMap) i :=
    Over.OverMorphism.ext (functionsTestHom_nested fq hi hi')
  have := LanglandsSpectral.isIso_toDisc hi rfl
  have := LanglandsSpectral.isIso_toDisc hi' rfl
  have := isIso_over_of_isIso_left (PuncturedDiscData.toDisc hi)
  have := isIso_over_of_isIso_left (PuncturedDiscData.toDisc hi')
  let jU := PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi
  have hjU := opensRange_toDisc_punctured hq hi
  have hle := graphsIdeal_le_of_discHom fq hfq
  have hN := hi.hasGlueCharts_nested hi' hle
    (exists_regular_equation (R := R) (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X).tuple)
    (exists_regular_equation (R := R) (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X).tuple)
    jU hjU
  have hsqU : IsPullback (𝟙 _) (functionsTestHom X fU) jU (PuncturedDiscData.toDisc hi) :=
    IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans hU.symm⟩
  have hsqD : IsPullback (PuncturedDiscData.toDisc hi') (functionsTestHom X fq)
      (nestedDiscHom (Spec.map (PuncturedDiscData.isSubtuple fq).discMap) i)
      (PuncturedDiscData.toDisc hi) :=
    IsPullback.of_horiz_isIso ⟨hg.symm⟩
  exact hN.of_isPullback hsqU hsqD

/-- The restrictions of punctured discs without a change of algebra are open immersions into the
disc. -/
theorem isOpenImmersion_functionsTestHom {hp : p ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩) (hf : f.map = 𝟙 R) :
    IsOpenImmersion (functionsTestHom X f).left := by
  obtain ⟨i, hi⟩ := exists_isDiscInclusion_of_curve
    (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple
  have h := functionsTestHom_samePoints (X := X) f hf hi
  have : IsOpenImmersion ((functionsTestHom X f).left ≫ (PuncturedDiscData.toDisc hi).left) := by
    rw [← Over.comp_left, h]
    infer_instance
  exact IsOpenImmersion.of_comp _ (PuncturedDiscData.toDisc hi).left

/-- The two pieces meet in the punctured disc of the smaller tuple. -/
theorem isPullback_discRestrict
    (a : (⟨R, s, q, hq⟩ : PuncturedDiscData X) ⟶ ⟨R, q, q, subset_rfl⟩)
    (b : (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X) ⟶ ⟨R, q, q, subset_rfl⟩)
    (hfU : fU.map = 𝟙 R) (hfq : fq.map = 𝟙 R) (ha : a.map = 𝟙 R) (hb : b.map = 𝟙 R) :
    IsPullback (functionsTestHom X a) (functionsTestHom X b) (functionsTestHom X fU)
      (functionsTestHom X fq) := by
  have hw : functionsTestHom X a ≫ functionsTestHom X fU =
      functionsTestHom X b ≫ functionsTestHom X fq := by
    have e : fq ≫ b = fU ≫ a := PuncturedDiscData.Hom.ext
      ((congrArg₂ (· ≫ ·) hfq hb).trans (congrArg₂ (· ≫ ·) hfU ha).symm)
    rw [ChainPoint.functionsTestHom_comp fU a (fU ≫ a) rfl,
      ChainPoint.functionsTestHom_comp fq b (fq ≫ b) rfl, e]
  obtain ⟨i, hi, hi'⟩ := exists_discInclusions fq hfq
  have hU := functionsTestHom_samePoints (X := X) fU hfU hi
  have hP := functionsTestHom_samePoints (X := X) b hb hi'
  have hg : functionsTestHom X fq ≫ PuncturedDiscData.toDisc hi = PuncturedDiscData.toDisc hi' ≫
      nestedDiscHom (Spec.map (PuncturedDiscData.isSubtuple fq).discMap) i :=
    Over.OverMorphism.ext (functionsTestHom_nested fq hi hi')
  have := LanglandsSpectral.isIso_toDisc hi rfl
  have := LanglandsSpectral.isIso_toDisc hi' rfl
  have := isIso_over_of_isIso_left (PuncturedDiscData.toDisc hi)
  have := isIso_over_of_isIso_left (PuncturedDiscData.toDisc hi')
  let jU := PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi
  let jP := PuncturedDiscData.toDisc (D := (⟨R, q, q, subset_rfl⟩ : PuncturedDiscData X)) hi'
  have hN := hi'.isPullback_nested (jU := jU) (opensRange_toDisc_punctured hq hi)
    (jP := jP) (opensRange_toDisc_univ hi') (u := functionsTestHom X a) (by
      rw [show jU = _ from hU.symm, ← Category.assoc, hw, Category.assoc, hg, ← Category.assoc,
        show jP = _ from hP.symm])
  exact hN.of_iso (Iso.refl _) (Iso.refl _) (asIso (PuncturedDiscData.toDisc hi')).symm
    (asIso (PuncturedDiscData.toDisc hi)).symm (by simp)
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq]
        exact hP.symm)
    (by simp only [Iso.refl_hom, Category.id_comp, Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq]
        exact hU.symm)
    (by simp only [Iso.symm_hom, asIso_inv, IsIso.comp_inv_eq, Category.assoc, hg,
      IsIso.inv_hom_id_assoc])

end Charts

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A punctured disc with all its points punctured is flatly dense in it. -/
theorem exists_hasGlueCharts_puncture {hp : p ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, s, subset_rfl⟩) (hf : f.map = 𝟙 R) :
    ∃ (D : Over (Spec (CommRingCat.of k)))
      (j : D ⟶ testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, s, p, hp⟩)),
      HasGlueCharts (functionsTestHom X f) j := by
  let fU : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶ ⟨R, s, s, subset_rfl⟩ :=
    ⟨𝟙 R, fun x hx => ⟨x, hx, by simp [testHom]⟩, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  let fp : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶ ⟨R, s, p, hp⟩ :=
    ⟨𝟙 R, fun x hx => ⟨x, hx, by simp [testHom]⟩, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  have hg := hasGlueCharts_discRestrict fU (𝟙 _) rfl rfl
  have := isOpenImmersion_functionsTestHom fp rfl
  have hc : functionsTestHom X f ≫ functionsTestHom X fp = functionsTestHom X fU :=
    ChainPoint.functionsTestHom_comp fp f fU (by rw [hf]; exact Category.comp_id _)
  have := isOpenImmersion_functionsTestHom f hf
  have : IsOpenImmersion (𝟙 (testScheme (PuncturedDiscData.functionsFunctor.obj
      (⟨R, s, s, subset_rfl⟩ : PuncturedDiscData X))) : _ ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  exact ⟨_, _, hg.of_isPullback (c₀ := functionsTestHom X fp) (pU := 𝟙 _)
    (isPullback_of_preimage ((Category.id_comp _).trans hc.symm) fun z _ _ => ⟨z, rfl⟩)
    (IsPullback.of_hasPullback _ (functionsTestHom X fp))⟩

/-- Maps of torsors on a punctured disc that agree where all its points are punctured are equal. -/
theorem mapOver_eq_of_puncture {hp : p ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, s, subset_rfl⟩) (hf : f.map = 𝟙 R)
    {Y₀ : Over (Spec (CommRingCat.of k))}
    {g : testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, s, p, hp⟩) ⟶ Y₀}
    {P : SchemeTorsor (hopfGroup k H) Y₀}
    {Q : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, s, p, hp⟩))}
    {Q' : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, s, s, subset_rfl⟩))}
    (e : MapOver (functionsTestHom X f) Q' Q) {m m' : MapOver g Q P}
    (he : e.hom ≫ m.hom = e.hom ≫ m'.hom) : m = m' := by
  obtain ⟨_, _, h⟩ := exists_hasGlueCharts_puncture f hf
  exact LanglandsSpectral.mapOver_eq_of_hasGlueCharts h e he

/-- **Torsors on a disc punctured at some points and on the disc of these points glue.** -/
theorem exists_glued_discRestrict [Algebra.FinitePresentation k H] {hq : q ⊆ s}
    {fU : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩}
    {fq : (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X) ⟶
      ⟨R, q, ∅, Finset.empty_subset q⟩}
    {a : (⟨R, s, q, hq⟩ : PuncturedDiscData X) ⟶ ⟨R, q, q, subset_rfl⟩}
    {b : (⟨R, q, ∅, Finset.empty_subset q⟩ : PuncturedDiscData X) ⟶ ⟨R, q, q, subset_rfl⟩}
    (hfU : fU.map = 𝟙 R) (hfq : fq.map = 𝟙 R) (ha : a.map = 𝟙 R) (hb : b.map = 𝟙 R)
    {P : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, s, q, hq⟩))}
    {Q : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, q, ∅, Finset.empty_subset q⟩))}
    {M : SchemeTorsor (hopfGroup k H)
      (testScheme (PuncturedDiscData.functionsFunctor.obj ⟨R, q, q, subset_rfl⟩))}
    (eP : MapOver (functionsTestHom X a) M P) (eQ : MapOver (functionsTestHom X b) M Q) :
    ∃ (N : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj
        (⟨R, s, ∅, Finset.empty_subset s⟩ : PuncturedDiscData X))))
      (m₁ : MapOver (functionsTestHom X fU) P N) (m₂ : MapOver (functionsTestHom X fq) Q N),
      eP.hom ≫ m₁.hom = eQ.hom ≫ m₂.hom :=
  (hasGlueCharts_discRestrict fU fq hfU hfq).canGlue
    (isPullback_discRestrict fU fq a b hfU hfq ha hb) eP eQ

end LanglandsTheory

end
