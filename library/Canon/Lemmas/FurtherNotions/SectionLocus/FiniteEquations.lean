import Canon.Lemmas.ClassicalLanglands.IndScheme.ClosedEquality
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfEquations

/-!
# Points of an ind-projective functor agree on a locus with finitely many equations

Over a field two points of a scheme that is separated and locally of finite type agree after exactly
the changes of algebras that kill finitely many functions, since the diagonal is of finite
presentation.  So do two points of a functor that is ind-projective over such a scheme, and the
values of a section of the functor are cut out, together with the points that avoid them.

## Main results

* `LanglandsTheory.exists_finset_testHom_comp_eq_iff`: the equations for a scheme.
* `AlgebraicGeometry.IsIndProjectiveOnAlgebras.exists_finset_map_eq_iff`: the equations for an
  ind-projective functor.
* `LanglandsTheory.Kashiwara.cutOut_range_section`: the values of a section.
-/

universe u w

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] [IsNoetherianRing k] {X : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType X.hom]

/-- The equalizer of two maps to a scheme locally of finite type over a field is locally of finite
presentation. -/
theorem locallyOfFinitePresentation_equalizer {Y : Over (Spec (CommRingCat.of k))} (p p' : Y ⟶ X) :
    LocallyOfFinitePresentation (equalizer.ι p p').left := by
  have : LocallyOfFiniteType (X ⨯ X).hom := by
    rw [← Over.w (prod.fst : X ⨯ X ⟶ X), ← Over.prodLeftIsoPullback_hom_fst]
    infer_instance
  have : IsLocallyNoetherian (X ⨯ X).left := LocallyOfFiniteType.isLocallyNoetherian (X ⨯ X).hom
  have : LocallyOfFiniteType ((prod.lift (𝟙 X) (𝟙 X)).left ≫ (X ⨯ X).hom) := by
    rw [Over.w]
    infer_instance
  have := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2
    (locallyOfFiniteType_of_comp (prod.lift (𝟙 X) (𝟙 X)).left (X ⨯ X).hom)
  exact MorphismProperty.of_isPullback
    ((isPullback_equalizer_prod p p').map (Over.forget _)).flip this

/-- **Two points of a scheme separated and locally of finite type over a field agree on a locus with
finitely many equations.** -/
theorem exists_finset_testHom_comp_eq_iff [IsSeparated X.hom] {R : CommAlgCat.{u} k}
    (p p' : testScheme R ⟶ X) : ∃ t : Finset R, ∀ (S : CommAlgCat.{u} k) (h : R ⟶ S),
      testHom h ≫ p = testHom h ≫ p' ↔ ∀ r ∈ t, h r = 0 := by
  obtain ⟨J, hJ⟩ := exists_ideal_testHom_comp_eq_iff p p'
  suffices hfg : J.FG by
    obtain ⟨t, rfl⟩ := hfg
    exact ⟨t, fun S h => (hJ S h).trans Ideal.span_le⟩
  let π : R ⟶ CommAlgCat.of k ((R : Type u) ⧸ J) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J)
  have hπ : Function.Surjective π.hom := Ideal.Quotient.mk_surjective (I := J)
  have : IsClosedImmersion (testHom π).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom π.hom.toRingHom) hπ
  have : Mono (testHom π) :=
    (Over.forget _).mono_of_mono_map (inferInstanceAs (Mono (testHom π).left))
  -- the quotient by the ideal is the equalizer
  have : IsAffine (equalizer p p').left := isAffine_of_isAffineHom (equalizer.ι p p').left
  obtain ⟨A, ⟨e⟩⟩ := UnitLocus.exists_iso_testScheme (equalizer p p')
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let ρ : R ⟶ A := (F.preimage (e.inv ≫ equalizer.ι p p')).unop
  have hρ : testHom ρ = e.inv ≫ equalizer.ι p p' := F.map_preimage _
  have hle : J ≤ RingHom.ker ρ.hom := (hJ A ρ).1 (by
    rw [hρ, Category.assoc, Category.assoc, equalizer.condition])
  have hρπ : π ≫ CommAlgCat.ofHom (Ideal.Quotient.liftₐ J ρ.hom hle) = ρ := rfl
  let v := equalizer.lift (testHom π) ((hJ _ π).2 Ideal.mk_ker.ge)
  let w := e.hom ≫ testHom (CommAlgCat.ofHom (Ideal.Quotient.liftₐ J ρ.hom hle))
  have hv : v ≫ equalizer.ι p p' = testHom π := equalizer.lift_ι _ _
  have hw : w ≫ testHom π = equalizer.ι p p' := by
    rw [Category.assoc, ← PuncturedDiscData.testHom_comp, hρπ, hρ, e.hom_inv_id_assoc]
  have : IsIso v := ⟨w,
    (cancel_mono (testHom π)).1 (by rw [Category.assoc, hw, hv, Category.id_comp]),
    (cancel_mono (equalizer.ι p p')).1 (by rw [Category.assoc, hv, hw, Category.id_comp])⟩
  have := locallyOfFinitePresentation_equalizer p p'
  have h : LocallyOfFinitePresentation (testHom π).left := by
    rw [← hv, Over.comp_left]
    have : IsIso v.left := inferInstanceAs (IsIso ((Over.forget _).map v))
    infer_instance
  have h' : π.hom.toRingHom.FinitePresentation := (LocallyOfFinitePresentation.SpecMap_iff _).1 h
  let _ := π.hom.toRingHom.toAlgebra
  have : Algebra.FinitePresentation R ((R : Type u) ⧸ J) := h'
  have hker := Algebra.FinitePresentation.ker_fG_of_surjective
    (Algebra.ofId R ((R : Type u) ⧸ J)) hπ
  rwa [show RingHom.ker (Algebra.ofId R ((R : Type u) ⧸ J)).toRingHom = J from Ideal.mk_ker]
    at hker

end LanglandsTheory

namespace AlgebraicGeometry

variable {k : Type u} [CommRing k]

/-- A scheme that is projective over one locally of finite type is locally of finite type. -/
theorem IsProjectiveOver.locallyOfFiniteType {Z Y : Over (Spec (CommRingCat.of k))} {q : Z ⟶ Y}
    (hq : IsProjectiveOver q) [LocallyOfFiniteType Y.hom] : LocallyOfFiniteType Z.hom := by
  obtain ⟨n, i, hi, hiq⟩ := hq
  have : LocallyOfFiniteType q.left := by
    rw [← hiq]
    infer_instance
  rw [← Over.w q]
  infer_instance

/-- **Two points of an ind-projective functor agree on a locus with finitely many equations.** -/
theorem IsIndProjectiveOnAlgebras.exists_finset_map_eq_iff [IsNoetherianRing k]
    {F : CommAlgCat.{u} k ⥤ Type (max u w)} {Y : Over (Spec (CommRingCat.of k))}
    {p : F ⟶ (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{w}}
    (hp : IsIndProjectiveOnAlgebras (k := CommRingCat.of k) (F := F) p) [IsSeparated Y.hom]
    [LocallyOfFiniteType Y.hom] {R : CommAlgCat.{u} k} (a b : F.obj R) :
    ∃ t : Finset R, ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S),
      F.map φ a = F.map φ b ↔ ∀ r ∈ t, φ r = 0 := by
  obtain ⟨Z, q, x, y, hq, h⟩ := hp.exists_map_eq_iff_comp_eq a b
  have := hq.isSeparated
  have := hq.locallyOfFiniteType
  exact (LanglandsTheory.exists_finset_testHom_comp_eq_iff x y).imp fun t ht S φ =>
    (h S φ).trans (ht S φ)

end AlgebraicGeometry

namespace LanglandsTheory.Kashiwara

variable {k : Type u} [CommRing k] {W : ClassicalPrestack k} {F G : CommAlgCat.{u} k ⥤ Type w}

/-- **The values of a section are cut out**, together with the points that avoid them: let the
points of a prestack have natural values in a functor `F` whose points agree on loci with finitely
many equations; then so are the points with a value in the image of a section of a map from `F`. -/
theorem cutOut_range_section {e : ∀ a : W.obj, F.obj (W.p.obj a)}
    (he : ∀ {a b : W.obj} (φ : a ⟶ b), F.map (W.p.map φ) (e a) = e b) {p : F ⟶ G} {s : G ⟶ F}
    (hsp : s ≫ p = 𝟙 G) (h : ∀ {R : CommAlgCat.{u} k} (a b : F.obj R), ∃ t : Finset R,
      ∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), F.map φ a = F.map φ b ↔ ∀ r ∈ t, φ r = 0) :
    CutOut W {b | e b ∈ Set.range (s.app (W.p.obj b))}
      (avoiding W {b | e b ∈ Set.range (s.app (W.p.obj b))}) := by
  refine cutOut_avoiding fun a => ?_
  obtain ⟨t, ht⟩ := h (s.app _ (p.app _ (e a))) (e a)
  refine ⟨t, fun b φ => Iff.trans ?_ (ht _ (W.p.map φ))⟩
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, he φ]
  refine ⟨fun ⟨z, hz⟩ => ?_, fun hb => ⟨_, hb⟩⟩
  exact hz ▸ congrArg (s.app _) (ConcreteCategory.congr_hom (NatTrans.congr_app hsp _) z)

end LanglandsTheory.Kashiwara

end
