import Canon.ClassicalLanglands.Pinning
import Canon.Lemmas.InfinityCat.CechConerveEdge
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.InfinityCat.KernelTheoryOfFunctors
import Canon.Lemmas.LanglandsTheory.RankOne.SkyscraperTwoPoints
import Canon.Lemmas.LanglandsStatement.TwistedCohomologyValues
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusCase
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusExponential
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullback
import Canon.Lemmas.Quasicategory.ChainColimit

/-!
# Twisted cohomology on a space that is a point

On a prestack equivalent to the point there is nothing to integrate: `Γ(Z, Q ⊗ O)` is `Q` read at
that point.  The de Rham prestack of a space with a single point over every reduced algebra is such
a prestack, also when the space has nilpotent functions, and so is that of `Bun_N` for a torus.
To read a functor is more than to have its values: the zero map has those of an identity.

## Main results

* `LanglandsStatement.TwistedValues.isTwistedCohomology_iff_isPullbackToPoint`: on a point.
* `LanglandsStatement.TwistedValues.isTwistedCohomology_iff_of_iso`: isomorphic twists.
* `LanglandsStatement.TwistedValues.trivialFibrations_deRham_ofFunctor`: infinitesimal spaces.
* `LanglandsStatement.TwistedValues.trivialFibrations_deRham_bunUnipotentStack`: tori.
* `LanglandsStatement.TwistedValues.exists_not_areNaturallyEquivalent_of_app_eq`: equal values.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  Limits

noncomputable section

namespace LanglandsStatement.TwistedValues

open DerivedGeometry LanglandsTheory.RankOne

attribute [local instance] TwoCells.homCategoryQCat

/-- An edge that is naturally equivalent to a constant functor is invertible. -/
theorem isInvertibleEdge_of_areNaturallyEquivalent_const {C : SSet.{u}} [Quasicategory C]
    {x y z : C _⦋0⦌} {e : Edge x y}
    (h : AreNaturallyEquivalent (SSet.const z) (SSet.yonedaEquiv.symm e.edge)) :
    InfinityCat.IsInvertibleEdge e := by
  have := ChainColimit.quasicategory_stdSimplex.{u} 1
  obtain ⟨φ⟩ := h.nonempty_iso_hoFunctor
  let ε := Edge.mk' (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
  have key := NatIso.isIso_map_iff φ (Truncated.HomotopyCategory.homMk ε.toTruncated)
  rw [hoFunctor_map_homMk, hoFunctor_map_homMk] at key
  refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_iff_isIso_class _).2 (key.1
    ((isInvertibleEdge_iff_isIso_class _).1
      (isInvertibleEdge_of_edge_eq (f := Edge.id z) ?_ (isInvertibleEdge_id z)))))
  · exact (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans (Equiv.apply_symm_apply _ _))
  · exact congrArg (fun r : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map r.op z) (Subsingleton.elim _ _)

variable {k : Type u} [CommRing k]

/-- **On the point the zero map from `O` to `O` has the values of its identity**, but is not
naturally equivalent to it. -/
theorem exists_not_areNaturallyEquivalent_of_app_eq [Algebra ℚ k] [Nontrivial k] :
    ∃ c Q : (Δ[1] : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k),
      (∀ a : (Δ[1] : SSet.{u + 1}) _⦋0⦌, c.app _ a = Q.app _ a) ∧ ¬ AreNaturallyEquivalent c Q := by
  have := quasicategory_sheaves (Prestack.point k)
  let O := Prestack.structureSheaf (Prestack.point k)
  obtain ⟨z, hz⟩ := exists_isZeroVertex_point (k := k)
  have hz' := isZero_hoObj hz
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (hz'.from_ (SSet.hoObj O) ≫ hz'.to_ (SSet.hoObj O))
  refine ⟨SSet.const O, SSet.yonedaEquiv.symm e.edge, fun a => ?_, fun h => ?_⟩
  · obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    rw [SSet.const_app_vertex]
    fin_cases i
    · exact ((yonedaEquiv_symm_app_zero _).trans e.src_eq).symm
    · exact ((yonedaEquiv_symm_app_one _).trans e.tgt_eq).symm
  · have hi : IsIso (hz'.from_ (SSet.hoObj O) ≫ hz'.to_ (SSet.hoObj O)) :=
      he ▸ (isInvertibleEdge_iff_isIso_class e).1
        (isInvertibleEdge_of_areNaturallyEquivalent_const h)
    exact not_isZeroVertex_of_iso_structureSheaf
      ⟨hz'.to_ _ ≫ inv (hz'.from_ (SSet.hoObj O) ≫ hz'.to_ (SSet.hoObj O)), hz'.from_ _,
        hz'.eq_of_src _ _, by rw [← Category.assoc, IsIso.hom_inv_id]⟩ hz

/-- **On a point there is nothing to integrate**: if `Z` is a point then `Γ(Z, Q ⊗ O)` is `Q` read
at that point. -/
theorem isTwistedCohomology_iff_isPullbackToPoint [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Z} {c : X ⟶ Prestack.QCoh (Prestack.point k)}
    (hZ : SSet.trivialFibrations Z.proj) :
    IsTwistedCohomology Q (Prestack.structureSheaf Z) 0 c ↔ IsPullbackToPoint Q c := by
  have hE := Prestack.isEquivalence_underlyingPullback_toPoint Z hZ
  let A : SSet.QCat.{u + 1} :=
    ⟨(Prestack.QCoh (Prestack.point k) : SSet.{u + 1}), quasicategory_sheaves _⟩
  let B : SSet.QCat.{u + 1} := ⟨(Prestack.QCoh Z : SSet.{u + 1}), quasicategory_sheaves Z⟩
  have := quasicategory_sheaves Z
  have := quasicategory_sheaves (Prestack.point k)
  obtain ⟨Γ, ⟨a⟩, -, ⟨i⟩, ⟨j⟩⟩ := exists_adjoints_of_isEquivalence (C := A) (D := B)
    (Φ := InducedCategory.homMk (Prestack.underlyingPullback (Prestack.toPoint Z))) hE
  obtain ⟨adj⟩ := (InfinityCat.Adjunction.nonempty_iff_bicategory _ _).2 ⟨a⟩
  have hi : AreNaturallyEquivalent (𝟙 _)
      (Prestack.underlyingPullback (Prestack.toPoint Z) ≫ Γ.hom) :=
    @InfinityCat.areNaturallyEquivalent_of_isIso _ _ _ _ i.hom ⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩
  have hj : AreNaturallyEquivalent (Γ.hom ≫ Prestack.underlyingPullback (Prestack.toPoint Z))
      (𝟙 _) :=
    @InfinityCat.areNaturallyEquivalent_of_isIso _ _ _ _ j.hom ⟨j.inv, j.hom_inv_id, j.inv_hom_id⟩
  rw [isTwistedCohomology_structureSheaf_iff_of_isLeftAdjoint adj.isLeftAdjoint]
  refine ⟨fun h => (h.comp_right _).trans ?_, fun h => AreNaturallyEquivalent.trans ?_
    (h.comp_right Γ.hom)⟩
  · simpa only [Category.assoc, Category.comp_id] using hj.comp_left Q
  · simpa only [Category.assoc, Category.comp_id] using hi.comp_left c

/-- The cohomology depends on the twist up to isomorphism only. -/
theorem isTwistedCohomology_iff_of_iso [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}
    {Q : X ⟶ Prestack.QCoh Z} {x x' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (i : SSet.hoObj x ≅ SSet.hoObj x') {n : ℤ} {c : X ⟶ Prestack.QCoh (Prestack.point k)} :
    IsTwistedCohomology Q x n c ↔ IsTwistedCohomology Q x' n c := by
  have := quasicategory_sheaves Z
  have key {x x' : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (i : SSet.hoObj x ≅ SSet.hoObj x') :
      IsTwistedCohomology Q x n c → IsTwistedCohomology Q x' n c := fun h => by
    obtain ⟨T, c₀, hT, h⟩ := isTwistedCohomology_iff.1 h
    obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
    exact isTwistedCohomology_iff.2 ⟨T, c₀, hT.congr (isSymmetricMonoidal_sheaves Z)
      (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_const_of_edge e he)
      (areNaturallyEquivalent_refl _), h⟩
  exact ⟨key i, key i.symm⟩

/-- A functor to the sheaves on a point is read there by some functor. -/
theorem exists_isPullbackToPoint [Algebra ℚ k] {X : SSet.{u + 1}} {Z : Prestack k}
    (hZ : SSet.trivialFibrations Z.proj) (Q : X ⟶ Prestack.QCoh Z) :
    ∃ c, IsPullbackToPoint Q c := by
  obtain ⟨-, -, G, -, hG⟩ := Prestack.isEquivalence_underlyingPullback_toPoint Z hZ
  exact ⟨Q ≫ G, by simpa [IsPullbackToPoint] using hG.comp_left Q⟩

open AlgebraicGeometry ClassicalLanglands HopfAlgebra in
/-- For a torus `Bun_N` is a point, and so is its de Rham prestack. -/
theorem trivialFibrations_deRham_bunUnipotentStack {k : Type u} [Field k] [IsAlgClosed k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {P : Pinning k H X} (hP : Function.Injective P.torus)
    {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.toBorelTorus.torusGroup C} :
    SSet.trivialFibrations (bunUnipotentStack P.toBorelTorus C F).deRham.proj :=
  have := isEquivalence_bunUnipotentStack (P := P.toBorelTorus) (C := C) (F := F) hP
  ClassicalPrestack.trivialFibrations_deRham_proj _ fun R =>
    let ⟨a, ha⟩ := exists_point_of_injective hP R
    ⟨a, ha⟩

/-- A space with one point over each reduced algebra has the de Rham prestack of a point. -/
theorem trivialFibrations_deRham_ofFunctor (F : CommAlgCat.{u} k ⥤ Type u)
    (hF : ∀ R : CommAlgCat.{u} k, IsReduced R → Nonempty (Unique (F.obj R))) :
    SSet.trivialFibrations (ClassicalPrestack.ofFunctor F).deRham.proj := by
  let T := CommAlgCat.nilradicalReduction k
  have hT : ∀ R, Nonempty (Unique ((T ⋙ F).obj R)) := fun R =>
    hF _ ((Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _))
  have h := (InfinityCat.isPullback_nerve_elementsBaseMap T F).flip
  have hp := isPullback_fibreProduct (ClassicalPrestack.ofFunctor F).pointsProjection
    (animatedAlgebras.reducedPiZero k)
  have hw := hp.w.trans (Category.assoc _ (animatedAlgebras.piZero k) (nerveMap T)).symm
  have hl := IsPullback.of_right (by rw [h.lift_fst _ _ hw]; exact hp) (h.lift_snd _ _ hw) h
  have : (CategoryOfElements.π (T ⋙ F)).Full := ⟨fun {a b} f =>
    ⟨CategoryOfElements.homMk a b f ((hT _).some.instSubsingleton.elim _ _), rfl⟩⟩
  exact MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp)
    hl (InfinityCat.trivialFibrations_nerveMap (CategoryOfElements.π (T ⋙ F)) fun R =>
      ⟨⟨R, (hT R).some.default⟩, rfl⟩)

end LanglandsStatement.TwistedValues

end
