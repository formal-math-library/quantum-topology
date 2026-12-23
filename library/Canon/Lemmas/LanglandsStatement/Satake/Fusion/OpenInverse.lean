import Canon.Lemmas.AlgebraicGeometry.ReducedPointLocus
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.SectionValues

/-!
# Inverse images of the complement of a closed subfunctor

Let the points of a scheme of finite type map to a functor on algebras with a closed subfunctor.
The points that go to the complement of the subfunctor, under every change to a non-zero algebra,
are those of an open subscheme.

## Main results

* `AlgebraicGeometry.IsClosedSubfunctor.exists_opens`: the open subscheme.
-/

noncomputable section

universe u w

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- **The inverse image of the complement of a closed subfunctor** in a scheme is an open
subscheme. -/
theorem IsClosedSubfunctor.exists_opens {F : CommAlgCat.{u} k ⥤ Type w} {Z : Subfunctor F}
    (hZ : IsClosedSubfunctor Z) {Y : Over (Spec (CommRingCat.of k))}
    (η : ∀ R : CommAlgCat.{u} k, (algSpecObj R ⟶ Y) → F.obj R)
    (hη : ∀ {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (y : algSpecObj R ⟶ Y),
      η S (((schemePointsUlift.{u, w} Y).map φ (ULift.up y)).down) = F.map φ (η R y)) :
    ∃ U : Y.left.Opens, ∀ (R : CommAlgCat.{u} k) (y : algSpecObj R ⟶ Y),
      (∀ (S : CommAlgCat.{u} k) (φ : R ⟶ S), Nontrivial S → F.map φ (η R y) ∉ Z.obj S) ↔
        Set.range y.left ⊆ U := by
  obtain ⟨W, hW, hW'⟩ := hZ.exists_comap (F := schemePointsUlift.{u, w} Y)
    (fun R y => η R y.down) fun φ y => hη φ y.down
  obtain ⟨X, i, hi, hmem⟩ := exists_isClosedImmersion_range_points_eq W hW
  have hW {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (y : algSpecObj R ⟶ Y) :
      F.map φ (η R y) ∈ Z.obj S ↔ ∃ x : (schemePointsUlift.{u, w} X).obj S,
        x.down ≫ i = ((schemePointsUlift.{u, w} Y).map φ (ULift.up y)).down := by
    rw [← hmem, hW', Set.mem_preimage, hη]
  refine ⟨⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩,
    fun R y => ⟨?_, fun h S φ hS hZ => ?_⟩⟩
  · rintro h _ ⟨q, rfl⟩ hq
    let p : PrimeSpectrum R := q
    let κ : CommAlgCat.{u} k := CommAlgCat.of k p.asIdeal.ResidueField
    let f : R ⟶ κ := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R p.asIdeal.ResidueField)
    refine h κ f (inferInstanceAs (Nontrivial p.asIdeal.ResidueField)) ((hW f y).2 ?_)
    have : IsReduced (algSpecObj κ).left :=
      inferInstanceAs (IsReduced (Spec (.of p.asIdeal.ResidueField)))
    obtain ⟨t, ht⟩ := exists_lift_over_of_range_subset (T := algSpecObj κ) i
      ((schemePointsUlift.{u, w} Y).map f (ULift.up y)).down (by
        rintro _ ⟨z, rfl⟩
        let z' : PrimeSpectrum p.asIdeal.ResidueField := z
        have hz : PrimeSpectrum.comap (algebraMap R p.asIdeal.ResidueField) z' = p :=
          (PrimeSpectrum.residueField_comap p).le ⟨z', rfl⟩
        exact Set.mem_of_eq_of_mem (congrArg y.left hz) hq)
    exact ⟨ULift.up t, ht⟩
  · obtain ⟨x, hx⟩ := (hW φ y).1 hZ
    obtain ⟨z⟩ : Nonempty (PrimeSpectrum S) := inferInstance
    refine h ⟨PrimeSpectrum.comap φ.hom.toRingHom z, rfl⟩ ⟨x.down.left z, ?_⟩
    exact congrArg (fun g : algSpecObj S ⟶ Y => g.left z) hx

/-- A rational point outside a closed subfunctor stays outside over every non-zero algebra. -/
theorem IsClosedSubfunctor.forall_notMem_iff {F : CommAlgCat.{u} k ⥤ Type w} {Z : Subfunctor F}
    (hZ : IsClosedSubfunctor Z) {x : F.obj (CommAlgCat.of k k)} :
    (∀ (S : CommAlgCat.{u} k) (φ : CommAlgCat.of k k ⟶ S), Nontrivial S → F.map φ x ∉ Z.obj S) ↔
      x ∉ Z.obj (CommAlgCat.of k k) := by
  obtain ⟨I, hI⟩ := hZ (CommAlgCat.of k k) x
  refine ⟨fun h hx => h _ (𝟙 _) inferInstance (by rwa [F.map_id]), fun hx S φ hS h => hx ?_⟩
  have h' := (hI _ (𝟙 _)).2 fun a ha => (φ.hom.toRingHom.injective
    (((hI S φ).1 h a ha).trans (map_zero φ.hom).symm) :)
  rwa [F.map_id] at h'

end AlgebraicGeometry

end
