/-
The Verlinde category of quantum `sl₂` is the category of the quantum group of type `A₁`.
-/
import Canon.Lemmas.FurtherTheorems.VerlindeTilting.Realization
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.QuotientLift

/-!
# The Verlinde category and the category of the quantum group of type `A₁`

Let `k` be a field of characteristic zero and `s` a unit of `k`.  The category
`QuantumSl2.VerlindeCat s` is built from matrices; `Tilting.quantumGroupCategory C ζ` is the
quotient of the category of the tilting modules of the restricted quantum group of the Cartan datum
`C` at `ζ` by the negligible morphisms.

* `FurtherTheorems.VerlindeTilting.verlindeFunctor s`: the functor from the first category to the
  second for the type `A₁` and `ζ = s ^ 2`, which sends the class of a family of matrices to the
  class of the tilting module with these matrices.  It is linear, monoidal and an equivalence.
* `FurtherTheorems.VerlindeTilting.isTensorEquivalent_quantumGroupCategory`: the two categories are
  equivalent as linear monoidal categories.
-/

namespace FurtherTheorems.VerlindeTilting

open QuantumGroup QuantumSl2 CategoryTheory Tilting

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)

/-- At `ζ = s ^ 2` the ideal divided out in the category of the quantum group of type `A₁` consists
of all negligible morphisms. -/
theorem mem_negligible_iff
    {X Y : (quantumGroupCategory.tilting (k := k) (CartanDatum.typeA 1) (s ^ 2)).FullSubcategory}
    (f : X ⟶ Y) :
    f ∈ (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1) (s ^ 2)).hom X Y ↔
      ∀ g : Y ⟶ X, quantumGroupCategory.trace (CartanDatum.typeA 1) (s ^ 2) X (f ≫ g) = 0 :=
  quantumGroupCategory.mem_negligible_iff_forall_trace_comp_eq_zero_of_exists_zpow_eq
    (CartanDatum.typeA 1) (s ^ 2) isFiniteType_typeA_one
    ⟨s, congrArg (s ^ ·) CartanDatum.index_typeA_one⟩ f

/-- The homomorphism of a morphism is negligible exactly when the morphism is negligible. -/
theorem realization_map_mem_negligible_iff {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    (realization (s ^ 2)).map f ∈
        (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1) (s ^ 2)).hom _ _ ↔
      f ∈ (tiltingNegligibleIdeal s).hom X Y := by
  refine (mem_negligible_iff s _).trans ⟨fun h g => ?_, fun h g => ?_⟩
  · have h3 := h ((realization (s ^ 2)).map g)
    rw [← Functor.map_comp] at h3
    exact (trace_realization X (f ≫ g)).symm.trans h3
  · obtain ⟨g, rfl⟩ := (realization (s ^ 2)).map_surjective g
    rw [← Functor.map_comp]
    exact (trace_realization X (f ≫ g)).trans (h g)

/-- The functor that sends a tilting module given by matrices to the class of its representation in
the category of the quantum group. -/
noncomputable abbrev classFunctor :
    TiltingCat (s ^ 2) ⥤
      (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1) (s ^ 2)).Quotient :=
  realization (k := k) (s ^ 2) ⋙
    (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1) (s ^ 2)).quotientFunctor

/-- The class of the homomorphism of a morphism vanishes exactly when the morphism is negligible. -/
theorem classFunctor_map_eq_zero_iff {X Y : TiltingCat (s ^ 2)} (f : X ⟶ Y) :
    (classFunctor s).map f = 0 ↔ f ∈ (tiltingNegligibleIdeal s).hom X Y :=
  ((quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1)
    (s ^ 2)).quotientFunctor_map_eq_zero_iff ((realization (s ^ 2)).map f)).trans
      (realization_map_mem_negligible_iff s f)

/-- The functor from the Verlinde category of quantum `sl₂` to the category of the quantum group of
type `A₁`: the class of a tilting module given by matrices goes to the class of its
representation. -/
noncomputable def verlindeFunctor :
    VerlindeCat s ⥤ quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2) :=
  ((tiltingNegligibleIdeal s).lift (classFunctor s)
    fun f hf => (classFunctor_map_eq_zero_iff s f).2 hf :
      (tiltingNegligibleIdeal s).Quotient ⥤
        (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1) (s ^ 2)).Quotient)

/-- The functor from the Verlinde category to the category of the quantum group is additive. -/
instance verlindeFunctor_additive : (verlindeFunctor (k := k) s).Additive :=
  (tiltingNegligibleIdeal s).lift_additive (classFunctor s)
    fun f hf => (classFunctor_map_eq_zero_iff s f).2 hf

/-- The functor from the Verlinde category to the category of the quantum group is linear. -/
instance verlindeFunctor_linear : (verlindeFunctor (k := k) s).Linear k :=
  (tiltingNegligibleIdeal s).lift_linear (classFunctor s)
    fun f hf => (classFunctor_map_eq_zero_iff s f).2 hf

/-- The functor from the Verlinde category to the category of the quantum group is monoidal. -/
noncomputable instance verlindeFunctor_monoidal : (verlindeFunctor (k := k) s).Monoidal :=
  (tiltingNegligibleIdeal s).liftMonoidal (classFunctor s)
    fun f hf => (classFunctor_map_eq_zero_iff s f).2 hf

/-- The functor from the Verlinde category to the category of the quantum group is an
equivalence. -/
instance verlindeFunctor_isEquivalence : (verlindeFunctor (k := k) s).IsEquivalence :=
  (tiltingNegligibleIdeal s).lift_isEquivalence (classFunctor s)
    (fun f hf => (classFunctor_map_eq_zero_iff s f).2 hf)
    (fun f hf => (classFunctor_map_eq_zero_iff s f).1 hf)
    (fun g => by
      obtain ⟨g, rfl⟩ := (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1)
        (s ^ 2)).quotientFunctor_map_surjective _ _ g
      obtain ⟨f, rfl⟩ := (realization (s ^ 2)).map_surjective g
      exact ⟨f, rfl⟩)
    (fun N => by
      obtain ⟨N, rfl⟩ := (quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1)
        (s ^ 2)).quotientFunctor_obj_surjective N
      obtain ⟨X, ⟨e⟩⟩ := exists_realization_iso N
      exact ⟨X, ⟨(quantumGroupCategory.negligible (k := k) (CartanDatum.typeA 1)
        (s ^ 2)).quotientFunctor.mapIso e⟩⟩)

/-- **The Verlinde category of quantum `sl₂` is the category of the quantum group of type `A₁`**, as
a linear monoidal category. -/
theorem isTensorEquivalent_quantumGroupCategory :
    TensorCat.IsTensorEquivalent k (VerlindeCat s)
      (quantumGroupCategory (k := k) (CartanDatum.typeA 1) (s ^ 2)) :=
  ⟨verlindeFunctor s, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end FurtherTheorems.VerlindeTilting
