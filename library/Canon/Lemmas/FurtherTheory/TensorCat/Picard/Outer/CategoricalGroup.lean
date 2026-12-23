/-
The categorical group of outer bimodule categories.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.Picard.Outer.Autoequivalence
import Canon.Lemmas.TensorCat.Picard.UnitAutomorphisms

/-!
# The categorical group of `Out(C)`

* `FurtherTheory.OuterTwist.outPresentation C`: the categorical group of `Out(C)`.
* `FurtherTheory.OuterTwist.exists_outer_quotient`,
  `FurtherTheory.OuterTwist.toSkeleton_outer_eq_iff`: its group of classes is that of the tensor
  autoequivalences of `C` modulo the conjugations.
* `FurtherTheory.OuterTwist.nonempty_aut_unit_mulEquiv`: the automorphisms of its unit are the
  invertible objects of the Drinfeld centre.
-/

noncomputable section

namespace FurtherTheory.OuterTwist

open CategoryTheory MonoidalCategory TensorCat EquivClassCat

universe w

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

/-- The outer bimodule categories with the classes of their equivalences. -/
abbrev OutGroup : Type (w + 2) := (fullProperty (isFullSubgroup_outer C)).FullSubcategory

/-- The categorical group of `Out(C)`. -/
def outPresentation : (outClass C).GroupPresentation (OutGroup C) :=
  fullPresentation (isFullSubgroup_outer C)

variable {C}

/-- The object `M_F` of the categorical group. -/
def outer (F : TensorAutoequivalence k C.carrier) : OutGroup C :=
  ⟨⟨autTwisted F⟩, autTwisted_mem F⟩

/-- Two classes of bimodule categories are isomorphic exactly when these are equivalent. -/
theorem nonempty_iso_iff {D : FinTensorCat.{w, w, w + 1} k} (M N : EquivClassCat C D) :
    Nonempty (M ≅ N) ↔ M.as.IsEquivalent N.as :=
  ⟨fun ⟨e⟩ => ⟨rep e.hom, Class.rep_isEquivalence e.hom⟩, fun ⟨F, hF⟩ => ⟨asIso (homMk F hF)⟩⟩

/-- Two outer bimodule categories have the same class exactly when they are equivalent. -/
theorem toSkeleton_eq_iff (X Y : OutGroup C) :
    toSkeleton X = toSkeleton Y ↔ X.obj.as.IsEquivalent Y.obj.as :=
  Iff.trans ⟨fun h => (_root_.Quotient.exact h).map
      (fullProperty (isFullSubgroup_outer C)).ι.mapIso,
    fun ⟨e⟩ => _root_.Quotient.sound ⟨(fullProperty (isFullSubgroup_outer C)).isoMk e⟩⟩
    (nonempty_iso_iff X.obj Y.obj)

/-- The classes of `M_F` and `M_G` agree exactly when `F` is `G` followed by a conjugation. -/
theorem toSkeleton_outer_eq_iff (F G : TensorAutoequivalence k C.carrier) :
    toSkeleton (outer F) = toSkeleton (outer G) ↔
      ∃ (x y : C.carrier) (_ : ExactPairing x y) (_ : IsIso (η_ x y)) (_ : IsIso (ε_ x y))
        (i : F.toFunctor ≅ G.toFunctor ⋙ conjugation x y), NatTrans.IsMonoidal i.hom :=
  (toSkeleton_eq_iff _ _).trans (twisted_isEquivalent_iff F.toFunctor G.toFunctor
    (isRightExactLinear_aut F) (isRightExactLinear_aut G))

/-- The map `F ↦ M_F` takes composites to products and reaches every class of `Out(C)`. -/
theorem exists_outer_quotient :
    ∃ φ : Skeleton (TensorAutoequivalence k C.carrier) →* Skeleton (OutGroup C),
      (∀ F, φ (toSkeleton F) = toSkeleton (outer F)) ∧ Function.Surjective φ := by
  let φ : Skeleton (TensorAutoequivalence k C.carrier) → Skeleton (OutGroup C) :=
    _root_.Quotient.lift (fun F => toSkeleton (outer F)) fun F G ⟨e⟩ =>
      (toSkeleton_eq_iff _ _).2 (twisted_isEquivalent_of_iso (isRightExactLinear_aut F)
        (isRightExactLinear_aut G) e.hom.iso)
  have hφ (F) : φ (toSkeleton F) = toSkeleton (outer F) := rfl
  refine ⟨⟨⟨φ, ?_⟩, ?_⟩, hφ, ?_⟩
  · rw [Skeleton.one_eq, hφ, Skeleton.one_eq]
    exact (toSkeleton_eq_iff _ _).2
      (twisted_id_isEquivalent (isRightExactLinear_aut (𝟙_ (TensorAutoequivalence k C.carrier))))
  · intro a b
    obtain ⟨F, rfl⟩ := _root_.Quotient.exists_rep a
    obtain ⟨G, rfl⟩ := _root_.Quotient.exists_rep b
    obtain ⟨e⟩ := nonempty_iso_of_composite (M := (outer F).obj) (N := (outer G).obj)
      (L := (outer (F ⊗ G)).obj) (twistedComposite F.toFunctor (isRightExactLinear_aut F)
        G.toFunctor (isRightExactLinear_aut G))
    change φ (toSkeleton F * toSkeleton G) = toSkeleton (outer F) * toSkeleton (outer G)
    rw [← Skeleton.toSkeleton_tensorObj, ← Skeleton.toSkeleton_tensorObj, hφ]
    exact (toSkeleton_eq_iff _ _).2 ((nonempty_iso_iff _ _).1 ⟨e.symm⟩)
  · intro a
    obtain ⟨X, rfl⟩ := _root_.Quotient.exists_rep a
    obtain ⟨F, hF⟩ := (outer_iff X.obj.as).1 X.property
    exact ⟨toSkeleton F, (toSkeleton_eq_iff (outer F) X).2 hF⟩

variable (C) in
/-- The automorphisms of the unit of `Out(C)` are the invertible objects of the Drinfeld centre. -/
theorem nonempty_aut_unit_mulEquiv :
    Nonempty (Aut (𝟙_ (OutGroup C)) ≃* (Skeleton (DrinfeldCenter C.carrier))ˣ) := by
  obtain ⟨θ, -⟩ := (brauerPicardPresentation C).exists_isCentreIdentification
  exact ⟨((fullProperty (isFullSubgroup_outer C)).fullyFaithfulι.autMulEquivOfFullyFaithful
      (𝟙_ (OutGroup C))).trans (((invertible C).fullyFaithfulι.autMulEquivOfFullyFaithful
        (𝟙_ (invertible C).FullSubcategory)).symm.trans θ.symm)⟩

end FurtherTheory.OuterTwist
