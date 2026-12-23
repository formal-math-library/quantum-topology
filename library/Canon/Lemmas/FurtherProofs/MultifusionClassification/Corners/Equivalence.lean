/-
Multifusion 2-categories with centre `sVect` are the same as Morita contexts.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ContextFibre
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ContextFunctor
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.ContextNerve
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Slices
import Canon.Lemmas.FurtherProofs.MultifusionClassification.NonzeroNerves

/-!
# Multifusion 2-categories are contexts

A multifusion 2-category with centre `sVect` is determined by the context of the simple summands of
its unit, and every context arises. Over a fixed set of summands this is
`SplitMultifusion.isWeakEquivalence_nerveMap_context`; the general case follows by relative
Theorem A, as both sides lie over the groupoid of finite sets.

## Main results

* `FurtherProofs.MultifusionClassification.SuperMultifusion.isWeakEquivalence_nerveMap_context`:
  the functor to contexts is a weak equivalence of nerves.
* `FurtherProofs.MultifusionClassification.exists_corner`: the same with the numbers of the simple
  summands.
-/

universe u

open CategoryTheory HigherFusion TensorCat HigherCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Projections to different simple summands differ. -/
theorem SuperMultifusion.Point.projection_injective {X : SuperMultifusion k} :
    Function.Injective (Point.projection (X := X)) := fun χ χ' h => by
  by_contra h'
  have h₁ := χ'.toFun_projection_self
  rw [← h, Point.toFun_projection_of_ne (Ne.symm h')] at h₁
  exact zero_ne_one h₁

namespace SplitMultifusion

open SuperMultifusion (Point contextMap framedMap number_renumber renumber)

variable {n : ℕ}

/-- Multifusion 2-categories with a bijection of the summands of the unit with a fixed set. -/
abbrev Slice (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :=
  CostructuredArrow (SuperMultifusion.context (k := k) ⋙ NumberedBimodules.numbers) ⟨n⟩

variable {x y : Slice k n}

/-- The simple summands of the unit, with the given numbers. -/
noncomputable def sliceNumber (x : Slice k n) : Fin (n + 1) ≃ x.left.Point :=
  (Equiv.symm x.hom).trans x.left.number

theorem sliceNumber_hom (x : Slice k n) (i : Fin (x.left.last + 1)) :
    sliceNumber x (Equiv.toFun x.hom i) = x.left.number i :=
  congrArg x.left.number (Equiv.symm_apply_apply x.hom i)

theorem sliceNumber_map (f : x ⟶ y) (i : Fin (n + 1)) :
    sliceNumber y i = Point.equiv f.left (sliceNumber x i) := by
  obtain ⟨i, rfl⟩ := Equiv.surjective x.hom i
  have h : Equiv.toFun y.hom (renumber f.left i) = Equiv.toFun x.hom i :=
    congrArg (fun σ => Equiv.toFun σ i) (CostructuredArrow.w f)
  refine Eq.trans ?_ (congrArg _ (sliceNumber_hom x i)).symm
  refine (congrArg (sliceNumber y) h.symm).trans ((sliceNumber_hom y _).trans ?_)
  exact number_renumber f.left i

/-- The objects of a slice are multifusion 2-categories with projections. -/
noncomputable def ofSlice (n : ℕ) : Slice k n ⥤ SplitMultifusion k n where
  obj x := x.left.split (sliceNumber x)
  map f := ⟨framedMap f.left id (sliceNumber_map f), f.left.2⟩

instance : (ofSlice (k := k) n).Faithful where
  map_injective h := CostructuredArrow.hom_ext _ _ (Subtype.ext (congrArg (fun Φ => Φ.1.1) h))

instance : (ofSlice (k := k) n).Full where
  map_surjective {x y} Φ := by
    let f : x.left ⟶ y.left := ⟨Φ.1.1, Φ.2⟩
    have h (i : Fin (n + 1)) : sliceNumber y i = Point.equiv f (sliceNumber x i) :=
      Point.projection_injective ((Framed.pushed_frame Φ.1 i).symm.trans
        (SuperMultifusion.unitMap_projection f (sliceNumber x i)))
    refine ⟨CostructuredArrow.homMk f (Equiv.ext fun i => ?_), rfl⟩
    refine (sliceNumber y).injective ((sliceNumber_hom y _).trans ?_)
    refine (number_renumber f i).trans ((h (Equiv.toFun x.hom i)).trans ?_).symm
    exact congrArg _ (sliceNumber_hom x i)

instance : (ofSlice (k := k) n).IsEquivalence where
  essSurj := ⟨fun Z => by
    obtain ⟨ν, hν⟩ := SuperMultifusion.exists_framed_eq Z.isSplit
    let X : SuperMultifusion k :=
      ⟨Z.toFramed.toCentralCat, Z.isSplit.isMultifusion, Z.isSplit.isEquivalence_lift⟩
    let σ : (SuperMultifusion.context ⋙ NumberedBimodules.numbers).obj X ⟶ ⟨n⟩ :=
      X.number.trans ν.symm
    have h : sliceNumber (CostructuredArrow.mk σ) = ν :=
      Equiv.ext fun i => X.number.apply_symm_apply (ν i)
    exact ⟨CostructuredArrow.mk σ,
      ⟨eqToIso ((congrArg X.split h).trans (SplitMultifusion.ext hν))⟩⟩⟩

/-- The context of an object of a slice is one on the fixed set. -/
noncomputable def sliceHom (x : Slice k n) :
    (x.left.split x.left.number).numbered ⟶ (x.left.split (sliceNumber x)).numbered :=
  let σ : Fin (x.left.last + 1) ≃ Fin (n + 1) := x.hom
  numberedMap σ
    (framedMap (𝟙 x.left) σ fun i => (sliceNumber_hom x i).trans (Point.equiv_id _).symm)
    (𝟙 x.left : x.left ⟶ x.left).2

theorem contextMap_comp_sliceHom (f : x ⟶ y) : contextMap f.left ≫ sliceHom y =
    sliceHom x ≫ numberedMap (Equiv.refl _) (Y := (ofSlice n).obj y) ((ofSlice n).map f).1
      f.left.2 := by
  refine numberedMap_comm _ (𝟙 y.left : y.left ⟶ y.left).2 (𝟙 x.left : x.left ⟶ x.left).2 _ ?_ ?_
  · exact CostructuredArrow.w f
  · exact (Category.comp_id f.left.1).trans (Category.id_comp f.left.1).symm

/-- The functor to contexts on the slices is the one on the multifusion 2-categories with a fixed
set of projections. -/
noncomputable def sliceMap (n : ℕ) :
    CostructuredArrow.pre SuperMultifusion.context NumberedBimodules.numbers ⟨n⟩ ⟶
      ofSlice (k := k) n ⋙ context ⋙ NumberedBimodules.ofFibre n where
  app x := CostructuredArrow.homMk (sliceHom x) (Category.comp_id _)
  naturality _ _ f := CostructuredArrow.hom_ext _ _ (contextMap_comp_sliceHom f)

end SplitMultifusion

/-- **Multifusion 2-categories with centre `sVect` are contexts**: the functor to the contexts of
the simple summands of the unit is a weak equivalence of nerves. -/
theorem SuperMultifusion.isWeakEquivalence_nerveMap_context :
    IsWeakEquivalence (nerveMap (SuperMultifusion.context (k := k))) := by
  refine isWeakEquivalence_nerveMap_of_slices _ NumberedBimodules.numbers fun ⟨n⟩ => ?_
  have h := (isWeakEquivalence_nerveMap_of_isEquivalence (SplitMultifusion.ofSlice (k := k) n)).comp
    ((SplitMultifusion.isWeakEquivalence_nerveMap_context (k := k) (n := n)).comp
      (isWeakEquivalence_nerveMap_of_isEquivalence (NumberedBimodules.ofFibre n)))
  exact h.of_homotopyClass_eq (homotopyClass_nerveMap_eq (SplitMultifusion.sliceMap n)).symm

/-- **A multifusion 2-category with centre `sVect` is the same as the string of Witt equivalences of
the simple summands of its unit.** -/
theorem exists_corner (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (c : SuperMultifusion k ⥤ Context k)
      (ν : ∀ X : SuperMultifusion k, Fin ((c.obj X).objects.last + 1) ≃ X.Point),
      (∀ X, c.map (SuperMultifusion.parityAction.app X) = Context.parityAction.app (c.obj X)) ∧
      (∀ {X Y : SuperMultifusion k} (Φ : X ⟶ Y) (i : Fin ((c.obj X).objects.last + 1))
        (a : X.Unit), (ν Y (Equiv.toFun (c.map Φ).1 i)).toFun (SuperMultifusion.unitMap Φ a) =
          (ν X i).toFun a) ∧
      IsWeakEquivalence (nerveMap c) :=
  ⟨SuperMultifusion.context ⋙ NumberedBimodules.nonzeroPart, SuperMultifusion.number,
    fun X => (congrArg NumberedBimodules.nonzeroPart.map
      (SuperMultifusion.context_map_parityAction X)).trans
        (NumberedBimodules.nonzeroPart_map_parityAction _),
    SuperMultifusion.number_context_map, SuperMultifusion.isWeakEquivalence_nerveMap_context.comp
      NumberedBimodules.isWeakEquivalence_nonzeroPart⟩

end FurtherProofs.MultifusionClassification
