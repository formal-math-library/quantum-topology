import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Finiteness
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Numbering

/-!
# The points of a spectrum over a free model can be numbered

Let `π : E ⥤ F` be a faithful dominant braided linear functor of symmetric multifusion categories.
The fibres of the restriction of spectra are finite and not empty, and the parity does not move
their points.  So the points over a free model of the spectrum of `E` can be numbered.

## Main result

* `FurtherProofs.MultifusionClassification.nonempty_numbering`: the numbered points.
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F] (π : E ⥤ F) [π.Braided] [π.Additive] [π.Linear k]

/-- The classes of isomorphic points of the fibres. -/
private def fibreClasses : SuperFiberFunctor k E ⥤ Type (u + 1) where
  obj t := Quotient (isIsomorphicSetoid
    (CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t))
  map f := ↾Quotient.map (CostructuredArrow.map f).obj fun _ _ ⟨i⟩ =>
    ⟨(CostructuredArrow.map f).mapIso i⟩
  map_id t := by
    ext ⟨x⟩
    exact Quotient.sound ⟨CostructuredArrow.isoMk (Iso.refl _) (by simp)⟩
  map_comp f g := by
    ext ⟨x⟩
    exact Quotient.sound ⟨CostructuredArrow.isoMk (Iso.refl _) (by simp)⟩

/-- The class of a point. -/
private def fibreClass {t : SuperFiberFunctor k E}
    (x : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t) : (fibreClasses π).obj t :=
  Quotient.mk _ x

private theorem fibreClass_eq_iff {t : SuperFiberFunctor k E}
    {x y : CostructuredArrow (SuperFiberFunctor.restrict (k := k) π) t} :
    fibreClass π x = fibreClass π y ↔ Nonempty (x ⟶ y) :=
  ⟨fun h => (Quotient.exact h).map Iso.hom, fun ⟨f⟩ => Quotient.sound ⟨CostructuredArrow.isoMk
    ((Groupoid.isoEquivHom _ _).symm f.left) (CostructuredArrow.w f)⟩⟩

/-- The parity keeps the classes. -/
private theorem fibreClasses_parity (t : SuperFiberFunctor k E) :
    (fibreClasses π).map (SuperFiberFunctor.parityAction.app t) = 𝟙 _ := by
  ext ⟨x⟩
  refine Quotient.sound ⟨CostructuredArrow.isoMk
    ((Groupoid.isoEquivHom _ _).symm (SuperFiberFunctor.parityAction.app x.left)) ?_⟩
  exact (congrArg (· ≫ x.hom) (SuperFiberFunctor.restrict_parityAction π x.left)).trans
    (SuperFiberFunctor.parityAction.naturality x.hom).symm

variable [IsMultifusion k E] [IsMultifusion k F] [IsAlgClosed k] [CharZero k]

/-- **The points over a model can be numbered.** -/
theorem nonempty_numbering (hπ : π.Faithful) (hπ' : IsDominant π) (P : FreeModel k E) :
    Nonempty (Numbering π P) := by
  have h1 (t : SuperFiberFunctor k E) : ∃ n, Nonempty ((fibreClasses π).obj t ≃ Fin (n + 1)) := by
    have : Finite ((fibreClasses π).obj t) := finite_fibre k π hπ' t
    have := essSurj_restrict k π two_ne_zero hπ'
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ((fibreClasses π).obj t)
    have h2 : n ≠ 0 := by
      rintro rfl
      exact (e (fibreClass π (CostructuredArrow.mk
        ((SuperFiberFunctor.restrict (k := k) π).objObjPreimageIso t).hom))).elim0
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h2
    exact ⟨m, ⟨e⟩⟩
  choose n h using h1
  let K := fibreClasses (k := k) π
  let e (t : SuperFiberFunctor k E) : K.obj t ≃ Fin (n t + 1) := (h t).some
  have h2 {t : SuperFiberFunctor k E} (c : K.obj t) : ∃ x, fibreClass π x = c :=
    Quotient.exists_rep c
  choose out hout using @h2
  exact ⟨{
    sheets := {
      obj p := ⟨n (P.fiber.obj p)⟩
      map f := (e _).symm.trans ((K.mapIso (asIso (P.fiber.map f))).toEquiv.trans (e _))
      map_id p := Equiv.ext fun i => show e _ (K.map (P.fiber.map (𝟙 p)) ((e _).symm i)) = i by simp
      map_comp f g := Equiv.ext fun i => show e _ (K.map (P.fiber.map (f ≫ g)) ((e _).symm i)) =
        e _ (K.map (P.fiber.map g) ((e _).symm (e _ (K.map (P.fiber.map f) ((e _).symm i))))) by
          simp }
    map_parity p := Equiv.ext fun i =>
      show e _ (K.map (P.fiber.map (P.parity.app p)) ((e _).symm i)) = i by
        simp [K, P.fiber_parity, fibreClasses_parity]
    point i := out ((e _).symm i)
    eq_of_hom f := (e _).symm.injective (by simpa only [hout] using (fibreClass_eq_iff π).2 ⟨f⟩)
    exists_hom x := ⟨e _ (fibreClass π x), (fibreClass_eq_iff π).1 (by simp [hout])⟩
    nonempty_map f i := (fibreClass_eq_iff π).1 ((congrArg (K.map (P.fiber.map f)) (hout _)).trans
      (((e _).symm_apply_apply _).symm.trans (hout _).symm)) }⟩

end FurtherProofs.MultifusionClassification
