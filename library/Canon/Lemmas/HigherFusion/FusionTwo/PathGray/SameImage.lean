import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Factor
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Homotopy

/-!
# Monoidally equivalent equivalences have the same image in every groupoid

A monoidal transformation with equivalences as components is a strict functor from labelled objects
to the equivalences, and it joins the two compatible monoidal equivalences that it runs between.  So
these have the same image under every functor to a groupoid.  Conversely a monoidal transformation
from a compatible monoidal equivalence makes its target one.

## Main definitions

* `FurtherNotions.PathGray.Homotopy.endIso`: the component at an endomorphism of a unit.

## Main results

* `FurtherNotions.PathGray.Homotopy.exists_path_ends`: compatible monoidal equivalences joined by a
  compatible monoidal equivalence are the ends of one to the path object, on labelled objects.
* `FurtherNotions.PathGray.Homotopy.map_eq_map`: they have the same image in every groupoid.
* `FurtherNotions.PathGray.Homotopy.exists_map_eq`: the target of a monoidal transformation from a
  compatible monoidal equivalence underlies one with the same image.
-/

universe w u v₁ u₁ v₂ u₂ v₃ u₃

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

/-- Strict 2-functors with equal values at 2-morphisms are equal. -/
theorem twoFun_heq {B C : LinearTwoCat.{w, u} k} {f g : B → C} {F : LinearTwoFun B C f}
    {G : LinearTwoFun B C g} (hf : f = g) (h : ∀ θ, mapCell F θ = mapCell G θ) : HEq F G := by
  subst hf
  obtain ⟨F, _, _, _, _, _⟩ := F
  obtain ⟨G, _, _, _, _, _⟩ := G
  have hFG : F = G := funext₂ fun x y => CategoryTheory.Functor.hext
    (fun p => eq_of_arr (congrArg (fun c => arr c.dom) (h (cell (𝟙 p)))))
    fun p q η => heq_of_cell (h (cell η))
  subst hFG
  rfl

/-- Strict functors with equal values at 2-morphisms are equal. -/
theorem functor_ext {ι : Type} {C D : LinearGrayCat.{w, u} k ι} {Φ Ψ : LinearGrayCat.Functor C D}
    (h : ∀ i j θ, mapCell (Φ.fn i j) θ = mapCell (Ψ.fn i j) θ) : Φ = Ψ := by
  have ho : Φ.obj = Ψ.obj :=
    funext₃ fun i j x => congrArg Cell.src (h i j (cell (𝟙 (𝟙 x))))
  obtain ⟨o, F, _, _, _, _, _⟩ := Φ
  obtain ⟨o', G, _, _, _, _, _⟩ := Ψ
  subst ho
  have hFG : F = G := funext₂ fun i j => eq_of_heq (twoFun_heq rfl (h i j))
  subst hFG
  rfl

/-- The target of a 2-morphism to a constant square. -/
theorem cell_of_legsComm_idNat {B : Type*} [Bicategory B] [Strict B] {a b : B} {f g q : a ⟶ b}
    (i : f ≫ 𝟙 b ≅ 𝟙 a ≫ g) {s : f ⟶ q} {t : g ⟶ q} (h : LegsComm i (idNat q) s t) :
    cell t = vcomp (cell i.inv) (cell s) := by
  have h' := congrArg cell ((Iso.inv_comp_eq _).2 h)
  simpa [idNat, Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] using h'.symm

namespace Homotopy

section Lift

variable {ι : Type} {C D : LinearGrayCat.{w, u} k ι} {Φ Ψ : LinearGrayCat.Functor C D}
  (θ : Homotopy Φ Ψ)

/-- The source of a monoidal transformation on labelled objects. -/
theorem lift_pathSource :
    CategoryStruct.comp (Y := path D) (X := labelled C θ.labels) θ.lift (pathSource D) =
      CategoryStruct.comp (X := labelled C θ.labels) (Y := C) (forget C θ.labels) Φ :=
  functor_ext fun _ _ η => θ.cell_conjMap_src η.hom

/-- The target of a monoidal transformation on labelled objects. -/
theorem lift_pathTarget :
    CategoryStruct.comp (Y := path D) (X := labelled C θ.labels) θ.lift (pathTarget D) =
      CategoryStruct.comp (X := labelled C θ.labels) (Y := C) (forget C θ.labels) Ψ :=
  functor_ext fun _ _ η => θ.cell_conjMap_tgt η.hom

/-- The label of a unit, as a labelled object. -/
abbrev unitLabel (i : ι) : Σ x : C.hom i i, θ.Label x := (labelled C θ.labels).unit i

/-- The component of a monoidal transformation at an endomorphism of a unit. -/
noncomputable def endIso (i : ι) (z : C.EndUnit i) :
    (Φ.endMap i).obj z ≅ (Ψ.endMap i).obj z :=
  castIso (Path.Hom.iso (θ.conj (x := θ.unitLabel i) (y := θ.unitLabel i) z))
    ((congrArg arr (Strict.comp_id _)).trans ((θ.arr_conj_src _).trans (arr_endMap Φ z).symm))
    ((congrArg arr (Strict.id_comp _)).trans ((θ.arr_conj_tgt _).trans (arr_endMap Ψ z).symm))

/-- The target of a 2-morphism from a value of a monoidal transformation to a constant square. -/
theorem mapCell_target_lift {i : ι} {z : C.EndUnit i} {q : D.EndUnit i}
    (η : (LinearGrayCat.Functor.endMap θ.lift i).obj z ⟶ (constEnd D i).obj q) :
    mapCell ((pathTarget D).fn i i) (cell η) =
      vcomp (cell (θ.endIso i z).inv) (mapCell ((pathSource D).fn i i) (cell η)) :=
  (cell_of_legsComm_idNat _ η.2).trans (congrArg (vcomp · _) (cell_castIso_inv _ _ _).symm)

end Lift

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y : StrictIdentified.{w, u} (k := k) π}

section Label

variable (L : Labels X.toCentralCat.toGrayCat)
  (hL : ∀ i j (x : X.toCentralCat.toGrayCat.hom i j), Nonempty (L.label x))

/-- A multifusion 2-category with labelled objects. -/
noncomputable abbrev labelObject : StrictIdentified.{w, u} (k := k) π :=
  pullObject X (forget X.toCentralCat.toGrayCat L) (fun i j => isEquivalence_forget _ (hL i j))
    (fun i j x => ⟨⟨x, (hL i j x).some⟩, rfl⟩) (endSection X.toCentralCat.toGrayCat L)
    (fun _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (endSection_forget _ L) (isMonoidal_endSection _ L)

/-- Forgetting labels, as a compatible monoidal equivalence. -/
noncomputable abbrev labelObjectForget : labelObject L hL ⟶ X :=
  pullObjectFst (K := endSection X.toCentralCat.toGrayCat L) (hK := endSection_forget _ L)
    (fun i j => isEquivalence_forget _ (hL i j)) (fun i j x => ⟨⟨x, (hL i j x).some⟩, rfl⟩)
    (fun _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (isMonoidal_endSection _ L)

end Label

/-- An equivalence whose 2-functor is the source of one to the equivalences comes from one to the
path object. -/
theorem exists_lift_pathObject (g : X ⟶ Y)
    (W : X.toCentralCat.toGrayCat ⟶ path Y.toCentralCat.toGrayCat)
    (h : g.toHom.functor = W ≫ pathSource _) :
    ∃ g' : X ⟶ pathObject Y, g'.toHom.functor = W ∧ g' ≫ pathObjectSource Y = g :=
  exists_lift (X := Y) (D' := path Y.toCentralCat.toGrayCat) (Φ := pathSource _)
    (hΦ := fun _ _ => isEquivalence_source _) (hs := fun _ _ x => ⟨constObj x, rfl⟩)
    (K := constEnd _) (hl := fun _ => ⟨inferInstance, inferInstance⟩) (hK := constEnd_source _)
    (hm := isMonoidal_endMap_comp (pathConstant_pathSource _)) g W h

/-- The component at an object is a label of it. -/
theorem nonempty_label {f : X ⟶ Y} {Ψ : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat}
    (θ : Homotopy f.toHom.functor Ψ) (i j : Fin 1) (x : X.toCentralCat.toGrayCat.hom i j) :
    Nonempty (θ.labels.label x) :=
  ⟨⟨θ.obj x, 𝟙 _, rfl, rfl⟩⟩

/-- A monoidal transformation from a compatible monoidal equivalence, as one on labelled objects. -/
theorem exists_path (f : X ⟶ Y) {Ψ : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat}
    (θ : Homotopy f.toHom.functor Ψ) :
    ∃ p : labelObject θ.labels θ.nonempty_label ⟶ pathObject Y, p.toHom.functor = θ.lift ∧
      p ≫ pathObjectSource Y = labelObjectForget θ.labels θ.nonempty_label ≫ f :=
  exists_lift_pathObject (labelObjectForget θ.labels θ.nonempty_label ≫ f) θ.lift
    θ.lift_pathSource.symm

/-- Compatible monoidal equivalences joined by equivalences have the same image in every
groupoid. -/
theorem map_eq_of_path {f g : X ⟶ Y} {X' : StrictIdentified.{w, u} (k := k) π} {q : X' ⟶ X}
    {p : X' ⟶ pathObject Y} (hf : p ≫ pathObjectSource Y = q ≫ f)
    (hg : p ≫ pathObjectTarget Y = q ≫ g) {H : Type u₃} [Groupoid.{v₃} H]
    (G : StrictIdentified.{w, u} (k := k) π ⥤ H) : G.map f = G.map g := by
  rw [← cancel_epi (G.map q), ← G.map_comp, ← G.map_comp, ← hf, ← hg, G.map_comp, G.map_comp,
    map_source_eq_map_target]

/-- The target of a monoidal transformation with equivalences as components, from a compatible
monoidal equivalence, underlies one with the same image in every groupoid. -/
theorem exists_map_eq (f : X ⟶ Y) {Ψ : X.toCentralCat.toGrayCat ⟶ Y.toCentralCat.toGrayCat}
    (θ : Homotopy f.toHom.functor Ψ) :
    ∃ g : X ⟶ Y, g.toHom.functor = Ψ ∧ ∀ {H : Type u₃} [Groupoid.{v₃} H]
      (G : StrictIdentified.{w, u} (k := k) π ⥤ H), G.map f = G.map g := by
  obtain ⟨p, hW, hp⟩ := exists_path f θ
  have hW' : (p ≫ pathObjectTarget Y).toHom.functor =
      CategoryStruct.comp (Y := path Y.toCentralCat.toGrayCat) (X := labelled _ θ.labels)
        θ.lift (pathTarget Y.toCentralCat.toGrayCat) := hW ▸ rfl
  obtain ⟨g, hg, hp'⟩ := exists_descend (X := X) (Y := Y) (p ≫ pathObjectTarget Y) Ψ
    (hW'.trans θ.lift_pathTarget)
  exact ⟨g, hg, map_eq_of_path hp hp'.symm⟩

section

variable {f g : X ⟶ Y} (θ : Homotopy f.toHom.functor g.toHom.functor)
  (h : ∀ i e, (θ.endIso i ((X.toCentralCat.central.fn i).obj e)).hom ≫
    (g.toHom.compat.iso i).hom.app e = (f.toHom.compat.iso i).hom.app e)
  (h' : ∀ z, (θ.endIso 0 (X.identification.centre.obj z)).hom ≫ g.centreIso.hom.app z =
    f.centreIso.hom.app z)

include h h'

/-- Compatible monoidal equivalences joined by a compatible monoidal equivalence are the ends of one
from labelled objects to the path object. -/
theorem exists_path_ends : ∃ p : labelObject θ.labels θ.nonempty_label ⟶ pathObject Y,
    p ≫ pathObjectSource Y = labelObjectForget θ.labels θ.nonempty_label ≫ f ∧
      p ≫ pathObjectTarget Y = labelObjectForget θ.labels θ.nonempty_label ≫ g := by
  obtain ⟨p, hW, hp⟩ := exists_path f θ
  refine ⟨p, hp, ?_⟩
  obtain ⟨⟨W, c⟩, he, ci, hci, hc⟩ := p
  dsimp only at hW
  subst hW
  refine StrictIdentified.Hom.ext' (CentralCat.Hom.ext' θ.lift_pathTarget
    fun i e => heq_of_cell ?_) fun z => heq_of_cell ?_
  · have h₁ := (cell_comp_pullObjectHom _ i e).symm.trans ((congrArg (fun t => cell
      ((t.toHom.compat.iso i).hom.app e)) hp).trans (cell_pullObjectHom_comp _ i e))
    refine (cell_comp_pullObjectHom _ i e).trans (Eq.trans ?_ (cell_pullObjectHom_comp _ i e).symm)
    refine (θ.mapCell_target_lift _).trans ((congrArg (vcomp _) h₁).trans ?_)
    exact (cell_comp_eq _ _).symm.trans (congrArg cell ((Iso.inv_comp_eq _).2 (h i e).symm))
  · have h₁ := (cell_comp_pullObjectHom_centreIso _ z).symm.trans ((congrArg (fun t => cell
      (t.centreIso.hom.app z)) hp).trans (cell_pullObjectHom_comp_centreIso _ z))
    refine (cell_comp_pullObjectHom_centreIso _ z).trans
      (Eq.trans ?_ (cell_pullObjectHom_comp_centreIso _ z).symm)
    refine (θ.mapCell_target_lift _).trans ((congrArg (vcomp _) h₁).trans ?_)
    exact (cell_comp_eq _ _).symm.trans (congrArg cell ((Iso.inv_comp_eq _).2 (h' z).symm))

/-- **Compatible monoidal equivalences joined by a compatible monoidal equivalence have the same
image in every groupoid.** -/
theorem map_eq_map {H : Type u₃} [Groupoid.{v₃} H] (G : StrictIdentified.{w, u} (k := k) π ⥤ H) :
    G.map f = G.map g := by
  obtain ⟨p, hf, hg⟩ := θ.exists_path_ends h h'
  exact map_eq_of_path hf hg G

end

end Homotopy

end FurtherNotions.PathGray
