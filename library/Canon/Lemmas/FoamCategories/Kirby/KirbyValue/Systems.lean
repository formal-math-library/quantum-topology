/-
The value of an extended cabling functor at halves of the Kirby colour.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Extension
import Canon.Lemmas.FoamCategories.Kirby.ColourExtension.Evaluated
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.IndEvaluation

/-!
# Halves of the Kirby colour under a multilinear functor

In a fixed bidegree the extension of a multilinear functor to colours takes a tuple of halves of
the Kirby colour to the colimit, along the diagonal, of the images of the symmetrisers on the
values at tensor powers.

## Main definitions

* `FoamCat.KirbyColour.symmetrizedPart`: the image of the symmetrisers.
* `FoamCat.KirbyColour.symmetrizedSystem`: these images along the diagonal.

## Main results

* `FoamCat.KirbyColour.nonempty_partsValue_iso`: the value at a tuple of halves is the colimit.
* `FoamCat.KirbyColour.exists_isColourExtension_multilinear`: extensions exist.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k]

/-- Evaluation at a bidegree respects sums. -/
instance eval_additive (p : ℤ × ℤ) :
    (GradedObject.eval (C := ModuleCat.{0} k) p).Additive where
  map_add := rfl

/-- A multilinear functor is additive in each variable. -/
theorem MultilinearFunctor.additive_line (Φ : MultilinearFunctor k n) (i : Fin n)
    (X : {j : Fin n // j ≠ i} → ShiftedDottedTL k) :
    (Prod.sectR X _ ⋙ colourInsert i ⋙ Φ.toFunctor).Additive where
  map_add {A B f g} := funext fun p => by
    have h := Φ.map_smul_add i X (1 : k) f g p
    rwa [one_smul, one_smul] at h

/-- A multilinear functor has an extension to colours. -/
theorem exists_isColourExtension_multilinear (Φ : MultilinearFunctor k n) :
    ∃ Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k),
      IsColourExtension Φ.toFunctor Ψ :=
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  exists_isColourExtension_of_hasFilteredColimits Φ.toFunctor Φ.additive_line

variable {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- The extension in one bidegree, at tuples of tensor powers. -/
def powersValueIso (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ) :
    Functor.pi (fun _ : Fin n => colourEmbedding k) ⋙ Ψ ⋙ GradedObject.eval p ≅
      Φ.toFunctor ⋙ GradedObject.eval p :=
  Functor.isoWhiskerRight hΨ.restriction.some (GradedObject.eval p)

/-- The extension in one bidegree preserves filtered colimits in each variable. -/
theorem preservesFilteredColimits_value (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ)
    (i : Fin n) (X : {j : Fin n // j ≠ i} → AnnularColour k) :
    PreservesFilteredColimitsOfSize.{0, 0}
      (Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ ⋙ GradedObject.eval p) :=
  have := hΨ.preservesFilteredColimits i X
  inferInstanceAs (PreservesFilteredColimitsOfSize.{0, 0}
    ((Prod.sectR X (AnnularColour k) ⋙ colourInsert i ⋙ Ψ) ⋙ GradedObject.eval p))

/-- The tuple of tensor powers with `m + 2 i` strands, shifted down by their numbers. -/
abbrev diagonalPowers (k : Type) [CommRing k] (m : Fin n → ℕ) (i : ℕ) :
    Fin n → ShiftedDottedTL k :=
  powers k (fun l => -((m l + 2 * i : ℕ) : ℤ)) fun l => m l + 2 * i

variable [CharZero k]

/-- The tuple of symmetrisers. -/
def symmetrizers (t : Fin n → ℤ) (m : Fin n → ℕ) : powers k t m ⟶ powers k t m :=
  fun l => dottedSymmetrizer k (t l) (m l)

/-- The tuple of maps `U` between neighbouring terms of the diagonal. -/
def diagonalStep (m : Fin n → ℕ) (i : ℕ) :
    diagonalPowers k m i ⟶ diagonalPowers k m (i + 1) :=
  fun l => dottedSymmetrizer k _ _ ≫
    ShiftedDottedTL.dottedCup (t := -((m l + 2 * i : ℕ) : ℤ))
      (s := -((m l + 2 * (i + 1) : ℕ) : ℤ)) (m l + 2 * i) (by push_cast; ring) ≫
      dottedSymmetrizer k _ _

/-- The image of the symmetrisers in a bidegree of the value at tensor powers. -/
def symmetrizedPart (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (t : Fin n → ℤ) (m : Fin n → ℕ) :
    Submodule k (Φ.toFunctor.obj (powers k t m) p) :=
  LinearMap.range (Φ.toFunctor.map (symmetrizers t m) p).hom

/-- The symmetrisers absorb into the maps of the diagonal. -/
theorem diagonalStep_comp_symmetrizers (m : Fin n → ℕ) (i : ℕ) :
    diagonalStep (k := k) m i ≫
        (symmetrizers (fun l => -((m l + 2 * (i + 1) : ℕ) : ℤ)) fun l => m l + 2 * (i + 1) :
          diagonalPowers k m (i + 1) ⟶ diagonalPowers k m (i + 1)) =
      diagonalStep m i := by
  funext l
  refine (Category.assoc _ _ _).trans (congrArg (dottedSymmetrizer k _ _ ≫ ·) ?_)
  exact (Category.assoc _ _ _).trans (congrArg (ShiftedDottedTL.dottedCup _ _ ≫ ·)
    (isIdempotentElem_dottedSymmetrizer k _ (m l + 2 * (i + 1))))

/-- A map of the diagonal lands among symmetrised vectors. -/
theorem diagonalStep_mem (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (m : Fin n → ℕ) (i : ℕ)
    (x : Φ.toFunctor.obj (diagonalPowers k m i) p) :
    (Φ.toFunctor.map (diagonalStep m i) p).hom x ∈
      symmetrizedPart Φ p (fun l => -((m l + 2 * (i + 1) : ℕ) : ℤ))
        (fun l => m l + 2 * (i + 1)) :=
  ⟨(Φ.toFunctor.map (diagonalStep m i) p).hom x, by
    conv_rhs => rw [← diagonalStep_comp_symmetrizers, Φ.toFunctor.map_comp]
    rfl⟩

/-- The symmetrised values along the diagonal through `m`. -/
def symmetrizedSystem (Φ : MultilinearFunctor k n) (p : ℤ × ℤ) (m : Fin n → ℕ) :
    ℕ ⥤ ModuleCat.{0} k :=
  Functor.ofSequence
    (X := fun i => ModuleCat.of k
      (symmetrizedPart Φ p (fun l => -((m l + 2 * i : ℕ) : ℤ)) fun l => m l + 2 * i))
    fun i => ModuleCat.ofHom
      (((Φ.toFunctor.map (diagonalStep m i) p).hom.comp (Submodule.subtype _)).codRestrict _
        fun x => diagonalStep_mem Φ p m i x.1)

/-- The diagonal of the systems of the halves. -/
def diagonalSystem (k : Type) [Field k] [CharZero k] (m : Fin n → ℕ) :
    ℕ ⥤ (Fin n → Karoubi (AnnularBarNatan k)) :=
  Functor.pi' fun l => kirbySystem k (m l)

section Retract

variable {A B D : Type*} [Category A] [Category B] [Category D] {P : A ⥤ B} {W : B ⥤ D}
  {G : A ⥤ D} (α : P ⋙ W ≅ G)

/-- A retract of an object in the image goes to a retract of the value. -/
theorem retract_value {X : B} {Y : A} (a : X ⟶ P.obj Y) (b : P.obj Y ⟶ X) (h : a ≫ b = 𝟙 X) :
    (W.map a ≫ α.hom.app Y) ≫ α.inv.app Y ≫ W.map b = 𝟙 (W.obj X) := by
  rw [Category.assoc, Iso.hom_inv_id_app_assoc, ← W.map_comp, h, W.map_id]

/-- The idempotent of such a retract is the value of the idempotent upstairs. -/
theorem retract_idem {X : B} {Y : A} (a : X ⟶ P.obj Y) (b : P.obj Y ⟶ X) {e : Y ⟶ Y}
    (h : b ≫ a = P.map e) : (α.inv.app Y ≫ W.map b) ≫ W.map a ≫ α.hom.app Y = G.map e := by
  rw [Category.assoc, ← W.map_comp_assoc, h]
  exact NatIso.naturality_1 α e

/-- Maps of retracts commute with the inclusions of their values. -/
theorem retract_naturality {X X' : B} {Y Y' : A} (a : X ⟶ P.obj Y) (a' : X' ⟶ P.obj Y')
    (f : X ⟶ X') {g : Y ⟶ Y'} (h : f ≫ a' = a ≫ P.map g) :
    W.map f ≫ W.map a' ≫ α.hom.app Y' = (W.map a ≫ α.hom.app Y) ≫ G.map g := by
  rw [← W.map_comp_assoc, h, W.map_comp, Category.assoc, Category.assoc]
  exact congrArg _ (α.hom.naturality g)

end Retract

/-- The tuple of shifted symmetric powers at a term of the diagonal, as colours. -/
abbrev termColours (k : Type) [Field k] [CharZero k] (m : Fin n → ℕ) (i : ℕ) :
    Fin n → AnnularColour k :=
  (Indization.piYoneda (Fin n) (Karoubi (AnnularBarNatan k))).obj ((diagonalSystem k m).obj i)

/-- The inclusion of symmetric powers into tensor powers, as colours. -/
def colourIncl (m : Fin n → ℕ) (i : ℕ) :
    termColours k m i ⟶ (Functor.pi fun _ : Fin n => colourEmbedding k).obj
      (diagonalPowers k m i) :=
  fun l => Ind.yoneda.map ((kirbySystem k (m l)).obj i).decompId_i

/-- The projection of tensor powers to symmetric powers, as colours. -/
def colourProj (m : Fin n → ℕ) (i : ℕ) :
    (Functor.pi fun _ : Fin n => colourEmbedding k).obj (diagonalPowers k m i) ⟶
      termColours k m i :=
  fun l => Ind.yoneda.map ((kirbySystem k (m l)).obj i).decompId_p

/-- Symmetric powers are retracts of tensor powers. -/
theorem colourIncl_colourProj (m : Fin n → ℕ) (i : ℕ) :
    colourIncl (k := k) m i ≫ colourProj m i = 𝟙 _ := by
  funext l
  exact (Ind.yoneda.map_comp _ _).symm.trans
    ((congrArg Ind.yoneda.map (Karoubi.decompId ((kirbySystem k (m l)).obj i)).symm).trans
      (Ind.yoneda.map_id _))

/-- The idempotent of the retract is the symmetriser. -/
theorem colourProj_colourIncl (m : Fin n → ℕ) (i : ℕ) :
    colourProj (k := k) m i ≫ colourIncl m i =
      (Functor.pi fun _ : Fin n => colourEmbedding k).map (symmetrizers _ _) := by
  funext l
  refine (Ind.yoneda.map_comp _ _).symm.trans (congrArg Ind.yoneda.map (Karoubi.hom_ext _ _ ?_))
  change ((kirbySystem k (m l)).obj i).p ≫ ((kirbySystem k (m l)).obj i).p = _
  rw [Karoubi.idem]
  rfl

/-- The maps of the systems are those of the diagonal between tensor powers. -/
theorem colourIncl_step (m : Fin n → ℕ) (i : ℕ) :
    (Indization.piYoneda (Fin n) (Karoubi (AnnularBarNatan k))).map
        ((diagonalSystem k m).map (homOfLE (Nat.le_succ i))) ≫ colourIncl m (i + 1) =
      colourIncl m i ≫
        (Functor.pi fun _ : Fin n => colourEmbedding k).map (diagonalStep m i) := by
  funext l
  refine (Ind.yoneda.map_comp _ _).symm.trans (Eq.trans ?_ (Ind.yoneda.map_comp _ _))
  refine congrArg Ind.yoneda.map (Karoubi.hom_ext _ _ ?_)
  change ((kirbySystem k (m l)).map (homOfLE (Nat.le_succ i))).f ≫
      ((kirbySystem k (m l)).obj (i + 1)).p =
    ((kirbySystem k (m l)).obj i).p ≫ (Mat_.embedding _).map (diagonalStep m i l)
  rw [Karoubi.comp_p]
  refine Eq.trans ?_ ((Karoubi.p_comp (symPowerStep (k := k)
    (t := -((m l + 2 * i : ℕ) : ℤ)) (s := -((m l + 2 * (i + 1) : ℕ) : ℤ)) (m l + 2 * i)
      (by push_cast; ring))).symm)
  exact congrArg Karoubi.Hom.f (Functor.ofSequence_map_homOfLE_succ _ i)

variable (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ) (m : Fin n → ℕ)

/-- The value at a term of the diagonal, into the value at the tensor powers. -/
def termIncl (i : ℕ) :
    (Ψ ⋙ GradedObject.eval p).obj (termColours k m i) ⟶
      (Φ.toFunctor ⋙ GradedObject.eval p).obj (diagonalPowers k m i) :=
  (Ψ ⋙ GradedObject.eval p).map (colourIncl m i) ≫ (powersValueIso hΨ p).hom.app (diagonalPowers k m i)

/-- Back from the value at the tensor powers. -/
def termProj (i : ℕ) :
    (Φ.toFunctor ⋙ GradedObject.eval p).obj (diagonalPowers k m i) ⟶
      (Ψ ⋙ GradedObject.eval p).obj (termColours k m i) :=
  (powersValueIso hΨ p).inv.app (diagonalPowers k m i) ≫ (Ψ ⋙ GradedObject.eval p).map (colourProj m i)

/-- The value at a term is a retract. -/
theorem termIncl_termProj (i : ℕ) : termIncl hΨ p m i ≫ termProj hΨ p m i = 𝟙 _ :=
  retract_value (powersValueIso hΨ p) _ _ (colourIncl_colourProj m i)

/-- The retraction is the map of the symmetrisers. -/
theorem termProj_termIncl (i : ℕ) :
    termProj hΨ p m i ≫ termIncl hΨ p m i =
      (Φ.toFunctor ⋙ GradedObject.eval p).map (symmetrizers _ _) :=
  retract_idem (powersValueIso hΨ p) _ _ (colourProj_colourIncl m i)

/-- The inclusions commute with the maps of the systems. -/
theorem termIncl_naturality (i : ℕ) :
    (Ψ ⋙ GradedObject.eval p).map ((Indization.piYoneda (Fin n) _).map
        ((diagonalSystem k m).map (homOfLE (Nat.le_succ i)))) ≫ termIncl hΨ p m (i + 1) =
      termIncl hΨ p m i ≫ (Φ.toFunctor ⋙ GradedObject.eval p).map (diagonalStep m i) :=
  retract_naturality (powersValueIso hΨ p) _ _ _ (colourIncl_step m i)

/-- The value at a term is the image of the symmetrisers. -/
def termEquiv (i : ℕ) :
    (Ψ ⋙ GradedObject.eval p).obj (termColours k m i) ≅ (symmetrizedSystem Φ p m).obj i where
  hom := ModuleCat.ofHom ((termIncl hΨ p m i).hom.codRestrict _ fun x =>
    ⟨(termIncl hΨ p m i).hom x, by
      change ((Φ.toFunctor ⋙ GradedObject.eval p).map (symmetrizers _ _)).hom _ = _
      rw [← termProj_termIncl hΨ p m i, ← ConcreteCategory.comp_apply,
        ← Category.assoc, termIncl_termProj, Category.id_comp]⟩)
  inv := ModuleCat.ofHom ((termProj hΨ p m i).hom.comp (Submodule.subtype _))
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => congrArg (fun f => f.hom x)
    (termIncl_termProj hΨ p m i))
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun ⟨_, y, rfl⟩ => Subtype.ext (by
    change (termIncl hΨ p m i).hom ((termProj hΨ p m i).hom
      (((Φ.toFunctor ⋙ GradedObject.eval p).map (symmetrizers _ _)).hom y)) =
        ((Φ.toFunctor ⋙ GradedObject.eval p).map (symmetrizers _ _)).hom y
    rw [← termProj_termIncl hΨ p m i]
    exact congrArg (fun f => (termIncl hΨ p m i).hom (f.hom ((termProj hΨ p m i).hom y)))
      (termIncl_termProj hΨ p m i)))

/-- The values along the diagonal are the symmetrised system. -/
def termSystemIso :
    diagonalSystem k m ⋙ Indization.piYoneda (Fin n) _ ⋙ Ψ ⋙ GradedObject.eval p ≅
      symmetrizedSystem Φ p m :=
  have h : ∀ i, (Ψ ⋙ GradedObject.eval p).map ((Indization.piYoneda (Fin n) _).map
        ((diagonalSystem k m).map (homOfLE (Nat.le_succ i)))) ≫ (termEquiv hΨ p m (i + 1)).hom =
      (termEquiv hΨ p m i).hom ≫ (symmetrizedSystem Φ p m).map (homOfLE (Nat.le_succ i)) :=
    fun i => ModuleCat.hom_ext (LinearMap.ext fun x => Subtype.ext (by
      unfold symmetrizedSystem
      rw [Functor.ofSequence_map_homOfLE_succ]
      exact congrArg (fun f => f.hom x) (termIncl_naturality hΨ p m i)))
  let β : diagonalSystem k m ⋙ Indization.piYoneda (Fin n) _ ⋙ Ψ ⋙ GradedObject.eval p ⟶
      symmetrizedSystem Φ p m := NatTrans.ofSequence (fun i => (termEquiv hΨ p m i).hom) h
  NatIso.ofComponents (fun i => termEquiv hΨ p m i) fun f => β.naturality f

include hΨ in
/-- **The value at a tuple of halves** is the colimit of the symmetrised system. -/
theorem nonempty_partsValue_iso :
    Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun l => kirbyColourPart k (m l)) ≅
      colimit (symmetrizedSystem Φ p m)) := by
  obtain ⟨h⟩ := Indization.preservesColimit_of_isPointwiseLeftKanExtension
    (isPointwiseLeftKanExtensionOfPreserves (Ψ ⋙ GradedObject.eval p)
      (preservesFilteredColimits_value hΨ p))
    (diagonalSystem k m ⋙ Indization.piYoneda (Fin n) (Karoubi (AnnularBarNatan k)))
    (c := { pt := fun l => colimit (kirbySystem k (m l) ⋙ Ind.yoneda)
            ι := { app := fun i l => colimit.ι (kirbySystem k (m l) ⋙ Ind.yoneda) i
                   naturality := fun a b f => funext fun l =>
                     (colimit.w (kirbySystem k (m l) ⋙ Ind.yoneda) f).trans
                       (Category.comp_id _).symm } })
    fun l => colimit.isColimit (kirbySystem k (m l) ⋙ Ind.yoneda)
  exact ⟨h.coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    HasColimit.isoOfNatIso (Functor.associator _ _ _ ≪≫ termSystemIso hΨ p m)⟩

end FoamCat.KirbyColour

end
