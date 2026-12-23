/-
The laws of a braided pseudomonoid of Cauchy complete linear categories, on objects.
-/
import Canon.Lemmas.FurtherTheorems.CauchyTarget.CellComponents
import Canon.Lemmas.FurtherTheorems.CauchyTarget.ObjectNaturality

/-!
# The laws of a braided pseudomonoid, on objects

For cells `m`, `e`, `α`, `l`, `r`, `c` and `t` on an object `A` of `2Vect_k` of the shapes of those
of a balanced pseudomonoid, each law of such a pseudomonoid holds exactly when the equation of the
same name holds between the isomorphisms `assocObj`, `leftUnitObj`, `rightUnitObj` and `braidObj` on
objects.  It is enough to have the equation at the members of a generating family.

* `pentagonLaw_iff`: the pentagon equation.
* `triangleLaw_iff`: the triangle equation.
* `hexagonLaw_iff`, `hexagonLaw'_iff`: the two hexagon equations.
* `balanceLaw_iff`, `twistUnitLaw_iff`: the balance equation and the unit equation of a twist.
-/

universe u

open CategoryTheory Bicategory HandleCalculus.CompletedTensor
open scoped CategoryTheory.Prod

namespace FurtherTheorems.CauchyTarget

variable {k : Type u} [Field k]

/-- Two 2-cells are equal when their components at the members of a generating family are equal. -/
theorem cell_eq_iff_of_generates {C D : TwoVect.{u, u, u + 1} k} {J : Type*} {g : J → Ob C}
    (hg : GeneratesSummands g) {F G : C ⟶ D} {η θ : F ⟶ G} :
    η = θ ↔ ∀ j, cellApp η (g j) = cellApp θ (g j) :=
  ⟨fun h _ => h ▸ rfl,
    fun h => cell_eq (hg.natTrans_ext (F := linFunctor F) (F' := linFunctor G) h)⟩

variable (V : CompletedSymMonBicat k) {A : TwoVect.{u, u, u + 1} k}
  (m : V.monoidal.tensorObj A A ⟶ A) (e : V.monoidal.tensorUnit.unit ⟶ A)
  (α : V.monoidal.tensorHom m (𝟙 A) ≫ m ≅
    V.monoidal.assocApp A A A ≫ V.monoidal.tensorHom (𝟙 A) m ≫ m)
  (l : V.monoidal.tensorHom e (𝟙 A) ≫ m ≅ V.monoidal.tensorUnit.lApp A)
  (r : V.monoidal.tensorHom (𝟙 A) e ≫ m ≅ V.monoidal.tensorUnit.rApp A)
  (c : m ≅ V.symmetric.braiding.bApp A A ≫ m)

/-- The component of an associator cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_assoc_eq (x y z : Ob A) :
    appIso α (V.box.pure (V.box.pure x y) z) =
      (linFunctor m).mapIso (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) ≪≫ assocObj V m α x y z ≪≫
        ((linFunctor m).mapIso
          ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso (V.assocPure x y z) ≪≫
            V.box.mapPure (𝟙 A) m x (V.box.pure y z))).symm := by
  rw [assocObj]
  simp only [Iso.trans_assoc, Functor.mapIso_symm, Iso.self_symm_id, Iso.self_symm_id_assoc,
    Iso.trans_refl]

/-- The component of a left unitor cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_leftUnit_eq (x : Ob A) :
    appIso l (V.box.pure V.unitObj x) =
      (linFunctor m).mapIso (V.box.mapPure e (𝟙 A) V.unitObj x) ≪≫ leftUnitObj V m e l x ≪≫
        (V.leftPure x).symm := by
  ext
  simp [leftUnitObj]

/-- The component of a right unitor cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_rightUnit_eq (x : Ob A) :
    appIso r (V.box.pure x V.unitObj) =
      (linFunctor m).mapIso (V.box.mapPure (𝟙 A) e x V.unitObj) ≪≫ rightUnitObj V m e r x ≪≫
        (V.rightPure x).symm := by
  ext
  simp [rightUnitObj]

/-- The component of a braiding cell at a pure tensor, through its isomorphism on objects. -/
theorem appIso_braid_eq (x y : Ob A) :
    appIso c (V.box.pure x y) =
      braidObj V m c x y ≪≫ ((linFunctor m).mapIso (V.braidPure x y)).symm := by
  ext
  simp [braidObj]

/-- The component at a pure tensor of the associator cell read through the inverse of the
associativity equivalence, through the isomorphism on objects of the associator cell. -/
theorem appIso_assocInv_eq (x y z : Ob A) :
    appIso (Pseudomonoid.assocInv m α) (V.box.pure x (V.box.pure y z)) =
      (linFunctor m).mapIso (V.box.mapPure (𝟙 A) m x (V.box.pure y z)) ≪≫
        (assocObj V m α x y z).symm ≪≫
        ((linFunctor m).mapIso ((linFunctor (V.monoidal.tensorHom m (𝟙 A))).mapIso
            (transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x y z)) ≪≫
          V.box.mapPure m (𝟙 A) (V.box.pure x y) z)).symm :=
  appIso_assocInv_pure V α (appIso_assoc_eq V m α x y z)

variable {m e α l r c} {J : Type*} {g : J → Ob A}

/-- The pentagon law holds exactly when the pentagon equation holds for the isomorphisms on objects,
at the members of a generating family. -/
theorem pentagonLaw_iff (hg : GeneratesSummands g) :
    Pseudomonoid.PentagonLaw V.monoidal.pentagonator m α ↔ ∀ x y z t : J,
      (linFunctor m).mapIso (pureIso V (assocObj V m α (g x) (g y) (g z)) (Iso.refl (g t))) ≪≫
          assocObj V m α (g x) (mulObj V m (g y) (g z)) (g t) ≪≫
            (linFunctor m).mapIso (pureIso V (Iso.refl (g x)) (assocObj V m α (g y) (g z) (g t))) =
        assocObj V m α (mulObj V m (g x) (g y)) (g z) (g t) ≪≫
          assocObj V m α (g x) (g y) (mulObj V m (g z) (g t)) := by
  unfold Pseudomonoid.PentagonLaw
  rw [cell_eq_iff_of_generates (generates_pure_of V.box (generates_pure_of V.box
    (generates_pure_of V.box hg hg) hg) hg)]
  simp only [Prod.forall]
  refine forall₄_congr fun x y z t => ?_
  generalize g x = x, g y = y, g z = z, g t = t
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, cellApp_comp,
    cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom, cellApp_id,
    linFunctor_comp_obj, linFunctor_comp_map, Category.comp_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.assoc]
  simp only [cellApp_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom, ← Iso.ext_iff]
  simp only [appIso_symm, appIso_associator]
  let ea := V.box.mapPure (V.monoidal.assocApp A A A) (𝟙 A) (V.box.pure (V.box.pure x y) z) t ≪≫
    pureIso V (V.assocPure x y z) (Iso.refl t)
  let ez := V.assocPure (V.box.pure x y) z t
  rw [appIso_tensorRightIso₂₃_pure, appIso_pentagonator_pure,
    appIso_of_iso α ((linFunctor (V.monoidal.tensorHom (V.monoidal.tensorHom (𝟙 A) m) (𝟙 A))).mapIso
        ea ≪≫
      V.box.mapPure (V.monoidal.tensorHom (𝟙 A) m) (𝟙 A) (V.box.pure x (V.box.pure y z)) t ≪≫
      pureIso V (V.box.mapPure (𝟙 A) m x (V.box.pure y z)) (Iso.refl t)),
    appIso_of_iso (V.monoidal.assocNat (𝟙 A) m (𝟙 A)) ea,
    appIso_of_iso (V.monoidal.tensorLeftIso₂₃ A α)
      ((linFunctor (V.monoidal.assocApp A (V.monoidal.tensorObj A A) A)).mapIso ea ≪≫
        V.assocPure x (V.box.pure y z) t),
    appIso_of_iso α
      (V.box.mapPure (V.monoidal.tensorHom m (𝟙 A)) (𝟙 A) (V.box.pure (V.box.pure x y) z) t ≪≫
        pureIso V (V.box.mapPure m (𝟙 A) (V.box.pure x y) z) (Iso.refl t)),
    appIso_of_iso (V.monoidal.tensorInterchange₂ m m) ez,
    appIso_of_iso α ((linFunctor (V.monoidal.tensorHom (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) m)).mapIso
        ez ≪≫
      V.box.mapPure (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) m (V.box.pure x y) (V.box.pure z t) ≪≫
      pureIso V (V.box.mapPure (𝟙 A) (𝟙 A) x y) (Iso.refl _)),
    appIso_of_iso (V.monoidal.assocNat (𝟙 A) (𝟙 A) m) ez]
  simp only [appIso_assocNat_pure, appIso_tensorLeftIso₂₃_pure, appIso_tensorInterchange₂_pure,
    appIso_assoc_eq V, ea, ez,
    linFunctor_comp_obj, linFunctor_id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, linFunctor_comp_mapIso, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [linFunctor_id_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.symm_self_id_assoc, Iso.trans_refl]
  have h₁ : ∀ {a b d : Ob A} (f : a ≅ b) (g : b ≅ d),
      (linFunctor m).mapIso (pureIso V (f ≪≫ g) (Iso.refl t)) =
        (linFunctor m).mapIso (pureIso V f (Iso.refl t)) ≪≫
          (linFunctor m).mapIso (pureIso V g (Iso.refl t)) := fun f g => by
    rw [mapIso_pureIso_trans, Iso.refl_trans]
  have h₂ : ∀ {a b d : Ob A} (f : a ≅ b) (g : b ≅ d),
      (linFunctor m).mapIso (pureIso V (Iso.refl x) (f ≪≫ g)) =
        (linFunctor m).mapIso (pureIso V (Iso.refl x) f) ≪≫
          (linFunctor m).mapIso (pureIso V (Iso.refl x) g) := fun f g => by
    rw [mapIso_pureIso_trans, Iso.refl_trans]
  rw [h₁, h₂, pureIso_refl V, Functor.mapIso_refl, Iso.refl_trans]
  simp only [Iso.trans_assoc]
  simp only [Iso.ext_iff, Iso.trans_hom, cancel_epi]
  simp only [← Category.assoc, cancel_mono]

/-- The triangle law holds exactly when the triangle equation holds for the isomorphisms on objects,
at the members of a generating family. -/
theorem triangleLaw_iff (hg : GeneratesSummands g) :
    Pseudomonoid.TriangleLaw V.monoidal.twoUnitors m e α l r ↔ ∀ x w : J,
      assocObj V m α (g x) ((linFunctor e).obj V.unitObj) (g w) ≪≫
          (linFunctor m).mapIso (pureIso V (Iso.refl (g x)) (leftUnitObj V m e l (g w))) =
        (linFunctor m).mapIso (pureIso V (rightUnitObj V m e r (g x)) (Iso.refl (g w))) := by
  unfold Pseudomonoid.TriangleLaw
  rw [cell_eq_iff_of_generates (generates_pure_of V.box (generates_pure_of V.box hg
    (generates_unitObj V)) hg)]
  simp only [Prod.forall, forall_const]
  refine forall₂_congr fun x w => ?_
  generalize g x = x, g w = w
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, cellApp_comp,
    cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom, cellApp_id,
    linFunctor_comp_obj, linFunctor_comp_map, Category.id_comp, CategoryTheory.Functor.map_id,
    Category.assoc]
  simp only [cellApp_hom_eq, ← Functor.mapIso_hom, ← Iso.trans_hom, ← Iso.ext_iff]
  simp only [appIso_symm, appIso_associator]
  rw [appIso_of_iso α (V.box.mapPure (V.monoidal.tensorHom (𝟙 A) e) (𝟙 A)
      (V.box.pure x V.unitObj) w ≪≫ pureIso V (V.box.mapPure (𝟙 A) e x V.unitObj) (Iso.refl w)),
    appIso_assocNat_pure, appIso_middleApp_pure,
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.monoidal.tensorHom e (𝟙 A)) m)
      (V.assocPure x V.unitObj w),
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) l) (V.assocPure x V.unitObj w)]
  simp only [appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure, appIso_tensorHomIso_pure,
    appIso_assoc_eq V, appIso_leftUnit_eq V, appIso_rightUnit_eq V, appIso_refl,
    linFunctor_comp_obj, linFunctor_id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, linFunctor_comp_mapIso, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [linFunctor_id_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.symm_self_id_assoc, Iso.refl_trans, Iso.trans_refl]
  have h₁ : (linFunctor m).mapIso (pureIso V (V.rightPure x).symm (leftUnitObj V m e l w)) =
      (linFunctor m).mapIso (pureIso V (Iso.refl _) (leftUnitObj V m e l w)) ≪≫
        (linFunctor m).mapIso (pureIso V (V.rightPure x).symm (Iso.refl _)) := by
    rw [mapIso_pureIso_trans, Iso.refl_trans, Iso.trans_refl]
  have h₂ : ∀ {a b : Ob A} (f : (linFunctor m).obj ((linFunctor (V.monoidal.tensorHom (𝟙 A) e)).obj
      (V.box.pure x V.unitObj)) ≅ a) (g : a ≅ b) {d : Ob A} (j : b ≅ d),
      (linFunctor m).mapIso (pureIso V (f ≪≫ g ≪≫ j) (Iso.refl w)) =
        (linFunctor m).mapIso (pureIso V f (Iso.refl w)) ≪≫
          (linFunctor m).mapIso (pureIso V g (Iso.refl w)) ≪≫
            (linFunctor m).mapIso (pureIso V j (Iso.refl w)) := by
    intro a b f g d j
    simp only [mapIso_pureIso_trans, Iso.refl_trans]
  rw [h₁, h₂]
  simp only [Iso.trans_assoc]
  simp only [Iso.ext_iff, Iso.trans_hom, cancel_epi]
  simp only [← Category.assoc, cancel_mono]

/-- The first hexagon law holds exactly when the first hexagon equation holds for the isomorphisms
on objects, at the members of a generating family. -/
theorem hexagonLaw_iff (hg : GeneratesSummands g) :
    BalancedPseudomonoid.HexagonLaw V.symmetric.hexagonators m α c ↔ ∀ x y z : J,
      assocObj V m α (g x) (g y) (g z) ≪≫ braidObj V m c (g x) (mulObj V m (g y) (g z)) ≪≫
          assocObj V m α (g y) (g z) (g x) =
        (linFunctor m).mapIso (pureIso V (braidObj V m c (g x) (g y)) (Iso.refl (g z))) ≪≫
          assocObj V m α (g y) (g x) (g z) ≪≫
            (linFunctor m).mapIso (pureIso V (Iso.refl (g y)) (braidObj V m c (g x) (g z))) := by
  unfold BalancedPseudomonoid.HexagonLaw
  rw [cell_eq_iff_of_generates (generates_pure_of V.box (generates_pure_of V.box hg hg) hg)]
  simp only [Prod.forall]
  refine forall₃_congr fun x y z => ?_
  generalize g x = x, g y = y, g z = z
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, cellApp_comp,
    cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom, cellApp_id,
    linFunctor_comp_obj, linFunctor_comp_map, Category.comp_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.assoc]
  simp only [cellApp_hom_eq, cellApp_inv_eq, ← Functor.mapIso_hom, ← Iso.trans_hom,
    ← Iso.ext_iff]
  simp only [appIso_symm, appIso_associator]
  let ea := V.assocPure x y z
  let eb := V.box.mapPure (V.symmetric.braiding.bApp A A) (𝟙 A) (V.box.pure x y) z ≪≫
    pureIso V (V.braidPure x y) (Iso.refl z)
  rw [appIso_of_iso c ((linFunctor (V.monoidal.tensorHom (𝟙 A) m)).mapIso ea ≪≫
      V.box.mapPure (𝟙 A) m x (V.box.pure y z)),
    appIso_of_iso (V.symmetric.braiding.bNat (𝟙 A) m) ea,
    appIso_of_iso α
      ((linFunctor (V.symmetric.braiding.bApp A (V.monoidal.tensorObj A A))).mapIso ea ≪≫
        V.braidPure x (V.box.pure y z)),
    appIso_of_iso α eb,
    appIso_of_iso (V.monoidal.tensorHomIso (Iso.refl (𝟙 A)) c)
      ((linFunctor (V.monoidal.assocApp A A A)).mapIso eb ≪≫ V.assocPure y x z),
    appIso_of_iso (V.monoidal.tensorCompLeft A (V.symmetric.braiding.bApp A A) m)
      ((linFunctor (V.monoidal.assocApp A A A)).mapIso eb ≪≫ V.assocPure y x z)]
  simp only [appIso_bNat_pure, appIso_hexR_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    appIso_assoc_eq V, appIso_braid_eq V, appIso_refl, ea, eb,
    linFunctor_comp_obj, linFunctor_id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, linFunctor_comp_mapIso, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [linFunctor_id_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]
  simp only [Iso.ext_iff, Iso.trans_hom, cancel_epi]
  simp only [← Category.assoc, cancel_mono]

/-- The second hexagon law holds exactly when the second hexagon equation holds for the isomorphisms
on objects, at the members of a generating family. -/
theorem hexagonLaw'_iff (hg : GeneratesSummands g) :
    BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators m α c ↔ ∀ x y z : J,
      (assocObj V m α (g x) (g y) (g z)).symm ≪≫ braidObj V m c (mulObj V m (g x) (g y)) (g z) ≪≫
          (assocObj V m α (g z) (g x) (g y)).symm =
        (linFunctor m).mapIso (pureIso V (Iso.refl (g x)) (braidObj V m c (g y) (g z))) ≪≫
          (assocObj V m α (g x) (g z) (g y)).symm ≪≫
            (linFunctor m).mapIso (pureIso V (braidObj V m c (g x) (g z)) (Iso.refl (g y))) := by
  unfold BalancedPseudomonoid.HexagonLaw'
  rw [cell_eq_iff_of_generates (generates_pure_of V.box hg (generates_pure_of V.box hg hg))]
  simp only [Prod.forall]
  refine forall₃_congr fun x y z => ?_
  generalize g x = x, g y = y, g z = z
  dsimp only [bicategoricalComp, BicategoricalCoherence.iso]
  simp only [Iso.trans_hom, Iso.refl_hom, whiskerRightIso_hom, whiskerLeftIso_hom, cellApp_comp,
    cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_associator_hom, cellApp_id,
    linFunctor_comp_obj, linFunctor_comp_map, Category.comp_id, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.assoc]
  simp only [cellApp_hom_eq, cellApp_inv_eq, ← Functor.mapIso_hom, ← Iso.trans_hom,
    ← Iso.ext_iff]
  simp only [appIso_symm, appIso_associator]
  let ea := transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x y z)
  let eb := V.box.mapPure (𝟙 A) (V.symmetric.braiding.bApp A A) x (V.box.pure y z) ≪≫
    pureIso V (Iso.refl x) (V.braidPure y z)
  rw [appIso_of_iso c ((linFunctor (V.monoidal.tensorHom m (𝟙 A))).mapIso ea ≪≫
      V.box.mapPure m (𝟙 A) (V.box.pure x y) z),
    appIso_of_iso (V.symmetric.braiding.bNat m (𝟙 A)) ea,
    appIso_of_iso (Pseudomonoid.assocInv m α)
      ((linFunctor (V.symmetric.braiding.bApp (V.monoidal.tensorObj A A) A)).mapIso ea ≪≫
        V.braidPure (V.box.pure x y) z),
    appIso_of_iso (Pseudomonoid.assocInv m α) eb,
    appIso_of_iso (V.monoidal.tensorHomIso c (Iso.refl (𝟙 A)))
      ((linFunctor (V.monoidal.assocInvApp A A A)).mapIso eb ≪≫
        transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x z y)),
    appIso_of_iso (V.monoidal.tensorCompRight (V.symmetric.braiding.bApp A A) m A)
      ((linFunctor (V.monoidal.assocInvApp A A A)).mapIso eb ≪≫
        transpose (V.monoidal.assocUnitIso _ _ _) (V.assocPure x z y))]
  simp only [appIso_bNat_pure, appIso_hexS_pure, appIso_tensorHomIso_pure,
    appIso_tensorCompLeft_pure, appIso_tensorCompRight_pure,
    appIso_assocInv_eq V, appIso_braid_eq V, appIso_refl, ea, eb,
    linFunctor_comp_obj, linFunctor_id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, linFunctor_comp_mapIso, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  simp only [linFunctor_id_obj, mapIso_pureIso_trans_assoc, Iso.trans_assoc, Iso.symm_self_id,
    Iso.trans_refl]
  simp only [Iso.ext_iff, Iso.trans_hom, cancel_epi]
  simp only [← Category.assoc, cancel_mono]

/-- The full twist of the syllepsis at a pure tensor is the double symmetry. -/
theorem cellApp_fullTwistIso_pure {C D : TwoVect.{u, u, u + 1} k} (x : Ob C) (y : Ob D) :
    cellApp (V.symmetric.syllepsis.fullTwistIso C D).hom (V.box.pure x y) =
      (linFunctor (V.symmetric.braiding.bApp D C)).map (V.braidPure x y).hom ≫
        (V.braidPure y x).hom := by
  have hσ := (Iso.eq_comp_inv
    (transpose (braidUnitIso V.symmetric.braiding _ _) (V.braidPure y x))).2 (V.syllepsis_pure x y)
  have hu := cellApp_bCounitIso_bApp V (C := D) (D := C) (V.box.pure y x)
  change (linFunctor (V.symmetric.braiding.bApp D C)).map
      (cellApp (V.symmetric.syllepsis.app C D).hom (V.box.pure x y)) ≫
    cellApp (V.symmetric.braiding.bCounitIso D C).hom (V.box.pure x y) = _
  rw [hσ, transpose]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, appIso,
    CategoryTheory.Functor.map_comp, Category.assoc]
  congr 1
  have h2 : (linFunctor (V.symmetric.braiding.bApp D C)).map
        ((linFunctor (V.symmetric.braiding.bInvApp D C)).map (V.braidPure y x).hom) ≫
      cellApp (V.symmetric.braiding.bCounitIso D C).hom (V.box.pure x y) =
      cellApp (V.symmetric.braiding.bCounitIso D C).hom
        ((linFunctor (V.symmetric.braiding.bApp D C)).obj (V.box.pure y x)) ≫
        (V.braidPure y x).hom :=
    cellApp_naturality (V.symmetric.braiding.bCounitIso D C).hom (V.braidPure y x).hom
  refine (congrArg _ h2).trans ?_
  rw [← Category.assoc]
  refine (congrArg (fun t => t ≫ (V.braidPure y x).hom) hu).trans (Category.id_comp _)

/-- The component at a pure tensor of the double braiding is the composite of two braiding
isomorphisms on objects. -/
theorem cellApp_doubleBraid_pure (x y : Ob A) :
    cellApp (BalancedPseudomonoid.doubleBraid V.symmetric.syllepsis m c).hom
        (V.box.pure x y) =
      (braidObj V m c x y).hom ≫ (braidObj V m c y x).hom := by
  have hb : ∀ a b : Ob A, cellApp c.hom (V.box.pure a b) =
      (braidObj V m c a b).hom ≫ (linFunctor m).map (V.braidPure a b).inv := fun a b =>
    congrArg Iso.hom (appIso_braid_eq V m c a b)
  have hc : cellApp c.hom
      ((linFunctor (V.symmetric.braiding.bApp A A)).obj (V.box.pure x y)) =
      (linFunctor m).map (V.braidPure x y).hom ≫ cellApp c.hom (V.box.pure y x) ≫
        (linFunctor m).map
          ((linFunctor (V.symmetric.braiding.bApp A A)).map (V.braidPure x y).inv) :=
    cellApp_of_iso c.hom (V.braidPure x y)
  simp only [BalancedPseudomonoid.doubleBraid, Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Iso.symm_hom, cellApp_comp, cellApp_whiskerLeft,
    cellApp_whiskerRight, cellApp_associator_inv, cellApp_leftUnitor_hom, linFunctor_comp_obj,
    linFunctor_id_obj, Category.id_comp, Category.comp_id]
  rw [cellApp_fullTwistIso_pure, hc, hb x y, hb y x]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp, ← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp]
  simp

/-- The balance law holds exactly when the balance equation holds for the isomorphisms on objects,
at the members of a generating family. -/
theorem balanceLaw_iff (hg : GeneratesSummands g) {t : 𝟙 A ≅ 𝟙 A} :
    BalancedPseudomonoid.BalanceLaw V.symmetric.syllepsis m c t ↔ ∀ x y : J,
      cellApp t.hom (mulObj V m (g x) (g y)) =
        (braidObj V m c (g x) (g y)).hom ≫ (braidObj V m c (g y) (g x)).hom ≫
          mulHom V m (cellApp t.hom (g x)) (cellApp t.hom (g y)) := by
  unfold BalancedPseudomonoid.BalanceLaw
  rw [cell_eq_iff_of_generates (generates_pure_of V.box hg hg)]
  simp only [Prod.forall]
  refine forall₂_congr fun x y => ?_
  generalize g x = x, g y = y
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerRightIso_inv, cellApp_comp,
    cellApp_whiskerLeft, cellApp_whiskerRight, cellApp_leftUnitor_hom, cellApp_leftUnitor_inv,
    cellApp_rightUnitor_hom, cellApp_rightUnitor_inv, cellApp_tensorIdIso_pure,
    cellApp_tensorIdIso_inv_pure, cellApp_tensorHomIso_pure, cellApp_doubleBraid_pure,
    linFunctor_comp_obj, linFunctor_id_obj, Category.id_comp, Category.comp_id, Category.assoc,
    ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  refine Eq.congr_right ?_
  erw [← Category.assoc, braidObj_natural, Category.assoc, braidObj_natural]

/-- The unit equation of a twist holds exactly when its component at the unit object is the
identity. -/
theorem twistUnitLaw_iff {t : 𝟙 A ≅ 𝟙 A} :
    BalancedPseudomonoid.TwistUnitLaw e t ↔
      cellApp t.hom ((linFunctor e).obj V.unitObj) = 𝟙 ((linFunctor e).obj V.unitObj) :=
  (cell_eq_iff_of_generates (generates_unitObj V)).trans (forall_const PUnit)

end FurtherTheorems.CauchyTarget
