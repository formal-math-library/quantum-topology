import Canon.Lemmas.ClassicalLanglands.SheafOfModules.GrothendieckAbelian
import Canon.Lemmas.LanglandsSatake.Convolution.ClopenProjection
import Canon.Lemmas.LanglandsSatake.Convolution.GradedComp
import Canon.Lemmas.LanglandsSatake.Convolution.RelativeDimensionParts
import Canon.ClassicalLanglands.DModule.Holonomic

/-!
# Families of classes living on the parts

The projections onto open and closed parts commute with every class of every degree. A family of
classes lives on the parts of relative dimension `δ + n` exactly when the projections of those
parts fix it, on either side.

## Main results

* `LanglandsSatake.mk₀_clopenProjection_comp`
* `LanglandsSatake.clopenProjection_app_eq_id_of_isZeroOn_compl`
* `LanglandsSatake.mem_codimensionClasses_iff`, `LanglandsSatake.mem_codimensionClasses_iff_post`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

section Classes

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} {W : Opens T}
  (hW : IsClosed (W : Set T)) [HasExt.{w} (SheafOfModules.{u} R)]

/-- **The projection onto an open and closed part commutes with every class.** -/
theorem mk₀_clopenProjection_comp {A B : SheafOfModules.{u} R} {n : ℕ} (z : Ext A B n) :
    (Ext.mk₀ ((clopenProjection R hW).app A)).comp z (zero_add n) =
      z.comp (Ext.mk₀ ((clopenProjection R hW).app B)) (add_zero n) := by
  have := SheafOfModules.isGrothendieckAbelian R
  have h := ExtExternal.mapExactFunctor_naturality (clopenProjection R hW) z
  rw [mapExactFunctor_id_of_enoughInjectives] at h
  exact h.symm

/-- A class factors through the extension from the part exactly when the projection fixes it. -/
theorem exists_extendFromOpenUnit_comp_iff {A B : SheafOfModules.{u} R} {n : ℕ}
    (x : Ext A B n) :
    (∃ z : Ext ((extendFromOpen W R).obj A) B n,
      (Ext.mk₀ ((extendFromOpenUnit W R).app A)).comp z (zero_add n) = x) ↔
      (Ext.mk₀ ((clopenProjection R hW).app A)).comp x (zero_add n) = x := by
  constructor
  · rintro ⟨z, rfl⟩
    refine (Ext.mk₀_comp_mk₀_assoc _ _ z).trans ?_
    exact congrArg (fun φ => (Ext.mk₀ φ).comp z (zero_add n)) (clopenProjection_unit hW A)
  · intro h
    refine ⟨(Ext.mk₀ (extendFromClopenSection R hW A)).comp x (zero_add n), ?_⟩
    exact (Ext.mk₀_comp_mk₀_assoc _ _ x).trans h

/-- A class fixed by the projection of a part is killed by that of a disjoint part. -/
theorem mk₀_clopenProjection_comp_eq_zero {W' : Opens T} (hW' : IsClosed (W' : Set T))
    (hd : W' ⊓ W = ⊥) {A B : SheafOfModules.{u} R} {n : ℕ} {x : Ext A B n}
    (hx : (Ext.mk₀ ((clopenProjection R hW).app A)).comp x (zero_add n) = x) :
    (Ext.mk₀ ((clopenProjection R hW').app A)).comp x (zero_add n) = 0 := by
  rw [← hx, Ext.mk₀_comp_mk₀_assoc]
  have e : (clopenProjection R hW').app A ≫ (clopenProjection R hW).app A = 0 := by
    rw [← NatTrans.comp_app, clopenProjection_comp,
      clopenProjection_congr hd _ (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
    rfl
  refine (congrArg (fun φ => (Ext.mk₀ φ).comp x (zero_add n)) e).trans ?_
  rw [Ext.mk₀_zero, Ext.zero_comp]

end Classes

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

omit [Smooth X.hom] [Smooth Y.hom] in
/-- A module vanishing off a part is fixed by the projection onto it. -/
theorem clopenProjection_app_eq_id_of_isZeroOn_compl {W : X.left.Opens} (hW : IsClosed (W : Set X.left))
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsZeroOn M ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩) :
    (clopenProjection (differentialOperatorSheaf X) hW).app M = 𝟙 M := by
  refine hom_ext_sectionGerm fun U x hx s => ?_
  by_cases hxW : x ∈ W
  · exact sectionGerm_clopenProjection_of_mem hW M hx hxW s
  · refine (sectionGerm_clopenProjection_of_notMem hW M hx hxW s).trans ?_
    let W₀ : X.left.Opens := ⟨(W : Set X.left)ᶜ, hW.isOpen_compl⟩
    have := hM (W₀ ⊓ U) inf_le_left
    show 0 = sectionGerm M hx s
    rw [← sectionGerm_resHom M (inf_le_right : W₀ ⊓ U ≤ U) ⟨hxW, hx⟩ s,
      show resHom M (inf_le_right : W₀ ⊓ U ≤ U) s = 0 from
        Subsingleton.elim (α := DSections M (W₀ ⊓ U)) _ _]
    exact (map_zero _).symm

/-- The part carrying the classes of one codimension is closed. -/
theorem isClosed_codimensionLocus (f : X ⟶ Y) (δ n : ℕ) :
    IsClosed (codimensionLocus f δ n : Set X.left) := by
  rw [codimensionLocus_eq_relativeDimensionPart]
  exact isClosed_relativeDimensionPart f _

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] {f : X ⟶ Y} {δ : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {x : ∀ n, Ext ((transferBimodule f).sheafTensorOnSheaves.obj M) N n}

/-- **A family lives on the parts exactly when their projections fix it.** -/
theorem mem_codimensionClasses_iff :
    x ∈ codimensionClasses f δ M N ↔ ∀ n, (Ext.mk₀ ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_codimensionLocus f δ n)).app
        ((transferBimodule f).sheafTensorOnSheaves.obj M))).comp (x n) (zero_add n) = x n :=
  forall_congr' fun n =>
    exists_extendFromOpenUnit_comp_iff (isClosed_codimensionLocus f δ n) (x n)

/-- A family lives on the parts exactly when their projections on the target fix it. -/
theorem mem_codimensionClasses_iff_post :
    x ∈ codimensionClasses f δ M N ↔ ∀ n, (x n).comp (Ext.mk₀ ((clopenProjection
      (differentialOperatorSheaf X) (isClosed_codimensionLocus f δ n)).app N)) (add_zero n) =
        x n :=
  mem_codimensionClasses_iff.trans (forall_congr' fun n => by rw [mk₀_clopenProjection_comp])

end LanglandsSatake

end
