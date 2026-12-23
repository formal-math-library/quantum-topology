import Canon.Lemmas.InfinityCat.CoherentSliceNerve
import Canon.Lemmas.InfinityCat.CoherentSliceRestriction
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.Slice
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Slices under a strict pushout

Let `ia : a ⟶ m` and `ib : b ⟶ m` complete `fa : r ⟶ a` and `fb : r ⟶ b` to a square in a
simplicial category such that precomposition identifies the simplices of maps out of `m` with the
pairs of simplices of maps out of `a` and `b` that agree on `r`.  Then the slice of the coherent
nerve under `m` is the fibre product of those under `a` and `b` over that under `r`, so this fibre
product has a strongly initial vertex over `m`.

## Main results

* `CoherentNerve.exists_isIso_pullback_restrictSlice`: the fibre product.
* `CoherentNerve.exists_isStronglyInitial_pullback_restrictSlice`: its initial vertex.
-/

universe v u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite InfinityCat Limits

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {r a b m : C}

/-- Restriction of slices keeps the end of a cylinder. -/
theorem restrictSlice_forget (f : r ⟶ a) :
    restrictSlice f ≫ altSlice.forget _ = altSlice.forget _ := by
  ext n x
  rfl

/-- Restriction along an arrow carries the identity to the arrow. -/
theorem restrictSlice_identity {r a : C} (f : r ⟶ a) :
    (restrictSlice f).app (op ⦋0⦌) (altSlice.coconeVertexOf (p := (SSet.const (vertexOf a) :
      (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)) (SSet.const (vertexOf a)) (vertexOf a)
        (SSet.comp_const _ _) (SSet.comp_const _ _)) =
      altSlice.edgeVertex (vertexOf r) (morphismEdge f) := by
  let A := AsSmall.{max u v} (Discrete PUnit.{1})
  let o : A := AsSmall.up.obj ⟨PUnit.unit⟩
  let G : A ⥤ C := (Functor.const A).obj a
  let η : (Functor.const A).obj a ⟶ G := 𝟙 _
  have h := (congrArg ((restrictSlice f).app (op ⦋0⦌)) (toUnderSlice_app_vertex η o).symm).trans
    ((congrArg (fun φ : nerve A ⟶ underSlice r => φ.app (op ⦋0⦌) (nerveEquiv.symm o))
      (toUnderSlice_restrictSlice η f)).trans (toUnderSlice_app_vertex (precompFamily η f) o))
  refine Eq.trans (congrArg ((restrictSlice f).app (op ⦋0⦌)) ?_) (h.trans ?_)
  · refine altSlice.obj_ext ?_ rfl
    have he : (morphismEdge (𝟙 a)).edge = (SimplicialNerve C).σ 0 (vertexOf a) := by
      refine Eq.trans ?_ (NatTrans.naturality_apply (ofNerve C) (SimplexCategory.σ 0).op _)
      exact congrArg ((ofNerve C).app _) (nerve.σ₀_mk₀_eq a).symm
    have hc : SSet.yonedaEquiv.symm (morphismEdge (𝟙 a)).edge =
        (SSet.const (vertexOf a) : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C) := by
      rw [Equiv.symm_apply_eq, SSet.yonedaEquiv_const_one, he]
    change (fst _ _ ▷ Δ[1]) ≫ SSet.const _ =
      (fst _ _ ▷ Δ[1]) ≫ snd _ _ ≫ SSet.yonedaEquiv.symm (morphismEdge (η.app o)).edge
    rw [show η.app o = 𝟙 a from rfl, hc, SSet.comp_const (X := (Δ[0] : SSet.{max u v}) ⊗ Δ[1])]
  · exact congrArg (fun g => altSlice.edgeVertex (vertexOf r) (morphismEdge g))
      (Category.comp_id f)

variable {fa : r ⟶ a} {fb : r ⟶ b} (ia : a ⟶ m) (ib : b ⟶ m) (hw : fa ≫ ia = fb ≫ ib)
  (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (wa : (sHom a y).obj d) (wb : (sHom b y).obj d),
    sComp (constSimplex fa d) wa = sComp (constSimplex fb d) wb →
      ∃! x : (sHom m y).obj d,
        sComp (constSimplex ia d) x = wa ∧ sComp (constSimplex ib d) x = wb)

include hw hp in
/-- **Slices under a strict pushout are the fibre product of slices.** -/
theorem exists_isIso_pullback_restrictSlice :
    ∃ χ : underSlice m ⟶ pullback (restrictSlice fa) (restrictSlice fb), IsIso χ ∧
      χ ≫ pullback.fst (restrictSlice fa) (restrictSlice fb) = restrictSlice ia ∧
      χ ≫ pullback.snd (restrictSlice fa) (restrictSlice fb) = restrictSlice ib := by
  let σ : Bool → C := fun j => bif j then a else b
  let f : ∀ j, r ⟶ σ j := fun j => match j with
    | true => fa
    | false => fb
  let p : ∀ j, σ j ⟶ m := fun j => match j with
    | true => ia
    | false => ib
  have hfp : ∀ j, f j ≫ p j = fa ≫ ia := fun j => by
    cases j
    · exact hw.symm
    · rfl
  have hp' : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (z : (sHom r y).obj d)
      (w : ∀ j, (sHom (σ j) y).obj d), (∀ j, sComp (constSimplex (f j) d) (w j) = z) →
      ∃! x : (sHom m y).obj d, sComp (constSimplex (fa ≫ ia) d) x = z ∧
        ∀ j, sComp (constSimplex (p j) d) x = w j := fun y d z w hz => by
    obtain ⟨x, ⟨hxa, hxb⟩, hu⟩ := hp y d (w true) (w false) ((hz true).trans (hz false).symm)
    refine ⟨x, ⟨?_, fun j => ?_⟩, fun x' hx' => hu x' ⟨hx'.2 true, hx'.2 false⟩⟩
    · rw [← sComp_constSimplex, sComp_assoc]
      exact (congrArg (sComp (constSimplex fa d)) hxa).trans (hz true)
    · cases j
      · exact hxb
      · exact hxa
  let P := pullback (restrictSlice fa) (restrictSlice fb)
  let ws : ∀ j, P ⟶ underSlice (σ j) := fun j => match j with
    | true => pullback.fst _ _
    | false => pullback.snd _ _
  obtain ⟨e, ⟨-, hej⟩, -⟩ := existsUnique_lift_restrictSlice hp'
    (pullback.fst _ _ ≫ restrictSlice fa) ws fun j => by
      cases j
      · exact pullback.condition.symm
      · rfl
  have hia : restrictSlice ia ≫ restrictSlice fa = restrictSlice (fa ≫ ia) := restrictSlice_comp ..
  have hib : restrictSlice ib ≫ restrictSlice fb = restrictSlice (fa ≫ ia) := by
    rw [restrictSlice_comp, hw]
  let χ : underSlice m ⟶ P := pullback.lift (restrictSlice ia) (restrictSlice ib)
    (hia.trans hib.symm)
  have h₁ : e ≫ χ = 𝟙 P := pullback.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (pullback.lift_fst _ _ _)).trans
      ((hej true).trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((hej false).trans (Category.id_comp _).symm)))
  have h₂ : χ ≫ e = 𝟙 (underSlice m) := by
    obtain ⟨e', -, hu⟩ := existsUnique_lift_restrictSlice hp' (restrictSlice (fa ≫ ia))
      (fun j => restrictSlice (p j)) fun j => by rw [restrictSlice_comp, hfp]
    refine (hu _ ⟨?_, fun j => ?_⟩).trans (hu _ ⟨Category.id_comp _, fun j => Category.id_comp _⟩).symm
    · have he : e ≫ restrictSlice (fa ≫ ia) = pullback.fst _ _ ≫ restrictSlice fa := by
        rw [← hia, ← Category.assoc]
        exact congrArg (· ≫ restrictSlice fa) (hej true)
      rw [Category.assoc, he, ← Category.assoc, pullback.lift_fst, hia]
    · rw [Category.assoc, hej j]
      cases j
      · exact pullback.lift_snd _ _ _
      · exact pullback.lift_fst _ _ _
  exact ⟨χ, ⟨e, h₂, h₁⟩, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩

variable [Quasicategory (SimplicialNerve C)]

include hw hp in
/-- The fibre product of slices over a strict pushout has a strongly initial vertex, whose
projections are the two arrows to the pushout. -/
theorem exists_isStronglyInitial_pullback_restrictSlice :
    ∃ w : (pullback (restrictSlice fa) (restrictSlice fb)) _⦋0⦌, IsStronglyInitial w ∧
      (pullback.fst (restrictSlice fa) (restrictSlice fb)).app _ w =
          altSlice.edgeVertex (vertexOf a) (morphismEdge ia) ∧
        (pullback.snd (restrictSlice fa) (restrictSlice fb)).app _ w =
          altSlice.edgeVertex (vertexOf b) (morphismEdge ib) := by
  obtain ⟨χ, _, hχa, hχb⟩ := exists_isIso_pullback_restrictSlice ia ib hw hp
  have hd := HomInitial.isStronglyInitial_identity (vertexOf m)
  exact ⟨_, (isStronglyInitial_app_iff_of_isIso χ _).2 hd,
    (congrArg (fun φ : underSlice m ⟶ underSlice a => φ.app _ _) hχa).trans
      (restrictSlice_identity ia),
    (congrArg (fun φ : underSlice m ⟶ underSlice b => φ.app _ _) hχb).trans
      (restrictSlice_identity ib)⟩

end CoherentNerve
