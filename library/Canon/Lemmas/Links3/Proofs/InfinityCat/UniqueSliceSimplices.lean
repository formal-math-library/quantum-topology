import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Lemmas.Links3.Proofs.InfinityCat.UniqueSimplices

/-!
# Unique simplices and slices

A map of simplicial sets may have exactly one simplex over each simplex of the target with given
vertices over its vertices. This property passes to the parts over simplicial subsets of the target
and to the maps of slices over a vertex.

## Main definitions

* `Published3.Links.UniqueSimplices.HasUniqueSimplices`

## Main results

* `Published3.Links.UniqueSimplices.HasUniqueSimplices.mapTo`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace Published3.Links.UniqueSimplices

variable {X Y : SSet.{u}}

/-- The map `f` has exactly one simplex over each simplex of the target with given vertices over
its vertices. -/
structure HasUniqueSimplices (f : X ⟶ Y) : Prop where
  /-- A simplex is determined by its image and its vertices. -/
  eq_of_app : ∀ {d : SimplexCategoryᵒᵖ} {σ σ' : X.obj d}, f.app _ σ = f.app _ σ' →
    (∀ v : ⦋0⦌ ⟶ d.unop, X.map v.op σ = X.map v.op σ') → σ = σ'
  /-- Over a simplex whose vertices come from given vertices there is a simplex with them. -/
  exists_lift : ∀ {m : ℕ} (τ : Y _⦋m⦌) (x : (⦋0⦌ ⟶ ⦋m⦌) → X _⦋0⦌),
    (∀ v, f.app _ (x v) = Y.map v.op τ) →
      ∃ σ : X _⦋m⦌, f.app _ σ = τ ∧ ∀ v : ⦋0⦌ ⟶ ⦋m⦌, X.map v.op σ = x v

/-- A vertex of a simplex of a slice, other than the last one, is the source of its edge to the last
vertex. -/
theorem map_const_castSucc {x : X _⦋0⦌} {d : SimplexCategoryᵒᵖ} (σ : (overVertex x).obj d)
    (j : Fin (d.unop.len + 1)) :
    X.map (SimplexCategory.const ⦋0⦌ ⦋d.unop.len + 1⦌ j.castSucc).op σ.1 =
      (overVertex.forget x).app _
        ((overVertex x).map (SimplexCategory.const ⦋0⦌ d.unop j).op σ) :=
  (X.map_comp_apply (overVertex.initialFace d.unop).op (SimplexCategory.const ⦋0⦌ d.unop j).op
    σ.1).trans (NatTrans.naturality_apply (overVertex.forget x) _ σ).symm

namespace HasUniqueSimplices

variable {f : X ⟶ Y} (h : HasUniqueSimplices f)

include h

/-- A map of quasicategories with unique simplices is an equivalence if every vertex of the target
is equivalent to a value. -/
theorem isEquivalence [Quasicategory X] [Quasicategory Y]
    (hsurj : ∀ y : Y _⦋0⦌, ∃ (x : X _⦋0⦌) (e : Edge (f.app _ x) y), IsInvertibleEdge e) :
    IsEquivalence f :=
  UniqueSimplices.isEquivalence f (fun _ _ _ => h.eq_of_app) (fun _ => h.exists_lift) hsurj

/-- The part over a simplicial subset of the target has unique simplices over it. -/
theorem fromPreimage (D : Y.Subcomplex) : HasUniqueSimplices (D.fromPreimage f) where
  eq_of_app e hv :=
    Subtype.ext (h.eq_of_app (congrArg Subtype.val e) fun v => congrArg Subtype.val (hv v))
  exists_lift τ x hx := by
    obtain ⟨σ, hσ, hσ'⟩ :=
      h.exists_lift τ.1 (fun v => (x v).1) fun v => congrArg Subtype.val (hx v)
    exact ⟨⟨σ, show f.app _ σ ∈ D.obj _ from hσ ▸ τ.2⟩, Subtype.ext hσ, fun v =>
      Subtype.ext (hσ' v)⟩

/-- An edge between values comes from an edge. -/
theorem exists_edge {a b : X _⦋0⦌} (e : Edge (f.app _ a) (f.app _ b)) :
    ∃ e' : Edge a b, f.app _ e'.edge = e.edge := by
  have hδ : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) ∧
      SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
    constructor <;> (ext i; fin_cases i; rfl)
  obtain ⟨σ, hσ, hσ'⟩ := h.exists_lift e.edge (fun v => ![a, b] (v.toOrderHom 0)) fun v => by
    obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    fin_cases i
    · exact e.src_eq.symm.trans (congrArg (fun v => Y.map (Quiver.Hom.op v) e.edge) hδ.1.symm)
    · exact e.tgt_eq.symm.trans (congrArg (fun v => Y.map (Quiver.Hom.op v) e.edge) hδ.2.symm)
  exact ⟨Edge.mk σ ((congrArg (fun v => X.map (Quiver.Hom.op v) σ) hδ.1.symm).trans (hσ' _))
    ((congrArg (fun v => X.map (Quiver.Hom.op v) σ) hδ.2.symm).trans (hσ' _)), hσ⟩

/-- **Unique simplices of slices.** If a map has unique simplices, so does its map from the slice
over a vertex to the slice over the image. -/
theorem mapTo (x : X _⦋0⦌) : HasUniqueSimplices (overVertex.mapTo f x) where
  eq_of_app {d σ σ'} e hv := by
    refine Subtype.ext (h.eq_of_app (congrArg Subtype.val e) fun v => ?_)
    obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
    induction i using Fin.lastCases with
    | last => exact σ.2.trans σ'.2.symm
    | cast j =>
      exact (map_const_castSucc σ j).trans
        ((congrArg _ (hv _)).trans (map_const_castSucc σ' j).symm)
  exists_lift {m} τ z hz := by
    let w (i : Fin (m + 2)) : X _⦋0⦌ := Fin.lastCases (motive := fun _ => X _⦋0⦌) x
      (fun j => (overVertex.forget x).app _ (z (SimplexCategory.const ⦋0⦌ ⦋m⦌ j))) i
    have hw : w (Fin.last _) = x := Fin.lastCases_last
    have hw' (j : Fin (m + 1)) : w j.castSucc =
      (overVertex.forget x).app _ (z (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)) := Fin.lastCases_castSucc j
    obtain ⟨σ, hσ, hσ'⟩ := h.exists_lift τ.1 (fun v => w (v.toOrderHom 0)) fun v => by
      obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
      show f.app _ (w i) = _
      induction i using Fin.lastCases with
      | last => rw [hw]; exact τ.2.symm
      | cast j =>
        rw [hw']
        refine Eq.trans ?_ (map_const_castSucc τ j).symm
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (overVertex.mapTo_forget f x) _)
          (z _)).symm.trans (congrArg ((overVertex.forget (f.app _ x)).app _) (hz _))
    have hσx : X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op σ = x := (hσ' _).trans hw
    refine ⟨(⟨σ, hσx⟩ : (overVertex x) _⦋m⦌), Subtype.ext hσ, fun v =>
      Subtype.ext (h.eq_of_app (d := op ⦋1⦌) ?_ fun u => ?_)⟩
    · refine (NatTrans.naturality_apply f (overVertex.extendLast v).op σ).trans ?_
      exact (congrArg (Y.map _) hσ).trans (congrArg Subtype.val (hz v)).symm
    · obtain ⟨i, rfl⟩ := SimplexCategory.exists_eq_const_of_zero u
      induction i using Fin.lastCases with
      | last =>
        exact ((overVertex x).map v.op (⟨σ, hσx⟩ : (overVertex x) _⦋m⦌)).2.trans (z v).2.symm
      | cast j =>
        obtain ⟨k, rfl⟩ := SimplexCategory.exists_eq_const_of_zero v
        refine (X.map_comp_apply (overVertex.extendLast (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).op
          (SimplexCategory.const ⦋0⦌ ⦋1⦌ j.castSucc).op σ).symm.trans ((hσ' _).trans ?_)
        refine (congrArg w (overVertex.extendLast_castSucc _ j)).trans ((hw' k).trans ?_)
        refine Eq.trans (congrArg ((overVertex.forget x).app _) ?_)
          (map_const_castSucc (z (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)) j).symm
        exact ((overVertex x).map_id_apply _ _).symm.trans
          (congrArg (fun g => (overVertex x).map g _)
            (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))

end HasUniqueSimplices

end Published3.Links.UniqueSimplices
