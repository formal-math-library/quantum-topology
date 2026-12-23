import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.InfinityCat.PointedObjectsZero
import Mathlib.CategoryTheory.WithTerminal.Basic

/-!
# Diagrams of the shape of a product given by their legs

The opposite of a discrete category with a terminal object added has a star and one morphism from
it to each other object.  So edges out of one vertex are a diagram of this shape.  A left
fibration that is local along the inclusion of the discrete part into such a diagram then joins
any two points over the apex that have edges over the legs to the same points.

## Main definitions and results

* `InfinityCat.starDiagram`: the diagram with given legs, with `InfinityCat.starDiagram_leg`.
* `SSet.IsLocalAlong.nonempty_edge_of_legs`: points over the apex with the same ends are joined.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

variable {T : Type u} {B : SSet.{u}} {v : B _⦋0⦌} {x : T → B _⦋0⦌}

/-- `0` at the star and `1` at the other objects. -/
def starIndex (a : WithTerminal (Discrete T)) : Fin 2 :=
  WithTerminal.casesOn a (fun _ => 1) 0

/-- The index decreases along morphisms. -/
theorem starIndex_le {a b : WithTerminal (Discrete T)} (f : b ⟶ a) : starIndex a ≤ starIndex b := by
  rcases a with a | _
  · rcases b with b | _
    · exact le_rfl
    · exact (WithTerminal.false_of_from_star f).elim
  · exact Fin.zero_le _

/-- The simplex map that sends the vertices at the star to `0` and the others to `1`. -/
def starCut {d : SimplexCategoryᵒᵖ} (s : (nerve (WithTerminal (Discrete T))ᵒᵖ : SSet.{u}).obj d) :
    d.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun j => starIndex ((s : ComposableArrows _ d.unop.len).obj j).unop
      monotone' := fun _ _ h =>
        starIndex_le ((s : ComposableArrows _ d.unop.len).map (homOfLE h)).unop }

/-- The value at a simplex whose last vertex is given. -/
def starValue (e : ∀ i, SSet.Edge v (x i)) {d : SimplexCategoryᵒᵖ}
    (a : WithTerminal (Discrete T)) (α : d.unop ⟶ ⦋1⦌) : B.obj d :=
  WithTerminal.casesOn a (fun i => B.map α.op (e i.as).edge)
    (B.map (d.unop.const ⦋0⦌ 0).op v)

/-- The diagram of the shape of a product with given legs. -/
def starDiagram (e : ∀ i, SSet.Edge v (x i)) :
    nerve (WithTerminal (Discrete T))ᵒᵖ ⟶ B where
  app d := ↾fun s => starValue e
    ((s : ComposableArrows _ d.unop.len).obj (Fin.last _)).unop (starCut s)
  naturality d d' f := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    let c : ComposableArrows (WithTerminal (Discrete T))ᵒᵖ d.unop.len := s
    let g : Fin (d'.unop.len + 1) →o Fin (d.unop.len + 1) := f.unop.toOrderHom
    change starValue e (c.obj (g (Fin.last _))).unop _ =
      B.map f (starValue e (c.obj (Fin.last _)).unop (starCut s))
    have hle := (c.map (homOfLE (Fin.le_last (g (Fin.last _))))).unop
    revert hle
    have hcut : ∀ j, (starCut ((nerve _).map f s)).toOrderHom j = (starCut s).toOrderHom (g j) :=
      fun j => rfl
    generalize hb : (c.obj (g (Fin.last _))).unop = b
    generalize ha : (c.obj (Fin.last _)).unop = a
    intro hle
    rcases a with i | _
    · rcases b with i' | _
      · obtain rfl : i' = i := (Discrete.ext (Discrete.eq_of_hom hle)).symm
        change B.map _ _ = B.map f (B.map _ _)
        rw [← Functor.map_comp_apply]
        exact congrArg (fun α => B.map α (e i'.as).edge) (Quiver.Hom.unop_inj (by ext j; rfl))
      · change B.map _ v = B.map f (B.map _ _)
        rw [← Functor.map_comp_apply]
        refine (congrArg (B.map _) (e i.as).src_eq.symm).trans ?_
        change B.map _ (B.map (SimplexCategory.δ (1 : Fin 2)).op _) = _
        rw [← Functor.map_comp_apply]
        refine congrArg (fun α => B.map α (e i.as).edge) (Quiver.Hom.unop_inj ?_)
        ext j : 3
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = (starCut s).toOrderHom (g j)
        have hj := (starCut ((nerve _).map f s)).toOrderHom.monotone (Fin.le_last j)
        rw [hcut, hcut] at hj
        have h0 : (starCut s).toOrderHom (g (Fin.last _)) = 0 :=
          (congrArg starIndex hb).trans rfl
        rw [h0] at hj
        exact (le_antisymm hj (Fin.zero_le _)).symm
    · rcases b with i' | _
      · exact (WithTerminal.false_of_from_star hle).elim
      · change B.map _ v = B.map f (B.map _ v)
        rw [← Functor.map_comp_apply]
        exact congrArg (fun α => B.map α v) (Quiver.Hom.unop_inj (by ext j; rfl))

theorem starDiagram_star (e : ∀ i, SSet.Edge v (x i)) :
    (starDiagram e).app (op ⦋0⦌)
      (nerveEquiv.symm (op (WithTerminal.star : WithTerminal (Discrete T)))) = v := by
  change B.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v = v
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Subsingleton.elim _ _, op_id,
    Functor.map_id_apply]

theorem starDiagram_of (e : ∀ i, SSet.Edge v (x i)) (i : T) :
    (starDiagram e).app (op ⦋0⦌) (nerveEquiv.symm
      (op (WithTerminal.incl.obj (Discrete.mk i) : WithTerminal (Discrete T)))) = x i := by
  refine Eq.trans ?_ (e i).tgt_eq
  exact congrArg (fun α : ⦋0⦌ ⟶ ⦋1⦌ => B.map α.op (e i).edge)
    (by ext j : 3; obtain rfl : j = (0 : Fin 1) := Fin.eq_zero _; rfl)

/-- The legs of the diagram. -/
theorem starDiagram_leg (e : ∀ i, SSet.Edge v (x i)) (i : T)
    (h : (WithTerminal.incl.obj (Discrete.mk i) : WithTerminal (Discrete T)) ⟶
      WithTerminal.star) :
    ((nerve.edgeMk h.op).map (starDiagram e)).edge = (e i).edge := by
  change B.map _ _ = _
  refine Eq.trans (congrArg (fun α : ⦋1⦌ ⟶ ⦋1⦌ => B.map α.op (e i).edge) ?_)
    (Functor.map_id_apply B (op ⦋1⦌) _)
  ext j : 3
  fin_cases j <;> rfl

/-- The diagram of the images of the legs. -/
theorem starDiagram_comp {C : SSet.{u}} (e : ∀ i, SSet.Edge v (x i)) (p : B ⟶ C)
    {v' : C _⦋0⦌} {x' : T → C _⦋0⦌} (e' : ∀ i, SSet.Edge v' (x' i)) (hv : p.app _ v = v')
    (h : ∀ i, p.app _ (e i).edge = (e' i).edge) : starDiagram e ≫ p = starDiagram e' := by
  ext d s
  change p.app d (starValue e _ _) = starValue e' _ _
  generalize ((s : ComposableArrows _ d.unop.len).obj (Fin.last _)).unop = a
  rcases a with i | _
  · exact (NatTrans.naturality_apply p _ _).trans (congrArg (C.map _) (h i.as))
  · exact (NatTrans.naturality_apply p _ _).trans (congrArg (C.map _) hv)

/-- Maps out of the nerve of the opposite of a discrete category agree when they do on
vertices. -/
theorem hom_ext_discreteOp {f g : (nerve (Discrete T)ᵒᵖ : SSet.{u}) ⟶ B}
    (h : ∀ i, f.app (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i))) =
      g.app (op ⦋0⦌) (nerveEquiv.symm (op (Discrete.mk i)))) : f = g := by
  ext d s
  let c : ComposableArrows (Discrete T)ᵒᵖ d.unop.len := s
  have e : ∀ j, op (Discrete.mk (c.obj 0).unop.as) = c.obj j := fun j =>
    congrArg op (Discrete.ext (Discrete.eq_of_hom (c.map (homOfLE (Fin.zero_le j))).unop).symm)
  obtain ⟨i, rfl⟩ : ∃ i, s = (nerve (Discrete T)ᵒᵖ : SSet.{u}).map (d.unop.const ⦋0⦌ 0).op
      (nerveEquiv.symm (op (Discrete.mk i))) :=
    ⟨(c.obj 0).unop.as, (Functor.hext e fun a b φ =>
      Subsingleton.helim (congrArg₂ (· ⟶ ·) (e a) (e b)) _ _).symm⟩
  exact ((NatTrans.naturality_apply f _ _).trans (congrArg (B.map _) (h i))).trans
    (NatTrans.naturality_apply g _ _).symm

end InfinityCat

namespace SSet

open InfinityCat

variable {T : Type u} {B : SSet.{u}} {W : Over B}

/-- The inclusion of the discrete part into a diagram of the shape of a product. -/
abbrev starInclusion (F : (nerve (WithTerminal (Discrete T))ᵒᵖ : SSet.{u}) ⟶ B) :
    Over.mk (nerveMap (WithTerminal.incl (C := Discrete T)).op ≫ F) ⟶ Over.mk F :=
  Over.homMk (nerveMap (WithTerminal.incl (C := Discrete T)).op) rfl

/-- **Points over the apex with the same ends over the legs are joined**, when a left fibration is
local along the discrete part of the diagram of the legs. -/
theorem IsLocalAlong.nonempty_edge_of_legs (hW : leftFibrations W.hom) {a : B _⦋0⦌}
    {A : T → B _⦋0⦌} (π : ∀ i, Edge a (A i))
    (h : IsLocalAlong (starInclusion (starDiagram π)) W) {y y' : W.left _⦋0⦌}
    (hy : W.hom.app _ y = a) (hy' : W.hom.app _ y' = a) {z : T → W.left _⦋0⦌}
    (p : ∀ i, Edge y (z i)) (p' : ∀ i, Edge y' (z i))
    (hp : ∀ i, W.hom.app _ (p i).edge = (π i).edge)
    (hp' : ∀ i, W.hom.app _ (p' i).edge = (π i).edge) : Nonempty (Edge y y') := by
  have : Mono (starInclusion (starDiagram π)).left :=
    mono_nerveMap_of_injective _ fun p q hpq =>
      unop_injective (WithTerminal.of.inj (congrArg unop hpq))
  have hb := starDiagram_comp p W.hom π hy hp
  have hb' := starDiagram_comp p' W.hom π hy' hp'
  have hres : nerveMap (WithTerminal.incl (C := Discrete T)).op ≫ starDiagram p =
      nerveMap (WithTerminal.incl (C := Discrete T)).op ≫ starDiagram p' :=
    hom_ext_discreteOp fun i => (starDiagram_of p i).trans (starDiagram_of p' i).symm
  obtain ⟨f, hf⟩ := exists_hom_boundaryInterval (starDiagram p) (starDiagram p')
  have hfW : f ≫ W.hom = fst _ _ ≫ starDiagram π := by
    ext m w
    change W.hom.app m (f.app m w) = _
    rw [hf]
    split_ifs
    · exact congrArg (fun φ => φ.app m w.1) hb
    · exact congrArg (fun φ => φ.app m w.1) hb'
  obtain ⟨w, -, hwf, -⟩ := LeftLocalization.exists_extension
    ((isLocalAlong_iff_restricts _ hW).1 h (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι inferInstance)
    f (fst _ _ ≫ nerveMap (WithTerminal.incl (C := Discrete T)).op ≫ starDiagram p) hfW
    (by rw [Category.assoc, Category.assoc, hb]; rfl)
    (by
      ext m z
      change f.app m ((nerveMap (WithTerminal.incl (C := Discrete T)).op).app m z.1, z.2) = _
      refine (hf m _).trans ?_
      split_ifs
      · rfl
      · exact congrArg (fun φ => φ.app m z.1) hres.symm)
  let s : (nerve (WithTerminal (Discrete T))ᵒᵖ : SSet.{u}) _⦋0⦌ :=
    nerveEquiv.symm (op WithTerminal.star)
  let e : (Δ[1] : SSet.{u}) ⟶ W.left := lift (SSet.const s) (𝟙 _) ≫ w
  have he : ∀ i : Fin 2, e.app _ (stdSimplex.obj₀Equiv.symm i) = if i = 0 then y else y' := by
    intro i
    change w.app _ ((SSet.const s : (Δ[1] : SSet.{u}) ⟶ _).app _ _, _) = _
    rw [InitialVertex.const_app_zero]
    let z : (∂Δ[1] : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, by
      rw [boundary_obj_eq_univ 0 1 one_pos]
      exact Set.mem_univ _⟩
    have h' : w.app _ (s, z.1) = f.app _ (s, z) :=
      congrArg (fun φ : (Over.mk (starDiagram π)).left ⊗
        (∂Δ[1] : SSet.{u}) ⟶ W.left => φ.app (op ⦋0⦌) (s, z)) hwf
    refine h'.trans ((hf _ _).trans ?_)
    fin_cases i
    · exact (if_pos rfl).trans ((starDiagram_star p).trans (if_pos rfl).symm)
    · exact (if_neg (show ¬(1 : Fin 2) = 0 by decide)).trans
        ((starDiagram_star p').trans (if_neg (show ¬(1 : Fin 2) = 0 by decide)).symm)
  refine ⟨Edge.mk (yonedaEquiv e) ?_ ?_⟩
  · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    exact (he 0).trans (if_pos rfl)
  · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    exact (he 1).trans (if_neg (by decide))

end SSet

end
