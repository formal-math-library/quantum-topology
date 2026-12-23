import Canon.Lemmas.Links3.Proofs.InfinityCat.NerveSections
import Canon.Lemmas.Links3.Proofs.InfinityCat.RelativeNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Fibre
import Canon.Other.Proofs.Lemmas.HigherCategory.RelativeNerve.Reversed

/-!
# CoCartesian lifts and the opposite of a relative nerve

The proofs lift an arrow `f` at a vertex `v` of the value at its source to an edge of the relative
nerve, `Canon.RelativeNerve.pushEdge f v`. It is the only edge over `f` from `v` whose official last
value is degenerate. They also map the opposite of a relative nerve to the nerve of the opposite
category, `Canon.RelativeNerve.reversedBase`. This is the opposite of the official projection, with
the chains read backwards.

## Main definition

* `Published3.Links.RelativeNerves.opNerveIso`: the opposite of a nerve is the nerve of the
  opposite.

## Main results

* `Published3.Links.RelativeNerves.pushEdge_eq_iff`
* `Published3.Links.RelativeNerves.reversedBase_eq`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Published3.Links.RelativeNerves

open Export (RelativeNerveSimplex)
open Canon.RelativeNerve (Simplex initialIncl pushEdge reversedBase)

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

/-- The lift of an arrow at a vertex in terms of the values at the two initial segments. -/
theorem eq_pushEdge {c c' : I} (f : c ⟶ c') (v : (F.obj c) _⦋0⦌) (s : Simplex F 1)
    (hb : s.base = ComposableArrows.mk₁ f) (hv : s.fibre 0 ≍ v)
    (hd : s.fibre 1 ∈ (F.obj (s.base.obj 1)).degenerate 1) : pushEdge f v = s := by
  obtain ⟨base, fibre, compat⟩ := s
  dsimp only at hb
  subst hb
  obtain rfl : fibre 0 = v := eq_of_heq hv
  refine Simplex.ext rfl (heq_of_eq (funext fun j => ?_))
  match j with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ =>
    rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion] at hd
    obtain ⟨i, x, hx⟩ := hd
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    replace hx : (F.obj c').map (SimplexCategory.σ 0).op x = fibre 1 := hx
    have h := compat 0 1 (Fin.zero_le _)
    have hx' : (F.map f).app _ (fibre 0) = x := by
      refine (h.trans (congrArg _ hx.symm)).trans (((F.obj c').map_comp_apply _ _ x).symm.trans ?_)
      exact (congrArg (fun k => (F.obj c').map k x) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _))).trans ((F.obj c').map_id_apply _ x)
    exact (congrArg ((F.obj c').map (SimplexCategory.σ 0).op) hx').trans hx

/-- **The coCartesian lift of an arrow at a vertex.** It is the only edge of the relative nerve over
the arrow that starts at the vertex and has a degenerate last value. -/
theorem pushEdge_eq_iff {c c' : I} (f : c ⟶ c') (v : (F.obj c) _⦋0⦌)
    (e : (Export.relativeNerve F) _⦋1⦌) :
    (relativeNerveIso F).hom.app (op ⦋1⦌) (pushEdge f v) = e ↔
      (Export.relativeNerve.proj F).app (op ⦋1⦌) e = ComposableArrows.mk₁ f ∧
      relativeNerve.lastValue (F := F) (n := ⦋0⦌)
        ((Export.relativeNerve F).map (SimplexCategory.δ 1).op e) ≍ v ∧
      relativeNerve.lastValue (F := F) (n := ⦋1⦌) e ∈ (F.obj _).degenerate 1 := by
  obtain ⟨s, rfl⟩ : ∃ s : (Canon.relativeNerve F) _⦋1⦌, (relativeNerveIso F).hom.app (op ⦋1⦌) s = e :=
    ⟨(simplexEquiv F ⦋1⦌).symm e, (simplexEquiv F ⦋1⦌).apply_symm_apply e⟩
  have hδ : (Export.relativeNerve F).map (SimplexCategory.δ (1 : Fin 2)).op
      ((relativeNerveIso F).hom.app (op ⦋1⦌) s) = (relativeNerveIso F).hom.app (op ⦋0⦌)
        ((Canon.relativeNerve F).map (SimplexCategory.δ (1 : Fin 2)).op s) :=
    (NatTrans.naturality_apply (relativeNerveIso F).hom (SimplexCategory.δ (1 : Fin 2)).op s).symm
  have h₀ : relativeNerve.lastValue (F := F) (n := ⦋0⦌)
      ((Export.relativeNerve F).map (SimplexCategory.δ (1 : Fin 2)).op
        ((relativeNerveIso F).hom.app (op ⦋1⦌) s)) ≍ s.fibre 0 := by
    rw [hδ]
    refine (heq_of_eq (lastValue_hom _)).trans (heq_of_eq ?_)
    exact (congrArg (fun k => (F.obj (s.base.obj 0)).map k (s.fibre 0)) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
        ((F.obj (s.base.obj 0)).map_id_apply _ (s.fibre 0))
  have h₁ := lastValue_hom s
  constructor
  · intro h
    obtain rfl : pushEdge f v = s := (simplexEquiv F ⦋1⦌).injective h
    refine ⟨rfl, h₀, ?_⟩
    rw [h₁]
    exact SSet.σ_mem_degenerate (F.obj c') 0 ((F.map f).app _ v)
  · rintro ⟨hb, hv, hd⟩
    rw [h₁] at hd
    exact congrArg _ (eq_pushEdge f v s hb (h₀.symm.trans hv) hd)

variable {J : Type} [SmallCategory J]

variable (J) in
/-- The opposite of the nerve of a category is the nerve of the opposite category, by reading chains
backwards. On the one side the category is lifted to the universe `u`, on the other side the nerve.
-/
def opNerveIso : (nerve (AsSmall.{u} J)).op ≅ SSet.uliftFunctor.{u, 0}.obj (nerve Jᵒᵖ) :=
  NatIso.ofComponents (fun m => Equiv.toIso
    { toFun := fun c => ⟨Canon.opChain
        ((SSet.opObjEquiv c : ComposableArrows (AsSmall.{u} J) m.unop.len) ⋙ AsSmall.down)⟩
      invFun := fun c => SSet.opObjEquiv.symm
        ((Canon.reverseChain (c.down : ComposableArrows Jᵒᵖ m.unop.len) ⋙ AsSmall.up :
          ComposableArrows (AsSmall.{u} J) m.unop.len))
      left_inv := fun c => SSet.opObjEquiv.injective
        (congrArg (· ⋙ AsSmall.up) (Canon.reverseChain_opChain _))
      right_inv := fun c => ULift.ext _ _ (Canon.opChain_reverseChain c.down) })
    fun {m m'} g => by
      ext c
      have hg : SimplexCategory.rev.map (SimplexCategory.rev.map g.unop) = g.unop :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i =>
          (Fin.rev_rev _).trans (congrArg g.unop.toOrderHom (Fin.rev_rev i))))
      have e := Canon.opChain_map (SimplexCategory.rev.map g.unop).op
        ((SSet.opObjEquiv c : ComposableArrows (AsSmall.{u} J) m.unop.len) ⋙ AsSmall.down :)
      rw [Quiver.Hom.unop_op, hg] at e
      exact congrArg ULift.up e

/-- **The opposite of a relative nerve over the nerve of the opposite category.** The map to the
nerve is the opposite of the official projection, with the chains read backwards. -/
theorem reversedBase_eq (F : J ⥤ SSet.{u}) :
    reversedBase F = SSet.opFunctor.map ((NerveSection.smallIso F).hom ≫
      (relativeNerveIso (NerveSection.smallDiagram F)).hom ≫
        Export.relativeNerve.proj (NerveSection.smallDiagram F)) ≫ (opNerveIso J).hom :=
  rfl

end Published3.Links.RelativeNerves
