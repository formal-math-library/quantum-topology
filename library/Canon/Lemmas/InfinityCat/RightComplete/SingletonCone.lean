import Canon.Lemmas.InfinityCat.KanExtension.Cone
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# Limit cones on one object

A cone on a category with a single object and a single morphism is an edge.  Read backwards, it
is a colimit cone over the opposite of a map as soon as the final horns whose last edge is this
edge fill over every filling of their images.

## Main results

* `InfinityCat.NerveCone.isColimitOver_op_of_cartesian`
-/

universe u

open CategoryTheory Simplicial SSet Opposite

noncomputable section

namespace InfinityCat.NerveCone

variable {K : Type u} [Category.{u} K] [Unique K]

/-- The position of an object of `K ⋆ [r]` in `[r + 1]`. -/
def slot (r : ℕ) : Join K (Fin (r + 1)) → Fin (r + 2)
  | .left _ => 0
  | .right i => i.succ

/-- The object of `K ⋆ [r]` at a position in `[r + 1]`. -/
def slotObj (r : ℕ) : Fin (r + 2) → Join K (Fin (r + 1)) :=
  Fin.cases (.left default) .right

/-- Placing and taking the object back gives the object. -/
theorem slotObj_slot (r : ℕ) (x : Join K (Fin (r + 1))) : slotObj r (slot r x) = x := by
  rcases x with a | i
  · exact congrArg Join.left (Subsingleton.elim _ _)
  · rfl

/-- The object at a position has that position. -/
theorem slot_slotObj (r : ℕ) (i : Fin (r + 2)) :
    slot r (slotObj (K := K) r i) = i := by
  induction i using Fin.cases <;> rfl

omit [Unique K] in
/-- Morphisms go up. -/
theorem slot_le (r : ℕ) {x y : Join K (Fin (r + 1))} (f : x ⟶ y) : slot r x ≤ slot r y := by
  rcases x with a | i <;> rcases y with b | j
  · exact le_rfl
  · exact Fin.zero_le _
  · exact (Join.false_of_right_to_left f).elim
  · exact Fin.succ_le_succ_iff.2 (leOfHom f.down)

variable [Quiver.IsThin K]

instance hom_subsingleton (r : ℕ) (x y : Join K (Fin (r + 1))) : Subsingleton (x ⟶ y) := by
  rcases x with a | i <;> rcases y with b | j
  · exact inferInstanceAs (Subsingleton (ULift (a ⟶ b)))
  · exact inferInstanceAs (Subsingleton PUnit)
  · exact ⟨fun f => (Join.false_of_right_to_left f).elim⟩
  · exact inferInstanceAs (Subsingleton (ULift (i ⟶ j)))

/-- The morphism that goes up. -/
def homOfSlot (r : ℕ) : ∀ {x y : Join K (Fin (r + 1))}, slot r x ≤ slot r y → (x ⟶ y)
  | .left a, .left b, _ => ULift.up (eqToHom (Subsingleton.elim a b))
  | .left a, .right j, _ => Join.edge a j
  | .right i, .left _, h => absurd h (not_le.2 (Fin.succ_pos i))
  | .right _, .right _, h => ULift.up (homOfLE (Fin.succ_le_succ_iff.1 h))

omit [Unique K] in
/-- Two chains in `K ⋆ [r]` with the same objects are equal. -/
theorem chain_ext_obj {r d : ℕ} {x y : ComposableArrows (Join K (Fin (r + 1))) d}
    (h : ∀ i, x.obj i = y.obj i) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The simplex read backwards, as chains in `K ⋆ [r]`. -/
def ofSimplex (r : ℕ) : (Δ[r + 1] : SSet.{u}) ⟶ (nerve (Join K (Fin (r + 1)))).op where
  app d := ↾fun s => opObjEquiv.symm
    ({ obj := fun i => slotObj r ((stdSimplex.objEquiv s).toOrderHom i.rev).rev
       map := fun {i j} f => homOfSlot r (by
        rw [slot_slotObj, slot_slotObj]
        exact Fin.rev_le_rev.2 ((stdSimplex.objEquiv s).toOrderHom.monotone
          (Fin.rev_le_rev.2 (leOfHom f))))
       map_id := fun _ => Subsingleton.elim _ _
       map_comp := fun _ _ => Subsingleton.elim _ _ } : ComposableArrows _ d.unop.len)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    refine congrArg opObjEquiv.symm (chain_ext_obj fun i => ?_)
    change slotObj r
        ((stdSimplex.objEquiv s).toOrderHom (φ.unop.toOrderHom i.rev)).rev =
      slotObj r ((stdSimplex.objEquiv s).toOrderHom
        ((SimplexCategory.rev.map φ.unop).toOrderHom i).rev).rev
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

/-- The chains of `K ⋆ [r]`, as simplices read backwards. -/
def toSimplex (r : ℕ) : nerve (Join K (Fin (r + 1))) ⟶ (Δ[r + 1] : SSet.{u}).op where
  app d := ↾fun y => opObjEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => (slot r ((y : ComposableArrows (Join K (Fin (r + 1))) d.unop.len).obj i.rev)).rev,
      fun _ _ h => Fin.rev_le_rev.2 (slot_le r
        ((y : ComposableArrows (Join K (Fin (r + 1))) d.unop.len).map
          (homOfLE (Fin.rev_le_rev.2 h))))⟩))
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun y => ?_
    refine congrArg opObjEquiv.symm (stdSimplex.objEquiv.injective ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
    change (slot r ((y : ComposableArrows (Join K (Fin (r + 1))) d.unop.len).obj
        (φ.unop.toOrderHom i.rev))).rev =
      (slot r ((y : ComposableArrows (Join K (Fin (r + 1))) d.unop.len).obj
        ((SimplexCategory.rev.map φ.unop).toOrderHom i).rev)).rev
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev]

/-- Reading a chain as a simplex and back gives the chain. -/
theorem ofSimplex_toSimplex (r : ℕ) (d : SimplexCategoryᵒᵖ)
    (y : (nerve (Join K (Fin (r + 1)))).obj d) :
    opObjEquiv ((ofSimplex r).app d (opObjEquiv ((toSimplex r).app d y))) = y := by
  refine chain_ext_obj fun i => ?_
  change slotObj r (Fin.rev (Fin.rev (slot r
    ((y : ComposableArrows (Join K (Fin (r + 1))) d.unop.len).obj i.rev.rev)))) = _
  rw [Fin.rev_rev, Fin.rev_rev, slotObj_slot]

/-- The last edge of a final horn. -/
def lastEdge (n : ℕ) : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋1⦌ :=
  horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
    (Fin.le_last _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (by omega))

/-- The chain of the edge of a cone on one object. -/
def coneEdge : (nerve (Join K (Fin 1))) _⦋1⦌ :=
  ComposableArrows.mk₁ (Join.edge (default : K) (0 : Fin 1))

/-- The value on the last edge of a map read backwards. -/
theorem toRim_coneEdge (n : ℕ) :
    ((toRim (K := K) n).app _ coneEdge).1 =
      opObjEquiv ((ofSimplex (K := K) (n + 1)).app _ (lastEdge n).1) := by
  refine chain_ext_obj fun i => ?_
  match i with
  | 0 =>
    change slotObj (K := K) (n + 1) 0 = slotObj (n + 1) (Fin.last (n + 2)).rev
    rw [Fin.rev_last]
  | 1 =>
    change slotObj (K := K) (n + 1) 1 = slotObj (n + 1) (Fin.last (n + 1)).castSucc.rev
    rw [Fin.rev_castSucc, Fin.rev_last]
    rfl

variable {X S : SSet.{u}}

/-- A cone on one object, read backwards, is a colimit cone over the opposite of `q` when the
final horns with this last edge fill over `q`. -/
theorem isColimitOver_op_of_cartesian (q : X ⟶ S)
    (F : nerve (Join K (Fin 1)) ⟶ X.op)
    (h : ∀ (n : ℕ) (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ X) (τ : Δ[n + 2] ⟶ S),
      σ ≫ q = Λ[n + 2, Fin.last (n + 2)].ι ≫ τ →
        σ.app _ (lastEdge n) = opObjEquiv (F.app _ coneEdge) →
          ∃ l : Δ[n + 2] ⟶ X, Λ[n + 2, Fin.last (n + 2)].ι ≫ l = σ ∧ l ≫ q = τ) :
    IsColimitOver (opFunctor.map q) F := by
  intro r f w hfw hF
  have hmem : ∀ (d : SimplexCategoryᵒᵖ) (s : (Λ[r + 2, Fin.last (r + 2)] : SSet.{u}).obj d),
      opObjEquiv ((ofSimplex (K := K) (r + 1)).app d s.1) ∈ (rim K (r + 1)).obj d := by
    rintro d ⟨s, hs⟩
    obtain ⟨p, hp, hp'⟩ := (mem_horn_iff_notMem_range s (Fin.last (r + 2))).1 hs
    obtain ⟨l, hl⟩ := Fin.exists_succ_eq.2 (show p.rev ≠ 0 from fun e =>
      hp (Fin.rev_injective (e.trans (Fin.rev_last _).symm)))
    refine ⟨l, fun i e => hp' ⟨i.rev, ?_⟩⟩
    have e' := congrArg (slot (r + 1)) e
    change slot (r + 1) (slotObj (K := K) (r + 1)
      ((stdSimplex.objEquiv s).toOrderHom i.rev).rev) = _ at e'
    rw [slot_slotObj] at e'
    exact Fin.rev_injective (e'.trans hl)
  let ν : (Λ[r + 2, Fin.last (r + 2)] : SSet.{u}) ⟶ (rim K (r + 1) : SSet.{u}).op :=
    { app := fun d => ↾fun s => opObjEquiv.symm
        (⟨_, hmem d s⟩ : (rim K (r + 1) : SSet.{u}).obj d)
      naturality := fun d d' φ => by
        refine ConcreteCategory.hom_ext _ _ fun s => congrArg opObjEquiv.symm (Subtype.ext ?_)
        change opObjEquiv ((ofSimplex (K := K) (r + 1)).app d'
            ((Δ[r + 2] : SSet.{u}).map φ s.1)) =
          (nerve (Join K (Fin (r + 2)))).map (SimplexCategory.rev.map φ.unop).op
            (opObjEquiv ((ofSimplex (K := K) (r + 1)).app d s.1))
        rw [NatTrans.naturality_apply, SSet.op_map, Equiv.apply_symm_apply] }
  let σ : (Λ[r + 2, Fin.last (r + 2)] : SSet.{u}) ⟶ X :=
    ν ≫ opFunctor.map f ≫ opFunctorCompOpFunctorIso.hom.app X
  let τ : (Δ[r + 2] : SSet.{u}) ⟶ S :=
    ofSimplex (r + 1) ≫ opFunctor.map w ≫ opFunctorCompOpFunctorIso.hom.app S
  obtain ⟨l, hl, hlq⟩ := h r σ τ (by
    ext d s
    exact congrArg opObjEquiv
      (congrArg (fun ψ => ψ.app d ⟨_, hmem d s⟩) hfw)) (by
    rw [← hF]
    exact congrArg opObjEquiv (congrArg (f.app _) (Subtype.ext (toRim_coneEdge r).symm)))
  refine ⟨toSimplex (r + 1) ≫ opFunctor.map l, ?_, ?_⟩
  · ext d ⟨y, hy⟩
    have hy' : opObjEquiv ((toSimplex (r + 1)).app d y) ∈
        (Λ[r + 2, Fin.last (r + 2)]).obj d := by
      obtain ⟨a, ha⟩ := hy
      refine (mem_horn_iff_notMem_range _ _).2 ⟨(a.succ : Fin (r + 3)).rev, fun e =>
        Fin.succ_ne_zero a (by rw [← Fin.rev_rev a.succ, e, Fin.rev_last]), ?_⟩
      rintro ⟨i, hi⟩
      refine ha i.rev ?_
      rw [← slotObj_slot (r + 1) ((y : ComposableArrows _ _).obj i.rev),
        Fin.rev_injective (hi : (slot (r + 1) _).rev = _)]
      rfl
    refine (congrArg (fun ψ => opObjEquiv.symm (ψ.app d ⟨_, hy'⟩)) hl).trans ?_
    exact congrArg (f.app d) (Subtype.ext (ofSimplex_toSimplex (r + 1) d y))
  · ext d y
    refine (congrArg (fun ψ => opObjEquiv.symm (ψ.app d (opObjEquiv
      ((toSimplex (r + 1)).app d y)))) hlq).trans ?_
    exact congrArg (w.app d) (ofSimplex_toSimplex (r + 1) d y)

end InfinityCat.NerveCone
