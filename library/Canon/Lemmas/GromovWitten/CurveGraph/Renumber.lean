/-
New numbers for the vertices and edges of curve graphs.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Renumberings of curve graphs

The vertices and edges of a curve graph can be replaced by others, and an edge can be turned round,
so that its first end becomes the second one.

## Main definitions

* `GromovWitten.CurveGraph.Renumbering`: new vertices and edges, some of them turned round.
* `GromovWitten.CurveGraph.IsRenumbering`: two graphs differ by a renumbering.
* `GromovWitten.CurveGraph.IsRenumbering.label`: the new places of what lies at a vertex.

## Main results

* `GromovWitten.CurveGraph.Renumbering.card`: there are `a! e! 2 ^ e` renumberings of `a` vertices
  and `e` edges.
* `GromovWitten.CurveGraph.exists_isRenumbering`: every graph can be numbered anew.
-/

open Function

namespace GromovWitten.CurveGraph

variable {V V' V'' E E' E'' : Type} {n : ℕ}

/-- A **renumbering**: new vertices, new edges, and the edges that are turned round. -/
@[ext]
structure Renumbering (V E V' E' : Type) where
  /-- The new vertex. -/
  vertex : V ≃ V'
  /-- The new edge. -/
  edge : E ≃ E'
  /-- The edges that are turned round. -/
  turned : E → Bool

namespace Renumbering

/-- The new end of an edge. -/
def newEnd (ρ : Renumbering V E V' E') : E × Bool ≃ E' × Bool where
  toFun s := (ρ.edge s.1, s.2 ^^ ρ.turned s.1)
  invFun s := (ρ.edge.symm s.1, s.2 ^^ ρ.turned (ρ.edge.symm s.1))
  left_inv s := by simp
  right_inv s := by simp

@[simp]
theorem newEnd_mk (ρ : Renumbering V E V' E') (k : E) (s : Bool) :
    ρ.newEnd (k, s) = (ρ.edge k, s ^^ ρ.turned k) :=
  rfl

/-- The new end of an edge or marked point. -/
def slot (ρ : Renumbering V E V' E') : E × Bool ⊕ Fin n ≃ E' × Bool ⊕ Fin n :=
  Equiv.sumCongr ρ.newEnd (Equiv.refl _)

@[simp]
theorem slot_inl (ρ : Renumbering V E V' E') (s : E × Bool) :
    ρ.slot (n := n) (.inl s) = .inl (ρ.newEnd s) :=
  rfl

@[simp]
theorem slot_inr (ρ : Renumbering V E V' E') (y : Fin n) : ρ.slot (.inr y) = .inr y :=
  rfl

/-- The renumbering that changes nothing. -/
@[simps]
protected def refl (V E : Type) : Renumbering V E V E where
  vertex := .refl V
  edge := .refl E
  turned _ := false

/-- The inverse of a renumbering. -/
@[simps]
protected def symm (ρ : Renumbering V E V' E') : Renumbering V' E' V E where
  vertex := ρ.vertex.symm
  edge := ρ.edge.symm
  turned k := ρ.turned (ρ.edge.symm k)

/-- One renumbering after the other. -/
@[simps]
protected def trans (ρ : Renumbering V E V' E') (σ : Renumbering V' E' V'' E'') :
    Renumbering V E V'' E'' where
  vertex := ρ.vertex.trans σ.vertex
  edge := ρ.edge.trans σ.edge
  turned k := ρ.turned k ^^ σ.turned (ρ.edge k)

theorem slot_symm (ρ : Renumbering V E V' E') : ρ.symm.slot (n := n) = ρ.slot.symm := by
  ext x
  rcases x with ⟨k, s⟩ | y <;> rfl

theorem slot_trans (ρ : Renumbering V E V' E') (σ : Renumbering V' E' V'' E'')
    (x : E × Bool ⊕ Fin n) : (ρ.trans σ).slot x = σ.slot (ρ.slot x) := by
  rcases x with ⟨k, s⟩ | y
  · simp
  · rfl

/-- The renumberings of the vertices `V` and the edges `E` form a group. -/
instance : Group (Renumbering V E V E) where
  one := .refl V E
  mul ρ σ := σ.trans ρ
  inv := .symm
  mul_assoc ρ σ τ := Renumbering.ext rfl rfl (funext fun k => (Bool.xor_assoc _ _ _).symm)
  one_mul ρ := Renumbering.ext rfl rfl (funext fun k => Bool.xor_false _)
  mul_one ρ := Renumbering.ext rfl rfl (funext fun k => Bool.false_xor _)
  inv_mul_cancel ρ := Renumbering.ext (Equiv.self_trans_symm _) (Equiv.self_trans_symm _)
    (funext fun k => by
      change (ρ.turned k ^^ ρ.turned (ρ.edge.symm (ρ.edge k))) = false
      rw [Equiv.symm_apply_apply, Bool.xor_self])

theorem mul_eq (ρ σ : Renumbering V E V E) : ρ * σ = σ.trans ρ :=
  rfl

theorem inv_eq (ρ : Renumbering V E V E) : ρ⁻¹ = ρ.symm :=
  rfl

theorem one_eq : (1 : Renumbering V E V E) = .refl V E :=
  rfl

/-- A renumbering consists of new vertices, new edges and a set of edges. -/
def equivProd : Renumbering V E V' E' ≃ (V ≃ V') × (E ≃ E') × (E → Bool) where
  toFun ρ := (ρ.vertex, ρ.edge, ρ.turned)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩

instance [Finite V] [Finite E] [Finite V'] [Finite E'] : Finite (Renumbering V E V' E') :=
  .of_equiv _ equivProd.symm

open scoped Nat in
/-- **The number of renumberings** of `a` vertices and `e` edges. -/
theorem card (a e : ℕ) :
    Nat.card (Renumbering (Fin a) (Fin e) (Fin a) (Fin e)) = a ! * e ! * 2 ^ e := by
  rw [Nat.card_congr equivProd, Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_perm,
    Fintype.card_pi, Fintype.card_fin, Fintype.card_fin]
  simp [mul_assoc]

end Renumbering

/-- The graph `Γ'` is the graph `Γ` with new vertices and edges. -/
structure IsRenumbering (ρ : Renumbering V E V' E') (Γ : CurveGraph V E n)
    (Γ' : CurveGraph V' E' n) : Prop where
  genus : ∀ v, Γ'.genus (ρ.vertex v) = Γ.genus v
  slotVertex : ∀ x, Γ'.slotVertex (ρ.slot x) = ρ.vertex (Γ.slotVertex x)

/-- Every graph can be numbered anew, and what lies at its vertices can be put in any order. -/
theorem exists_isRenumbering (ρ : Renumbering V E V' E') (Γ : CurveGraph V E n)
    {L : List (E' × Bool ⊕ Fin n)} (hL : L.Nodup) (hL' : ∀ x, x ∈ L) :
    ∃ Γ', IsRenumbering ρ Γ Γ' ∧ Γ'.order = L := by
  let p : E' × Bool ⊕ Fin n → V' := fun x => ρ.vertex (Γ.slotVertex (ρ.slot.symm x))
  refine ⟨⟨fun v => Γ.genus (ρ.vertex.symm v), fun k s => p (.inl (k, s)), fun y => p (.inr y), L,
    hL, hL'⟩, ⟨fun v => congrArg Γ.genus (ρ.vertex.symm_apply_apply v), fun x => ?_⟩, rfl⟩
  have h (x) : Sum.elim (fun s : E' × Bool => p (.inl (s.1, s.2))) (fun y => p (.inr y)) x =
      p x := by
    rcases x with s | y <;> rfl
  exact (h _).trans (congrArg (fun x => ρ.vertex (Γ.slotVertex x)) (ρ.slot.symm_apply_apply x))

namespace IsRenumbering

variable {ρ : Renumbering V E V' E'} {σ : Renumbering V' E' V'' E''} {Γ : CurveGraph V E n}
  {Γ' Γ₁ : CurveGraph V' E' n} {Γ'' : CurveGraph V'' E'' n}

protected theorem refl (Γ : CurveGraph V E n) : IsRenumbering (.refl V E) Γ Γ where
  genus _ := rfl
  slotVertex x := by
    rcases x with ⟨k, s⟩ | y
    · simp
    · rfl

protected theorem trans (hρ : IsRenumbering ρ Γ Γ') (hσ : IsRenumbering σ Γ' Γ'') :
    IsRenumbering (ρ.trans σ) Γ Γ'' where
  genus v := (hσ.genus _).trans (hρ.genus v)
  slotVertex x := by
    rw [Renumbering.slot_trans, hσ.slotVertex, hρ.slotVertex]
    rfl

/-- The new graph is determined by the new vertices and edges, up to the order of what lies at its
vertices. -/
theorem target_eq (hρ : IsRenumbering ρ Γ Γ') (hρ₁ : IsRenumbering ρ Γ Γ₁)
    (h : Γ'.order = Γ₁.order) : Γ' = Γ₁ := by
  have hs (x) : Γ'.slotVertex x = Γ₁.slotVertex x := by
    obtain ⟨x, rfl⟩ := ρ.slot.surjective x
    rw [hρ.slotVertex, hρ₁.slotVertex]
  have hg : Γ'.genus = Γ₁.genus := funext (ρ.vertex.surjective.forall.2 fun v =>
    (hρ.genus v).trans (hρ₁.genus v).symm)
  have he : Γ'.ends = Γ₁.ends := funext₂ fun k s => hs (.inl (k, s))
  have hm : Γ'.mark = Γ₁.mark := funext fun y => hs (.inr y)
  cases Γ'
  cases Γ₁
  simp_all

variable (hρ : IsRenumbering ρ Γ Γ')

include hρ

protected theorem symm : IsRenumbering ρ.symm Γ' Γ where
  genus v := by
    obtain ⟨v, rfl⟩ := ρ.vertex.surjective v
    rw [hρ.genus]
    exact congrArg Γ.genus (ρ.vertex.symm_apply_apply v)
  slotVertex x := by
    obtain ⟨x, rfl⟩ := ρ.slot.surjective x
    rw [hρ.slotVertex, Renumbering.slot_symm, Equiv.symm_apply_apply]
    exact (ρ.vertex.symm_apply_apply _).symm

variable [DecidableEq V] [DecidableEq V']

/-- The special points at a vertex are permuted. -/
theorem perm_slots (v : V) : ((Γ.slots v).map ρ.slot).Perm (Γ'.slots (ρ.vertex v)) := by
  refine (List.perm_ext_iff_of_nodup (nodup_slots.map ρ.slot.injective) nodup_slots).2 fun x => ?_
  obtain ⟨x, rfl⟩ := ρ.slot.surjective x
  rw [List.mem_map_of_injective ρ.slot.injective, mem_slots, mem_slots, hρ.slotVertex,
    ρ.vertex.apply_eq_iff_eq]

theorem length_slots (v : V) : (Γ'.slots (ρ.vertex v)).length = (Γ.slots v).length := by
  rw [← (hρ.perm_slots v).length_eq, List.length_map]

theorem isPoint_iff {v : V} : Γ'.IsPoint (ρ.vertex v) ↔ Γ.IsPoint v := by
  rw [IsPoint, IsPoint, hρ.length_slots, hρ.genus]

theorem numPoints_eq (v : V) : Γ'.numPoints (ρ.vertex v) = Γ.numPoints v := by
  rw [numPoints, numPoints, hρ.length_slots]
  exact if_congr hρ.isPoint_iff rfl rfl

/-- The new numbers of the marked points of the curve at a vertex. -/
theorem exists_label (v : V) :
    ∃ σ : Fin (Γ.numPoints v) ≃ Fin (Γ'.numPoints (ρ.vertex v)), ¬ Γ.IsPoint v →
      ∀ x s, (Γ'.slots (ρ.vertex v))[(σ x : ℕ)]? = some (ρ.slot s) ↔
        (Γ.slots v)[(x : ℕ)]? = some s := by
  by_cases hv : Γ.IsPoint v
  · exact ⟨finCongr (hρ.numPoints_eq v).symm, fun h => absurd hv h⟩
  have hN : Γ.numPoints v = (Γ.slots v).length := if_neg hv
  have hN' : Γ'.numPoints (ρ.vertex v) = (Γ'.slots (ρ.vertex v)).length :=
    if_neg (mt hρ.isPoint_iff.1 hv)
  have hex (x : Fin (Γ.numPoints v)) : ∃ y : Fin (Γ'.numPoints (ρ.vertex v)), ∃ s,
      (Γ.slots v)[(x : ℕ)]? = some s ∧ (Γ'.slots (ρ.vertex v))[(y : ℕ)]? = some (ρ.slot s) := by
    have hx := List.getElem?_eq_getElem (hN ▸ x.2 : (x : ℕ) < (Γ.slots v).length)
    obtain ⟨y, hy⟩ := List.mem_iff_getElem?.1 ((hρ.perm_slots v).mem_iff.1
      (List.mem_map_of_mem (List.mem_of_getElem? hx)))
    exact ⟨⟨y, hN' ▸ (List.getElem?_eq_some_iff.1 hy).1⟩, _, hx, hy⟩
  choose σ s hs hs' using hex
  have hσ : Injective σ := fun x y hxy => by
    have h : some (ρ.slot (s x)) = some (ρ.slot (s y)) := by rw [← hs', ← hs', hxy]
    have h := (hs x).trans ((congrArg some (ρ.slot.injective (Option.some_injective _ h))).trans
      (hs y).symm)
    exact Fin.ext ((List.getElem?_inj (hN ▸ x.2) nodup_slots).1 h)
  refine ⟨.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).2 ⟨hσ, by
    rw [Fintype.card_fin, Fintype.card_fin, hρ.numPoints_eq]⟩), fun _ x t => ?_⟩
  rw [Equiv.ofBijective_apply, hs', hs]
  exact ⟨fun h => congrArg some (ρ.slot.injective (Option.some_injective _ h)),
    fun h => congrArg some (congrArg _ (Option.some_injective _ h))⟩

/-- The new number of a marked point of the curve at a vertex. -/
noncomputable def label (v : V) : Fin (Γ.numPoints v) ≃ Fin (Γ'.numPoints (ρ.vertex v)) :=
  (hρ.exists_label v).choose

theorem getElem?_slots_label {v : V} (hv : ¬ Γ.IsPoint v) (x : Fin (Γ.numPoints v))
    (s : E × Bool ⊕ Fin n) :
    (Γ'.slots (ρ.vertex v))[(hρ.label v x : ℕ)]? = some (ρ.slot s) ↔
      (Γ.slots v)[(x : ℕ)]? = some s :=
  (hρ.exists_label v).choose_spec hv x s

/-- The new numbers of the marked points of a curve are determined by their places. -/
theorem label_eq {v : V} (hv : ¬ Γ.IsPoint v)
    {τ : Fin (Γ.numPoints v) ≃ Fin (Γ'.numPoints (ρ.vertex v))}
    (hτ : ∀ (x : Fin (Γ.numPoints v)) s, (Γ.slots v)[(x : ℕ)]? = some s →
      (Γ'.slots (ρ.vertex v))[(τ x : ℕ)]? = some (ρ.slot s)) : hρ.label v = τ := by
  ext x
  have hN : Γ.numPoints v = (Γ.slots v).length := if_neg hv
  have hN' : Γ'.numPoints (ρ.vertex v) = (Γ'.slots (ρ.vertex v)).length :=
    if_neg (mt hρ.isPoint_iff.1 hv)
  have hs := List.getElem?_eq_getElem (hN ▸ x.2 : (x : ℕ) < (Γ.slots v).length)
  exact (List.getElem?_inj (hN' ▸ (hρ.label v x).2) nodup_slots).1
    (((hρ.getElem?_slots_label hv x _).2 hs).trans (hτ x _ hs).symm)

end IsRenumbering

end GromovWitten.CurveGraph
