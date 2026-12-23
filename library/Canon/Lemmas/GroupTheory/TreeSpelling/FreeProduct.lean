/-
Proper powers in the free product of a locally indicable group and an infinite cyclic group.
-/
import Canon.Lemmas.GroupTheory.TreeSpelling.Spelling
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Int.Basic

/-!
# Proper powers in the free product of a locally indicable group and an infinite cyclic group

In `G = A * ⟨t⟩` the elements are the edges of a tree and the cosets of `A` its vertices.  For a
locally indicable `A` the group `G` is locally indicable.  If `w` is a cyclically reduced word with
a letter outside the subgroup `C` of `A` and `n ≥ 2`, then `C * ⟨t⟩` embeds in the quotient of `G`
by the normal closure of `wⁿ`: this is a weak form of the spelling theorem of Howie and Pride.

## Main results

* `TreeSpelling.CoprodInt.isLocallyIndicable`.
* `TreeSpelling.CoprodInt.injective_map_mk`.

This file contains lemmas and auxiliary definitions only.
-/

namespace TreeSpelling

open NormalSurfaces.Haken Monoid

/-- The free product of `A` and an infinite cyclic group. -/
abbrev CoprodInt (A : Type*) [Group A] := Coprod A (Multiplicative ℤ)

namespace CoprodInt

variable {A : Type*} [Group A]

/-- The generator of the infinite cyclic factor. -/
abbrev gen : CoprodInt A := Coprod.inr (Multiplicative.ofAdd 1)

/-- The vertices of the tree: cosets of `A`. -/
abbrev Vertex (A : Type*) [Group A] :=
  CoprodInt A ⧸ (Coprod.inl : A →* CoprodInt A).range

/-- The vertex of an element. -/
abbrev vertex (g : CoprodInt A) : Vertex A := QuotientGroup.mk g

theorem vertex_mul_inl (g : CoprodInt A) (a : A) :
    vertex (g * Coprod.inl a) = vertex g :=
  (QuotientGroup.eq.2 (MonoidHom.mem_range.2 ⟨a, by group⟩)).symm

/-- The ends of the edge `g`. -/
def edgeEnds (g : CoprodInt A) (b : Bool) : Vertex A := vertex (if b then g * gen else g)

/-- The shift of a function on a group. -/
def shiftHom (G : Type*) [Group G] : G →* MulAut (Multiplicative (G → ZMod 2)) where
  toFun g :=
    { toFun := fun f => Multiplicative.ofAdd fun y => f.toAdd (g⁻¹ * y)
      invFun := fun f => Multiplicative.ofAdd fun y => f.toAdd (g * y)
      left_inv := fun f => Multiplicative.toAdd.injective (funext fun y => by simp)
      right_inv := fun f => Multiplicative.toAdd.injective (funext fun y => by simp)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun f => Multiplicative.toAdd.injective (funext fun y => by simp)
  map_mul' g h := MulEquiv.ext fun f => Multiplicative.toAdd.injective (funext fun y => by
    simp [mul_assoc])

open scoped Classical in
/-- The crossed homomorphism that vanishes on `A` and is the indicator of `1` at the generator. -/
noncomputable def crossedHom :
    CoprodInt A →* Multiplicative (CoprodInt A → ZMod 2) ⋊[shiftHom (CoprodInt A)] CoprodInt A :=
  Coprod.lift (SemidirectProduct.inr.comp Coprod.inl)
    (zpowersHom _ ⟨Multiplicative.ofAdd fun y => if y = 1 then 1 else 0, gen⟩)

theorem crossedHom_right (g : CoprodInt A) : (crossedHom g).right = g := by
  have h : SemidirectProduct.rightHom.comp crossedHom = MonoidHom.id (CoprodInt A) := by
    refine Coprod.hom_ext (MonoidHom.ext fun a => ?_) (MonoidHom.ext_mint ?_)
    · show ((crossedHom (Coprod.inl a)).right) = Coprod.inl a
      simp [crossedHom]
    · show ((crossedHom gen).right) = gen
      simp [crossedHom]
  exact DFunLike.congr_fun h g

/-- The colour of an edge before normalisation. -/
noncomputable def parity (g e : CoprodInt A) : ZMod 2 := (crossedHom g).left.toAdd e

theorem parity_mul_inl (g : CoprodInt A) (a : A) (e : CoprodInt A) :
    parity (g * Coprod.inl a) e = parity g e := by
  have h : (crossedHom (Coprod.inl a : CoprodInt A)).left = 1 := by simp [crossedHom]
  simp [parity, map_mul, SemidirectProduct.mul_left, h]

open scoped Classical in
theorem parity_mul_gen (g e : CoprodInt A) :
    parity (g * gen) e = parity g e + if g⁻¹ * e = 1 then 1 else 0 := by
  have h : (crossedHom (gen : CoprodInt A)).left =
      Multiplicative.ofAdd fun y => if y = 1 then 1 else 0 := by simp [crossedHom]
  simp only [parity, map_mul, SemidirectProduct.mul_left, crossedHom_right, h]
  rw [toAdd_mul, Pi.add_apply]
  congr 1

/-- Every element is joined to the base vertex inside any set of edges that is closed enough. -/
theorem exists_walk_of_mem_closure (S : Set (CoprodInt A))
    (hS : ∀ s ∈ S, s = gen ∨ ∃ a, s = Coprod.inl a) {u : CoprodInt A}
    (hu : u ∈ Subgroup.closure S) :
    ∃ l : List (CoprodInt A × Bool), IsEdgeWalk edgeEnds (vertex 1) l (vertex u) ∧
      ∀ s ∈ l, s.1 ∈ Subgroup.closure S := by
  induction hu using Subgroup.closure_induction_left with
  | one => exact ⟨[], rfl, by simp⟩
  | mul_left x hx y hy ih =>
    obtain ⟨l, hl, hlS⟩ := ih
    have hmove : IsEdgeWalk edgeEnds (vertex x) (l.map (moveDart x)) (vertex (x * y)) := by
      clear hlS
      have key : ∀ (g : CoprodInt A) (b : Bool), edgeEnds (x * g) b = x • edgeEnds g b :=
        fun g b => by cases b <;> simp [edgeEnds, vertex, MulAction.Quotient.smul_mk, mul_assoc]
      have hgen : ∀ (p q : Vertex A) (l : List (CoprodInt A × Bool)), IsEdgeWalk edgeEnds p l q →
          IsEdgeWalk edgeEnds (x • p) (l.map (moveDart x)) (x • q) := by
        intro p q l
        induction l generalizing p with
        | nil => exact fun h => congrArg (x • ·) h
        | cons s l ih =>
          exact fun h => ⟨by simp [moveDart, key, h.1], by simpa [moveDart, key] using ih _ h.2⟩
      simpa [MulAction.Quotient.smul_mk] using hgen _ _ _ hl
    have hmoveS : ∀ s ∈ l.map (moveDart x), s.1 ∈ Subgroup.closure S := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact mul_mem (Subgroup.subset_closure hx) (hlS t ht)
    rcases hS x hx with rfl | ⟨a, rfl⟩
    · refine ⟨((1 : CoprodInt A), true) :: l.map (moveDart (gen : CoprodInt A)), ⟨?_, ?_⟩, ?_⟩
      · simp [edgeEnds]
      · simpa [edgeEnds] using hmove
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        exacts [one_mem _, hmoveS s hs]
    · exact ⟨_, by simpa [← vertex_mul_inl 1 a] using hmove, hmoveS⟩
  | inv_mul_cancel x hx y hy ih =>
    obtain ⟨l, hl, hlS⟩ := ih
    have hgen : ∀ (p q : Vertex A) (l : List (CoprodInt A × Bool)), IsEdgeWalk edgeEnds p l q →
        IsEdgeWalk edgeEnds (x⁻¹ • p) (l.map (moveDart x⁻¹)) (x⁻¹ • q) := by
      intro p q l
      induction l generalizing p with
      | nil => exact fun h => congrArg (x⁻¹ • ·) h
      | cons s l ih =>
        have key : ∀ (g : CoprodInt A) (b : Bool), edgeEnds (x⁻¹ * g) b = x⁻¹ • edgeEnds g b :=
          fun g b => by cases b <;> simp [edgeEnds, vertex, MulAction.Quotient.smul_mk, mul_assoc]
        exact fun h => ⟨by simp [moveDart, key, h.1], by simpa [moveDart, key] using ih _ h.2⟩
    have hmove : IsEdgeWalk edgeEnds (vertex x⁻¹) (l.map (moveDart x⁻¹)) (vertex (x⁻¹ * y)) := by
      simpa [MulAction.Quotient.smul_mk] using hgen _ _ _ hl
    have hmoveS : ∀ s ∈ l.map (moveDart x⁻¹), s.1 ∈ Subgroup.closure S := fun s hs => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
      exact mul_mem (inv_mem (Subgroup.subset_closure hx)) (hlS t ht)
    rcases hS x hx with rfl | ⟨a, rfl⟩
    · refine ⟨((gen : CoprodInt A)⁻¹, false) :: l.map (moveDart (gen : CoprodInt A)⁻¹),
        ⟨?_, ?_⟩, ?_⟩
      · simp [edgeEnds]
      · simpa [edgeEnds] using hmove
      · intro s hs
        rcases List.mem_cons.1 hs with rfl | hs
        exacts [inv_mem (Subgroup.subset_closure hx), hmoveS s hs]
    · refine ⟨_, ?_, hmoveS⟩
      have : vertex (Coprod.inl a : CoprodInt A)⁻¹ = vertex 1 := by
        rw [← map_inv, ← one_mul (Coprod.inl a⁻¹), vertex_mul_inl]
      rwa [this] at hmove

theorem closure_gen_inl :
    Subgroup.closure (insert gen (Set.range (Coprod.inl : A → CoprodInt A))) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro u -
  induction u using Coprod.induction_on with
  | inl a => exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨a, rfl⟩)
  | inr z =>
    rw [show (Coprod.inr z : CoprodInt A) = gen ^ z.toAdd by
      rw [← map_zpow, ← ofAdd_zsmul]; simp]
    exact zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
  | mul x y hx hy => exact mul_mem hx hy

variable (A) in
open scoped Classical in
/-- **The tree of the free product.** -/
noncomputable def tree : FreeTree (CoprodInt A) (CoprodInt A) (Vertex A) where
  ends := edgeEnds
  colour e := Quotient.lift (fun g => decide (parity g e + parity e e = 1)) (by
    intro g g' h
    obtain ⟨a, ha⟩ := QuotientGroup.leftRel_apply.1 h
    rw [show g' = g * Coprod.inl a by rw [ha, mul_inv_cancel_left], parity_mul_inl])
  colour_self e b := by
    show decide (parity (if b then e * gen else e) e + parity e e = 1) = b
    cases b
    · simp [CharTwo.add_self_eq_zero]
    · simp [parity_mul_gen]
      rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  colour_other e f hf b := by
    have h : ∀ c : Bool, decide (parity (if c then f * gen else f) e + parity e e = 1) =
        decide (parity f e + parity e e = 1) := fun c => by
      cases c
      · simp
      · have hne : f⁻¹ * e ≠ 1 := fun h => hf (inv_mul_eq_one.1 h)
        simp [parity_mul_gen, hne]
    exact (h b).trans (h (!b)).symm
  ends_smul g e b := by cases b <;> simp [edgeEnds, MulAction.Quotient.smul_mk, mul_assoc]
  connected x y := by
    have hwalk : ∀ g : CoprodInt A, ∃ l, IsEdgeWalk edgeEnds (vertex 1) l (vertex g) := fun g => by
      obtain ⟨l, hl, -⟩ := exists_walk_of_mem_closure (A := A)
        (insert gen (Set.range Coprod.inl))
        (by rintro s (rfl | ⟨a, rfl⟩); exacts [.inl rfl, .inr ⟨a, rfl⟩])
        (by rw [closure_gen_inl]; exact Subgroup.mem_top g)
      exact ⟨l, hl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨l, hl⟩ := hwalk h
    obtain ⟨m, hm⟩ := hwalk g
    refine ⟨(m.map flipDart).reverse ++ l, IsEdgeWalk.append ?_ hl⟩
    clear hl hwalk
    have hrev : ∀ (p q : Vertex A) (m : List (CoprodInt A × Bool)), IsEdgeWalk edgeEnds p m q →
        IsEdgeWalk edgeEnds q (m.map flipDart).reverse p := by
      intro p q m
      induction m generalizing p with
      | nil => exact fun h => Eq.symm h
      | cons s m ih =>
        intro h
        rw [List.map_cons, List.reverse_cons]
        exact (ih _ h.2).append ⟨by simp, h.1⟩
    exact hrev _ _ m hm
  free g e h := mul_eq_right.1 h

theorem stabilizer_isLocallyIndicable (hA : IsLocallyIndicable A) (v : Vertex A) :
    IsLocallyIndicable ↥(MulAction.stabilizer (CoprodInt A) v) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  have hmem : ∀ x : ↥(MulAction.stabilizer (CoprodInt A) (vertex g)),
      g⁻¹ * (x : CoprodInt A) * g ∈ (Coprod.inl : A →* CoprodInt A).range := fun x => by
    have h := QuotientGroup.eq.1 (show vertex g = vertex ((x : CoprodInt A) * g) from
      (MulAction.mem_stabilizer_iff.1 x.2).symm)
    rwa [← mul_assoc] at h
  let φ : ↥(MulAction.stabilizer (CoprodInt A) (vertex g)) →* A :=
    MonoidHom.mk' (fun x => Coprod.fst (g⁻¹ * (x : CoprodInt A) * g)) fun x y => by
      rw [← map_mul, Subgroup.coe_mul]
      group
  refine hA.of_injective φ fun x y hxy => Subtype.ext ?_
  obtain ⟨a, ha⟩ := hmem x
  obtain ⟨b, hb⟩ := hmem y
  change Coprod.fst (g⁻¹ * (x : CoprodInt A) * g) = Coprod.fst (g⁻¹ * (y : CoprodInt A) * g) at hxy
  rw [← ha, ← hb, Coprod.fst_apply_inl, Coprod.fst_apply_inl] at hxy
  subst hxy
  exact mul_left_cancel (mul_right_cancel (ha.symm.trans hb))

/-- **The free product with an infinite cyclic group stays locally indicable.** -/
theorem isLocallyIndicable (hA : IsLocallyIndicable A) : IsLocallyIndicable (CoprodInt A) :=
  have : Nonempty (Vertex A) := ⟨vertex 1⟩
  (tree A).isLocallyIndicable (stabilizer_isLocallyIndicable hA)

/-- The element at the start of a directed edge. -/
def tailElt (s : CoprodInt A × Bool) : CoprodInt A := if s.2 then s.1 else s.1 * gen

/-- The element at the end of a directed edge. -/
def headElt (s : CoprodInt A × Bool) : CoprodInt A := if s.2 then s.1 * gen else s.1

/-- The element between two directed edges that meet. -/
def turn (s t : CoprodInt A × Bool) : CoprodInt A := (headElt s)⁻¹ * tailElt t

theorem turn_moveDart (y : CoprodInt A) (s t : CoprodInt A × Bool) :
    turn (moveDart y s) (moveDart y t) = turn s t := by
  obtain ⟨e, b⟩ := s
  obtain ⟨f, c⟩ := t
  cases b <;> cases c <;> simp [turn, headElt, tailElt, moveDart, mul_assoc]

/-- One letter of a word: the generator to the power `±1`, then an element of `A`. -/
def letter (s : Bool × A) : CoprodInt A := (if s.1 then gen else gen⁻¹) * Coprod.inl s.2

/-- No cancellation between a letter and the next one. -/
def NoPinch (s s' : Bool × A) : Prop := s.2 = 1 → s'.1 = s.1

/-- The directed edges of the walk of a word. -/
def letterDarts : CoprodInt A → List (Bool × A) → List (CoprodInt A × Bool)
  | _, [] => []
  | g, s :: L => (if s.1 then g else g * gen⁻¹, s.1) :: letterDarts (g * letter s) L

theorem length_letterDarts (g : CoprodInt A) (L : List (Bool × A)) :
    (letterDarts g L).length = L.length := by
  induction L generalizing g with
  | nil => rfl
  | cons s L ih => simp [letterDarts, ih]

theorem isEdgeWalk_letterDarts (g : CoprodInt A) (L : List (Bool × A)) :
    IsEdgeWalk (tree A).ends (vertex g) (letterDarts g L) (vertex (g * (L.map letter).prod)) := by
  induction L generalizing g with
  | nil => show vertex g = _; simp
  | cons s L ih =>
    obtain ⟨b, a⟩ := s
    refine ⟨by cases b <;> simp [tree, edgeEnds], ?_⟩
    have h := ih (g * letter (b, a))
    rw [mul_assoc g, ← List.prod_cons, ← List.map_cons (f := letter)] at h
    have hstart : (tree A).ends (if b then g else g * gen⁻¹) b = vertex (g * letter (b, a)) := by
      cases b <;> simp [tree, edgeEnds, letter, ← mul_assoc]
    exact hstart ▸ h

theorem tailElt_getElem (g : CoprodInt A) (L : List (Bool × A)) (j : ℕ) (hj : j < L.length) :
    tailElt ((letterDarts g L)[j]'(by rwa [length_letterDarts])) =
        g * ((L.take j).map letter).prod ∧
      headElt ((letterDarts g L)[j]'(by rwa [length_letterDarts])) =
        g * ((L.take j).map letter).prod * (if (L[j]).1 then gen else gen⁻¹) := by
  induction L generalizing g j with
  | nil => simp at hj
  | cons s L ih =>
    cases j with
    | zero => obtain ⟨b, a⟩ := s; cases b <;> simp [letterDarts, tailElt, headElt]
    | succ j =>
      have h := ih (g * letter s) j (by simpa using hj)
      simpa [letterDarts, mul_assoc] using h

/-- The edges of two letters differ unless they pinch. -/
theorem edge_ne_of_noPinch {g : CoprodInt A} {s s' : Bool × A} (h : NoPinch s s') :
    (if s'.1 then g * letter s else g * letter s * gen⁻¹) ≠ if s.1 then g else g * gen⁻¹ := by
  obtain ⟨b, a⟩ := s
  obtain ⟨c, a'⟩ := s'
  intro he
  cases b <;> cases c <;> simp [letter, mul_assoc] at he
  · simpa using congrArg Coprod.snd he
  · exact absurd (h (by simpa using congrArg Coprod.fst he)) (by simp)
  · exact absurd (h (by simpa using congrArg Coprod.fst he)) (by simp)
  · simpa using congrArg Coprod.snd he

theorem isReducedWalk_letterDarts (g : CoprodInt A) {L : List (Bool × A)} (hL : L.IsChain NoPinch) :
    IsReducedWalk (letterDarts g L) := by
  induction L generalizing g with
  | nil => exact List.isChain_nil
  | cons s L ih =>
    cases L with
    | nil => exact List.isChain_singleton _
    | cons s' L =>
      obtain ⟨h, h'⟩ := List.isChain_cons_cons.1 hL
      exact List.isChain_cons_cons.2 ⟨(edge_ne_of_noPinch h).symm, ih _ h'⟩

/-- The inclusion of `C * ⟨t⟩` is injective. -/
theorem map_subtype_injective (C : Subgroup A) :
    Function.Injective (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))) := by
  set φ := Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  let vmap : Vertex ↥C → Vertex A := Quotient.map' φ fun p q hpq => by
    obtain ⟨c, hc⟩ := QuotientGroup.leftRel_apply.1 hpq
    refine QuotientGroup.leftRel_apply.2 ⟨c, ?_⟩
    rw [← map_inv, ← map_mul, ← hc]
    rfl
  let dmap : CoprodInt ↥C × Bool → CoprodInt A × Bool := fun s => (φ s.1, s.2)
  have hgen : φ gen = gen := rfl
  have hwalk : ∀ p q l, IsEdgeWalk (tree ↥C).ends p l q →
      IsEdgeWalk (tree A).ends (vmap p) (l.map dmap) (vmap q) := by
    intro p q l
    induction l generalizing p with
    | nil => exact fun h => congrArg vmap h
    | cons s l ih =>
      intro h
      obtain ⟨e, b⟩ := s
      have he : ∀ c, (tree A).ends (φ e) c = vmap ((tree ↥C).ends e c) := fun c => by
        cases c
        · rfl
        · show vertex (φ e * gen) = vertex (φ (e * gen))
          rw [map_mul, hgen]
      exact ⟨(he _).trans (congrArg vmap h.1), by rw [he]; exact ih _ h.2⟩
  have hred : ∀ p q (l : List (CoprodInt ↥C × Bool)), IsEdgeWalk (tree ↥C).ends p l q →
      IsReducedWalk l → IsReducedWalk (l.map dmap) := by
    intro p q l
    induction l generalizing p with
    | nil => exact fun _ _ => List.isChain_nil
    | cons s l ih =>
      intro h hr
      cases l with
      | nil => exact List.isChain_singleton _
      | cons t l =>
        obtain ⟨hne, hr'⟩ := List.isChain_cons_cons.1 hr
        refine List.isChain_cons_cons.2 ⟨fun heq => ?_, ih _ h.2 hr'⟩
        have hmeet : ∃ c : ↥C, (Coprod.inl c : CoprodInt ↥C) = turn s t := by
          obtain ⟨e, b⟩ := s
          obtain ⟨f, c⟩ := t
          have := QuotientGroup.eq.1 (h.2.1.symm)
          obtain ⟨d, hd⟩ := this
          refine ⟨d, ?_⟩
          rw [hd]
          cases b <;> cases c <;> simp [turn, headElt, tailElt]
        obtain ⟨c, hc⟩ := hmeet
        obtain ⟨e, b⟩ := s
        obtain ⟨f, d⟩ := t
        change φ e = φ f at heq
        have h₁ := congrArg φ hc
        cases b <;> cases d
        · simp [turn, headElt, tailElt, φ, map_mul, map_inv] at h₁ heq
          rw [heq] at h₁
          have h₂ := congrArg Coprod.snd h₁
          simp at h₂
          exact absurd h₂ (by decide)
        · simp [turn, headElt, tailElt, φ, map_mul, map_inv] at h₁ heq
          rw [heq] at h₁
          have hc1 : c = 1 := Subtype.ext (by simpa using congrArg Coprod.fst h₁)
          rw [hc1, map_one] at hc
          change (1 : CoprodInt ↥C) = e⁻¹ * f at hc
          exact hne (inv_mul_eq_one.1 hc.symm)
        · simp [turn, headElt, tailElt, φ, map_mul, map_inv] at h₁ heq
          rw [heq] at h₁
          have hc1 : c = 1 := Subtype.ext (by simpa using congrArg Coprod.fst h₁)
          rw [hc1, map_one] at hc
          change (1 : CoprodInt ↥C) = (e * gen)⁻¹ * (f * gen) at hc
          exact hne (mul_right_cancel (inv_mul_eq_one.1 hc.symm))
        · simp [turn, headElt, tailElt, φ, map_mul, map_inv] at h₁ heq
          rw [heq] at h₁
          have h₂ := congrArg Coprod.snd h₁
          simp at h₂
  have h₁ := hwalk _ _ _ ((tree ↥C).path_walk (vertex 1) (vertex x))
  have h₂ : vmap (vertex x) = vmap (vertex 1) :=
    congrArg vertex (show φ x = φ 1 by rw [hx, map_one])
  rw [h₂] at h₁
  have h₃ := FreeTree.eq_path h₁ (hred _ _ _ ((tree ↥C).path_walk _ _) ((tree ↥C).path_reduced _ _))
  rw [FreeTree.path_self, List.map_eq_nil_iff] at h₃
  have h₄ : vertex (1 : CoprodInt ↥C) = vertex x := by
    have := (tree ↥C).path_walk (vertex 1) (vertex x)
    rwa [h₃] at this
  obtain ⟨c, hc⟩ := QuotientGroup.eq.1 h₄
  rw [inv_one, one_mul] at hc
  rw [← hc] at hx
  have : c = 1 := Subtype.ext (by simpa [φ] using congrArg Coprod.fst hx)
  rw [← hc, this, map_one]

/-- The generators of `C * ⟨t⟩`. -/
theorem closure_gen_inl_eq_range (C : Subgroup A) :
    Subgroup.closure (insert gen ((Coprod.inl : A → CoprodInt A) '' C)) =
      (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro _ (rfl | ⟨c, hc, rfl⟩)
    exacts [⟨gen, rfl⟩, ⟨Coprod.inl ⟨c, hc⟩, rfl⟩]
  · rintro _ ⟨z, rfl⟩
    induction z using Coprod.induction_on with
    | inl c => exact Subgroup.subset_closure (Set.mem_insert_of_mem _ ⟨c, c.2, rfl⟩)
    | inr m =>
      rw [Coprod.map_apply_inr, show (Coprod.inr (MonoidHom.id _ m) : CoprodInt A) = gen ^ m.toAdd
        by rw [← map_zpow, ← ofAdd_zsmul]; simp]
      exact zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb

/-- The edges between the base vertex and its image under an element of `C * ⟨t⟩` lie in it. -/
theorem mem_range_of_mem_path (C : Subgroup A) {u : CoprodInt A}
    (hu : u ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range) :
    ∀ e ∈ ((tree A).path (vertex 1) (vertex u)).map Prod.fst,
      e ∈ (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ))).range := by
  intro e he
  rw [← closure_gen_inl_eq_range] at hu ⊢
  obtain ⟨l, hl, hlD⟩ := exists_walk_of_mem_closure _
    (by rintro s (rfl | ⟨c, -, rfl⟩); exacts [.inl rfl, .inr ⟨c, rfl⟩]) hu
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 (FreeTree.mem_of_mem_path hl he)
  exact hlD s hs

/-- **A weak spelling theorem.**  If a cyclically reduced word has a letter outside `C` then
`C * ⟨t⟩` embeds in the quotient by the normal closure of a proper power of it. -/
theorem injective_map_mk (hA : IsLocallyIndicable A) (C : Subgroup A) {L : List (Bool × A)}
    (hL : L.IsChain NoPinch) (hwrap : ∀ hne : L ≠ [], NoPinch (L.getLast hne) (L.head hne))
    (hout : ∃ s ∈ L, s.2 ∉ C) {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective ((QuotientGroup.mk' (Subgroup.normalClosure {(L.map letter).prod ^ n})).comp
      (Coprod.map C.subtype (MonoidHom.id (Multiplicative ℤ)))) := by
  set w := (L.map letter).prod with hw
  refine (injective_iff_map_eq_one _).2 fun x hx => ?_
  have hxN : Coprod.map C.subtype (MonoidHom.id _) x ∈ Subgroup.normalClosure {w ^ n} :=
    (QuotientGroup.eq_one_iff _).1 hx
  refine map_subtype_injective C ?_
  rw [map_one]
  set u := Coprod.map C.subtype (MonoidHom.id _) x
  by_contra hu1
  -- The subgroup generated by `C` and the generator.
  set S : Set (CoprodInt A) := insert gen ((Coprod.inl : A → CoprodInt A) '' C)
  have hfst : ∀ g ∈ Subgroup.closure S, Coprod.fst g ∈ C := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | ⟨c, hc, rfl⟩
      · simp
      · simpa using hc
    | one => simp
    | mul a b _ _ iha ihb => rw [map_mul]; exact mul_mem iha ihb
    | inv a _ iha => rw [map_inv]; exact inv_mem iha
  have hpath : ∀ e ∈ ((tree A).path (vertex 1) (vertex u)).map Prod.fst,
      e ∈ Subgroup.closure S := fun e he => by
    rw [closure_gen_inl_eq_range]
    exact mem_range_of_mem_path C ⟨x, rfl⟩ e he
  -- The axis of the word and its root.
  obtain ⟨s₀, hs₀, hs₀C⟩ := hout
  have hLne : L ≠ [] := List.ne_nil_of_mem hs₀
  have hne : letterDarts 1 L ≠ [] := by
    simpa [← List.length_eq_zero_iff, length_letterDarts] using hLne
  have hwalk := isEdgeWalk_letterDarts 1 L
  rw [one_mul, ← hw, show vertex w = w • vertex (1 : CoprodInt A) by
    simp [MulAction.Quotient.smul_mk]] at hwalk
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hLne
  obtain ⟨Ax, hper, hdart⟩ := (tree A).exists_axis_of_walk hwalk
    (isReducedWalk_letterDarts 1 hL) hne (by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]
      obtain ⟨m, hm⟩ : ∃ m, L.length = m + 1 := ⟨L.length - 1, by omega⟩
      have ht₀ := (tailElt_getElem 1 L 0 hlen).1
      have htl := tailElt_getElem 1 L m (by omega)
      simp only [length_letterDarts, hm, add_tsub_cancel_right]
      intro he
      have hwm : w = ((L.take m).map letter).prod * letter L[m] := by
        have hsplit : L = L.take m ++ [L[m]] := by
          rw [← List.take_succ_eq_append_getElem (by omega), ← hm, List.take_length]
        have h := congrArg (fun l => (l.map letter).prod) hsplit
        simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton] at h
        rw [hw]
        exact h
      have hfirst : ∀ (g : CoprodInt A) (L : List (Bool × A)) (h : 0 < L.length),
          ((letterDarts g L)[0]'(by rwa [length_letterDarts])).1 =
            if (L[0]).1 then g else g * gen⁻¹ := by
        intro g L h
        cases L with
        | nil => simp at h
        | cons s L => simp [letterDarts]
      have hlast : ((letterDarts 1 L)[m]'(by rw [length_letterDarts]; omega)).1 =
          if (L[m]).1 then ((L.take m).map letter).prod
            else ((L.take m).map letter).prod * gen⁻¹ := by
        have h := htl.1
        have hb : ((letterDarts 1 L)[m]'(by rw [length_letterDarts]; omega)).2 = (L[m]).1 := by
          have : ∀ (g : CoprodInt A) (L : List (Bool × A)) (j : ℕ) (hj : j < L.length),
              ((letterDarts g L)[j]'(by rwa [length_letterDarts])).2 = (L[j]).1 := by
            intro g L
            induction L generalizing g with
            | nil => intro j hj; simp at hj
            | cons s L ih =>
              intro j hj
              cases j with
              | zero => rfl
              | succ j => exact ih _ j (by simpa using hj)
          exact this 1 L m (by omega)
        rw [tailElt, hb, one_mul] at h
        cases hc : (L[m]).1
        · rw [hc, if_neg Bool.false_ne_true] at h
          rw [if_neg Bool.false_ne_true, ← h]; group
        · rw [hc, if_pos rfl] at h
          rw [if_pos rfl, h]
      rw [hfirst 1 L hlen, hlast] at he
      refine edge_ne_of_noPinch (g := ((L.take m).map letter).prod) (s := L[m]) (s' := L[0])
        (by simpa [List.head_eq_getElem, List.getLast_eq_getElem, hm] using hwrap hLne) ?_
      rw [← hwm, ← he]
      cases (L[0]).1 <;> simp)
  rw [length_letterDarts] at hper
  obtain ⟨r, B, k, hk, hwr, hBdart, hB⟩ := Ax.exists_primitive
  have hspelt := B.isSpelt_path hB (stabilizer_isLocallyIndicable hA)
    (n := k * n) (by nlinarith) (u := u)
    (by rw [pow_mul, ← hwr]; exact hxN) hu1 (vertex 1)
  rw [show u • vertex (1 : CoprodInt A) = vertex u by simp [MulAction.Quotient.smul_mk]] at hspelt
  obtain ⟨y, i, hyi⟩ := hspelt
  have hedge : ∀ j, i ≤ j → j < i + ((B.period + 1 : ℕ) : ℤ) →
      y * (B.dart j).1 ∈ Subgroup.closure S := fun j h₁ h₂ => by
    refine hpath _ ?_
    have hmem : y * (B.dart j).1 ∈
        ((B.segment i ((k * n - 1) * B.period + 1)).map (moveDart y)).map Prod.fst :=
      List.mem_map.2 ⟨_, List.mem_map_of_mem (B.mem_segment h₁ (h₂.trans_le (add_le_add_right
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by
          have := Nat.mul_le_mul hk hn
          omega)) 1)) i))), rfl⟩
    rcases hyi with h | h
    · exact (h.map Prod.fst).subset hmem
    · refine (h.map Prod.fst).subset ?_
      simpa [List.map_reverse, List.map_map, Function.comp_def] using hmem
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hs₀
  apply hs₀C
  -- The turn after the letter outside `C`.
  have hturn : turn (B.dart j) (B.dart (j + 1)) = Coprod.inl (L[j]).2 := by
    rw [hBdart]
    obtain ⟨ht, hh⟩ := tailElt_getElem 1 L j hj
    have hnext : tailElt (Ax.dart ((j : ℤ) + 1)) = ((L.take (j + 1)).map letter).prod := by
      by_cases hj' : j + 1 < L.length
      · rw [show (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
          hdart _ (by rwa [length_letterDarts]), (tailElt_getElem 1 L (j + 1) hj').1, one_mul]
      · have hL' : j + 1 = L.length := by omega
        have h := Ax.moveDart_dart 0
        rw [zero_add, hper, show (L.length : ℤ) = (j : ℤ) + 1 by rw [← hL']; push_cast; ring] at h
        rw [← h, hL', List.take_length, ← hw]
        have h₀ := hdart 0 (by rwa [length_letterDarts])
        rw [Nat.cast_zero] at h₀
        rw [h₀]
        have ht₀ := (tailElt_getElem 1 L 0 hlen).1
        simp only [List.take_zero, List.map_nil, List.prod_nil, mul_one] at ht₀
        revert ht₀
        generalize (letterDarts 1 L)[0]'(by rwa [length_letterDarts]) = d
        obtain ⟨e, b⟩ := d
        cases b <;> simp [tailElt, moveDart]
        intro ht₀
        rw [mul_assoc, ht₀, mul_one]
    rw [turn, hdart j (by rwa [length_letterDarts]), hh, hnext, one_mul,
      List.take_succ_eq_append_getElem hj, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, letter]
    group
  set j' : ℤ := i + ((j : ℤ) - i) % B.period
  have hj₁ : 0 ≤ ((j : ℤ) - i) % B.period := Int.emod_nonneg _ (by have := B.period_pos; omega)
  have hj₂ : ((j : ℤ) - i) % B.period < B.period :=
    Int.emod_lt_of_pos _ (by have := B.period_pos; omega)
  have hm : ∃ m : ℤ, (j : ℤ) = j' + m * B.period :=
    ⟨((j : ℤ) - i) / B.period, by
      have := Int.emod_add_mul_ediv ((j : ℤ) - i) (B.period : ℤ)
      simp only [j']
      linarith⟩
  obtain ⟨m, hm⟩ := hm
  have hsame : turn (B.dart j') (B.dart (j' + 1)) = Coprod.inl (L[j]).2 := by
    rw [← hturn, hm, ← B.translates_zpow m j',
      show j' + m * B.period + 1 = (j' + 1) + m * B.period by ring, ← B.translates_zpow m (j' + 1),
      turn_moveDart]
  have hD : Coprod.inl (L[j]).2 ∈ Subgroup.closure S := by
    rw [← hsame, ← turn_moveDart y]
    have h₁ := hedge j' (by omega) (by push_cast; omega)
    have h₂ := hedge (j' + 1) (by omega) (by push_cast; omega)
    have hg : (gen : CoprodInt A) ∈ Subgroup.closure S := Subgroup.subset_closure (Set.mem_insert _ _)
    refine mul_mem (inv_mem ?_) ?_
    · rw [headElt]; split
      exacts [mul_mem h₁ hg, h₁]
    · rw [tailElt]; split
      exacts [h₂, mul_mem h₂ hg]
  simpa using hfst _ hD

end CoprodInt

end TreeSpelling
