import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.GlueFuse
import Canon.Lemmas.LMO.Graft

/-!
# Gluing legs: renaming the legs, and a fork grafted at either of two glued legs

Two facts about the contraction of the legs of uni-trivalent graphs along an involution, which
are the gluing steps in the proof that the formula of Le, Murakami and Ohtsuki for the map `ι_n`
respects the four-term relations.

* The contraction commutes with renaming the legs along a bijection that carries one involution
  to the other (`Jacobi.Space.contract_relabelLegs`).
* If the involution glues the leg `x₁` to the leg `x₂`, then grafting a fork at `x₁` and then
  gluing, and grafting a fork at `x₂` and then gluing, give opposite elements
  (`Jacobi.Space.contract_graft_add`): the two glued graphs differ by the exchange of two
  half-edges at the new vertex.

The chains of glued edges are handled through the relation `Jacobi.Diagram.Joined`: two
half-edges are joined when one is reached from the other by passing to the other half of an edge
or to the glued leg, any number of times. The far end of the chain from a half-edge `x` that is
not a glued leg is the only half-edge other than `x`, not a glued leg, that is joined to `x`
(`Jacobi.Diagram.glueEnd_eq_of_joined`).
-/

noncomputable section

namespace Jacobi

namespace Diagram

open Function

section joined

variable {V L : Type*}

/-- Two half-edges of a graph are joined, for a matching `m` of the legs, when one is reached
from the other by steps of two kinds, in either direction: from a half-edge to the other half of
its edge, and from a leg `l` to the leg `m l`. -/
def Joined (D : Diagram V L) (m : L → L) : HalfEdge V L → HalfEdge V L → Prop :=
  Relation.EqvGen fun z z' => z' = D.pair z ∨ z' = legMap m z

theorem Joined.refl (D : Diagram V L) (m : L → L) (z : HalfEdge V L) : D.Joined m z z :=
  Relation.EqvGen.refl z

theorem Joined.symm {D : Diagram V L} {m : L → L} {a b : HalfEdge V L} (h : D.Joined m a b) :
    D.Joined m b a :=
  Relation.EqvGen.symm a b h

theorem Joined.trans {D : Diagram V L} {m : L → L} {a b c : HalfEdge V L} (h : D.Joined m a b)
    (h' : D.Joined m b c) : D.Joined m a c :=
  Relation.EqvGen.trans a b c h h'

/-- A half-edge is joined to the other half of its edge. -/
theorem Joined.pair (D : Diagram V L) (m : L → L) (z : HalfEdge V L) :
    D.Joined m z (D.pair z) :=
  Relation.EqvGen.rel z _ (Or.inl rfl)

/-- A leg is joined to the leg it is glued to. -/
theorem Joined.legMap (D : Diagram V L) (m : L → L) (z : HalfEdge V L) :
    D.Joined m z (legMap m z) :=
  Relation.EqvGen.rel z _ (Or.inr rfl)

/-- If a half-edge is the other half of the edge of a second one, the two are joined. -/
theorem Joined.of_pair_eq {D : Diagram V L} {m : L → L} {a b : HalfEdge V L}
    (h : D.pair a = b) : D.Joined m a b :=
  h ▸ Joined.pair D m a

variable [DecidableEq V] [DecidableEq L]

/-- Every half-edge on a chain of glued edges is joined to the start of the chain. -/
theorem joined_chase (D : Diagram V L) (m : L → L) (n : ℕ) (y : HalfEdge V L) :
    D.Joined m y (D.chase m n y) := by
  induction n generalizing y with
  | zero => exact Joined.refl D m y
  | succ n ih =>
    by_cases hy : Diagram.legMap m y = y
    · rw [D.chase_of_fixed m _ hy]
      exact Joined.refl D m y
    · rw [D.chase_succ_of_ne m n hy]
      exact ((Joined.legMap D m y).trans (Joined.pair D m _)).trans (ih _)

variable [Fintype L] [Finite V]

/-- For an involution `m` of the legs: if `x` and `y` are two different half-edges, neither of
them a glued leg, and they are joined, then `y` is the far end of the chain of glued edges that
starts at `x`. -/
theorem glueEnd_eq_of_joined (D : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    {x y : HalfEdge V L} (hx : Diagram.legMap m x = x) (hy : Diagram.legMap m y = y)
    (hxy : y ≠ x) (h : D.Joined m x y) : D.glueEnd m x = y := by
  set γ : Equiv.Perm (HalfEdge V L) :=
    Function.Involutive.toPerm (Diagram.legMap m) (legMap_legMap hm) with hγdef
  have hγ : ∀ z, γ z = Diagram.legMap m z := fun z => rfl
  have hγγ : ∀ z, γ (γ z) = z := fun z => legMap_legMap hm z
  have hxγ : γ x = x := hx
  have step1 : ∀ a, (D.pair * γ).SameCycle x a → (D.pair * γ).SameCycle x (D.pair a) := by
    rintro a ⟨i, rfl⟩
    refine ⟨1 + -i, ?_⟩
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      ← HalfTurn.gamma_zpow_apply D.pair_pair hγγ hxγ i, hγγ]
  have step2 : ∀ a, (D.pair * γ).SameCycle x a → (D.pair * γ).SameCycle x (γ a) := by
    rintro a ⟨i, rfl⟩
    exact ⟨-i, (HalfTurn.gamma_zpow_apply D.pair_pair hγγ hxγ i).symm⟩
  have hcyc : ∀ a b, D.Joined m a b →
      ((D.pair * γ).SameCycle x a ↔ (D.pair * γ).SameCycle x b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact ⟨step1 a, fun h => by simpa using step1 _ h⟩
      · exact ⟨step2 a, fun h => by
          have := step2 _ h
          rwa [hγ, legMap_legMap hm] at this⟩
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hxy' : (D.pair * γ).SameCycle x y := (hcyc x y h).1 (Equiv.Perm.SameCycle.refl _ _)
  rcases HalfTurn.eq_or_eq_halfTurn D.pair_pair hγγ D.pair_ne hxγ hy hxy' with h1 | h1
  · exact absurd h1 hxy
  · rw [D.glueEnd_eq_halfTurn hγ hm hx, h1]

/-- Two graphs on the same half-edges have the same chains of glued edges, as soon as the steps
of the chains of the second graph lead, after a map `φ` of the half-edges that fixes all
half-edges other than glued legs, to joined half-edges of the first graph. -/
theorem glueEnd_eq_of_forall_joined (E E' : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    (φ : HalfEdge V L → HalfEdge V L) (hφ : ∀ z, Diagram.legMap m z = z → φ z = z)
    (h1 : ∀ z, E.Joined m (φ z) (φ (E'.pair z)))
    (h2 : ∀ z, E.Joined m (φ z) (φ (Diagram.legMap m z)))
    {x : HalfEdge V L} (hx : Diagram.legMap m x = x) : E.glueEnd m x = E'.glueEnd m x := by
  obtain ⟨hy, -, hne⟩ := E'.glueValid_of_involutive hm x hx
  have hj : E'.Joined m x (E'.glueEnd m x) :=
    (Joined.pair E' m x).trans (joined_chase E' m _ _)
  have hmap : ∀ a b, E'.Joined m a b → E.Joined m (φ a) (φ b) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      rcases hab with rfl | rfl
      · exact h1 a
      · exact h2 a
    | refl a => exact Joined.refl E m _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  have hj' := hmap _ _ hj
  rw [hφ x hx, hφ _ hy] at hj'
  exact E.glueEnd_eq_of_joined hm hx hy hne hj'

/-- Under the hypotheses of `glueEnd_eq_of_forall_joined` the two glued graphs are equal. -/
theorem glue_eq_of_forall_joined (E E' : Diagram V L) {m : L → L} (hm : ∀ l, m (m l) = l)
    (φ : HalfEdge V L → HalfEdge V L) (hφ : ∀ z, Diagram.legMap m z = z → φ z = z)
    (h1 : ∀ z, E.Joined m (φ z) (φ (E'.pair z)))
    (h2 : ∀ z, E.Joined m (φ z) (φ (Diagram.legMap m z))) :
    E.glue m (E.glueValid_of_involutive hm) = E'.glue m (E'.glueValid_of_involutive hm) := by
  ext x
  apply glueIncl_injective m
  rw [glueIncl_glue_pair, glueIncl_glue_pair]
  exact glueEnd_eq_of_forall_joined E E' hm φ hφ h1 h2 (legMap_glueIncl m x)

end joined

section noEnd

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- The chain of glued edges from the half-edge `y` never ends: it runs round a closed circle
without trivalent vertices. -/
def NoEnd (D : Diagram V L) (m : L → L) (y : HalfEdge V L) : Prop :=
  ∀ n, Diagram.legMap m (D.chase m n y) ≠ D.chase m n y

theorem NoEnd.ne {D : Diagram V L} {m : L → L} {y : HalfEdge V L} (h : D.NoEnd m y) :
    Diagram.legMap m y ≠ y :=
  h 0

/-- A chain that never ends does not end after its first step. -/
theorem NoEnd.next {D : Diagram V L} {m : L → L} {y : HalfEdge V L} (h : D.NoEnd m y) :
    D.NoEnd m (D.pair (Diagram.legMap m y)) := fun n => by
  have := h (n + 1)
  rwa [D.chase_succ_of_ne m n h.ne] at this

/-- A chain that never ends starts at a leg. -/
theorem NoEnd.exists_leg {D : Diagram V L} {m : L → L} {y : HalfEdge V L} (h : D.NoEnd m y) :
    ∃ l, y = Sum.inr l := by
  rcases y with a | l
  · exact absurd (legMap_inl m a) (h 0)
  · exact ⟨l, rfl⟩

/-- A chain ends, if it ends at all, after at most as many steps as there are legs. -/
theorem noEnd_iff [Fintype L] (D : Diagram V L) {m : L → L} (hm : Function.Injective m)
    (y : HalfEdge V L) :
    D.NoEnd m y ↔ Diagram.legMap m (D.chase m (Fintype.card L) y) ≠
      D.chase m (Fintype.card L) y :=
  ⟨fun h => h _, fun h n hn => h (D.chase_card_fixed_of_exists hm y ⟨n, hn⟩)⟩

/-- For an involution of the legs, the chain from the other half of the edge of a half-edge
that is not a glued leg ends. -/
theorem not_noEnd_pair [Fintype L] [Finite V] (D : Diagram V L) {m : L → L}
    (hm : ∀ l, m (m l) = l) {x : HalfEdge V L} (hx : Diagram.legMap m x = x) :
    ¬ D.NoEnd m (D.pair x) := fun h =>
  h (Fintype.card L) (D.glueValid_of_involutive hm x hx).1

/-- Two graphs that have the same edges at the legs glued to the legs of the closed circles of
the first one have the same chains along these circles. -/
theorem NoEnd.iterate_eq {E E' : Diagram V L} {m : L → L}
    (h : ∀ l, E.NoEnd m (Sum.inr l) → E'.pair (Sum.inr (m l)) = E.pair (Sum.inr (m l)))
    {y : HalfEdge V L} (hy : E.NoEnd m y) (n : ℕ) :
    (fun z => E'.pair (Diagram.legMap m z))^[n] y =
        (fun z => E.pair (Diagram.legMap m z))^[n] y ∧
      E'.chase m n y = E.chase m n y := by
  induction n generalizing y with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨l, rfl⟩ := hy.exists_leg
    have hstep : E'.pair (Diagram.legMap m (Sum.inr l)) = E.pair (Diagram.legMap m (Sum.inr l)) :=
      h l hy
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep]
      exact (ih hy.next).1
    · rw [E'.chase_succ_of_ne m n hy.ne, E.chase_succ_of_ne m n hy.ne, hstep]
      exact (ih hy.next).2

theorem NoEnd.congr {E E' : Diagram V L} {m : L → L}
    (h : ∀ l, E.NoEnd m (Sum.inr l) → E'.pair (Sum.inr (m l)) = E.pair (Sum.inr (m l)))
    {y : HalfEdge V L} (hy : E.NoEnd m y) : E'.NoEnd m y := fun n => by
  rw [(NoEnd.iterate_eq h hy n).2]
  exact hy n

/-- Two graphs on the same half-edges that have the same edges at the legs glued to the legs of
their closed circles have the same number of closed circles. -/
theorem glueLoops_congr [Fintype L] (E E' : Diagram V L) {m : L → L}
    (hm : Function.Injective m)
    (h : ∀ l, E.NoEnd m (Sum.inr l) → E'.pair (Sum.inr (m l)) = E.pair (Sum.inr (m l)))
    (h' : ∀ l, E'.NoEnd m (Sum.inr l) → E.pair (Sum.inr (m l)) = E'.pair (Sum.inr (m l))) :
    E.glueLoops m = E'.glueLoops m := by
  unfold glueLoops
  have hset : (Finset.univ.filter fun l : L =>
      Diagram.legMap m (E.chase m (Fintype.card L) (Sum.inr l)) ≠
        E.chase m (Fintype.card L) (Sum.inr l)) =
      Finset.univ.filter fun l : L =>
        Diagram.legMap m (E'.chase m (Fintype.card L) (Sum.inr l)) ≠
          E'.chase m (Fintype.card L) (Sum.inr l) := by
    refine Finset.filter_congr fun l _ => ?_
    rw [← noEnd_iff E hm, ← noEnd_iff E' hm]
    exact ⟨NoEnd.congr h, NoEnd.congr h'⟩
  rw [← hset]
  congr 1
  refine Finset.image_congr fun l hl => ?_
  have hl' : E.NoEnd m (Sum.inr l) := (noEnd_iff E hm _).2 (Finset.mem_filter.1 hl).2
  have key : ∀ i, (fun z => E'.pair (Diagram.legMap m z))^[i] (Sum.inr l) =
      (fun z => E.pair (Diagram.legMap m z))^[i] (Sum.inr l) :=
    fun i => (NoEnd.iterate_eq h hl' i).1
  simp only [chainLegs, key]

end noEnd

section relabelLegs

variable {V L M : Type*} [DecidableEq V] [DecidableEq L] [DecidableEq M] [Fintype L] [Fintype M]

/-- Gluing commutes with renaming the legs along a bijection that carries the matching of the
legs to the matching of their new names. -/
theorem glue_relabelLegs (D : Diagram V L) (e : L ≃ M) {m : L → L} {m' : M → M}
    (hcomm : ∀ l, m' (e l) = e (m l)) (h : D.GlueValid m)
    (h' : (D.relabelLegs e).GlueValid m') :
    (D.relabelLegs e).glue m' h' =
      (D.glue m h).relabelLegs (e.subtypeEquiv (fixed_iff_of_comm e hcomm)) := by
  have key := glue_map (m := m) (m' := m') (legEquiv V e)
    (legMap_sumCongr (Equiv.refl _) e hcomm) D (Fintype.card_congr e) h h'
  rw [show glueEquiv (legEquiv V e) (legMap_sumCongr (Equiv.refl _) e hcomm) =
    Equiv.sumCongr (Equiv.refl _) (e.subtypeEquiv (fixed_iff_of_comm e hcomm)) from
      glueEquiv_sumCongr (Equiv.refl _) e hcomm] at key
  exact key

/-- Renaming the legs along a bijection that carries the matching of the legs to the matching
of their new names does not change the number of closed circles that arise in the gluing. -/
theorem glueLoops_relabelLegs (D : Diagram V L) (e : L ≃ M) {m : L → L} {m' : M → M}
    (hcomm : ∀ l, m' (e l) = e (m l)) :
    (D.relabelLegs e).glueLoops m' = D.glueLoops m := by
  have hg : ∀ x, Diagram.legMap m' (legEquiv V e x) = legEquiv V e (Diagram.legMap m x) :=
    legMap_sumCongr (Equiv.refl _) e hcomm
  have hcard : Fintype.card L = Fintype.card M := Fintype.card_congr e
  have hiter : ∀ (i : ℕ) (y : HalfEdge V L),
      (fun z => (D.relabelLegs e).pair (Diagram.legMap m' z))^[i] (legEquiv V e y) =
        legEquiv V e ((fun z => D.pair (Diagram.legMap m z))^[i] y) := by
    intro i
    induction i with
    | zero => intro y; rfl
    | succ i ih =>
      intro y
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hg, relabelLegs,
        map_pair_apply]
      exact ih _
  have hS : (Finset.univ.filter fun l' : M =>
      Diagram.legMap m' ((D.relabelLegs e).chase m' (Fintype.card M) (Sum.inr l')) ≠
        (D.relabelLegs e).chase m' (Fintype.card M) (Sum.inr l')) =
      (Finset.univ.filter fun l : L =>
        Diagram.legMap m (D.chase m (Fintype.card L) (Sum.inr l)) ≠
          D.chase m (Fintype.card L) (Sum.inr l)).map e.toEmbedding := by
    ext l'
    obtain ⟨l, rfl⟩ := e.surjective l'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply]
    rw [← hcard, show (Sum.inr (e l) : HalfEdge V M) = legEquiv V e (Sum.inr l) from rfl,
      relabelLegs, D.chase_map (legEquiv V e) hg, hg, Ne, (legEquiv V e).injective.eq_iff]
  have hC : ∀ l, (D.relabelLegs e).chainLegs m' (e l) = (D.chainLegs m l).map e.toEmbedding := by
    intro l
    ext l'
    obtain ⟨l₀, rfl⟩ := e.surjective l'
    simp only [chainLegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
      Equiv.symm_apply_apply, hcomm]
    rw [← hcard]
    have e1 : ∀ l₁ : L, (Sum.inr (e l₁) : HalfEdge V M) = legEquiv V e (Sum.inr l₁) :=
      fun _ => rfl
    simp only [e1, hiter, (legEquiv V e).injective.eq_iff]
  unfold glueLoops
  rw [hS, Finset.map_eq_image, Finset.image_image,
    show (D.relabelLegs e).chainLegs m' ∘ ⇑e.toEmbedding =
      Finset.map e.toEmbedding ∘ D.chainLegs m from funext hC,
    ← Finset.image_image, Finset.card_image_of_injective _ (Finset.map_injective _)]

end relabelLegs

section graft

variable {V L : Type*} [DecidableEq V] [DecidableEq L]

/-- In the grafted graph the half-edge `2` of the new vertex is joined to the leg `x`. -/
theorem graft_pair_vertex_two (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inl (Sum.inr (), 2)) = Sum.inr (Sum.inl x) := by
  rw [← graft_pair_leg D x, pair_pair]

/-- In the grafted graph the half-edge `1` of the new vertex is joined to the new leg. -/
theorem graft_pair_vertex_one (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inl (Sum.inr (), 1)) = Sum.inr (Sum.inr ()) := by
  rw [← graft_pair_new D x, pair_pair]

/-- In the grafted graph the half-edge that was joined to the leg `x` is joined to the
half-edge `0` of the new vertex. -/
theorem graft_pair_partner (D : Diagram V L) (x : L) {y : HalfEdge V L}
    (hy : D.pair y = Sum.inr x) :
    (D.graft x).pair (sumEquiv V Unit L Unit (Sum.inl y)) = Sum.inl (Sum.inr (), 0) := by
  have hy' : y = D.pair (Sum.inr x) := by rw [← hy, pair_pair]
  rw [hy', ← graft_pair_base D x, pair_pair]

omit [DecidableEq V] [DecidableEq L] in
/-- An old half-edge is not a half-edge of the new vertex. -/
theorem sumEquiv_inl_ne_vertex (y : HalfEdge V L) (i : Fin 3) :
    sumEquiv V Unit L Unit (Sum.inl y) ≠ Sum.inl (Sum.inr (), i) := by
  rcases y with ⟨v, j⟩ | l
  · rw [sumEquiv_inl_inl]
    simp
  · rw [sumEquiv_inl_inr]
    simp

omit [DecidableEq V] [DecidableEq L] in
/-- An old half-edge is the old leg `x` of the grafted graph exactly when it is the leg `x`. -/
theorem sumEquiv_inl_eq_leg_iff (y : HalfEdge V L) (x : L) :
    sumEquiv V Unit L Unit (Sum.inl y) = Sum.inr (Sum.inl x) ↔ y = Sum.inr x := by
  rw [← sumEquiv_inl_inr (V := V) (W := Unit) (M := Unit) x,
    (sumEquiv V Unit L Unit).injective.eq_iff, Sum.inl.injEq]

/-- The map of the half-edges of a grafted graph that sends the old legs `x₁` and `x₂` to the
half-edge `0` of the new vertex and leaves the other half-edges in place. -/
def graftFold (V : Type*) {L : Type*} [DecidableEq V] [DecidableEq L] (x₁ x₂ : L)
    (z : HalfEdge (V ⊕ Unit) (L ⊕ Unit)) : HalfEdge (V ⊕ Unit) (L ⊕ Unit) :=
  if z = Sum.inr (Sum.inl x₁) ∨ z = Sum.inr (Sum.inl x₂) then Sum.inl (Sum.inr (), 0) else z

theorem graftFold_left (x₁ x₂ : L) :
    graftFold V x₁ x₂ (Sum.inr (Sum.inl x₁)) = Sum.inl (Sum.inr (), 0) :=
  if_pos (Or.inl rfl)

theorem graftFold_right (x₁ x₂ : L) :
    graftFold V x₁ x₂ (Sum.inr (Sum.inl x₂)) = Sum.inl (Sum.inr (), 0) :=
  if_pos (Or.inr rfl)

theorem graftFold_of_ne {x₁ x₂ : L} {z : HalfEdge (V ⊕ Unit) (L ⊕ Unit)}
    (h1 : z ≠ Sum.inr (Sum.inl x₁)) (h2 : z ≠ Sum.inr (Sum.inl x₂)) :
    graftFold V x₁ x₂ z = z :=
  if_neg (not_or.mpr ⟨h1, h2⟩)

theorem graftFold_vertex (x₁ x₂ : L) (i : Fin 3) :
    graftFold V x₁ x₂ (Sum.inl (Sum.inr (), i)) = Sum.inl (Sum.inr (), i) :=
  graftFold_of_ne (by simp) (by simp)

theorem graftFold_leg (x₁ x₂ : L) :
    graftFold V x₁ x₂ (Sum.inr (Sum.inr ())) = Sum.inr (Sum.inr ()) :=
  graftFold_of_ne (by simp) (by simp)

theorem graftFold_old {x₁ x₂ : L} {y : HalfEdge V L} (h1 : y ≠ Sum.inr x₁)
    (h2 : y ≠ Sum.inr x₂) :
    graftFold V x₁ x₂ (sumEquiv V Unit L Unit (Sum.inl y)) =
      sumEquiv V Unit L Unit (Sum.inl y) :=
  graftFold_of_ne (fun h => h1 ((sumEquiv_inl_eq_leg_iff y x₁).1 h))
    (fun h => h2 ((sumEquiv_inl_eq_leg_iff y x₂).1 h))

variable [Fintype L] [Finite V]

/-- If the involution `m` glues the legs `x₁` and `x₂`, then gluing the graph with a fork grafted
at `x₁` gives the same graph as gluing the graph with a fork grafted at `x₂` in which the
half-edges `0` and `2` of the new vertex have exchanged their partners. -/
theorem glue_graft_eq (D : Diagram V L) {m : L ⊕ Unit → L ⊕ Unit} (hm : ∀ l, m (m l) = l)
    {x₁ x₂ : L} (hne : x₁ ≠ x₂) (hx : m (Sum.inl x₁) = Sum.inl x₂) :
    (D.graft x₁).glue m ((D.graft x₁).glueValid_of_involutive hm) =
      ((D.graft x₂).conj (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2)))).glue m
        (glueValid_of_involutive _ hm) := by
  have hx' : m (Sum.inl x₂) = Sum.inl x₁ := by rw [← hx, hm]
  have hne' : (Sum.inr x₁ : HalfEdge V L) ≠ Sum.inr x₂ := fun h => hne (Sum.inr_injective h)
  -- the two glued legs and the half-edge `2` of the new vertex lie on one chain
  have hX : (D.graft x₁).Joined m (Sum.inr (Sum.inl x₂)) (Sum.inl (Sum.inr (), 2)) := by
    have a : (D.graft x₁).Joined m (Sum.inr (Sum.inl x₁)) (Sum.inr (Sum.inl x₂)) := by
      have := Joined.legMap (D.graft x₁) m (Sum.inr (Sum.inl x₁))
      rwa [legMap_inr, hx] at this
    exact a.symm.trans (Joined.of_pair_eq (graft_pair_leg D x₁))
  have hτ : ∀ y : HalfEdge V L,
      Equiv.swap (Sum.inl (Sum.inr (), 0) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
        (Sum.inl (Sum.inr (), 2)) (sumEquiv V Unit L Unit (Sum.inl y)) =
        sumEquiv V Unit L Unit (Sum.inl y) := fun y =>
    Equiv.swap_apply_of_ne_of_ne (sumEquiv_inl_ne_vertex y 0) (sumEquiv_inl_ne_vertex y 2)
  have hτ1 : Equiv.swap (Sum.inl (Sum.inr (), 0) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
      (Sum.inl (Sum.inr (), 2)) (Sum.inl (Sum.inr (), 1)) = Sum.inl (Sum.inr (), 1) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hτN : Equiv.swap (Sum.inl (Sum.inr (), 0) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
      (Sum.inl (Sum.inr (), 2)) (Sum.inr (Sum.inr ())) = Sum.inr (Sum.inr ()) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  have hτX : Equiv.swap (Sum.inl (Sum.inr (), 0) : HalfEdge (V ⊕ Unit) (L ⊕ Unit))
      (Sum.inl (Sum.inr (), 2)) (Sum.inr (Sum.inl x₂)) = Sum.inr (Sum.inl x₂) :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  -- the steps of the second graph at the old half-edges
  have hold : ∀ y : HalfEdge V L, (D.graft x₁).Joined m
      (graftFold V x₁ x₂ (sumEquiv V Unit L Unit (Sum.inl y)))
      (graftFold V x₁ x₂ (((D.graft x₂).conj (Equiv.swap (Sum.inl (Sum.inr (), 0))
        (Sum.inl (Sum.inr (), 2)))).pair (sumEquiv V Unit L Unit (Sum.inl y)))) := by
    intro y
    rw [conj, map_pair, Equiv.symm_swap, hτ]
    by_cases hy2 : y = Sum.inr x₂
    · subst hy2
      rw [sumEquiv_inl_inr, graft_pair_leg, Equiv.swap_apply_right, graftFold_right,
        graftFold_vertex]
      exact Joined.refl _ _ _
    by_cases hp2 : D.pair y = Sum.inr x₂
    · rw [graft_pair_partner D x₂ hp2, Equiv.swap_apply_left, graftFold_vertex]
      by_cases hy1 : y = Sum.inr x₁
      · subst hy1
        rw [sumEquiv_inl_inr, graftFold_left]
        have hb : (D.graft x₁).pair (Sum.inl (Sum.inr (), 0)) = Sum.inr (Sum.inl x₂) := by
          rw [graft_pair_base, hp2, sumEquiv_inl_inr]
        exact (Joined.of_pair_eq hb).trans hX
      · rw [graftFold_old hy1 hy2]
        have hb : (D.graft x₁).pair (sumEquiv V Unit L Unit (Sum.inl y)) =
            Sum.inr (Sum.inl x₂) := by
          rw [graft_pair_of_ne D x₁ hy1 (by rw [hp2]; exact fun h => hne' h.symm), hp2,
            sumEquiv_inl_inr]
        exact (Joined.of_pair_eq hb).trans hX
    · rw [graft_pair_of_ne D x₂ hy2 hp2, hτ]
      by_cases hy1 : y = Sum.inr x₁
      · subst hy1
        rw [sumEquiv_inl_inr, graftFold_left, graftFold_old (D.pair_ne _) hp2]
        exact Joined.of_pair_eq (graft_pair_base D x₁)
      by_cases hp1 : D.pair y = Sum.inr x₁
      · rw [graftFold_old hy1 hy2, hp1, sumEquiv_inl_inr, graftFold_left]
        exact Joined.of_pair_eq (graft_pair_partner D x₁ hp1)
      · rw [graftFold_old hy1 hy2, graftFold_old hp1 hp2]
        exact Joined.of_pair_eq (graft_pair_of_ne D x₁ hy1 hp1)
  refine glue_eq_of_forall_joined _ _ hm (graftFold V x₁ x₂) ?_ ?_ ?_
  · intro z hz
    refine graftFold_of_ne ?_ ?_
    · rintro rfl
      rw [legMap_inr, hx] at hz
      exact hne (Sum.inl_injective (Sum.inr_injective hz)).symm
    · rintro rfl
      rw [legMap_inr, hx'] at hz
      exact hne (Sum.inl_injective (Sum.inr_injective hz))
  · intro z
    rcases z with ⟨v | u, i⟩ | l | u
    · exact hold (Sum.inl (v, i))
    · cases u
      rw [conj, map_pair, Equiv.symm_swap]
      fin_cases i
      · change (D.graft x₁).Joined m (graftFold V x₁ x₂ (Sum.inl (Sum.inr (), 0)))
          (graftFold V x₁ x₂ (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2))
            ((D.graft x₂).pair (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2))
              (Sum.inl (Sum.inr (), 0))))))
        rw [Equiv.swap_apply_left, graft_pair_vertex_two, hτX, graftFold_right, graftFold_vertex]
        exact Joined.refl _ _ _
      · change (D.graft x₁).Joined m (graftFold V x₁ x₂ (Sum.inl (Sum.inr (), 1)))
          (graftFold V x₁ x₂ (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2))
            ((D.graft x₂).pair (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2))
              (Sum.inl (Sum.inr (), 1))))))
        rw [hτ1, graft_pair_vertex_one, hτN, graftFold_vertex, graftFold_leg]
        exact Joined.of_pair_eq (graft_pair_vertex_one D x₁)
      · change (D.graft x₁).Joined m (graftFold V x₁ x₂ (Sum.inl (Sum.inr (), 2)))
          (graftFold V x₁ x₂ (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2))
            ((D.graft x₂).pair (Equiv.swap (Sum.inl (Sum.inr (), 0)) (Sum.inl (Sum.inr (), 2))
              (Sum.inl (Sum.inr (), 2))))))
        rw [Equiv.swap_apply_right, graft_pair_base, hτ, graftFold_vertex]
        by_cases hp : D.pair (Sum.inr x₂) = Sum.inr x₁
        · rw [hp, sumEquiv_inl_inr, graftFold_left]
          have hb : (D.graft x₁).pair (Sum.inr (Sum.inl x₂)) = Sum.inl (Sum.inr (), 0) :=
            graft_pair_partner D x₁ hp
          exact hX.symm.trans (Joined.of_pair_eq hb)
        · rw [graftFold_old hp (D.pair_ne _)]
          have hb : (D.graft x₁).pair (Sum.inr (Sum.inl x₂)) =
              sumEquiv V Unit L Unit (Sum.inl (D.pair (Sum.inr x₂))) :=
            graft_pair_of_ne D x₁ (fun h => hne' h.symm) hp
          exact hX.symm.trans (Joined.of_pair_eq hb)
    · exact hold (Sum.inr l)
    · cases u
      rw [conj, map_pair, Equiv.symm_swap, hτN, graft_pair_new, hτ1, graftFold_vertex,
        graftFold_leg]
      exact Joined.of_pair_eq (graft_pair_new D x₁)
  · intro z
    by_cases h1 : z = Sum.inr (Sum.inl x₁)
    · subst h1
      rw [legMap_inr, hx, graftFold_left, graftFold_right]
      exact Joined.refl _ _ _
    by_cases h2 : z = Sum.inr (Sum.inl x₂)
    · subst h2
      rw [legMap_inr, hx', graftFold_left, graftFold_right]
      exact Joined.refl _ _ _
    · have h3 : Diagram.legMap m z ≠ Sum.inr (Sum.inl x₁) := by
        intro h
        apply h2
        rw [← legMap_legMap hm z, h, legMap_inr, hx]
      have h4 : Diagram.legMap m z ≠ Sum.inr (Sum.inl x₂) := by
        intro h
        apply h1
        rw [← legMap_legMap hm z, h, legMap_inr, hx']
      rw [graftFold_of_ne h1 h2, graftFold_of_ne h3 h4]
      exact Joined.legMap _ _ _

/-- If the involution `m` glues the legs `x₁` and `x₂`, the legs glued to the legs on a closed
circle of the graph with a fork grafted at `x₁` carry the same edges in the graph with a fork
grafted at `x₂`. -/
theorem graft_pair_eq_of_noEnd (D : Diagram V L) {m : L ⊕ Unit → L ⊕ Unit}
    (hm : ∀ l, m (m l) = l) {x₁ x₂ : L} (hx : m (Sum.inl x₁) = Sum.inl x₂) (l : L ⊕ Unit)
    (h : (D.graft x₁).NoEnd m (Sum.inr l)) :
    (D.graft x₂).pair (Sum.inr (m l)) = (D.graft x₁).pair (Sum.inr (m l)) := by
  have hx' : m (Sum.inl x₂) = Sum.inl x₁ := by rw [← hx, hm]
  have h1 : (D.graft x₁).NoEnd m ((D.graft x₁).pair (Sum.inr (m l))) := h.next
  rcases hml : m l with l' | u
  · rw [hml] at h1
    by_cases e1 : l' = x₁
    · subst e1
      rw [graft_pair_leg] at h1
      exact absurd (legMap_inl m _) h1.ne
    by_cases e2 : l' = x₂
    · subst e2
      have hl : l = Sum.inl x₁ := by rw [← hx', ← hml, hm]
      subst hl
      have h2 := not_noEnd_pair (D.graft x₁) hm (x := Sum.inl (Sum.inr (), 2)) (legMap_inl m _)
      rw [graft_pair_vertex_two] at h2
      exact absurd h h2
    have e1' : (Sum.inr l' : HalfEdge V L) ≠ Sum.inr x₁ := fun h => e1 (Sum.inr_injective h)
    have e2' : (Sum.inr l' : HalfEdge V L) ≠ Sum.inr x₂ := fun h => e2 (Sum.inr_injective h)
    by_cases e3 : D.pair (Sum.inr l') = Sum.inr x₁
    · have h2 := graft_pair_partner D x₁ e3
      rw [sumEquiv_inl_inr] at h2
      rw [h2] at h1
      exact absurd (legMap_inl m _) h1.ne
    by_cases e4 : D.pair (Sum.inr l') = Sum.inr x₂
    · have h2 := graft_pair_of_ne D x₁ e1' e3
      rw [e4, sumEquiv_inl_inr, sumEquiv_inl_inr] at h2
      rw [h2] at h1
      have h3 := h1.next
      rw [legMap_inr, hx', graft_pair_leg] at h3
      exact absurd (legMap_inl m _) h3.ne
    · have a1 := graft_pair_of_ne D x₁ e1' e3
      have a2 := graft_pair_of_ne D x₂ e2' e4
      rw [sumEquiv_inl_inr] at a1 a2
      rw [a1, a2]
  · cases u
    rw [graft_pair_new, graft_pair_new]

/-- If the involution `m` glues the legs `x₁` and `x₂`, then gluing the graph with a fork grafted
at `x₁` and gluing the graph with a fork grafted at `x₂` give the same number of closed
circles. -/
theorem glueLoops_graft_eq (D : Diagram V L) {m : L ⊕ Unit → L ⊕ Unit} (hm : ∀ l, m (m l) = l)
    {x₁ x₂ : L} (hx : m (Sum.inl x₁) = Sum.inl x₂) :
    (D.graft x₁).glueLoops m = (D.graft x₂).glueLoops m := by
  have hx' : m (Sum.inl x₂) = Sum.inl x₁ := by rw [← hx, hm]
  have hinj : Function.Injective m := fun a b hab => by rw [← hm a, hab, hm]
  exact glueLoops_congr _ _ hinj (graft_pair_eq_of_noEnd D hm hx)
    (graft_pair_eq_of_noEnd D hm hx')

end graft

end Diagram

variable (R : Type*) [CommRing R] {L M : Type*} [DecidableEq L] [DecidableEq M] [Fintype L]
  [Fintype M]

/-- The contraction of the legs commutes with renaming the legs along a bijection `e` that
carries the involution of the legs to the involution of their new names: the legs that remain
are renamed by `e` as well. -/
theorem Space.contract_relabelLegs (δ : R) (e : L ≃ M) {m : L → L} {m' : M → M}
    (hm : ∀ l, m (m l) = l) (hm' : ∀ l, m' (m' l) = l) (h : ∀ l, m' (e l) = e (m l))
    (T : Space R L) :
    Space.contract R δ m' hm' (Space.relabelLegs R e T) =
      Space.relabelLegs R (e.subtypeEquiv (Diagram.fixed_iff_of_comm e h))
        (Space.contract R δ m hm T) := by
  have key : (Space.contract R δ m' hm').comp (Space.relabelLegs R e) =
      (Space.relabelLegs R (e.subtypeEquiv (Diagram.fixed_iff_of_comm e h))).comp
        (Space.contract R δ m hm) :=
    Space.hom_ext fun n D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.relabelLegs_of, Space.contract_of,
        Space.contract_of, map_smul, Space.relabelLegs_cls, Diagram.glueLoops_relabelLegs D e h,
        Diagram.glue_relabelLegs D e h]
  exact LinearMap.congr_fun key T

/-- If the involution `m` glues the leg `x₁` to the leg `x₂`, then the contraction of an element
with a fork grafted at `x₁` and the contraction of the same element with a fork grafted at `x₂`
add up to zero: the two glued graphs differ by the exchange of two half-edges at the new
vertex. -/
theorem Space.contract_graft_add {L : Type*} [DecidableEq L] [Fintype L] (δ : R)
    (m : L ⊕ Unit → L ⊕ Unit) (hm : ∀ l, m (m l) = l) {x₁ x₂ : L} (hne : x₁ ≠ x₂)
    (hx : m (Sum.inl x₁) = Sum.inl x₂) (T : Space R L) :
    Space.contract R δ m hm (Space.graft R x₁ T) +
      Space.contract R δ m hm (Space.graft R x₂ T) = 0 := by
  have key : (Space.contract R δ m hm).comp (Space.graft R x₁) +
      (Space.contract R δ m hm).comp (Space.graft R x₂) = 0 :=
    Space.hom_ext fun n D => by
      have hs : Equiv.swap (Sum.inl (Sum.inr (), 0) : HalfEdge (Fin n ⊕ Unit) (L ⊕ Unit))
          (Sum.inl (Sum.inr (), 2)) =
          Equiv.sumCongr (Equiv.swap (Sum.inr (), 0) (Sum.inr (), 2)) (Equiv.refl (L ⊕ Unit)) :=
        (Equiv.Perm.sumCongr_swap_refl _ _).symm
      have h2 : Space.contract R δ m hm ((D.graft x₂).cls R) =
          - Space.contract R δ m hm (((D.graft x₂).conj (Equiv.swap (Sum.inl (Sum.inr (), 0))
            (Sum.inl (Sum.inr (), 2)))).cls R) := by
        rw [Diagram.cls_swap_slots _ _ (by decide), map_neg, neg_neg]
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
        Space.graft_of, Space.graft_of, h2, Space.contract_cls, Space.contract_cls,
        Diagram.glue_graft_eq D hm hne hx, Diagram.glueLoops_graft_eq D hm hx]
      simp only [Diagram.conj, hs]
      rw [Diagram.glueLoops_map, add_neg_cancel]
  exact LinearMap.congr_fun key T

end Jacobi

end
