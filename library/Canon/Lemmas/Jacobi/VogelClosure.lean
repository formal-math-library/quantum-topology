import Canon.Lemmas.Jacobi.VogelElement
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.StateSumInsert
import Canon.Lemmas.Jacobi.TriangleSquare
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Closing the legs of an element of Vogel's `Λ`

Closing the three legs of an element of `Λ` by a new trivalent vertex commutes with the action of
`Λ` and identifies `Λ` with the span of the connected graphs without legs (Chmutov, Duzhin and
Mostovoy, Proposition 7.6.4). For surjectivity one needs, in a connected graph, a vertex without
a loop whose removal leaves the graph connected; a graph with a loop has class zero.

The weight system of the alternating tensor on three colours multiplies by `-1` when the triangle
acts.

## Main results

* `Jacobi.Lambda.closeMap_act_comm`: closing commutes with the action of `Λ`.
* `Jacobi.Lambda.closeMap_injective`: closing is injective on `Λ`.
* `Jacobi.Lambda.exists_closeMap_eq`: every element of the connected part of the space of graphs
  without legs is the closing of an element of `Λ`.
* `Jacobi.Lambda.closeMap_act_eq_sum`: the closing of a product in terms of two graphs
  representing the closings of the factors.
* `Jacobi.Lambda.epsilonWeight_T_mul`: the weight of a product with the triangle.
-/

noncomputable section

namespace Jacobi

open Equiv

namespace Diagram

variable {V : Type*} [DecidableEq V]

/-- Renaming the legs and closing is closing and permuting the half-edges at the new vertex. -/
theorem close_relabelLegs {Z : Type*} [DecidableEq Z] (U : Diagram Z (Fin 3))
    (σ : Perm (Fin 3)) :
    (U.relabelLegs σ).close = U.close.conj (slotPerm Empty none σ) := by
  rw [relabelLegs, close, close, conj, map_map, map_map]
  congr 1
  ext x
  rcases x with ⟨z, k⟩ | k
  · exact (slotPerm_inl_of_ne (by simp) σ k).symm
  · exact (slotPerm_inl_self (none : Option Z) σ k).symm

/-- Closing a graph opened at the vertex `v` gives the graph back, with `v` as the new vertex. -/
theorem openAt_close (D : Diagram V Empty) (v : V) :
    (D.openAt v).close = D.relabel (Equiv.optionSubtypeNe v).symm := by
  rw [openAt, close, relabel, map_map]
  congr 1
  ext x
  rcases x with ⟨u, k⟩ | e
  · by_cases h : u = v
    · subst h
      simp [closeEquiv, openEquiv, vertexEquiv_inl]
    · simp [closeEquiv, openEquiv, vertexEquiv_inl, h]
  · exact e.elim

/-- A connected graph without legs and without loops has a vertex whose removal leaves a connected
diagram with three legs. -/
theorem exists_openAt_connected [Finite V] (D : Diagram V Empty) (hD : D.Connected)
    (hloop : ∀ v i j, D.pair (Sum.inl (v, i)) ≠ Sum.inl (v, j)) :
    ∃ v, (D.openAt v).Connected := by
  let G : SimpleGraph V :=
    SimpleGraph.fromRel fun u w => ∃ i j, D.pair (Sum.inl (u, i)) = Sum.inl (w, j)
  have hlift : ∀ a b : V ⊕ Empty, D.Linked a b → ∀ u w, a = Sum.inl u → b = Sum.inl w →
      G.Reachable u w := by
    intro a b h
    induction h with
    | refl =>
      intro u w ha hb
      obtain rfl : u = w := Sum.inl_injective (ha.symm.trans hb)
      exact SimpleGraph.Reachable.refl u
    | @tail b c _ hbc ih =>
      intro u w ha hc
      obtain ⟨x, hx, hx'⟩ := hbc
      rcases b with t | e
      · refine (ih u t ha rfl).trans ?_
        rcases x with ⟨t', i⟩ | e
        · obtain rfl : t' = t := Sum.inl_injective hx
          rcases hp : D.pair (Sum.inl (t', i)) with ⟨w', j⟩ | e
          · rw [hp] at hx'
            obtain rfl : w' = w := Sum.inl_injective (hx'.trans hc)
            exact SimpleGraph.Adj.reachable
              ⟨fun h => hloop t' i j (h ▸ hp), Or.inl ⟨i, j, hp⟩⟩
          · exact e.elim
        · exact e.elim
      · exact e.elim
  have hne : Nonempty V := by
    obtain ⟨v | e⟩ := hD.1
    · exact ⟨v⟩
    · exact e.elim
  have hG : G.Connected :=
    ⟨fun u w => hlift _ _ (hD.2 (Sum.inl u) (Sum.inl w)) u w rfl rfl⟩
  obtain ⟨v, hv⟩ := hG.exists_preconnected_induce_compl_singleton_of_finite
  have hstep : ∀ (u w : ↥({v}ᶜ : Set V)), (G.induce {v}ᶜ).Reachable u w →
      (D.openAt v).Linked (Sum.inl ⟨u.1, u.2⟩) (Sum.inl ⟨w.1, w.2⟩) := by
    intro u w h
    induction (SimpleGraph.reachable_iff_reflTransGen u w).mp h with
    | refl => exact Linked.refl _ _
    | @tail b c _ hbc ih =>
      refine (ih ((SimpleGraph.reachable_iff_reflTransGen u b).mpr ‹_›)).trans ?_
      have key : ∀ (p q : ↥({v}ᶜ : Set V)) (i j : Fin 3),
          D.pair (Sum.inl (p.1, i)) = Sum.inl (q.1, j) →
            (D.openAt v).Linked (Sum.inl ⟨p.1, p.2⟩) (Sum.inl ⟨q.1, q.2⟩) := by
        intro p q i j hp
        have h1 := (D.openAt v).linked_pair (openEquiv v (Sum.inl (p.1, i)))
        rw [openAt, map_pair_apply, hp, openEquiv_of_ne p.2, openEquiv_of_ne q.2] at h1
        exact h1
      have hadj : G.Adj b.1 c.1 := hbc
      rcases (SimpleGraph.fromRel_adj _ _ _).mp hadj with ⟨-, ⟨i, j, h⟩ | ⟨i, j, h⟩⟩
      · exact key b c i j h
      · exact (key c b i j h).symm
  have hleg : ∀ k : Fin 3, ∃ u : {u : V // u ≠ v},
      (D.openAt v).Linked (Sum.inr k) (Sum.inl u) := by
    intro k
    rcases hp : D.pair (Sum.inl (v, k)) with ⟨u, j⟩ | e
    · have hu : u ≠ v := fun h => hloop v k j (h ▸ hp)
      have h1 := (D.openAt v).linked_pair (openEquiv v (Sum.inl (v, k)))
      rw [openAt, map_pair_apply, hp, openEquiv_self, openEquiv_of_ne hu] at h1
      exact ⟨⟨u, hu⟩, h1⟩
    · exact e.elim
  refine ⟨v, ⟨Sum.inr 0⟩, fun a b => ?_⟩
  have key : ∀ a : {u : V // u ≠ v} ⊕ Fin 3, ∃ u : {u : V // u ≠ v},
      (D.openAt v).Linked a (Sum.inl u) := by
    rintro (u | k)
    · exact ⟨u, Linked.refl _ _⟩
    · exact hleg k
  obtain ⟨u, hu⟩ := key a
  obtain ⟨w, hw⟩ := key b
  exact hu.trans ((hstep ⟨u.1, u.2⟩ ⟨w.1, w.2⟩ (hv _ _)).trans hw.symm)

end Diagram

/-- A permutation of the three legs multiplies the closing by its sign. -/
theorem closeMap_relabelLegs {R : Type*} [CommRing R] (σ : Perm (Fin 3))
    (x : Space R (Fin 3)) :
    closeMap R (Space.relabelLegs R σ x) = Perm.sign σ • closeMap R x := by
  induction x using Space.induction_on with
  | h0 => simp
  | hof n U =>
    rw [Space.relabelLegs_of, closeMap_of, closeMap_of, Diagram.close_relabelLegs,
      Diagram.cls_conj_slotPerm, Units.smul_def]
  | hadd x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, hx, smul_comm]

/-- The closing of the alternating sum over the six orders of the legs is six times the
closing. -/
theorem closeMap_altLegs {R : Type*} [CommRing R] (x : Space R (Fin 3)) :
    closeMap R (altLegs R x) = (6 : R) • closeMap R x := by
  rw [altLegs_apply, map_sum]
  have : ∀ σ : Perm (Fin 3),
      closeMap R (Perm.sign σ • Space.relabelLegs R σ x) = closeMap R x := fun σ => by
    rw [Units.smul_def, map_zsmul, closeMap_relabelLegs, ← Units.smul_def, smul_smul,
      Int.units_mul_self, one_smul]
  rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul R]
  norm_num [Nat.factorial]

namespace Lambda

/-- Closing commutes with the action of `Λ` on the connected part. -/
theorem closeMap_act_comm (x : Lambda) {w : Space ℚ (Fin 3)}
    (hw : w ∈ connSubmodule ℚ (Fin 3)) :
    closeMap ℚ (act (Fin 3) x w) = act Empty x (closeMap ℚ w) := by
  rw [closeMap_act x hw]
  refine Submodule.span_induction
    (p := fun w _ => glueMap ℚ w (val x) = act Empty x (closeMap ℚ w)) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨k, E, hE, rfl⟩
    rw [glueMap_of, closeMap_of, act_cls x E.close hE.close none]
  · simp
  · intro a b _ _ ha hb
    rw [map_add, LinearMap.add_apply, map_add, map_add, ha, hb]
  · intro r a _ ha
    rw [map_smul, LinearMap.smul_apply, map_smul, map_smul, ha]

/-- The closing of a connected diagram lies in the connected part. -/
theorem closeMap_val_mem (x : Lambda) : closeMap ℚ (val x) ∈ connSubmodule ℚ Empty := by
  refine Submodule.span_induction
    (p := fun w _ => closeMap ℚ w ∈ connSubmodule ℚ Empty) ?_ ?_ ?_ ?_ (val_mem_conn x)
  · rintro _ ⟨k, E, hE, rfl⟩
    rw [closeMap_of]
    exact hE.close.cls_mem
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  · intro r a _ ha
    rw [map_smul]
    exact Submodule.smul_mem _ r ha

/-- Opening the closing gives six times the element back. -/
theorem openMap_closeMap_val (x : Lambda) :
    openMap ℚ (closeMap ℚ (val x)) = (6 : ℚ) • val x := by
  rw [openMap_closeMap (val_mem_conn x), altLegs_of_sign (relabelLegs_val x)]

/-- Closing is injective on `Λ`. -/
theorem closeMap_injective : Function.Injective fun x : Lambda => closeMap ℚ (val x) := by
  intro x y h
  have h1 : openMap ℚ (closeMap ℚ (val x)) = openMap ℚ (closeMap ℚ (val y)) :=
    congrArg (openMap ℚ) h
  rw [openMap_closeMap_val, openMap_closeMap_val] at h1
  exact val_injective (smul_right_injective _ (by norm_num : (6 : ℚ) ≠ 0) h1)

/-- Every element of the connected part of the space of graphs without legs is the closing of an
element of `Λ`. -/
theorem exists_closeMap_eq {z : Space ℚ Empty} (hz : z ∈ connSubmodule ℚ Empty) :
    ∃ x : Lambda, closeMap ℚ (val x) = z := by
  refine Submodule.span_induction (p := fun z _ => ∃ x : Lambda, closeMap ℚ (val x) = z)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨n, D, hD, rfl⟩
    by_cases hloop : ∃ v i j, D.pair (Sum.inl (v, i)) = Sum.inl (v, j)
    · obtain ⟨v, i, j, h⟩ := hloop
      refine ⟨0, ?_⟩
      rw [map_zero, map_zero, ← Diagram.cls_fin (R := ℚ) n D, Diagram.cls_eq_zero_of_loop D h]
    · push Not at hloop
      obtain ⟨v, hv⟩ := D.exists_openAt_connected hD hloop
      have hmem : D.openCls ℚ v ∈ Lambda := by
        refine ⟨?_, fun σ => ?_⟩
        · rw [Diagram.openCls, altLegs_apply]
          exact Submodule.sum_mem _ fun τ _ =>
            Submodule.smul_of_tower_mem _ _ (Space.relabelLegs_mem_connSubmodule _ hv.cls_mem)
        · rw [Diagram.openCls, altLegs_apply, map_sum, Finset.smul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
          rw [Units.smul_def, map_zsmul, Space.relabelLegs_relabelLegs, Equiv.coe_mulLeft,
            ← Units.smul_def, smul_smul, Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]
          rfl
      refine ⟨(6⁻¹ : ℚ) • ⟨D.openCls ℚ v, hmem⟩, ?_⟩
      rw [map_smul, map_smul]
      change (6⁻¹ : ℚ) • closeMap ℚ (D.openCls ℚ v) = _
      rw [Diagram.openCls, closeMap_altLegs, closeMap_cls, Diagram.openAt_close,
        Diagram.cls_relabel, Diagram.cls_fin, smul_smul, inv_mul_cancel₀ (by norm_num : (6 : ℚ) ≠ 0),
        one_smul]
  · exact ⟨0, by rw [map_zero, map_zero]⟩
  · rintro a b _ _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, map_add, hx, hy]⟩
  · rintro r a _ ⟨x, hx⟩
    exact ⟨r • x, by rw [map_smul, map_smul, hx]⟩

/-- If the closings of `x` and `y` are minus the classes of the connected graphs `D` and `E`,
minus the closing of the action of `x` on `y` is the signed average of the six ways of putting
`E`, opened at a vertex `w`, in place of a vertex `v` of `D`: a way that keeps the cyclic order
counts with `-1`. -/
theorem closeMap_act_eq_sum (x y : Lambda) {V W : Type} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] (D : Diagram V Empty) (E : Diagram W Empty) (hD : D.Connected)
    (hE : E.Connected) (hx : -closeMap ℚ (val x) = D.cls ℚ) (hy : -closeMap ℚ (val y) = E.cls ℚ)
    (v : V) (w : W) :
    -closeMap ℚ (act (Fin 3) x (val y)) =
      (6⁻¹ : ℚ) • ∑ σ : Perm (Fin 3), (-Perm.sign σ : ℤˣ) •
        D.insertAt ℚ v (Space.relabelLegs ℚ σ ((E.openAt w).cls ℚ)) := by
  have hE' : E.openCls ℚ w = -((6 : ℚ) • val y) := by
    rw [← openMap_cls E hE w, ← hy, map_neg, openMap_closeMap_val]
  have hs : ∑ σ : Perm (Fin 3), (-Perm.sign σ : ℤˣ) •
      D.insertAt ℚ v (Space.relabelLegs ℚ σ ((E.openAt w).cls ℚ)) =
        -(D.insertAt ℚ v (E.openCls ℚ w)) := by
    rw [Diagram.openCls, altLegs_apply, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ _ => by
      rw [Units.neg_smul, Units.smul_def, Units.smul_def, map_zsmul]
  rw [hs, hE', map_neg, neg_neg, map_smul, smul_smul, inv_mul_cancel₀ (by norm_num : (6 : ℚ) ≠ 0),
    one_smul, act_comm, closeMap_act_comm y (val_mem_conn x), ← map_neg, hx, act_cls y D hD v]

/-- The weight system of the alternating tensor takes minus its value when the triangle acts. -/
theorem epsilonWeight_T_mul (c : Fin 3 → Fin 3) (y : Lambda) :
    Space.epsilonWeight ℚ c (val (T * y)) = -Space.epsilonWeight ℚ c (val y) := by
  rw [val_mul]
  refine Submodule.span_induction
    (p := fun z _ => Space.epsilonWeight ℚ c (act (Fin 3) T z) = -Space.epsilonWeight ℚ c z)
    ?_ ?_ ?_ ?_ (val_mem_conn y)
  · rintro _ ⟨k, E, hE, rfl⟩
    obtain ⟨v⟩ := nonempty_of_connected_three hE
    have hκ : ∀ d : Fin 3 → Fin 3, Diagram.triangle.stateSum epsilonInt d =
        -1 * epsilonInt (d 0) (d 1) (d 2) := by
      have key : ∀ a b c : Fin 3, Diagram.triangle.stateSum epsilonInt ![a, b, c] =
          -1 * epsilonInt a b c := by
        intro a b c
        rw [Diagram.stateSum_eq_sum_internal _ Diagram.triangle _ Diagram.triangleInner
          (by decide) (by decide) (by decide)]
        simp only [Diagram.sum_fin_succ_fun, Diagram.sum_fin_zero_fun]
        revert a b c
        decide
      intro d
      have hd : d = ![d 0, d 1, d 2] := by
        funext i
        fin_cases i <;> rfl
      rw [hd]
      exact key (d 0) (d 1) (d 2)
    rw [← Diagram.cls_fin (R := ℚ) k E, act_cls T E hE v, val_T, Diagram.insertAt_cls,
      Diagram.insertCls_of_legsOnVertices _ _ Diagram.triangle_legsOnVertices,
      Space.epsilonWeight_cls, Space.epsilonWeight_cls,
      Diagram.stateSum_replaceVertex_of_forall epsilonInt E v Diagram.triangle
        Diagram.triangle_legsOnVertices (-1) hκ c]
    push_cast
    ring
  · simp
  · intro a b _ _ ha hb
    rw [map_add, map_add, map_add, ha, hb]
    ring
  · intro r a _ ha
    rw [map_smul, map_smul, map_smul, ha, smul_neg]

/-- The weight system of the alternating tensor takes the value `(-1) ^ n` on the `n`-th power of
the triangle. -/
theorem epsilonWeight_T_pow (n : ℕ) :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (val (T ^ n)) = (-1) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, val_one, Space.epsilonWeight_cls, stateSum_epsilonInt_tripod,
      epsilonInt_zero_one_two]
    norm_num
  | succ n ih => rw [pow_succ', epsilonWeight_T_mul, ih, pow_succ']; ring

end Lambda

end Jacobi
