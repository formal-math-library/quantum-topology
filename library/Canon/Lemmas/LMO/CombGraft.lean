import Canon.Lemmas.LMO.Graft
import Canon.LMO.Tree
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The combs of Le, Murakami and Ohtsuki are built by grafting

The trees `LMO.tree.comb τ` are obtained from the comb of the identity by renaming the hanging legs,
and the comb of the identity with `k + 1` vertices is the comb with `k` vertices with a fork
grafted at its last leg, or at its first leg.

## Main results

* `LMO.comb_eq_relabelLegs`: the tree of a permutation is the tree of the identity with its
  hanging legs renamed.
* `LMO.comb_succ_cls`: the comb with `k + 1` vertices is the comb with `k` vertices grafted at its
  last leg.
* `LMO.comb_succ_cls'`: the same, grafted at its first leg.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L : Type*}

/-- Two graphs are equal as soon as they are paired in the same way at the half-edges of the
trivalent vertices, and each leg is joined to a vertex in the second graph or has the same
partner in both. -/
theorem ext_of_inl {D E : Diagram V L}
    (h : ∀ a : V × Fin 3, D.pair (Sum.inl a) = E.pair (Sum.inl a))
    (hl : ∀ l : L, (∃ a : V × Fin 3, E.pair (Sum.inr l) = Sum.inl a) ∨
      D.pair (Sum.inr l) = E.pair (Sum.inr l)) : D = E := by
  ext x
  rcases x with a | l
  · exact h a
  · rcases hl l with ⟨a, ha⟩ | h'
    · have h1 : E.pair (Sum.inl a) = Sum.inr l := by rw [← ha, pair_pair]
      rw [ha, ← h1, ← h a, pair_pair]
    · exact h'

/-- A graph `X` in which a permutation `g` of the half-edges at the vertices has been let act is
the graph `Y` as soon as `g` carries the partner in `X` of each half-edge at a vertex to the
partner in `Y` of its image, and all legs of `Y` are joined to vertices. -/
theorem conj_eq_of_inl {X Y : Diagram V L} {g : Equiv.Perm (HalfEdge V L)}
    (hg : ∀ l : L, g (Sum.inr l) = Sum.inr l)
    (h : ∀ a : V × Fin 3, g (X.pair (Sum.inl a)) = Y.pair (g (Sum.inl a)))
    (hl : ∀ l : L, ∃ a : V × Fin 3, Y.pair (Sum.inr l) = Sum.inl a) : X.conj g = Y := by
  refine ext_of_inl (fun a => ?_) (fun l => Or.inl (hl l))
  obtain ⟨y, hy⟩ := g.surjective (Sum.inl a)
  rcases y with b | l
  · rw [← hy, map_pair_apply, h]
  · rw [hg] at hy
    exact absurd hy (by simp)

/-- Renaming the legs does not move a half-edge at a vertex. -/
theorem legEquiv_inl {M : Type*} (e : L ≃ M) (p : V × Fin 3) :
    legEquiv V e (Sum.inl p) = Sum.inl p := rfl

/-- Renaming the legs moves the half-edge of the leg `l` to that of the leg `e l`. -/
theorem legEquiv_inr {M : Type*} (e : L ≃ M) (l : L) :
    legEquiv V e (Sum.inr l) = Sum.inr (e l) := rfl

variable [DecidableEq V] [DecidableEq L]

/-- In the grafted graph the half-edge `1` of the new vertex is joined to the new leg. -/
theorem graft_pair_new_one (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inl (Sum.inr (), 1)) = Sum.inr (Sum.inr ()) := by
  rw [← graft_pair_new D x, pair_pair]

/-- In the grafted graph the half-edge `2` of the new vertex is joined to the leg `x`. -/
theorem graft_pair_new_two (D : Diagram V L) (x : L) :
    (D.graft x).pair (Sum.inl (Sum.inr (), 2)) = Sum.inr (Sum.inl x) := by
  rw [← graft_pair_leg D x, pair_pair]

/-- In the grafted graph the half-edge that was joined to the leg `x` is joined to the half-edge
`0` of the new vertex. -/
theorem graft_pair_inl_of_eq (D : Diagram V L) (x : L) {v : V} {i : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inr x) :
    (D.graft x).pair (Sum.inl (Sum.inl v, i)) = Sum.inl (Sum.inr (), 0) := by
  have h1 := graft_pair_base D x
  rw [← h, pair_pair, sumEquiv_inl_inl] at h1
  rw [← h1, pair_pair]

/-- In the grafted graph a half-edge of an old vertex that was not joined to the leg `x` keeps
its partner. -/
theorem graft_pair_inl_of_ne (D : Diagram V L) (x : L) {v : V} {i : Fin 3}
    (h : D.pair (Sum.inl (v, i)) ≠ Sum.inr x) :
    (D.graft x).pair (Sum.inl (Sum.inl v, i)) =
      sumEquiv V Unit L Unit (Sum.inl (D.pair (Sum.inl (v, i)))) :=
  graft_pair_of_ne D x (y := Sum.inl (v, i)) (by simp) h

end Diagram

end Jacobi

namespace LMO

open Jacobi

open tree forest

/-- The pairing of the half-edges of the tree `T_τ` is the explicit function
`LMO.tree.combFun τ`. -/
theorem comb_pair {k : ℕ} (τ : Equiv.Perm (Fin k)) (x : HalfEdge (Fin k) (Fin (k + 2))) :
    (comb τ).pair x = combFun τ x := rfl

/-- In a comb with a trivalent vertex every leg is joined to a vertex. -/
theorem comb_pair_inr_of_pos {k : ℕ} (hk : 0 < k) (τ : Equiv.Perm (Fin k)) (l : Fin (k + 2)) :
    ∃ a : Fin k × Fin 3, (comb τ).pair (Sum.inr l) = Sum.inl a := by
  rw [comb_pair, combFun_inr]
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- The hanging legs of a comb with `k` trivalent vertices, among its `k + 2` legs. -/
def hangEmb (k : ℕ) : Fin k ↪ Fin (k + 2) :=
  ⟨fun j => j.castSucc.succ, fun a b h => by simpa using h⟩

/-- The hanging leg of the `j`-th vertex of a comb is the leg `j + 1`. -/
theorem hangEmb_apply {k : ℕ} (j : Fin k) : hangEmb k j = j.castSucc.succ := rfl

/-- The first leg of a comb is not a hanging leg. -/
theorem zero_notMem_range_hangEmb (k : ℕ) : (0 : Fin (k + 2)) ∉ Set.range (hangEmb k) := by
  rintro ⟨j, hj⟩
  have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) hj
  simp [hangEmb_apply] at this

/-- The last leg of a comb is not a hanging leg. -/
theorem last_notMem_range_hangEmb (k : ℕ) : Fin.last (k + 1) ∉ Set.range (hangEmb k) := by
  rintro ⟨j, hj⟩
  have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) hj
  have hj' := j.isLt
  simp [hangEmb_apply] at this
  omega

/-- (D0) The tree of a permutation is the tree of the identity with its hanging legs renamed. -/
theorem comb_eq_relabelLegs {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    comb τ = (comb (1 : Equiv.Perm (Fin k))).relabelLegs (τ.viaFintypeEmbedding (hangEmb k)) := by
  set e := τ.viaFintypeEmbedding (hangEmb k) with he
  have e0 : e 0 = 0 := Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
    (zero_notMem_range_hangEmb k)
  have el : e (Fin.last (k + 1)) = Fin.last (k + 1) :=
    Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ (last_notMem_range_hangEmb k)
  refine Diagram.ext_of_inl ?_ ?_
  · rintro ⟨j, i⟩
    rw [Diagram.relabelLegs_pair_inl, comb_pair, comb_pair]
    fin_cases i
    · change combFun τ (Sum.inl (j, 0)) = Diagram.legEquiv _ e (combFun 1 (Sum.inl (j, 0)))
      rw [combFun_inl_zero, combFun_inl_zero]
      split_ifs
      · change _ = Sum.inr (e 0)
        rw [e0]
      · rfl
    · change combFun τ (Sum.inl (j, 1)) = Diagram.legEquiv _ e (combFun 1 (Sum.inl (j, 1)))
      rw [combFun_inl_one, combFun_inl_one]
      change _ = Sum.inr (e (hangEmb k j))
      rw [he, Equiv.Perm.viaFintypeEmbedding_apply_image]
      rfl
    · change combFun τ (Sum.inl (j, 2)) = Diagram.legEquiv _ e (combFun 1 (Sum.inl (j, 2)))
      rw [combFun_inl_two, combFun_inl_two]
      split_ifs
      · rfl
      · change _ = Sum.inr (e (Fin.last (k + 1)))
        rw [el]
  · intro l
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      right
      have he1 : e = 1 := by
        ext x
        rw [he, Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _
          (fun ⟨j, _⟩ => j.elim0)]
        rfl
      rw [he1, Subsingleton.elim τ 1]
      change _ = (Diagram.map (Diagram.legEquiv _ (Equiv.refl _)) _).pair _
      have : Diagram.legEquiv (Fin 0) (Equiv.refl (Fin (0 + 2))) = Equiv.refl _ := by
        ext x; rcases x with a | l <;> rfl
      rw [this, Diagram.map_refl]
    · left
      obtain ⟨a, ha⟩ := comb_pair_inr_of_pos hk 1 (e.symm l)
      refine ⟨a, ?_⟩
      have h := Diagram.relabelLegs_pair_inr e (comb (1 : Equiv.Perm (Fin k))) (e.symm l)
      rw [Equiv.apply_symm_apply, ha] at h
      exact h

/-- When the new point is the last one, the old points keep their places. -/
theorem val_graftEquiv_last_inl {k : ℕ} (j : Fin k) :
    ((graftEquiv (Fin.last k) (Sum.inl j) : Fin (k + 1)) : ℕ) = j := by
  simp

/-- When the new point is the last but one, the old points before it keep their places and the
old last point moves up by one. -/
theorem val_graftEquiv_castSucc_last_inl {k : ℕ} (l : Fin (k + 2)) :
    ((graftEquiv (Fin.last (k + 1)).castSucc (Sum.inl l) : Fin (k + 3)) : ℕ) =
      if (l : ℕ) < k + 1 then (l : ℕ) else l + 1 := by
  rw [graftEquiv_inl]
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, h])]
    simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
    simp

/-- The comb with `k + 1` vertices is, as a graph, the comb with `k` vertices with a fork grafted
at its last leg: the new vertex is the last one, the new leg is the leg `k + 1`, and the old
last leg becomes the leg `k + 2`. -/
theorem comb_succ_eq (k : ℕ) :
    (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).relabelLegs
        (graftEquiv (Fin.last (k + 1)).castSucc)).relabel (graftEquiv (Fin.last k)) =
      comb (1 : Equiv.Perm (Fin (k + 1))) := by
  refine Diagram.ext_of_inl ?_ (fun l => Or.inl (comb_pair_inr_of_pos k.succ_pos 1 l))
  rintro ⟨w, i⟩
  obtain ⟨v, rfl⟩ := (graftEquiv (Fin.last k)).surjective w
  rw [Diagram.relabel_pair_inl, Diagram.relabelLegs_pair_inl, comb_pair]
  rcases v with j | u
  · have hj := j.isLt
    have hf := val_graftEquiv_last_inl j
    fin_cases i
    · have h0 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 0)) ≠
          Sum.inr (Fin.last (k + 1)) := by
        rw [comb_pair, combFun_inl_zero]
        split_ifs
        · intro h
          have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) (Sum.inr_injective h)
          simp at this
        · simp
      change Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).pair
          (Sum.inl (Sum.inl j, 0)))) = combFun 1 (Sum.inl (_, 0))
      rw [Diagram.graft_pair_inl_of_ne _ _ h0, comb_pair, combFun_inl_zero, combFun_inl_zero]
      split_ifs with h1 h2 h2
      · change Sum.inr (graftEquiv (Fin.last (k + 1)).castSucc (Sum.inl 0)) = _
        congr 1
      · omega
      · omega
      · change Sum.inl (graftEquiv (Fin.last k) (Sum.inl _), (2 : Fin 3)) = _
        congr 2
        apply Fin.ext
        simp only [val_graftEquiv_last_inl]
    · have h1 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 1)) ≠
          Sum.inr (Fin.last (k + 1)) := by
        rw [comb_pair, combFun_inl_one]
        intro h
        have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) (Sum.inr_injective h)
        simp at this
        omega
      change Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).pair
          (Sum.inl (Sum.inl j, 1)))) = combFun 1 (Sum.inl (_, 1))
      rw [Diagram.graft_pair_inl_of_ne _ _ h1, comb_pair, combFun_inl_one, combFun_inl_one]
      change Sum.inr (graftEquiv (Fin.last (k + 1)).castSucc (Sum.inl _)) = _
      congr 1
      apply Fin.ext
      rw [val_graftEquiv_castSucc_last_inl]
      simp
    · change Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).pair
          (Sum.inl (Sum.inl j, 2)))) = combFun 1 (Sum.inl (_, 2))
      rw [combFun_inl_two, dif_pos (by omega)]
      by_cases hjk : (j : ℕ) + 1 < k
      · have h2 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 2)) =
            Sum.inl (⟨j + 1, hjk⟩, 0) := by
          rw [comb_pair, combFun_inl_two, dif_pos hjk]
        rw [Diagram.graft_pair_inl_of_ne _ _ (by rw [h2]; simp), h2]
        change Sum.inl (graftEquiv (Fin.last k) (Sum.inl _), (0 : Fin 3)) = _
        congr 2
        apply Fin.ext
        rw [val_graftEquiv_last_inl]
        simp
      · have h2 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 2)) =
            Sum.inr (Fin.last (k + 1)) := by
          rw [comb_pair, combFun_inl_two, dif_neg hjk]
        rw [Diagram.graft_pair_inl_of_eq _ _ h2]
        change Sum.inl (graftEquiv (Fin.last k) (Sum.inr ()), (0 : Fin 3)) = _
        congr 2
        apply Fin.ext
        simp
        omega
  · have hl : ((graftEquiv (Fin.last k) (Sum.inr u) : Fin (k + 1)) : ℕ) = k := by simp
    fin_cases i
    · change Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).pair
          (Sum.inl (Sum.inr (), 0)))) = combFun 1 (Sum.inl (_, 0))
      rw [Diagram.graft_pair_base, comb_pair, combFun_inr, combFun_inl_zero,
        dif_neg (by simp), dif_pos (by simp)]
      split_ifs with h1 h2 h2
      · omega
      · change Sum.inl (graftEquiv (Fin.last k) (Sum.inl _), (2 : Fin 3)) = _
        congr 2
        apply Fin.ext
        simp only [val_graftEquiv_last_inl, hl]
      · change Sum.inr (graftEquiv (Fin.last (k + 1)).castSucc (Sum.inl 0)) = _
        congr 1
      · omega
    · change Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).pair
          (Sum.inl (Sum.inr (), 1)))) = combFun 1 (Sum.inl (_, 1))
      rw [Diagram.graft_pair_new_one, combFun_inl_one]
      change Sum.inr (graftEquiv (Fin.last (k + 1)).castSucc (Sum.inr ())) = _
      congr 1
    · change Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft (Fin.last (k + 1))).pair
          (Sum.inl (Sum.inr (), 2)))) = combFun 1 (Sum.inl (_, 2))
      rw [Diagram.graft_pair_new_two, combFun_inl_two, dif_neg (by omega)]
      change Sum.inr (graftEquiv (Fin.last (k + 1)).castSucc (Sum.inl _)) = _
      congr 1
      apply Fin.ext
      rw [val_graftEquiv_castSucc_last_inl]
      simp

variable (R : Type*) [CommRing R]

/-- (D1) The comb with `k + 1` vertices is the comb with `k` vertices grafted at its last leg:
the new leg hangs from the last vertex, so it is the leg `k + 1`, and the old last leg becomes
the leg `k + 2`. -/
theorem comb_succ_cls (k : ℕ) :
    (comb (1 : Equiv.Perm (Fin (k + 1)))).cls R =
      Space.relabelLegs R (graftEquiv (Fin.last (k + 1)).castSucc)
        (Space.graft R (Fin.last (k + 1)) ((comb (1 : Equiv.Perm (Fin k))).cls R)) := by
  rw [Space.graft_cls, Space.relabelLegs_cls, ← comb_succ_eq, Diagram.cls_relabel]

/-- When the new point is the first one, the old points move up by one. -/
theorem val_graftEquiv_zero_inl {n : ℕ} (j : Fin n) :
    ((graftEquiv (0 : Fin (n + 1)) (Sum.inl j) : Fin (n + 1)) : ℕ) = j + 1 := by
  simp

/-- When the new point is the first one, no old point is the first one. -/
theorem graftEquiv_zero_inl_ne {n : ℕ} (j : Fin n) :
    graftEquiv (0 : Fin (n + 1)) (Sum.inl j) ≠ 0 := by
  simp

/-- The comb with `k + 1` vertices is, as a graph, the comb with `k` vertices with a fork grafted
at its first leg, up to a rotation of the half-edges of the new vertex: the new vertex is the
first one, the new leg is the leg `0`, and the old leg `i` becomes the leg `i + 1`. -/
theorem comb_succ_eq' (k : ℕ) :
    ((((comb (1 : Equiv.Perm (Fin k))).graft 0).relabelLegs (graftEquiv 0)).relabel
        (graftEquiv 0)).conj
        (Diagram.slotPerm (Fin (k + 1 + 2)) (0 : Fin (k + 1)) (Equiv.subRight 1)) =
      comb (1 : Equiv.Perm (Fin (k + 1))) := by
  refine Diagram.conj_eq_of_inl (fun l => Diagram.slotPerm_inr _ _ l) ?_
    (fun l => comb_pair_inr_of_pos k.succ_pos 1 l)
  rintro ⟨w, i⟩
  obtain ⟨v, rfl⟩ := (graftEquiv (0 : Fin (k + 1))).surjective w
  rw [Diagram.relabel_pair_inl, Diagram.relabelLegs_pair_inl, comb_pair]
  rcases v with j | u
  · have hj := j.isLt
    have hf := val_graftEquiv_zero_inl j
    rw [Diagram.slotPerm_inl_of_ne (graftEquiv_zero_inl_ne j)]
    fin_cases i
    · change Diagram.slotPerm _ _ _ (Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft 0).pair (Sum.inl (Sum.inl j, 0))))) =
          combFun 1 (Sum.inl (_, 0))
      rw [combFun_inl_zero, dif_neg (by omega)]
      by_cases hj0 : (j : ℕ) = 0
      · have h0 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 0)) = Sum.inr 0 := by
          rw [comb_pair, combFun_inl_zero, dif_pos hj0]
        rw [Diagram.graft_pair_inl_of_eq _ _ h0]
        change Diagram.slotPerm _ _ _
          (Sum.inl (graftEquiv (0 : Fin (k + 1)) (Sum.inr ()), (0 : Fin 3))) = _
        rw [graftEquiv_inr, Diagram.slotPerm_inl_self]
        congr 2
        · apply Fin.ext
          change (0 : ℕ) = (graftEquiv (0 : Fin (k + 1)) (Sum.inl j) : ℕ) - 1
          omega
      · have h0 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 0)) =
            Sum.inl (⟨j - 1, by omega⟩, 2) := by
          rw [comb_pair, combFun_inl_zero, dif_neg hj0]
        rw [Diagram.graft_pair_inl_of_ne _ _ (by rw [h0]; simp), h0]
        change Diagram.slotPerm _ _ _
          (Sum.inl (graftEquiv (0 : Fin (k + 1)) (Sum.inl _), (2 : Fin 3))) = _
        rw [Diagram.slotPerm_inl_of_ne (graftEquiv_zero_inl_ne _)]
        congr 2
        apply Fin.ext
        simp only [val_graftEquiv_zero_inl]
        omega
    · have h1 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 1)) ≠ Sum.inr 0 := by
        rw [comb_pair, combFun_inl_one]
        intro h
        have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) (Sum.inr_injective h)
        simp at this
      change Diagram.slotPerm _ _ _ (Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft 0).pair (Sum.inl (Sum.inl j, 1))))) =
          combFun 1 (Sum.inl (_, 1))
      rw [Diagram.graft_pair_inl_of_ne _ _ h1, comb_pair, combFun_inl_one, combFun_inl_one]
      simp only [Diagram.sumEquiv_inl_inr, Diagram.legEquiv_inr, Diagram.vertexEquiv_inr,
        Diagram.slotPerm_inr]
      congr 1
    · change Diagram.slotPerm _ _ _ (Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft 0).pair (Sum.inl (Sum.inl j, 2))))) =
          combFun 1 (Sum.inl (_, 2))
      rw [combFun_inl_two]
      by_cases hjk : (j : ℕ) + 1 < k
      · have h2 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 2)) =
            Sum.inl (⟨j + 1, hjk⟩, 0) := by
          rw [comb_pair, combFun_inl_two, dif_pos hjk]
        rw [Diagram.graft_pair_inl_of_ne _ _ (by rw [h2]; simp), h2, dif_pos (by omega)]
        change Diagram.slotPerm _ _ _
          (Sum.inl (graftEquiv (0 : Fin (k + 1)) (Sum.inl _), (0 : Fin 3))) = _
        rw [Diagram.slotPerm_inl_of_ne (graftEquiv_zero_inl_ne _)]
        congr 2
      · have h2 : (comb (1 : Equiv.Perm (Fin k))).pair (Sum.inl (j, 2)) =
            Sum.inr (Fin.last (k + 1)) := by
          rw [comb_pair, combFun_inl_two, dif_neg hjk]
        rw [Diagram.graft_pair_inl_of_ne _ _ (by
          rw [h2]
          intro h
          have := congrArg (fun l : Fin (k + 2) => (l : ℕ)) (Sum.inr_injective h)
          simp at this), h2, dif_neg (by omega)]
        simp only [Diagram.sumEquiv_inl_inr, Diagram.legEquiv_inr, Diagram.vertexEquiv_inr,
          Diagram.slotPerm_inr]
        congr 1
  · rw [graftEquiv_inr, Diagram.slotPerm_inl_self]
    fin_cases i
    · change Diagram.slotPerm _ _ _ (Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft 0).pair (Sum.inl (Sum.inr (), 0))))) =
          combFun 1 (Sum.inl (0, 2))
      rw [Diagram.graft_pair_base, comb_pair, combFun_inr, combFun_inl_two, dif_pos (by simp)]
      by_cases hk : 0 < k
      · rw [dif_pos hk, dif_pos (by simpa using hk)]
        simp only [Diagram.sumEquiv_inl_inl, Diagram.legEquiv_inl, Diagram.vertexEquiv_inl]
        rw [Diagram.slotPerm_inl_of_ne (graftEquiv_zero_inl_ne _)]
        congr 2
      · rw [dif_neg hk, dif_neg (by simpa using hk)]
        simp only [Diagram.sumEquiv_inl_inr, Diagram.legEquiv_inr, Diagram.vertexEquiv_inr,
          Diagram.slotPerm_inr]
        congr 1
    · change Diagram.slotPerm _ _ _ (Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft 0).pair (Sum.inl (Sum.inr (), 1))))) =
          combFun 1 (Sum.inl (0, 0))
      rw [Diagram.graft_pair_new_one, combFun_inl_zero, dif_pos (by simp)]
      simp only [Diagram.legEquiv_inr, Diagram.vertexEquiv_inr, Diagram.slotPerm_inr,
        graftEquiv_inr]
    · change Diagram.slotPerm _ _ _ (Diagram.vertexEquiv _ _ (Diagram.legEquiv _ _
        (((comb (1 : Equiv.Perm (Fin k))).graft 0).pair (Sum.inl (Sum.inr (), 2))))) =
          combFun 1 (Sum.inl (0, 1))
      rw [Diagram.graft_pair_new_two, combFun_inl_one]
      simp only [Diagram.legEquiv_inr, Diagram.vertexEquiv_inr, Diagram.slotPerm_inr]
      congr 1

/-- (D1') The comb with `k + 1` vertices is the comb with `k` vertices grafted at its first leg:
the new leg becomes the leg `0`, and the old leg `i` the leg `i + 1`. -/
theorem comb_succ_cls' (k : ℕ) :
    (comb (1 : Equiv.Perm (Fin (k + 1)))).cls R =
      Space.relabelLegs R (graftEquiv 0)
        (Space.graft R 0 ((comb (1 : Equiv.Perm (Fin k))).cls R)) := by
  rw [Space.graft_cls, Space.relabelLegs_cls, ← comb_succ_eq',
    Diagram.cls_conj_slotPerm_of_sign _ _ (Diagram.sign_subRight 1), Diagram.cls_relabel]

end LMO

end
