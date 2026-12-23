/-
Contractions of a network on a combinatorial map with one edge left open.
-/
import Canon.Lemmas.CombinatorialMap.Contraction

/-!
# Contractions with an open edge

A network puts a tensor at every vertex of a combinatorial map, with one slot for each dart. In a
contraction with an open edge the two slots of that edge are filled by two given indices, one at
its tail and one at its head, and the slots of every other edge by one index, which is summed over.

## Main definitions

* `CombinatorialMapB.openContraction`: the contraction with an open edge.

## Main results

* `CombinatorialMapB.sum_openContraction`: closing the open edge gives the full contraction.
* `CombinatorialMapB.openContraction_eq_sum`: the change of variables at all slots.
-/

namespace CombinatorialMapB

variable {D V E F R β β' : Type*} [Fintype D] [Fintype V] [Fintype E] [DecidableEq D]
  [DecidableEq V] [DecidableEq E] [Fintype β] [Fintype β'] [DecidableEq β] [DecidableEq β']
  [CommSemiring R]

/-- The contraction of a network with the edge `e₀` open: the slot at its tail holds `x`, the slot
at its head `x'`. -/
def openContraction (Γ : CombinatorialMapB D V E F) (dir : E → D) (e₀ : E)
    (f : ∀ v, ({d // Γ.vert d = v} → β) → R) (x x' : β) : R :=
  ∑ Y : D → β, if (∀ e, e ≠ e₀ → Y (dir e) = Y (Γ.flip (dir e))) ∧
      Y (dir e₀) = x ∧ Y (Γ.flip (dir e₀)) = x' then ∏ v, f v fun d => Y d.1 else 0

variable {Γ : CombinatorialMapB D V E F} {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
include hdir

omit [DecidableEq V] in
/-- Closing the open edge gives the contraction of the network. -/
theorem sum_openContraction (e₀ : E) (f : ∀ v, ({d // Γ.vert d = v} → β) → R) :
    ∑ x, openContraction Γ dir e₀ f x x = ∑ g : E → β, ∏ v, f v fun d => g (Γ.edge d.1) := by
  have hflip : ∀ e, Γ.edge (Γ.flip (dir e)) = e := fun e =>
    ((Γ.edge_eq_iff _ _).2 (Or.inr rfl)).symm.trans (hdir e)
  simp only [openContraction]
  rw [Finset.sum_comm]
  have step : ∀ Y : D → β, (∑ x, if (∀ e, e ≠ e₀ → Y (dir e) = Y (Γ.flip (dir e))) ∧
      Y (dir e₀) = x ∧ Y (Γ.flip (dir e₀)) = x then ∏ v, f v fun d => Y d.1 else 0) =
      if ∀ e, Y (dir e) = Y (Γ.flip (dir e)) then ∏ v, f v fun d => Y d.1 else 0 := by
    intro Y
    rw [Finset.sum_eq_single (Y (dir e₀))]
    · refine if_congr ⟨fun h e => ?_, fun h => ⟨fun e _ => h e, rfl, (h e₀).symm⟩⟩ rfl rfl
      by_cases he : e = e₀
      · rw [he, h.2.2]
      · exact h.1 e he
    · exact fun x _ hx => if_neg fun h => hx h.2.1.symm
    · simp
  simp only [step, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun Y e => Y (dir e)) (fun g d => g (Γ.edge d)) (by simp) ?_ ?_ ?_ ?_
  · intro g _
    simp [hdir, hflip]
  · intro Y hY
    rw [Finset.mem_filter] at hY
    funext d
    rcases (Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir _) with e | e
    · exact (congrArg Y e).symm
    · exact (hY.2 _).trans (congrArg Y e).symm
  · intro g _
    exact funext fun e => congrArg g (hdir e)
  · intro Y hY
    rw [Finset.mem_filter] at hY
    refine Finset.prod_congr rfl fun v _ => congrArg (f v) (funext fun d => ?_)
    rcases (Γ.edge_eq_iff (dir (Γ.edge d.1)) d.1).1 (hdir _) with e | e
    · exact congrArg Y e
    · exact (congrArg Y e).trans (hY.2 _).symm

omit [Fintype V] [DecidableEq V] [DecidableEq β] in
/-- A sum over indices at the darts of a product over edges is the product over the edges of the
sums over the two indices of an edge. -/
theorem sum_darts_prod_edges (F : E → β → β → R) :
    ∑ Y : D → β, ∏ e, F e (Y (dir e)) (Y (Γ.flip (dir e))) = ∏ e, ∑ z, ∑ z', F e z z' := by
  have hflip : ∀ e, Γ.edge (Γ.flip (dir e)) = e := fun e =>
    ((Γ.edge_eq_iff _ _).2 (Or.inr rfl)).symm.trans (hdir e)
  have hd : ∀ d, dir (Γ.edge d) = d ∨ d = Γ.flip (dir (Γ.edge d)) := fun d =>
    ((Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir _)).imp Eq.symm id
  simp only [← Fintype.sum_prod_type', Fintype.prod_sum]
  refine Finset.sum_nbij' (fun Y e => (Y (dir e), Y (Γ.flip (dir e))))
    (fun g d => if dir (Γ.edge d) = d then (g (Γ.edge d)).1 else (g (Γ.edge d)).2)
    (by simp) (by simp) ?_ ?_ (by simp)
  · intro Y _
    funext d
    by_cases h : dir (Γ.edge d) = d
    · simp only [if_pos h]
      rw [h]
    · simp only [if_neg h]
      exact (congrArg Y ((hd d).resolve_left h)).symm
  · intro g _
    funext e
    simp [hdir, hflip, (Γ.flip_ne (dir e)).symm]

/-- **Change of variables in an open contraction.** If the tensor at each vertex arises from
another one by a matrix in each slot, and at each edge but the open one the two matrices contract
to a diagonal matrix whose entries are one on the terms that are not zero, then the open
contraction arises from the other one by the two matrices of the open edge. -/
theorem openContraction_eq_sum (e₀ : E) {f : ∀ v, ({d // Γ.vert d = v} → β) → R}
    {f' : ∀ v, ({d // Γ.vert d = v} → β') → R} (N : D → β' → β → R) (w : E → β' → R)
    (hf : ∀ v x, f v x = ∑ y, f' v y * ∏ d, N d.1 (y d) (x d))
    (hN : ∀ e, e ≠ e₀ → ∀ y y',
      ∑ x, N (dir e) y x * N (Γ.flip (dir e)) y' x = if y = y' then w e y else 0)
    (hw : ∀ Y : D → β', (∏ v, f' v fun d => Y d.1) ≠ 0 → ∀ e, e ≠ e₀ → w e (Y (dir e)) = 1)
    (x x' : β) :
    openContraction Γ dir e₀ f x x' =
      ∑ y, ∑ y', openContraction Γ dir e₀ f' y y' *
        (N (dir e₀) y x * N (Γ.flip (dir e₀)) y' x') := by
  classical
  let Φ : (D → β') ≃ (∀ v, {d // Γ.vert d = v} → β') :=
    { toFun := fun Y v d => Y d.1
      invFun := fun Z d => Z (Γ.vert d) ⟨d, rfl⟩
      left_inv := fun Y => rfl
      right_inv := fun Z => by
        funext v ⟨d, hd⟩
        subst hd
        rfl }
  have hprod : ∀ Y : D → β, (∏ v, f v fun d => Y d.1) =
      ∑ Z : D → β', (∏ v, f' v fun d => Z d.1) *
        ∏ e, N (dir e) (Z (dir e)) (Y (dir e)) *
          N (Γ.flip (dir e)) (Z (Γ.flip (dir e))) (Y (Γ.flip (dir e))) := by
    intro Y
    simp only [hf, Fintype.prod_sum]
    rw [← Φ.sum_comp]
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [Finset.prod_mul_distrib]
    refine congrArg _ ?_
    exact (Fintype.prod_fiberwise Γ.vert fun d => N d (Z d) (Y d)).trans
      (Γ.prod_darts_eq_prod_edges hdir fun d => N d (Z d) (Y d))
  have hcond : ∀ Y : D → β, (if (∀ e, e ≠ e₀ → Y (dir e) = Y (Γ.flip (dir e))) ∧
      Y (dir e₀) = x ∧ Y (Γ.flip (dir e₀)) = x' then (1 : R) else 0) =
      ∏ e, if e = e₀ then (if Y (dir e) = x ∧ Y (Γ.flip (dir e)) = x' then 1 else 0)
        else if Y (dir e) = Y (Γ.flip (dir e)) then 1 else 0 := by
    intro Y
    have h : ∀ e, (if e = e₀ then (if Y (dir e) = x ∧ Y (Γ.flip (dir e)) = x' then (1 : R) else 0)
        else if Y (dir e) = Y (Γ.flip (dir e)) then 1 else 0) =
        if (e ≠ e₀ → Y (dir e) = Y (Γ.flip (dir e))) ∧
          (e = e₀ → Y (dir e) = x ∧ Y (Γ.flip (dir e)) = x') then 1 else 0 := by
      intro e
      by_cases he : e = e₀ <;> simp [he]
    simp only [h, Finset.prod_boole, Finset.mem_univ, forall_const]
    refine if_congr ⟨fun h e => ⟨h.1 e, fun he => he ▸ h.2⟩,
      fun h => ⟨fun e => (h e).1, (h e₀).2 rfl⟩⟩ rfl rfl
  have hinner : ∀ Z : D → β', (∑ Y : D → β,
      (if (∀ e, e ≠ e₀ → Y (dir e) = Y (Γ.flip (dir e))) ∧
        Y (dir e₀) = x ∧ Y (Γ.flip (dir e₀)) = x' then (1 : R) else 0) *
        ∏ e, N (dir e) (Z (dir e)) (Y (dir e)) *
          N (Γ.flip (dir e)) (Z (Γ.flip (dir e))) (Y (Γ.flip (dir e)))) =
      N (dir e₀) (Z (dir e₀)) x * N (Γ.flip (dir e₀)) (Z (Γ.flip (dir e₀))) x' *
        ∏ e ∈ Finset.univ.erase e₀,
          if Z (dir e) = Z (Γ.flip (dir e)) then w e (Z (dir e)) else 0 := by
    intro Z
    simp only [hcond, ← Finset.prod_mul_distrib]
    rw [sum_darts_prod_edges (Γ := Γ) hdir fun e z z' =>
      (if e = e₀ then (if z = x ∧ z' = x' then 1 else 0) else if z = z' then 1 else 0) *
        (N (dir e) (Z (dir e)) z * N (Γ.flip (dir e)) (Z (Γ.flip (dir e))) z'),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ e₀)]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun e he => ?_)
    · simp [ite_and]
    · rw [← hN e (Finset.ne_of_mem_erase he)]
      simp [Finset.ne_of_mem_erase he]
  simp only [openContraction, Finset.sum_mul, ite_mul, zero_mul]
  calc ∑ Y : D → β, (if (∀ e, e ≠ e₀ → Y (dir e) = Y (Γ.flip (dir e))) ∧
        Y (dir e₀) = x ∧ Y (Γ.flip (dir e₀)) = x' then ∏ v, f v fun d => Y d.1 else 0)
      = ∑ Z : D → β', (∏ v, f' v fun d => Z d.1) *
          (N (dir e₀) (Z (dir e₀)) x * N (Γ.flip (dir e₀)) (Z (Γ.flip (dir e₀))) x' *
            ∏ e ∈ Finset.univ.erase e₀,
              if Z (dir e) = Z (Γ.flip (dir e)) then w e (Z (dir e)) else 0) := by
        simp only [← hinner, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun Y _ => ?_
        rw [hprod]
        split_ifs <;> simp
    _ = ∑ Z : D → β', if ∀ e, e ≠ e₀ → Z (dir e) = Z (Γ.flip (dir e)) then
          (∏ v, f' v fun d => Z d.1) *
            (N (dir e₀) (Z (dir e₀)) x * N (Γ.flip (dir e₀)) (Z (Γ.flip (dir e₀))) x') else 0 := by
        refine Finset.sum_congr rfl fun Z _ => ?_
        by_cases h0 : (∏ v, f' v fun d => Z d.1) = 0
        · simp [h0]
        split_ifs with h
        · have h1 : (∏ e ∈ Finset.univ.erase e₀,
              if Z (dir e) = Z (Γ.flip (dir e)) then w e (Z (dir e)) else 0) = 1 :=
            Finset.prod_eq_one fun e he => by
              have he' := Finset.ne_of_mem_erase he
              rw [if_pos (h e he'), hw Z h0 e he']
          rw [h1, mul_one]
        · push Not at h
          obtain ⟨e, he, hne⟩ := h
          rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨he, Finset.mem_univ e⟩) (if_neg hne),
            mul_zero, mul_zero]
    _ = _ := by
        conv_rhs => rw [Finset.sum_congr rfl fun y _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Finset.sum_eq_single (Z (dir e₀)), Finset.sum_eq_single (Z (Γ.flip (dir e₀)))]
        · simp
        · exact fun y _ hy => if_neg fun h => hy h.2.2.symm
        · simp
        · exact fun y _ hy => Finset.sum_eq_zero fun y' _ => if_neg fun h => hy h.2.1.symm
        · simp

end CombinatorialMapB
