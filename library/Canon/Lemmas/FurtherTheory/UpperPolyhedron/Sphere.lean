/-
The boundary of the upper polyhedron of a link diagram is a sphere.
-/
import Canon.Diagram.UpperPolyhedron

/-!
# The boundary of the upper polyhedron

The map on the boundary of the upper polyhedron of a link diagram has genus zero.  Start with the
map of the diagram and split the rotation at every crossing, so that the strand above goes straight
on: its regions and strands are those of the diagram.  Then take the overcrossing ends out of the
strands.  Both steps only split cycles, and this keeps genus zero.  So does a cut along a non-prime
arc, which splits a white face.

## Main results

* `CombinatorialMapB.IsGenusZero.swap_mul`: splitting a cycle keeps genus zero.
* `FurtherTheory.isGenusZero_firstReturn_firstReturn`: taking first returns keeps genus zero.
* `FurtherTheory.isGenusZero_upperPolyhedron`: the upper polyhedron has genus zero.
-/

open Equiv Equiv.Perm Diagram Relation

namespace CombinatorialMapB

variable {D : Type*} {σ τ : Perm D}

/-- A permutation and its inverse have the same number of cycles. -/
theorem numOrbits_inv (σ : Perm D) : numOrbits ({σ⁻¹} : Set (Perm D)) = numOrbits {σ} :=
  numOrbits_congr (by rw [← Set.inv_singleton, Subgroup.closure_inv])

/-- Genus zero does not depend on the order of the two permutations. -/
theorem IsGenusZero.symm (h : IsGenusZero σ τ) : IsGenusZero τ σ := by
  unfold IsGenusZero at h ⊢
  rw [numOrbits_mul_comm, Set.pair_comm, ← h]
  omega

/-- Genus zero does not depend on the orientation. -/
theorem IsGenusZero.inv (h : IsGenusZero σ τ) : IsGenusZero σ⁻¹ τ⁻¹ := by
  unfold IsGenusZero at h ⊢
  have hpair : numOrbits ({σ⁻¹, τ⁻¹} : Set (Perm D)) = numOrbits {σ, τ} :=
    numOrbits_congr (by rw [← Set.inv_singleton, ← Set.inv_insert, Subgroup.closure_inv])
  rw [hpair, ← mul_inv_rev, numOrbits_inv, numOrbits_inv, numOrbits_inv, numOrbits_mul_comm, h]

/-- Three permutations with product one play the same role for genus zero. -/
theorem IsGenusZero.rotate (h : IsGenusZero σ τ) : IsGenusZero τ (σ * τ)⁻¹ := by
  unfold IsGenusZero at h ⊢
  have hpair : numOrbits ({τ, (σ * τ)⁻¹} : Set (Perm D)) = numOrbits {σ, τ} := by
    have hl : ∀ a b : Perm D, a ∈ Subgroup.closure ({a, b} : Set (Perm D)) := fun a b =>
      Subgroup.subset_closure (Set.mem_insert _ _)
    have hr : ∀ a b : Perm D, b ∈ Subgroup.closure ({a, b} : Set (Perm D)) := fun a b =>
      Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
    refine numOrbits_congr (le_antisymm ?_ ?_) <;> rw [Subgroup.closure_le]
    · rintro g (rfl | rfl)
      exacts [hr _ _, inv_mem (mul_mem (hl _ _) (hr _ _))]
    · rintro g (rfl | rfl)
      · have := mul_mem (inv_mem (hr τ (g * τ)⁻¹)) (inv_mem (hl τ (g * τ)⁻¹))
        rwa [inv_inv, mul_inv_cancel_right] at this
      · exact hl _ _
  rw [hpair, numOrbits_inv, mul_inv_rev, mul_inv_cancel_left, numOrbits_inv, ← h]
  omega

/-- **Splitting a cycle** of one of the permutations keeps genus zero. -/
theorem IsGenusZero.swap_mul [Finite D] [DecidableEq D] (h : IsGenusZero σ τ) {p q : D}
    (hpq : σ.SameCycle p q) : IsGenusZero (swap p q * σ) τ := by
  by_cases hne : p = q
  · rwa [hne, swap_self, ← Perm.one_def, one_mul]
  by_cases hν : (σ * τ).SameCycle p q
  · exact (h.swap_mul_split hne hpq hν).1
  have h₁ := card_cycles_swap_mul_of_sameCycle σ hpq hne
  have h₂ := card_cycles_swap_mul_of_not_sameCycle (σ * τ) hν
  have h₃ : SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ =
      SameCycle.setoid σ ⊔ SameCycle.setoid τ := by
    refine le_antisymm (sup_le_sup_right (setoid_swap_mul_le hpq) _)
      (sup_le (fun u v huv => ?_) le_sup_right)
    set R := SameCycle.setoid (swap p q * σ) ⊔ SameCycle.setoid τ
    have hR : R p q := sameCycle_setoid_mul_le (swap p q * σ) τ
      (by rw [mul_assoc]; exact sameCycle_swap_mul_of_not_sameCycle (σ * τ) hν)
    rcases sameCycle_of_swap_mul R le_sup_left huv with e | ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact e
    · exact R.trans e₁ (R.trans hR (R.symm e₂))
    · exact R.trans e₁ (R.trans (R.symm hR) (R.symm e₂))
  rw [isGenusZero_iff] at h ⊢
  rw [h₃, mul_assoc]
  omega

end CombinatorialMapB

open CombinatorialMapB

namespace FurtherTheory

section FirstReturn

variable {D : Type*} [Fintype D] {p : D → Prop} [DecidablePred p]

/-- Taking a point outside the set out of its cycle does not change the first returns. -/
theorem firstReturn_swap_mul [DecidableEq D] (f : Perm D) {z : D} (hz : ¬p z) :
    firstReturn (swap z (f z) * f) p = firstReturn f p := by
  set g := swap z (f z) * f with hg
  have hskip : ∀ x ≠ z, f x = z → g x = f (f x) ∧ f (f x) ≠ z := fun x hx h => by
    refine ⟨by rw [hg, mul_apply, h, swap_apply_left], fun e => hx (f.injective ?_)⟩
    rw [h] at e ⊢
    exact e.symm
  have hstay : ∀ x ≠ z, f x ≠ z → g x = f x := fun x hx h =>
    swap_apply_of_ne_of_ne h (f.injective.ne hx)
  have key : ∀ j x, x ≠ z → p (f^[j + 1] x) → (∀ i < j, ¬p (f^[i + 1] x)) →
      ∃ k, g^[k + 1] x = f^[j + 1] x ∧ ∀ i < k, ¬p (g^[i + 1] x) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro x hx hj hj'
    by_cases h : f x = z
    · obtain ⟨h₁, h₂⟩ := hskip x hx h
      obtain _ | _ | j := j
      · exact absurd (h ▸ hj) hz
      · exact ⟨0, h₁, by simp⟩
      · obtain ⟨k, hk, hk'⟩ := ih j (by omega) _ h₂ hj fun i hi => hj' (i + 2) (by omega)
        refine ⟨k + 1, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, h₁, hk]
          rfl
        · rintro (_ | i) hi
          · exact fun e : p (g x) => hj' 1 (by omega) (h₁ ▸ e : p (f (f x)))
          · rw [Function.iterate_succ_apply, h₁]
            exact hk' i (by omega)
    · have h₁ := hstay x hx h
      obtain _ | j := j
      · exact ⟨0, h₁, by simp⟩
      · obtain ⟨k, hk, hk'⟩ := ih j (by omega) _ h hj fun i hi => hj' (i + 1) (by omega)
        refine ⟨k + 1, ?_, ?_⟩
        · rw [Function.iterate_succ_apply, h₁, hk]
          rfl
        · rintro (_ | i) hi
          · exact fun e : p (g x) => hj' 0 (by omega) (h₁ ▸ e : p (f x))
          · rw [Function.iterate_succ_apply, h₁]
            exact hk' i (by omega)
  refine Equiv.ext fun x => ?_
  obtain ⟨j, h, hj⟩ := exists_firstReturn_eq f x
  obtain ⟨k, hk, hk'⟩ := key j x (fun e => hz (e ▸ x.2)) (h ▸ (firstReturn f p x).2) hj
  exact firstReturn_eq (hk.trans h.symm) hk'

/-- **Taking first returns** of both permutations keeps genus zero. -/
theorem isGenusZero_firstReturn_firstReturn {f t : Perm D} (h : IsGenusZero f t) :
    IsGenusZero (firstReturn f p) (firstReturn t p) := by
  classical
  have key : ∀ S : Finset D, (∀ z ∈ S, ¬p z) → ∃ t' : Perm D, IsGenusZero f t' ∧
      firstReturn t' p = firstReturn t p ∧ ∀ z ∈ S, t' z = z := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨t, h, rfl, by simp⟩
    | insert z S _ ih =>
      intro hS
      obtain ⟨t', h₁, h₂, h₃⟩ := ih fun y hy => hS y (Finset.mem_insert_of_mem hy)
      refine ⟨swap z (t' z) * t', (h₁.symm.swap_mul (sameCycle_apply_right.2 .rfl)).symm,
        (firstReturn_swap_mul t' (hS z (Finset.mem_insert_self _ _))).trans h₂, fun y hy => ?_⟩
      by_cases hyz : y = z
      · rw [hyz, mul_apply, swap_apply_right]
      · have hy' := h₃ y (Finset.mem_of_mem_insert_of_ne hy hyz)
        rw [mul_apply, hy', swap_apply_of_ne_of_ne hyz]
        exact fun e => hyz (t'.injective (hy'.trans e))
  obtain ⟨t', h₁, h₂, h₃⟩ := key (Finset.univ.filter fun d => ¬p d) (by simp)
  have ht : ∀ d, ¬p d → t' d = d := fun d hd => h₃ d (by simpa using hd)
  have := isGenusZero_firstReturn ht h₁
  rwa [← h₂, show firstReturn t' p = t'.subtypePerm (apply_mem_iff_of_fix ht) from
    Equiv.ext fun x => firstReturn_eq (j := 0) rfl (by simp)]

end FirstReturn

variable (P : PD)

/-- The walk round the regions and the strands above the plane make a map of genus zero. -/
theorem isGenusZero_alongStrand : IsGenusZero (regionWalk P) (alongStrand P) := by
  classical
  -- at the crossings of a finite set the strand above goes straight on
  have key : ∀ S : Finset P.Crossing, ∃ o : Perm P.Dart,
      IsGenusZero (o * P.rotPerm⁻¹) P.nextCorner ∧
        ∀ d, o d = if d.1 ∈ S ∧ P.isOver d then P.opp d else d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      have h := P.isGenusZero.rotate.rotate.inv.symm
      rwa [inv_inv, mul_inv_rev, mul_inv_cancel_left, mul_inv_rev, inv_inv, inv_inv] at h
    | insert c S hc ih =>
      obtain ⟨o, h, ho⟩ := ih
      obtain ⟨x, rfl, hx⟩ : ∃ x : P.Dart, x.1 = c ∧ P.isOver x := by
        by_cases h : P.isOver (c, 0)
        · exact ⟨_, rfl, h⟩
        · exact ⟨_, rfl, (P.isOver_rot c 0).trans (by simpa using h)⟩
      have hback : ∀ i, (o * P.rotPerm⁻¹) (x.1, i) = (x.1, i - 1) := fun i =>
        (ho _).trans (if_neg fun e => hc e.1)
      refine ⟨swap x (P.opp x) * o, ?_, fun d => ?_⟩
      · rw [mul_assoc]
        refine h.swap_mul ⟨2, ?_⟩
        rw [zpow_two, mul_apply, hback, hback]
        exact Prod.ext rfl ((by decide : ∀ i : ZMod 4, i - 1 - 1 = i + 2) x.2)
      · rw [mul_apply, ho]
        by_cases hd : d.1 = x.1
        · rw [if_neg fun e => hc (hd ▸ e.1), hd]
          by_cases hd' : P.isOver d
          · rw [if_pos ⟨Finset.mem_insert_self _ _, hd'⟩]
            obtain rfl | rfl : d = x ∨ d = P.opp x := by
              obtain ⟨c, i⟩ := x
              obtain ⟨c, k⟩ := d
              obtain rfl : c = _ := hd
              rw [P.isOver_eq] at hx hd'
              have key : ∀ (b : Bool) (i k : ZMod 4), (decide (i = 1 ∨ i = 3) == b) = true →
                  (decide (k = 1 ∨ k = 3) == b) = true → k = i ∨ k = i + 2 := by decide
              exact (key _ i k hx hd').imp (congrArg _) (congrArg _)
            · exact swap_apply_left _ _
            · rw [swap_apply_right, opp_opp]
          · rw [if_neg fun e => hd' e.2]
            refine swap_apply_of_ne_of_ne (fun e => hd' (e ▸ hx)) fun e => hd' ?_
            rwa [e, isOver_opp]
        · have hne : ∀ y z : P.Dart, y.1 = d.1 → z.1 = x.1 → y ≠ z := fun y z hy hz e =>
            hd (hy.symm.trans ((congrArg Prod.fst e).trans hz))
          simp only [Finset.mem_insert, hd, false_or]
          split_ifs
          · exact swap_apply_of_ne_of_ne (hne _ _ rfl rfl) (hne _ _ rfl rfl)
          · exact swap_apply_of_ne_of_ne (hne _ _ rfl rfl) (hne _ _ rfl rfl)
  obtain ⟨o, h, ho⟩ := key Finset.univ
  replace ho : ∀ d, o d = if P.isOver d then P.opp d else d := fun d => by simpa using ho d
  have hoo : ∀ d, o (o d) = d := fun d => by
    by_cases hd : P.isOver d
    · rw [ho d, if_pos hd, ho, isOver_opp, if_pos hd, opp_opp]
    · rw [ho d, if_neg hd, ho, if_neg hd]
  have h' := h.rotate
  rw [show (o * P.rotPerm⁻¹ * P.nextCorner)⁻¹ = P.edgePerm * o from
    inv_eq_of_mul_eq_one_right (Equiv.ext fun d => ?_)] at h'
  · have := isGenusZero_firstReturn_firstReturn (p := fun d => P.isOver d = false) h'
    rwa [show firstReturn (P.edgePerm * o) (fun d => P.isOver d = false) = alongStrand P from
      Equiv.ext fun x => ?_] at this
    obtain ⟨j, hj, hj'⟩ := exists_firstReturn_eq (P.edgePerm * P.oppPerm) (throughCrossing P x)
    have hiter : ∀ i ≤ j, (P.edgePerm * o)^[i + 1] x =
        (P.edgePerm * P.oppPerm)^[i + 1] (throughCrossing P x) := by
      intro i
      induction i with
      | zero =>
        intro _
        show P.edge (o x) = P.edge (P.opp (P.opp x))
        rw [ho, if_neg (by simp [x.2]), opp_opp]
      | succ i ih =>
        intro hi
        rw [Function.iterate_succ_apply', ih (by omega), Function.iterate_succ_apply' _ (i + 1)]
        exact congrArg P.edge ((ho _).trans (if_pos (by simpa using hj' i (by omega))))
    exact firstReturn_eq ((hiter j le_rfl).trans hj.symm) fun i hi => hiter i hi.le ▸ hj' i hi
  · show o (P.rotPerm.symm (P.rotPerm (P.edge (P.edge (o d))))) = d
    rw [P.edge_edge, symm_apply_apply, hoo]

/-- The map with given faces and given pairs of darts has genus zero if the two permutations
have. -/
theorem isGenusZero_mapOfWalk {D : Type*} [Finite D] {w f : Perm D} (hf : ∀ d, f (f d) = d)
    (hne : ∀ d, f d ≠ d) (h : IsGenusZero w f) :
    IsGenusZero (mapOfWalk w f hf hne).rot (mapOfWalk w f hf hne).flip := by
  have := h.symm.rotate.rotate.inv
  rwa [inv_inv, inv_inv, mul_inv_rev, mul_inv_cancel_left,
    inv_eq_of_mul_eq_one_left (Equiv.ext hf)] at this

/-- The white faces and the strands above the plane make a map of genus zero, whatever cuts along
non-prime arcs are made. -/
theorem isGenusZero_of_reflTransGen {w : Perm (UnderEnd P)}
    (hw : ReflTransGen (IsArcCut P) (regionWalk P) w) : IsGenusZero w (alongStrand P) := by
  induction hw with
  | refl => exact isGenusZero_alongStrand P
  | tail _ hcut ih =>
    obtain ⟨e, f, -, hef, -, rfl⟩ := hcut
    rw [mul_swap_eq_swap_mul]
    exact ih.swap_mul (sameCycle_apply_left.2 (sameCycle_apply_right.2 hef))

/-- **The upper polyhedron has genus zero**: its boundary is a sphere, or several spheres. -/
theorem isGenusZero_upperPolyhedron :
    IsGenusZero (upperPolyhedron P).rot (upperPolyhedron P).flip :=
  isGenusZero_medialMap _ (isGenusZero_mapOfWalk _ _
    (isGenusZero_of_reflTransGen P (existsUnique_isWhiteFaceWalk P).choose_spec.1.1))

end FurtherTheory
