/-
The surface on which the patch of a plaquette lies.
-/
import Canon.HigherFusion.WalkerWang.Patch

/-!
# The surface of a patch

When all legs of a plaquette lie on one side of its boundary, the prism that closes up the boundary
and its legs lies on a sphere: its faces are the plaquette, its copy and one square between any two
neighbouring legs.

## Main results

* `HigherFusion.WalkerWang.Patch.prism_hasGenus_zero`: the genus of such a prism is zero.
-/

open CombinatorialMapB

attribute [-simp] finRotate_apply finRotate_symm_apply

namespace HigherFusion.WalkerWang.Patch

/-- An equivalence relation on a cycle that holds between neighbours holds everywhere. -/
theorem rel_of_finRotate {k : ℕ} {r : Fin k → Fin k → Prop} (hr : Equivalence r)
    (h : ∀ i, r i (finRotate k i)) (i j : Fin k) : r i j := by
  obtain _ | k := k
  · exact i.elim0
  have h0 : ∀ i, r 0 i := fun i => by
    induction i using Fin.induction with
    | zero => exact hr.refl _
    | succ i ih =>
      have := h i.castSucc
      rw [finRotate_apply, Fin.coeSucc_eq_succ] at this
      exact hr.trans ih this
  exact hr.trans (hr.symm (h0 i)) (h0 j)

/-- A permutation has as many cycles as an invariant function has values when each of them is
taken on one cycle only. -/
theorem card_cycles_eq {D G : Type*} [Finite D] {φ : Equiv.Perm D} (f : D → G) (b : G → D)
    (hf : ∀ d, f (φ d) = f d) (hb : ∀ g, f (b g) = g) (h : ∀ d, φ.SameCycle (b (f d)) d) :
    Nat.card (Quotient (Equiv.Perm.SameCycle.setoid φ)) = Nat.card G := by
  have hc : ∀ x y, φ.SameCycle x y → f x = f y := fun x y hxy => by
    obtain ⟨n, rfl⟩ := hxy.exists_nat_pow_eq
    clear hxy
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hf, ih]
  exact Nat.card_congr
    { toFun := Quotient.lift f hc
      invFun := fun g => Quotient.mk _ (b g)
      left_inv := fun q => q.inductionOn fun d => Quotient.sound (h d)
      right_inv := hb }

variable {k : ℕ} [NeZero k]

/-- The face on which a dart lies, when all legs turn in one sense: the plaquette, its copy or the
square before or after a leg. -/
def prismFace (o : Bool) (d : Dart k) : Bool ⊕ Fin k :=
  if d.2.2 = bif o ^^ d.1 then 0 else 1 then Sum.inl d.1
  else if d.1 = false ∧ d.2.2 ≠ 2 ∨ d.1 = true ∧ d.2.2 = 2 then Sum.inr d.2.1
  else Sum.inr (if o then (finRotate k).symm d.2.1 else finRotate k d.2.1)

/-- When all legs of a plaquette lie on one side of its boundary, the prism lies on a sphere. -/
theorem prism_hasGenus_zero (k : ℕ) [NeZero k] (o : Bool) :
    (prism fun _ : Fin k => o).HasGenus 0 := by
  refine ⟨⟨(false, 0, 0)⟩, ?_, ?_⟩
  · set M := prism fun _ : Fin k => o with hM
    have hr : Equivalence fun d d' : Dart k => ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d' :=
      ⟨fun d => ⟨1, one_mem _, rfl⟩,
        fun ⟨s, hs, h⟩ => ⟨s⁻¹, inv_mem hs, by simp [← h]⟩,
        fun ⟨s, hs, h⟩ ⟨t, ht, h'⟩ => ⟨t * s, mul_mem ht hs, by rw [Equiv.Perm.mul_apply, h, h']⟩⟩
    have hflip (d : Dart k) : ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = flipFun d :=
      ⟨M.flip, Subgroup.subset_closure (by simp), rfl⟩
    have hslot (c : Bool) (i : Fin k) (j j' : Fin 3) :
        ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s (c, i, j) = (c, i, j') := by
      obtain ⟨n, hn⟩ := (M.vert_eq_iff (c, i, j) (c, i, j')).1 rfl
      exact ⟨M.rot ^ n, zpow_mem (Subgroup.subset_closure (by simp)) n, hn⟩
    have hrim (i : Fin k) : ∃ s ∈ Subgroup.closure {M.rot, M.flip},
        s (false, i, 0) = (false, finRotate k i, 0) :=
      hr.trans (hslot false i 0 1) (hflip (false, i, 1))
    have h0 (d : Dart k) : ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s (false, 0, 0) = d := by
      obtain ⟨c, i, j⟩ := d
      have h1 := rel_of_finRotate (r := fun i i' => ∃ s ∈ Subgroup.closure {M.rot, M.flip},
        s (false, i, 0) = (false, i', 0)) ⟨fun i => hr.refl _, hr.symm, hr.trans⟩ hrim 0 i
      cases c
      · exact hr.trans h1 (hslot false i 0 j)
      · exact hr.trans (hr.trans h1 (hslot false i 0 2))
          (hr.trans (hflip (false, i, 2)) (hslot true i 2 j))
    exact fun d d' => hr.trans (hr.symm (h0 d)) (h0 d')
  · have hface : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
        ((rot fun _ : Fin k => o)⁻¹ * Function.Involutive.toPerm flipFun flipFun_flipFun))) =
        Nat.card (Bool ⊕ Fin k) := by
      set φ := (rot fun _ : Fin k => o)⁻¹ * Function.Involutive.toPerm flipFun flipFun_flipFun
        with hφ
      have step (d : Dart k) : φ.SameCycle d (φ d) := ⟨1, by simp⟩
      have hval (c : Bool) (i : Fin k) (j : Fin 3) : φ (c, i, j) =
          (rot fun _ : Fin k => o).symm (flipFun (c, i, j)) := rfl
      refine card_cycles_eq (prismFace o)
        (Sum.elim (fun c => (c, 0, bif o ^^ c then 0 else 1))
          fun i => (false, i, bif o then 1 else 0))
        ?_ ?_ ?_
      · rintro ⟨c, i, j⟩
        cases o <;> cases c <;> fin_cases j <;>
          simp [hφ, prismFace, rot, flipFun, predSlot, succSlot, Equiv.Perm.mul_apply]
      · rintro (c | i)
        · cases o <;> cases c <;> simp [prismFace]
        · cases o <;> simp [prismFace]
      · have hrim (c : Bool) (i : Fin k) :
            φ.SameCycle (c, 0, bif o ^^ c then 0 else 1) (c, i, bif o ^^ c then 0 else 1) := by
          refine rel_of_finRotate (r := fun i i' =>
            φ.SameCycle (c, i, bif o ^^ c then 0 else 1) (c, i', bif o ^^ c then 0 else 1))
            ⟨fun i => .refl _ _, .symm, .trans⟩ (fun i => ?_) 0 i
          have h1 := step (c, i, 1)
          have h2 := (step (c, finRotate k i, 0)).symm
          cases o <;> cases c <;>
            simp_all [rot, flipFun, predSlot, succSlot]
        rintro ⟨c, i, j⟩
        cases o
        · have h0 : φ.SameCycle (false, finRotate k i, 0) (false, i, 2) := by
            simpa [hval, rot, flipFun, predSlot, succSlot] using step (false, finRotate k i, 0)
          have h1 : φ.SameCycle (false, i, 2) (true, i, 1) := by
            simpa [hval, rot, flipFun, predSlot, succSlot] using step (false, i, 2)
          have h2 : φ.SameCycle (true, i, 2) (false, i, 0) := by
            simpa [hval, rot, flipFun, predSlot, succSlot] using step (true, i, 2)
          cases c <;> fin_cases j
          exacts [.refl _ _, hrim false i, h0, hrim true i, h0.trans h1, h2.symm]
        · have h0 : φ.SameCycle (false, (finRotate k).symm i, 1) (false, i, 2) := by
            simpa [hval, rot, flipFun, predSlot, succSlot] using
              step (false, (finRotate k).symm i, 1)
          have h1 : φ.SameCycle (false, i, 2) (true, i, 0) := by
            simpa [hval, rot, flipFun, predSlot, succSlot] using step (false, i, 2)
          have h2 : φ.SameCycle (true, i, 2) (false, i, 1) := by
            simpa [hval, rot, flipFun, predSlot, succSlot] using step (true, i, 2)
          cases c <;> fin_cases j
          exacts [hrim false i, .refl _ _, h0, h0.trans h1, hrim true i, h2.symm]
    rw [hface]
    simp

end HigherFusion.WalkerWang.Patch
