import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Reflection of a map at some vertices

Inverting the rotation of a combinatorial map at a set of vertices, given by `σ : V → Bool`,
gives a map with the same darts, vertices and edges. When `σ` is constant along edges it is the
mirror image of some components of the surface.

## Main definitions

* `LatticeConjectures.Reflection.map`: the map with its rotation inverted where `σ` holds.
* `LatticeConjectures.Reflection.branch`: the orientation reversed where `σ` holds.

## Main results

* `LatticeConjectures.Reflection.isTrivalent_map`, `isBranching_branch`: trivalence and branchings
  are kept.
-/

namespace LatticeConjectures.Reflection

open Equiv Equiv.Perm CombinatorialMapB

variable {D V E F : Type*} [Finite D] (Γ : CombinatorialMapB D V E F) (σ : V → Bool)

/-- The rotation, inverted at the vertices where `σ` holds. -/
def rot : Perm D where
  toFun d := if σ (Γ.vert d) then Γ.rot.symm d else Γ.rot d
  invFun d := if σ (Γ.vert d) then Γ.rot d else Γ.rot.symm d
  left_inv d := by
    have h : Γ.vert (Γ.rot.symm d) = Γ.vert d := by
      simpa using (Γ.vert_rot_apply (Γ.rot.symm d)).symm
    cases hσ : σ (Γ.vert d) <;> simp [hσ, h, Γ.vert_rot_apply]
  right_inv d := by
    have h : Γ.vert (Γ.rot.symm d) = Γ.vert d := by
      simpa using (Γ.vert_rot_apply (Γ.rot.symm d)).symm
    cases hσ : σ (Γ.vert d) <;> simp [hσ, h, Γ.vert_rot_apply]

/-- Where `σ` holds the new rotation is the inverse one. -/
theorem rot_of_true {d : D} (h : σ (Γ.vert d) = true) : rot Γ σ d = Γ.rot.symm d :=
  if_pos h

/-- Elsewhere the rotation is unchanged. -/
theorem rot_of_false {d : D} (h : σ (Γ.vert d) = false) : rot Γ σ d = Γ.rot d :=
  if_neg (by simp [h])

/-- Powers of the new rotation are powers of the old one or of its inverse. -/
theorem rot_pow_apply (n : ℕ) (d : D) :
    (rot Γ σ ^ n) d = if σ (Γ.vert d) then (Γ.rot.symm ^ n) d else (Γ.rot ^ n) d := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hv : Γ.vert ((rot Γ σ ^ n) d) = Γ.vert d := by
      rw [ih]
      split_ifs
      · have h := Γ.vert_rot_pow_apply ((Γ.rot.symm ^ n) d) n
        rw [← Perm.inv_def, inv_pow, Perm.inv_def, apply_symm_apply] at h
        rw [← Perm.inv_def, inv_pow, Perm.inv_def]
        exact h.symm
      · exact Γ.vert_rot_pow_apply d n
    rw [pow_succ', Perm.mul_apply]
    cases hσ : σ (Γ.vert d)
    · rw [rot_of_false Γ σ (by rw [hv, hσ]), ih, hσ, if_neg (by simp), if_neg (by simp), pow_succ',
        Perm.mul_apply]
    · rw [rot_of_true Γ σ (by rw [hv, hσ]), ih, hσ, if_pos rfl, if_pos rfl, pow_succ',
        Perm.mul_apply]

/-- The cycles of the new rotation are those of the old one. -/
theorem sameCycle_rot (d d' : D) : (rot Γ σ).SameCycle d d' ↔ Γ.rot.SameCycle d d' := by
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    rw [rot_pow_apply]
    split_ifs
    · rw [← Perm.inv_def, inv_pow, ← zpow_natCast, ← zpow_neg]
      exact ⟨-n, rfl⟩
    · exact ⟨n, by simp⟩
  · intro h
    cases hσ : σ (Γ.vert d)
    · obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
      exact ⟨n, by rw [zpow_natCast, rot_pow_apply, hσ, if_neg (by simp)]⟩
    · obtain ⟨n, rfl⟩ := (sameCycle_inv.2 h).exists_nat_pow_eq
      exact ⟨n, by rw [zpow_natCast, rot_pow_apply, hσ, if_pos rfl, Perm.inv_def]⟩

/-- The faces of the reflected map: the cycles of its face permutation. -/
def Face : Type _ :=
  Quotient (SameCycle.setoid ((rot Γ σ)⁻¹ * Γ.flip))

/-- The map with its rotation inverted where `σ` holds. -/
def map : CombinatorialMapB D V E (Face Γ σ) where
  rot := rot Γ σ
  flip := Γ.flip
  vert := Γ.vert
  edge := Γ.edge
  face d := Quotient.mk'' d
  flip_flip := Γ.flip_flip
  flip_ne := Γ.flip_ne
  vert_surjective := Γ.vert_surjective
  edge_surjective := Γ.edge_surjective
  face_surjective := Quotient.mk''_surjective
  vert_eq_iff d d' := (Γ.vert_eq_iff d d').trans (sameCycle_rot Γ σ d d').symm
  edge_eq_iff := Γ.edge_eq_iff
  face_eq_iff _ _ := Quotient.eq''

/-- Reflection keeps a map trivalent. -/
theorem isTrivalent_map (h : Γ.IsTrivalent) : (map Γ σ).IsTrivalent := fun d => by
  have e : ∀ x, Γ.rot.symm x = Γ.rot (Γ.rot x) := fun x =>
    Γ.rot.symm_apply_eq.2 (h.rot_rot_rot x).symm
  change rot Γ σ (rot Γ σ (rot Γ σ d)) = d ∧ rot Γ σ d ≠ d
  cases hσ : σ (Γ.vert d)
  · simp [rot_of_false, hσ, Γ.vert_rot_apply, h.rot_rot_rot, h.rot_ne]
  · simp [rot_of_true, e, hσ, Γ.vert_rot_apply, h.rot_rot_rot, h.rot_rot_ne]

/-- An orientation with the edges at the vertices where `σ` holds reversed. -/
def branch (dir : E → D) (e : E) : D :=
  if σ (Γ.vert (dir e)) then Γ.flip (dir e) else dir e

/-- Where `σ` holds a dart leaves in the new orientation exactly when it entered. -/
theorem branch_edge_eq_iff {dir : E → D} (hdir : ∀ e, Γ.edge (dir e) = e)
    (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) (d : D) :
    branch Γ σ dir (Γ.edge d) = d ↔ (dir (Γ.edge d) = d ↔ σ (Γ.vert d) = false) := by
  rcases (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hdir _).symm with h | h
  · cases hd : σ (Γ.vert d) <;> simp [branch, h, hd, Γ.flip_ne]
  · cases hd : σ (Γ.vert d) <;> simp [branch, h, hσ, hd, Γ.flip_flip, Γ.flip_ne]

/-- Reversing the edges of reflected components keeps a branching. -/
theorem isBranching_branch {dir : E → D} (hb : Γ.IsBranching dir)
    (hσ : ∀ d, σ (Γ.vert (Γ.flip d)) = σ (Γ.vert d)) :
    (map Γ σ).IsBranching (branch Γ σ dir) := by
  refine ⟨fun e => ?_, fun v => ?_⟩
  · change Γ.edge (branch Γ σ dir e) = e
    unfold branch
    split_ifs
    · rw [Γ.edge_flip_apply, hb.1]
    · exact hb.1 e
  · obtain ⟨⟨d, hd, hout⟩, d', hd', hin⟩ := hb.2 v
    change (∃ d, Γ.vert d = v ∧ branch Γ σ dir (Γ.edge d) = d) ∧
      ∃ d, Γ.vert d = v ∧ branch Γ σ dir (Γ.edge d) ≠ d
    simp only [Ne, branch_edge_eq_iff Γ σ hb.1 hσ]
    cases hv : σ v
    · exact ⟨⟨d, hd, by simp [hd, hv, hout]⟩, d', hd', by simp [hd', hv, hin]⟩
    · exact ⟨⟨d', hd', by simp [hd', hv, hin]⟩, d, hd, by simp [hd, hv, hout]⟩

end LatticeConjectures.Reflection
