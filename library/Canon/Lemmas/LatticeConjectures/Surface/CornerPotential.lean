/-
Potentials on the corners of a crossing flat labelling.
-/
import Canon.Lemmas.LatticeConjectures.LevinWen.Gauge
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.Tactic.Group

/-!
# Corner potentials of a crossing flat labelling

The corner of a dart `d` is the place of the face on its left at its vertex. A crossing flat
labelling `c` of a trivalent map has, at each vertex, transports `t` between the corners, with
`c d = t d * (t (rot⁻¹ d))⁻¹`, and the change of `t` along a side of a face is a flat connection
in the edge paths. Where this connection has a potential, the transports can be chosen so that
they do not change along the sides.

## Main results

* `LatticeConjectures.exists_cornerTransport`: the transports exist.
* `LatticeConjectures.isFlat_cornerShift`: their change along the sides is flat.
* `LatticeConjectures.exists_cornerPotential`: the choice constant along a set of sides on
  which flat connections have potentials.
-/

namespace LatticeConjectures

open CombinatorialMapB

variable {D V E F : Type*} [Finite D] {G : Type*} [Group G] {Γ : CombinatorialMapB D V E F}

/-- At every vertex of a trivalent map a crossing flat labelling has transports between the
corners: crossing a dart leads from the corner before it to its own corner. -/
theorem exists_cornerTransport (hΓ : Γ.IsTrivalent) {c : D → G} (hc : IsCrossingFlat Γ c) :
    ∃ t : D → G, ∀ d, c d = t d * (t (Γ.rot.symm d))⁻¹ := by
  classical
  let root : D → D := fun d => Function.surjInv Γ.vert_surjective (Γ.vert d)
  let t : D → G := fun d =>
    if d = root d then 1
    else if d = Γ.rot (root d) then c d else c d * c (Γ.rot (root d))
  refine ⟨t, fun d => ?_⟩
  have hv : Γ.vert d = Γ.vert (root d) :=
    (Function.surjInv_eq Γ.vert_surjective (Γ.vert d)).symm
  have hroot : ∀ x, Γ.vert x = Γ.vert d → root x = root d := fun x hx => by simp only [root, hx]
  have hr0 : root (root d) = root d := hroot _ hv.symm
  have hr1 : root (Γ.rot (root d)) = root d := hroot _ (by rw [vert_rot_apply, hv])
  have hr2 : root (Γ.rot (Γ.rot (root d))) = root d :=
    hroot _ (by rw [vert_rot_apply, vert_rot_apply, hv])
  have t0 : t (root d) = 1 := by simp only [t, hr0, if_pos]
  have t1 : t (Γ.rot (root d)) = c (Γ.rot (root d)) := by
    simp only [t, hr1, if_neg (hΓ.rot_ne _), if_pos]
  have t2 : t (Γ.rot (Γ.rot (root d))) =
      c (Γ.rot (Γ.rot (root d))) * c (Γ.rot (root d)) := by
    simp only [t, hr2, if_neg (hΓ.rot_rot_ne _), if_neg (hΓ.rot_rot_ne_rot _)]
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv with h | h | h
  · rw [h, rot_symm_eq hΓ, t0, t2, one_mul]
    exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hc.vertex _)
  · rw [h, Equiv.symm_apply_apply, t0, t1, inv_one, mul_one]
  · rw [h, Equiv.symm_apply_apply, t1, t2, mul_inv_cancel_right]

/-- The product along a walk round a face of the changes of a function on the darts is the
change over the whole walk. -/
theorem prod_faceStep (t : D → G) (d : D) (n : ℕ) :
    ((List.range n).map fun k =>
        (t (((Γ.rot⁻¹ * Γ.flip) ^ k) d))⁻¹ *
          t ((Γ.rot⁻¹ * Γ.flip) (((Γ.rot⁻¹ * Γ.flip) ^ k) d))).prod =
      (t d)⁻¹ * t (((Γ.rot⁻¹ * Γ.flip) ^ n) d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
      List.prod_singleton, mul_assoc, mul_inv_cancel_left, pow_succ' (Γ.rot⁻¹ * Γ.flip) n]
    rfl

/-- The change of the transports along the sides, seen from the face on the left, is a flat
connection. -/
theorem isFlat_cornerShift {c t : D → G} (hflip : ∀ d, c (Γ.flip d) = (c d)⁻¹)
    (ht : ∀ d, c d = t d * (t (Γ.rot.symm d))⁻¹) :
    Γ.IsFlat fun d => (t d)⁻¹ * t (Γ.rot.symm (Γ.flip d)) := by
  refine ⟨fun d => ?_, fun d n hn => ?_⟩
  · have h := hflip d
    rw [ht, ht d, mul_inv_rev, inv_inv, mul_inv_eq_iff_eq_mul] at h
    simp only [Γ.flip_flip, h]
    group
  · refine (prod_faceStep t d n).trans ?_
    rw [hn, inv_mul_cancel]

/-- Where all flat connections with values in `G` have potentials, a crossing flat labelling has
transports that are constant along the sides: on the darts in `K` the corners at the two ends of
the side on the left agree. -/
theorem exists_cornerPotential (hΓ : Γ.IsTrivalent) (K : D → Prop)
    (hK : ∀ ψ : D → G, Γ.IsFlat ψ → ∃ pot : V → G, ∀ d, K d →
      ψ d = (pot (Γ.vert d))⁻¹ * pot (Γ.vert (Γ.flip d)))
    {c : D → G} (hc : IsCrossingFlat Γ c) :
    ∃ L : D → G, (∀ d, L d = c d * L (Γ.rot.symm d)) ∧
      ∀ d, K d → L (Γ.rot.symm (Γ.flip d)) = L d := by
  obtain ⟨t, ht⟩ := exists_cornerTransport hΓ hc
  obtain ⟨pot, hpot⟩ := hK _ (isFlat_cornerShift hc.flip ht)
  have hv : ∀ d, Γ.vert (Γ.rot.symm d) = Γ.vert d := fun d => by
    conv_rhs => rw [← Γ.rot.apply_symm_apply d, vert_rot_apply]
  refine ⟨fun d => t d * (pot (Γ.vert d))⁻¹, fun d => ?_, fun d hd => ?_⟩
  · simp only [hv, ht d]
    group
  · simp only [hv]
    rw [inv_mul_eq_iff_eq_mul.1 (hpot d hd)]
    group

end LatticeConjectures
