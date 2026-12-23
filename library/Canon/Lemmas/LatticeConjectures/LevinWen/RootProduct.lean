import Canon.FusionTheory.LevinWen
import Canon.Lemmas.CombinatorialMap.Trivalent
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Products over the roots of a branching

In a trivalent map with a branching every dart shares its vertex with exactly one root, so a
product over the darts is a product over the roots of the three darts at each of their vertices.
If each edge has a factor, counted at the vertex where it starts and inversely at the vertex where
it ends, the product over all roots is `1` (`prod_root_ratio`).
-/

namespace LatticeConjectures.LevinWen

variable {D V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {dir : E → D} {A : Type*} [CommGroup A]

omit [DecidableEq D] in
/-- Of the three darts at a vertex of a trivalent map with a branching exactly one is a root. -/
theorem isRoot_exactlyOne (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (d : D) :
    (Γ.IsRoot dir d ∨ Γ.IsRoot dir (Γ.rot d) ∨ Γ.IsRoot dir (Γ.rot (Γ.rot d))) ∧
      ¬(Γ.IsRoot dir d ∧ Γ.IsRoot dir (Γ.rot d)) ∧
      ¬(Γ.IsRoot dir d ∧ Γ.IsRoot dir (Γ.rot (Γ.rot d))) ∧
      ¬(Γ.IsRoot dir (Γ.rot d) ∧ Γ.IsRoot dir (Γ.rot (Γ.rot d))) := by
  obtain ⟨⟨x, hx, hxo⟩, ⟨y, hy, hyi⟩⟩ := hb.2 (Γ.vert d)
  have h3 := hΓ.rot_rot_rot d
  have hout : dir (Γ.edge d) = d ∨ dir (Γ.edge (Γ.rot d)) = Γ.rot d ∨
      dir (Γ.edge (Γ.rot (Γ.rot d))) = Γ.rot (Γ.rot d) := by
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hx with e | e | e <;> subst e <;> tauto
  have hin : dir (Γ.edge d) ≠ d ∨ dir (Γ.edge (Γ.rot d)) ≠ Γ.rot d ∨
      dir (Γ.edge (Γ.rot (Γ.rot d))) ≠ Γ.rot (Γ.rot d) := by
    rcases hΓ.eq_or_eq_or_eq_of_vert_eq hy with e | e | e <;> subst e <;> tauto
  unfold CombinatorialMapB.IsRoot
  rw [h3]
  tauto

/-- A product over all darts is a product over the roots of the factors of the three darts at
each. -/
theorem prod_darts_eq_prod_root (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (g : D → A) :
    ∏ d, g d = ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
      g r * g (Γ.rot r) * g (Γ.rot (Γ.rot r)) := by
  have hsplit : ∀ d, g d = (if Γ.IsRoot dir d then g d else 1) *
      (if Γ.IsRoot dir (Γ.rot d) then g d else 1) *
      (if Γ.IsRoot dir (Γ.rot (Γ.rot d)) then g d else 1) := fun d => by
    have := isRoot_exactlyOne hΓ hb d
    split_ifs <;> simp_all
  have h1 : ∏ d, (if Γ.IsRoot dir (Γ.rot d) then g d else 1) =
      ∏ r, if Γ.IsRoot dir r then g (Γ.rot (Γ.rot r)) else 1 := by
    rw [← Equiv.prod_comp Γ.rot fun r => if Γ.IsRoot dir r then g (Γ.rot (Γ.rot r)) else 1]
    simp only [hΓ.rot_rot_rot]
  have h2 : ∏ d, (if Γ.IsRoot dir (Γ.rot (Γ.rot d)) then g d else 1) =
      ∏ r, if Γ.IsRoot dir r then g (Γ.rot r) else 1 := by
    rw [← Equiv.prod_comp (Γ.rot.trans Γ.rot) fun r => if Γ.IsRoot dir r then g (Γ.rot r) else 1]
    simp only [Equiv.trans_apply, hΓ.rot_rot_rot]
  calc ∏ d, g d = ∏ d, ((if Γ.IsRoot dir d then g d else 1) *
        (if Γ.IsRoot dir (Γ.rot d) then g d else 1) *
        (if Γ.IsRoot dir (Γ.rot (Γ.rot d)) then g d else 1)) :=
      Finset.prod_congr rfl fun d _ => hsplit d
    _ = ∏ r, if Γ.IsRoot dir r then g r * g (Γ.rot r) * g (Γ.rot (Γ.rot r)) else 1 := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, h2, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun r _ => by
        split_ifs <;> simp [mul_comm, mul_left_comm]
    _ = _ := (Finset.prod_filter _ _).symm

/-- Factors of the edges telescope over the roots: each edge counts once where it starts and once
inversely where it ends. At a root that leaves (a fusion vertex) the root is the only edge that
starts, at one that enters (a splitting vertex) the only edge that ends. -/
theorem prod_root_ratio (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (f : E → A) :
    (∏ r ∈ Finset.univ.filter (Γ.IsRoot dir),
      if dir (Γ.edge r) = r then
        f (Γ.edge r) / (f (Γ.edge (Γ.firstLeg dir r)) * f (Γ.edge (Γ.secondLeg dir r)))
      else f (Γ.edge (Γ.firstLeg dir r)) * f (Γ.edge (Γ.secondLeg dir r)) / f (Γ.edge r)) = 1 := by
  let g : D → A := fun d => if dir (Γ.edge d) = d then f (Γ.edge d) else (f (Γ.edge d))⁻¹
  have hg : ∏ d, g d = 1 := by
    refine Finset.prod_involution (fun d _ => Γ.flip d) (fun d _ => ?_)
      (fun d _ _ => Γ.flip_ne d) (fun d _ => Finset.mem_univ _) (fun d _ => Γ.flip_flip d)
    have he : Γ.edge (Γ.flip d) = Γ.edge d := Γ.edge_flip_apply d
    change (if dir (Γ.edge d) = d then _ else _) *
      (if dir (Γ.edge (Γ.flip d)) = Γ.flip d then _ else _) = (1 : A)
    rw [he]
    rcases (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hb.1 (Γ.edge d)).symm with h | h
    · rw [if_pos h, if_neg (by rw [h]; exact (Γ.flip_ne d).symm), mul_inv_cancel]
    · rw [if_pos h, if_neg (by rw [h]; exact Γ.flip_ne d), inv_mul_cancel]
  rw [prod_darts_eq_prod_root hΓ hb g] at hg
  rw [← hg]
  refine Finset.prod_congr rfl fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := (Finset.mem_filter.1 hr).2
  simp only [g, CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg]
  by_cases h : dir (Γ.edge r) = r
  · simp only [if_pos h, if_neg (hr1.1 h), if_neg (hr2.1 h)]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]
  · simp only [if_neg h, if_pos (not_not.1 (mt hr1.2 h)), if_pos (not_not.1 (mt hr2.2 h))]
    simp [div_eq_mul_inv, mul_comm, mul_assoc]

end LatticeConjectures.LevinWen
