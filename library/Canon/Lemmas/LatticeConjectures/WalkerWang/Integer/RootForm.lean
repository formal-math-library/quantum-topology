import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.PointPotential
import Canon.FusionTheory.LevinWen

/-!
# The ribbon form at the roots

With the cut of every vertex at its root, the ribbon form is a sum of one term for each vertex:
the pairing of the first flow at the second leg with the second flow at the first leg, negative
at a splitting vertex and positive at a fusion vertex.

## Main results

* `LatticeConjectures.ribbonForm_eq_sum_roots`: the ribbon form at the roots.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (r : V → D) (dir : E → D)
  {A B L : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup L]

/-- A sum over all darts, vertex by vertex. -/
theorem sum_eq_sum_vert [Fintype V] [DecidableEq V] (hΓ : Γ.IsTrivalent)
    (hr : ∀ v, Γ.vert (r v) = v) (f : D → A) :
    ∑ d, f d = ∑ v, (f (r v) + f (Γ.rot (r v)) + f (Γ.rot (Γ.rot (r v)))) := by
  rw [← Finset.sum_fiberwise Finset.univ Γ.vert f]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_filter, sum_ite_vert Γ r hΓ hr]

/-- With the cut at the roots the ribbon form has one term for each vertex: the second leg of
the first flow paired with the first leg of the second one, negative where the vertex splits. -/
theorem ribbonForm_eq_sum_roots [Fintype V] [DecidableEq V] (hΓ : Γ.IsTrivalent)
    (hr : ∀ v, Γ.vert (r v) = v) (hroot : ∀ v, Γ.IsRoot dir (r v)) (m : A →+ B →+ L)
    (w : D → A) {z : D → B}
    (hw₀ : ∀ d, w d + w (Γ.rot d) + w (Γ.rot (Γ.rot d)) = 0)
    (hz₀ : ∀ d, z d + z (Γ.rot d) + z (Γ.rot (Γ.rot d)) = 0) :
    ribbonForm Γ r dir m w z = ∑ v, if dir (Γ.edge (r v)) = r v then
      m (w (Γ.secondLeg dir (r v))) (z (Γ.firstLeg dir (r v)))
    else -m (w (Γ.secondLeg dir (r v))) (z (Γ.firstLeg dir (r v))) := by
  rw [ribbonForm_apply, sum_eq_sum_vert Γ r hΓ hr]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hb : sumBefore Γ r z (r v) = 0 := by simp [sumBefore, hr]
  have hwr : w (r v) = -(w (Γ.rot (r v)) + w (Γ.rot (Γ.rot (r v)))) :=
    eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans (hw₀ _))
  have hzr : z (r v) = -(z (Γ.rot (r v)) + z (Γ.rot (Γ.rot (r v)))) :=
    eq_neg_of_add_eq_zero_left ((add_assoc _ _ _).symm.trans (hz₀ _))
  obtain ⟨h1, h2⟩ := hroot v
  simp only [leftPotential_apply, sumAfter, firstLeg, secondLeg,
    sumBefore_rot Γ r hΓ hr (hz₀ (r v)), sumBefore_rot Γ r hΓ hr (hz₀ (Γ.rot (r v))), hb]
  by_cases h : dir (Γ.edge (r v)) = r v
  · simp only [if_pos h, if_neg (h1.1 h), if_neg (h2.1 h), hwr, hzr, zero_add, map_add, map_neg,
      AddMonoidHom.add_apply, AddMonoidHom.neg_apply]
    abel
  · simp only [if_neg h, if_pos (not_not.1 (h1.not.1 h)), if_pos (not_not.1 (h2.not.1 h)), hwr,
      hzr, zero_add, map_add, map_neg, map_zero]
    abel

end LatticeConjectures
