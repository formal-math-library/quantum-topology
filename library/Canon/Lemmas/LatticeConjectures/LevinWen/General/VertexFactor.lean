import Canon.Lemmas.LatticeConjectures.LevinWen.General.GaugeInterface
import Canon.Lemmas.CombinatorialMap.Trivalent
import Canon.Lemmas.LatticeConjectures.Basic

/-!
# The product of two vertex factors at a root

At a root of a trivalent map with a branching the product of two vertex factors is
a sum, over a channel at each corner and a bond at each dart of the vertex, of single ones.

## Main results

* `LatticeConjectures.LevinWenNet.root_out`, `root_in`: the three darts at a root.
* `LatticeConjectures.LevinWenNet.rootMatrix_mul_rootMatrix`.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {dir : E → D}

omit [DecidableEq D] in
/-- The darts before the three darts at a vertex, counted from the dart `r`. -/
theorem rot_symm_eq (hΓ : Γ.IsTrivalent) (r : D) :
    Γ.rot.symm r = Γ.rot (Γ.rot r) ∧ Γ.rot.symm (Γ.rot r) = r ∧
      Γ.rot.symm (Γ.rot (Γ.rot r)) = Γ.rot r := by
  refine ⟨?_, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _⟩
  rw [Equiv.symm_apply_eq, hΓ.rot_rot_rot]

/-- At a root where the edge leaves, both legs come in, and the corners are named from the
root. -/
theorem root_out (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot dir r)
    (h : dir (Γ.edge r) = r) :
    dir (Γ.edge (Γ.firstLeg dir r)) ≠ Γ.firstLeg dir r ∧
      dir (Γ.edge (Γ.secondLeg dir r)) ≠ Γ.secondLeg dir r ∧
      Γ.rot.symm (Γ.firstLeg dir r) = r ∧
      Γ.rot.symm (Γ.secondLeg dir r) = Γ.firstLeg dir r ∧
      Γ.rot.symm r = Γ.secondLeg dir r := by
  obtain ⟨e₁, e₂, e₃⟩ := rot_symm_eq hΓ r
  simp only [firstLeg, secondLeg, if_pos h]
  exact ⟨hr.1.1 h, hr.2.1 h, e₂, e₃, e₁⟩

/-- At a root where the edge comes in, both legs leave, and the corners are named from the first
leg. -/
theorem root_in (hΓ : Γ.IsTrivalent) {r : D} (hr : Γ.IsRoot dir r)
    (h : dir (Γ.edge r) ≠ r) :
    dir (Γ.edge (Γ.firstLeg dir r)) = Γ.firstLeg dir r ∧
      dir (Γ.edge (Γ.secondLeg dir r)) = Γ.secondLeg dir r ∧
      Γ.rot.symm (Γ.firstLeg dir r) = Γ.secondLeg dir r ∧
      Γ.rot.symm (Γ.secondLeg dir r) = r ∧ Γ.rot.symm r = Γ.firstLeg dir r := by
  obtain ⟨e₁, e₂, e₃⟩ := rot_symm_eq hΓ r
  simp only [firstLeg, secondLeg, if_neg h]
  refine ⟨?_, ?_, e₃, e₂, e₁⟩
  · by_contra hne
    exact h (hr.2.2 hne)
  · by_contra hne
    exact h (hr.1.2 hne)

/-- The darts at the vertex of a root are the root and its two legs. -/
theorem eq_root_or_leg (hΓ : Γ.IsTrivalent) {r d : D} (hd : Γ.vert d = Γ.vert r) :
    d = Γ.firstLeg dir r ∨ d = Γ.secondLeg dir r ∨ d = r := by
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq hd with e | e | e
  · exact Or.inr (Or.inr e)
  all_goals
    unfold firstLeg secondLeg
    split_ifs <;> simp [e]

/-- The two legs and the root are three darts. -/
theorem legs_ne (hΓ : Γ.IsTrivalent) (dir : E → D) (r : D) :
    Γ.firstLeg dir r ≠ Γ.secondLeg dir r ∧ Γ.firstLeg dir r ≠ r ∧
      Γ.secondLeg dir r ≠ r := by
  unfold firstLeg secondLeg
  split_ifs
  · exact ⟨(hΓ.rot_rot_ne_rot r).symm, hΓ.rot_ne r, hΓ.rot_rot_ne r⟩
  · exact ⟨hΓ.rot_rot_ne_rot r, hΓ.rot_rot_ne r, hΓ.rot_ne r⟩

/-- A function on the darts at the vertex of a root is three values: at the first leg, at the
second leg and at the root. -/
def rootFiberEquiv (hΓ : Γ.IsTrivalent) (dir : E → D) {r : D} {v : V}
    (hr : Γ.vert r = v) (P : Type*) : ({d // Γ.vert d = v} → P) ≃ P × P × P where
  toFun z := (z ⟨Γ.firstLeg dir r, (vert_legs (Γ := Γ) (dir := dir) r).1.trans hr⟩,
    z ⟨Γ.secondLeg dir r, (vert_legs (Γ := Γ) (dir := dir) r).2.trans hr⟩, z ⟨r, hr⟩)
  invFun t d :=
    if d.1 = Γ.firstLeg dir r then t.1 else if d.1 = Γ.secondLeg dir r then t.2.1 else t.2.2
  left_inv z := by
    funext ⟨d, hd⟩
    obtain ⟨n1, n2, n3⟩ := legs_ne hΓ dir r
    rcases eq_root_or_leg hΓ (dir := dir) (hd.trans hr.symm) with rfl | rfl | rfl
    · simp
    · simp [n1.symm]
    · simp [n2.symm, n3.symm]
  right_inv t := by
    obtain ⟨n1, n2, n3⟩ := legs_ne hΓ dir r
    simp [n1.symm, n2.symm, n3.symm]

variable {K : Bond T → Bond T → State T → State T → Bond T → ℂ}

/-- The product of the vertex factors of two strings at a root is the sum, over a channel at each
corner and a bond at each dart of the vertex, of the gauges at the three darts times the vertex
factor of the channels. The functions `i`, `m` may be anything that agrees with the summation
variable on the darts of the vertex. -/
theorem rootMatrix_mul_rootMatrix [DecidableEq V] (hK : IsBondGauge T K) (hΓ : Γ.IsTrivalent)
    {r : D} (hr : Γ.IsRoot dir r) {v : V} (hv : Γ.vert r = v) (σ τ : D → M) (g g' : D → Bond T)
    (ext : ({d // Γ.vert d = v} → State T × Bond T) → D → State T × Bond T)
    (hext : ∀ z d (h : Γ.vert d = v), ext z d = z ⟨d, h⟩) :
    rootMatrix T Γ dir σ g r * rootMatrix T Γ dir τ g' r =
      ∑ z : {d // Γ.vert d = v} → State T × Bond T,
        if ∀ d : {d // Γ.vert d = v}, IsChannel T (σ d.1) (τ d.1) (z d).1 then
          (∏ d : {d // Γ.vert d = v},
              dartGauge T Γ dir K d.1 (fun x => (ext z x).1) (g d.1) (g' d.1) (z d).2) •
            rootMatrix T Γ dir (fun x => (ext z x).1.2.2.1) (fun x => (ext z x).2) r
        else 0 := by
  obtain ⟨hv1, hv2⟩ := vert_legs (Γ := Γ) (dir := dir) r
  obtain ⟨n1, n2, n3⟩ := legs_ne hΓ dir r
  rw [← (rootFiberEquiv hΓ dir hv (State T × Bond T)).symm.sum_comp]
  have hz : ∀ t : (State T × Bond T) × (State T × Bond T) × (State T × Bond T),
      ext ((rootFiberEquiv hΓ dir hv _).symm t) (Γ.firstLeg dir r) = t.1 ∧
      ext ((rootFiberEquiv hΓ dir hv _).symm t) (Γ.secondLeg dir r) = t.2.1 ∧
      ext ((rootFiberEquiv hΓ dir hv _).symm t) r = t.2.2 := by
    intro t
    rw [hext _ _ (hv1.trans hv), hext _ _ (hv2.trans hv), hext _ _ hv]
    simp [rootFiberEquiv, n1.symm, n2.symm, n3.symm]
  have hall : ∀ p : {d // Γ.vert d = v} → Prop, (∀ d, p d) ↔
      p ⟨_, hv1.trans hv⟩ ∧ p ⟨_, hv2.trans hv⟩ ∧ p ⟨r, hv⟩ := by
    refine fun p => ⟨fun h => ⟨h _, h _, h _⟩, fun h d => ?_⟩
    obtain ⟨d, hd⟩ := d
    rcases eq_root_or_leg hΓ (dir := dir) (hd.trans hv.symm) with rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2]
  have hprod : ∀ f : {d // Γ.vert d = v} → ℂ,
      ∏ d, f d = f ⟨_, hv1.trans hv⟩ * f ⟨_, hv2.trans hv⟩ * f ⟨r, hv⟩ := by
    intro f
    have : (Finset.univ : Finset {d // Γ.vert d = v}) =
        {⟨_, hv1.trans hv⟩, ⟨_, hv2.trans hv⟩, ⟨r, hv⟩} := by
      ext d
      obtain ⟨d, hd⟩ := d
      simpa using eq_root_or_leg hΓ (dir := dir) (hd.trans hv.symm)
    rw [this, Finset.prod_insert (by simp [n1, n2]), Finset.prod_pair (by simp [n3]), mul_assoc]
  by_cases ho : dir (Γ.edge r) = r
  · obtain ⟨l1, l2, e1, e2, e3⟩ := root_out hΓ hr ho
    have hstar : ∀ A B : Matrix (State T) (State T) ℂ,
        (A * B).map star = A.map star * B.map star := fun A B =>
      Matrix.map_mul (f := starRingEnd ℂ)
    rw [rootMatrix, rootMatrix, if_pos ho, if_pos ho, ← hstar, hK.core_mul]
    simp only [← Fintype.sum_prod_type']
    rw [show ∀ h : State T × State T × State T × Bond T × Bond T × Bond T →
        Matrix (State T) (State T) ℂ, (∑ x, h x).map star = ∑ x, (h x).map star from fun h => by
      ext a b; simp [Matrix.sum_apply]]
    refine Fintype.sum_equiv
      { toFun := fun (x : State T × State T × State T × Bond T × Bond T × Bond T) =>
          ((x.2.1, x.2.2.2.1), (x.2.2.1, x.2.2.2.2.1), (x.1, x.2.2.2.2.2))
        invFun := fun t => (t.2.2.1, t.1.1, t.2.1.1, t.1.2, t.2.1.2, t.2.2.2) } _ _ fun x => ?_
    obtain ⟨iL, iM, iR, ma, mb, mc⟩ := x
    obtain ⟨z1, z2, z3⟩ := hz ((iM, ma), (iR, mb), (iL, mc))
    simp only [Equiv.coe_fn_mk, hall, hprod, rootMatrix, if_pos ho, dartGauge, if_neg l1,
      if_neg l2, e1, e2, e3, cornerLabels, z1, z2, z3,
      ← hext _ _ (hv1.trans hv), ← hext _ _ (hv2.trans hv), ← hext _ _ hv]
    rw [z1, z2, z3]
    split_ifs with h₁ h₂ h₂
    · ext a b
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, star_mul', star_star]
    · exact absurd ⟨h₁.2.1, h₁.2.2, h₁.1⟩ h₂
    · exact absurd ⟨h₂.2.2, h₂.1, h₂.2.1⟩ h₁
    · exact Matrix.map_zero _ (star_zero _)
  · obtain ⟨l1, l2, e1, e2, e3⟩ := root_in hΓ hr ho
    rw [rootMatrix, rootMatrix, if_neg ho, if_neg ho, hK.core_mul]
    simp only [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv
      { toFun := fun (x : State T × State T × State T × Bond T × Bond T × Bond T) =>
          ((x.1, x.2.2.2.1), (x.2.1, x.2.2.2.2.1), (x.2.2.1, x.2.2.2.2.2))
        invFun := fun t => (t.1.1, t.2.1.1, t.2.2.1, t.1.2, t.2.1.2, t.2.2.2) } _ _ fun x => ?_
    obtain ⟨iL, iM, iR, ma, mb, mc⟩ := x
    obtain ⟨z1, z2, z3⟩ := hz ((iL, ma), (iM, mb), (iR, mc))
    simp only [Equiv.coe_fn_mk, hall, hprod, rootMatrix, if_neg ho, dartGauge, if_pos l1,
      if_pos l2, e1, e2, e3, cornerLabels, z1, z2, z3,
      ← hext _ _ (hv1.trans hv), ← hext _ _ (hv2.trans hv), ← hext _ _ hv]
    rw [z1, z2, z3]

end LatticeConjectures.LevinWenNet
