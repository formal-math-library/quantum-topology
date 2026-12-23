import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Potential
import Canon.Lemmas.CombinatorialMap.PlaquetteSystem

/-!
# Potentials at the points of plaquette curves

The points on the sides of the hexagon of a vertex are ordered from a chosen dart of the vertex.
A point on a corner stands after its dart, a point on the middle of an edge at the left side of
the edge. A flux on the points is an integer function which changes sign along a chord and
across a side, as the direction of curves does. Its sum against the potentials of a flow is the
ribbon form of the chain that it carries along the middles of the edges.

## Main definitions

* `LatticeConjectures.cutPosition`: the position of a dart counted from the chosen one.
* `LatticeConjectures.pointShift`: whether a point stands after its dart.
* `LatticeConjectures.pointPotential`: the potential of a flow at a point.
* `LatticeConjectures.chainOf`: the chain carried by a flux along the middles of the edges.
* `LatticeConjectures.fluxPotential`, `LatticeConjectures.topFluxPotential`: the sums of a flux
  against the potentials, over all points and over the top sheet.

## Main results

* `LatticeConjectures.pointPotential_eq_sum`: the potential as a sum over the darts passed.
* `LatticeConjectures.fluxPotential_eq_ribbonForm`: the corners cancel.
* `LatticeConjectures.chainOf_flip`, `LatticeConjectures.chainOf_balanced`: the chain of a flux
  is a balanced flow.
-/

namespace LatticeConjectures

open CombinatorialMapB

universe u

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  (Γ : CombinatorialMapB D V E F) (r : V → D) (dir : E → D) {A : Type*} [AddCommGroup A]
  {mid : E → Bool → ℕ} {corner : D → ℕ}

/-- The position of a dart among the three at its vertex, counted from the chosen one. -/
def cutPosition (d : D) : ℕ :=
  if d = r (Γ.vert d) then 0 else if d = Γ.rot (r (Γ.vert d)) then 1 else 2

/-- A point stands after its dart when it is on a corner or the edge of its dart leaves. -/
def pointShift (x : Γ.SidePoint mid corner) : ℕ :=
  if x.2.1 = true ∨ dir (Γ.edge x.1) = x.1 then 1 else 0

/-- The potential of a flow at a point of a hexagon. -/
def pointPotential (z : D → A) (x : Γ.SidePoint mid corner) : A :=
  if x.2.1 then sumAfter Γ r z x.1 else leftPotential Γ r dir z x.1

/-- The darts at the vertex of the chosen one, by position. -/
theorem cutPosition_cases (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) (v : V) :
    cutPosition Γ r (r v) = 0 ∧ cutPosition Γ r (Γ.rot (r v)) = 1 ∧
      cutPosition Γ r (Γ.rot (Γ.rot (r v))) = 2 := by
  simp [cutPosition, Γ.vert_rot_apply, hr, hΓ.rot_ne, hΓ.rot_rot_ne]

/-- The position of a dart is one of `0`, `1`, `2`. -/
theorem cutPosition_lt (d : D) : cutPosition Γ r d < 3 := by
  unfold cutPosition
  split_ifs <;> omega

/-- A point stands at most one place after its dart. -/
theorem pointShift_le_one (x : Γ.SidePoint mid corner) : pointShift Γ dir x ≤ 1 := by
  unfold pointShift
  split_ifs <;> omega

/-- A sum over the darts at a vertex has three terms. -/
theorem sum_ite_vert [DecidableEq V] (hΓ : Γ.IsTrivalent) (hr : ∀ v, Γ.vert (r v) = v) (v : V)
    (f : D → A) :
    ∑ d, (if Γ.vert d = v then f d else 0) =
      f (r v) + f (Γ.rot (r v)) + f (Γ.rot (Γ.rot (r v))) := by
  have h : Finset.univ.filter (fun d => Γ.vert d = v) =
      {r v, Γ.rot (r v), Γ.rot (Γ.rot (r v))} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · exact fun hd => hΓ.eq_or_eq_or_eq_of_vert_eq (hd.trans (hr v).symm)
    · rintro (rfl | rfl | rfl) <;> simp [Γ.vert_rot_apply, hr]
  rw [← Finset.sum_filter, h, Finset.sum_insert (by simp [(hΓ.rot_ne _).symm,
    (hΓ.rot_rot_ne _).symm]), Finset.sum_insert (by simp [(hΓ.rot_rot_ne_rot _).symm]),
    Finset.sum_singleton, add_assoc]

/-- The potential at a point is the sum of the flow at the darts passed before it. -/
theorem pointPotential_eq_sum [DecidableEq V] (hΓ : Γ.IsTrivalent)
    (hr : ∀ v, Γ.vert (r v) = v) (z : D → A) (x : Γ.SidePoint mid corner) :
    pointPotential Γ r dir z x = ∑ d, if Γ.vert d = Γ.vert x.1 then
      (if cutPosition Γ r d < cutPosition Γ r x.1 + pointShift Γ dir x then z d else 0) else 0 := by
  rw [sum_ite_vert Γ r hΓ hr]
  obtain ⟨p₀, p₁, p₂⟩ := cutPosition_cases Γ r hΓ hr (Γ.vert x.1)
  rcases hΓ.eq_or_eq_or_eq_of_vert_eq (hr (Γ.vert x.1)).symm with h | h | h
  · have hp : cutPosition Γ r x.1 = 0 := h.symm ▸ p₀
    have hb : sumBefore Γ r z x.1 = 0 := if_pos h
    simp only [p₀, p₁, p₂, hp, pointPotential, leftPotential_apply, sumAfter, hb, pointShift]
    by_cases hc : x.2.1 <;> by_cases ho : dir (Γ.edge x.1) = x.1 <;> simp [hc, ho, ← h]
  · have hne : x.1 ≠ r (Γ.vert x.1) := fun e => hΓ.rot_ne _ (h.symm.trans e)
    have hp : cutPosition Γ r x.1 = 1 := h.symm ▸ p₁
    have hb : sumBefore Γ r z x.1 = z (r (Γ.vert x.1)) := (if_neg hne).trans (if_pos h)
    simp only [p₀, p₁, p₂, hp, pointPotential, leftPotential_apply, sumAfter, hb, pointShift]
    by_cases hc : x.2.1 <;> by_cases ho : dir (Γ.edge x.1) = x.1 <;> simp [hc, ho, ← h]
  · have hne : x.1 ≠ r (Γ.vert x.1) := fun e => hΓ.rot_rot_ne _ (h.symm.trans e)
    have hne' : x.1 ≠ Γ.rot (r (Γ.vert x.1)) :=
      fun e => hΓ.rot_rot_ne_rot _ (h.symm.trans e)
    have hp : cutPosition Γ r x.1 = 2 := h.symm ▸ p₂
    have hb : sumBefore Γ r z x.1 = z (r (Γ.vert x.1)) + z (Γ.rot (r (Γ.vert x.1))) :=
      (if_neg hne).trans (if_neg hne')
    simp only [p₀, p₁, p₂, hp, pointPotential, leftPotential_apply, sumAfter, hb, pointShift]
    by_cases hc : x.2.1 <;> by_cases ho : dir (Γ.edge x.1) = x.1 <;> simp [hc, ho, ← h]

/-- A corner has the same potential from both sheets. -/
theorem pointPotential_joinPoint_of_corner (z : D → A) {x : Γ.SidePoint mid corner}
    (hx : x.2.1 = true) :
    pointPotential Γ r dir z (joinPoint x) = pointPotential Γ r dir z x := by
  simp [pointPotential, joinPoint_side, joinPoint_dart_of_corner hx, hx]

/-- The chain of a flux: at each dart the flux out of its vertex through the middle of its edge,
in both sheets. -/
def chainOf (u : Γ.SidePoint mid corner → ℤ) (d : D) : ℤ :=
  ∑ x : Γ.SidePoint mid corner, if x.2.1 = false ∧ x.1 = d then u x else 0

/-- A flux summed against the potentials of a flow, over all points. -/
def fluxPotential (u : Γ.SidePoint mid corner → ℤ) (z : D → A) : A :=
  ∑ x, u x • pointPotential Γ r dir z x

/-- A flux summed against the potentials of a flow, over the points of the top sheet. -/
def topFluxPotential (u : Γ.SidePoint mid corner → ℤ) (z : D → A) : A :=
  ∑ x, if x.2.2.1 then u x • pointPotential Γ r dir z x else 0

variable {u : Γ.SidePoint mid corner → ℤ}

/-- The corners cancel: a flux sees only the ribbon form of its chain. -/
theorem fluxPotential_eq_ribbonForm (hu : ∀ x, u (joinPoint x) = -u x) (z : D → A) :
    fluxPotential Γ r dir u z = ribbonForm Γ r dir (smulAddHom ℤ A) (chainOf Γ u) z := by
  rw [ribbonForm_apply]
  simp only [fluxPotential, smulAddHom_apply, chainOf, Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  have hcor : ∑ x ∈ Finset.univ.filter (fun x : Γ.SidePoint mid corner => x.2.1 = true),
      u x • pointPotential Γ r dir z x = 0 := by
    refine Finset.sum_involution (fun x _ => joinPoint x) (fun x hx => ?_)
      (fun x hx h e => h ?_) (fun x hx => ?_) (fun x _ => joinPoint_joinPoint x)
    · rw [hu, pointPotential_joinPoint_of_corner Γ r dir z (Finset.mem_filter.1 hx).2, neg_smul,
        add_neg_cancel]
    · have h0 : u x = 0 := by
        have := hu x
        rw [e] at this
        omega
      simp [h0]
    · simpa [joinPoint_side] using hx
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : Γ.SidePoint mid corner => x.2.1 = true), hcor, zero_add, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hc : x.2.1 <;> simp [pointPotential, hc]

/-- The chain of a flux changes sign along an edge. -/
theorem chainOf_flip (hu : ∀ x, u (joinPoint x) = -u x) (d : D) :
    chainOf Γ u (Γ.flip d) = -chainOf Γ u d := by
  simp only [chainOf, ← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' joinPoint joinPoint (fun x _ => Finset.mem_univ _)
    (fun x _ => Finset.mem_univ _) (fun x _ => joinPoint_joinPoint x)
    (fun x _ => joinPoint_joinPoint x) fun x _ => ?_
  rw [joinPoint_side, hu]
  cases hc : x.2.1
  · rw [joinPoint_dart_of_mid hc]
    have h : Γ.flip x.1 = d ↔ x.1 = Γ.flip d :=
      ⟨fun h => by rw [← h, Γ.flip_flip], fun h => by rw [h, Γ.flip_flip]⟩
    simp only [true_and, h]
    split_ifs <;> simp
  · simp

omit [DecidableEq D] in
/-- A flux that changes sign along chords sums to zero against every function on the vertices. -/
theorem sum_flux_smul_vert (chord : Γ.SidePoint mid corner → Γ.SidePoint mid corner)
    (hcc : ∀ x, chord (chord x) = x) (hv : ∀ x, Γ.vert (chord x).1 = Γ.vert x.1)
    (hc : ∀ x, u (chord x) = -u x) (g : V → A) :
    ∑ x : Γ.SidePoint mid corner, u x • g (Γ.vert x.1) = 0 := by
  refine Finset.sum_involution (fun x _ => chord x) (fun x _ => ?_) (fun x _ h e => h ?_)
    (fun x _ => Finset.mem_univ _) (fun x _ => hcc x)
  · rw [hc, hv, neg_smul, add_neg_cancel]
  · have h0 : u x = 0 := by
      have := hc x
      rw [e] at this
      omega
    simp [h0]

/-- The chain of a flux that changes sign along chords and across sides balances at every
vertex. -/
theorem chainOf_balanced [DecidableEq V] (hΓ : Γ.IsTrivalent)
    (hu : ∀ x, u (joinPoint x) = -u x)
    (chord : Γ.SidePoint mid corner → Γ.SidePoint mid corner) (hcc : ∀ x, chord (chord x) = x)
    (hv : ∀ x, Γ.vert (chord x).1 = Γ.vert x.1) (hc : ∀ x, u (chord x) = -u x) (d : D) :
    chainOf Γ u d + chainOf Γ u (Γ.rot d) + chainOf Γ u (Γ.rot (Γ.rot d)) = 0 := by
  have h := sum_flux_smul_vert Γ chord hcc hv hc fun v => if v = Γ.vert d then (1 : ℤ) else 0
  have hcor : ∑ x : Γ.SidePoint mid corner,
      (if x.2.1 = true ∧ Γ.vert x.1 = Γ.vert d then u x else 0) = 0 := by
    refine Finset.sum_involution (fun x _ => joinPoint x) (fun x _ => ?_) (fun x _ h e => h ?_)
      (fun x _ => Finset.mem_univ _) (fun x _ => joinPoint_joinPoint x)
    · rw [joinPoint_side, hu]
      cases hc' : x.2.1
      · simp
      · rw [joinPoint_dart_of_corner hc']
        split_ifs <;> simp
    · have h0 : u x = 0 := by
        have := hu x
        rw [e] at this
        omega
      simp [h0]
  simp only [chainOf, ← Finset.sum_add_distrib]
  refine Eq.trans ?_ (show (∑ x : Γ.SidePoint mid corner,
      u x • (if Γ.vert x.1 = Γ.vert d then (1 : ℤ) else 0)) -
        ∑ x : Γ.SidePoint mid corner,
          (if x.2.1 = true ∧ Γ.vert x.1 = Γ.vert d then u x else 0) = 0 by rw [h, hcor, sub_zero])
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hcs : x.2.1
  · by_cases hv' : Γ.vert x.1 = Γ.vert d
    · rcases hΓ.eq_or_eq_or_eq_of_vert_eq hv' with e | e | e <;>
        simp [e, Γ.vert_rot_apply, hΓ.rot_ne, hΓ.rot_rot_ne,
          (hΓ.rot_ne _).symm, (hΓ.rot_rot_ne _).symm]
    · have h1 : x.1 ≠ d := fun e => hv' (e ▸ rfl)
      have h2 : x.1 ≠ Γ.rot d := fun e => hv' (by rw [e, Γ.vert_rot_apply])
      have h3 : x.1 ≠ Γ.rot (Γ.rot d) :=
        fun e => hv' (by rw [e, Γ.vert_rot_apply, Γ.vert_rot_apply])
      simp [hv', h1, h2, h3]
  · by_cases hv' : Γ.vert x.1 = Γ.vert d <;> simp [hv']

end LatticeConjectures
