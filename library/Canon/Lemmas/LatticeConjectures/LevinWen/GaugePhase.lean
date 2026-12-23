import Canon.Lemmas.LatticeConjectures.LevinWen.Gauge
import Canon.Lemmas.LatticeConjectures.LevinWen.PhaseDefs
import Canon.Lemmas.LatticeConjectures.LevinWen.RootProduct

/-!
# The composition law of the phases of gauge transformations

On a trivalent map with a branching the phases `gaugePhase` form a cocycle for the action of the
functions on the faces by gauge transformations (`gaugePhase_mul`): at each root the composition
leaves one factor for each of its three edges, and these telescope over the map. The phase of a
transformation that fixes the trivial labelling is `1` there (`gaugePhase_eq_one_of_gauge_one`),
and a phase reads a labelling only near the faces where the transformation is not trivial
(`gaugePhase_congr`).

The corners `L`, `M`, `R` at a root `r` are on the left of `r`, between its two legs, and on the
right of `r`, the edges being read along the branching.
-/

namespace LatticeConjectures

open LevinWen (vertexPhase edgePhase vertexPhase_mul vertexPhase_one vertexPhase_vacuum
  prod_root_ratio)

variable {D V E F : Type*} [Fintype D] [DecidableEq D] {G A : Type*} [Group G] [CommGroup A]
  {Γ : CombinatorialMapB D V E F} {dir : E → D} {ω : G → G → G → A}

/-- The faces along the three edges at a root: the left of the first leg is `L`, its right and
the left of the second leg are `M`, the right of the second leg is `R`. -/
theorem face_legs_root (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) {r : D}
    (hr : Γ.IsRoot dir r) :
    Γ.face (dir (Γ.edge (Γ.firstLeg dir r))) = Γ.face (dir (Γ.edge r)) ∧
      Γ.face (Γ.flip (dir (Γ.edge (Γ.firstLeg dir r)))) = Γ.face (Γ.rot r) ∧
      Γ.face (dir (Γ.edge (Γ.secondLeg dir r))) = Γ.face (Γ.rot r) ∧
      Γ.face (Γ.flip (dir (Γ.edge (Γ.secondLeg dir r)))) =
        Γ.face (Γ.flip (dir (Γ.edge r))) := by
  have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hb.1 (Γ.edge d)).symm
  have h3 := hΓ.rot_rot_rot r
  unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  by_cases h : dir (Γ.edge r) = r
  · rw [if_pos h, if_pos h, h, (hor _).resolve_left (hr.1.1 h), (hor _).resolve_left (hr.2.1 h)]
    simp [Γ.flip_flip, face_flip_rot_rot hΓ, h3]
  · rw [if_neg h, if_neg h, (hor _).resolve_left h, not_not.1 (mt hr.1.2 h),
      not_not.1 (mt hr.2.2 h)]
    simp [Γ.flip_flip, face_flip_rot_rot hΓ, h3]

omit [DecidableEq D] in
/-- The face on either side of the edge of a dart, read along the orientation, is the face of a
dart at the same vertex. -/
theorem exists_corner (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (d : D) :
    (∃ d', Γ.vert d' = Γ.vert d ∧ Γ.face d' = Γ.face (dir (Γ.edge d))) ∧
      ∃ d', Γ.vert d' = Γ.vert d ∧ Γ.face d' = Γ.face (Γ.flip (dir (Γ.edge d))) := by
  have hv : Γ.vert (Γ.rot (Γ.rot d)) = Γ.vert d := by
    rw [Γ.vert_rot_apply, Γ.vert_rot_apply]
  rcases (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hb.1 (Γ.edge d)).symm with h | h <;> rw [h]
  · exact ⟨⟨d, rfl, rfl⟩, _, hv, (face_flip_rot_rot hΓ d).symm⟩
  · exact ⟨⟨_, hv, (face_flip_rot_rot hΓ d).symm⟩, d, rfl, by rw [Γ.flip_flip]⟩

/-- If the two darts of every edge have inverse labels and the clockwise product at a root is
trivial, the label of the root is the product of those of its legs, all read along the
orientation. -/
theorem label_root_eq_mul (hb : Γ.IsBranching dir) {l : D → G}
    (hflip : ∀ d, l (Γ.flip d) = (l d)⁻¹) {r : D} (hr : Γ.IsRoot dir r)
    (hv : l r * l (Γ.rot (Γ.rot r)) * l (Γ.rot r) = 1) :
    l (dir (Γ.edge r)) =
      l (dir (Γ.edge (Γ.firstLeg dir r))) * l (dir (Γ.edge (Γ.secondLeg dir r))) := by
  have hor : ∀ d, dir (Γ.edge d) = d ∨ dir (Γ.edge d) = Γ.flip d := fun d =>
    (Γ.edge_eq_iff d (dir (Γ.edge d))).1 (hb.1 (Γ.edge d)).symm
  unfold CombinatorialMapB.firstLeg CombinatorialMapB.secondLeg
  by_cases h : dir (Γ.edge r) = r
  · rw [if_pos h, if_pos h, h, (hor _).resolve_left (hr.1.1 h),
      (hor _).resolve_left (hr.2.1 h), hflip, hflip, ← mul_inv_rev]
    rw [mul_assoc] at hv
    exact eq_inv_of_mul_eq_one_left hv
  · rw [if_neg h, if_neg h, (hor _).resolve_left h, not_not.1 (mt hr.1.2 h),
      not_not.1 (mt hr.2.2 h), hflip]
    rw [mul_assoc] at hv
    exact inv_eq_of_mul_eq_one_right hv

/-- The sign of a root is multiplicative. -/
theorem orientSign_mul (r : D) (x y : A) :
    orientSign Γ dir r (x * y) = orientSign Γ dir r x * orientSign Γ dir r y := by
  unfold orientSign
  split_ifs <;> simp [mul_inv_rev, mul_comm]

/-- The edge factors at the roots, with their signs, multiply to `1`. -/
theorem prod_orientSign_edges (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir) (f : E → A) :
    ∏ r ∈ Finset.univ.filter (Γ.IsRoot dir), orientSign Γ dir r
      (f (Γ.edge (Γ.firstLeg dir r)) * f (Γ.edge (Γ.secondLeg dir r)) / f (Γ.edge r)) = 1 := by
  refine Eq.trans (Finset.prod_congr rfl fun r _ => ?_) (prod_root_ratio hΓ hb f)
  unfold orientSign
  split_ifs <;> simp

/-- The trivial gauge transformation has phase `1`. -/
theorem gaugePhase_one (h₁ : ∀ a b, ω 1 a b = 1) (h₂ : ∀ a b, ω a 1 b = 1)
    (h₃ : ∀ a b, ω a b 1 = 1) (l : D → G) : gaugePhase Γ dir ω (1 : F → G) l = 1 :=
  Finset.prod_eq_one fun r _ => by
    simp [orientSign, vertexPhase_one h₁ h₂ h₃]

/-- The composition law of the phases. The labelling has to obey the fusion rule only at the
roots with a corner in which one of the two transformations is not trivial. -/
theorem gaugePhase_mul (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hω : ∀ x y z v, ω (x * y) z v * ω x y (z * v) = ω x y z * ω x (y * z) v * ω y z v)
    (h₁ : ∀ a b, ω 1 a b = 1) (h₂ : ∀ a b, ω a 1 b = 1) (h₃ : ∀ a b, ω a b 1 = 1)
    (g h : F → G) (l : D → G)
    (hl : ∀ r, Γ.IsRoot dir r →
      (∃ d, Γ.vert d = Γ.vert r ∧ (g (Γ.face d) ≠ 1 ∨ h (Γ.face d) ≠ 1)) →
      l (dir (Γ.edge r)) =
        l (dir (Γ.edge (Γ.firstLeg dir r))) * l (dir (Γ.edge (Γ.secondLeg dir r)))) :
    gaugePhase Γ dir ω (g * h) l =
      gaugePhase Γ dir ω g (gauge Γ h l) * gaugePhase Γ dir ω h l := by
  let κ : E → A := fun e => edgePhase ω (g (Γ.face (dir e))) (g (Γ.face (Γ.flip (dir e))))
    (h (Γ.face (dir e))) (h (Γ.face (Γ.flip (dir e)))) (l (dir e))
  rw [← mul_one (gaugePhase Γ dir ω (g * h) l), ← prod_orientSign_edges hΓ hb κ]
  simp only [gaugePhase, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [← orientSign_mul, ← orientSign_mul]
  refine congrArg (orientSign Γ dir r) ?_
  have hr' := (Finset.mem_filter.1 hr).2
  obtain ⟨e1, e2, e3, e4⟩ := face_legs_root hΓ hb hr'
  simp only [κ, gauge, Pi.mul_apply, e1, e2, e3, e4]
  by_cases hc : ∃ d, Γ.vert d = Γ.vert r ∧ (g (Γ.face d) ≠ 1 ∨ h (Γ.face d) ≠ 1)
  · rw [hl r hr' hc, vertexPhase_mul hω h₂ h₃]
    simp only [div_eq_mul_inv, mul_assoc]
  · have ht : ∀ p, (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = p) → g p = 1 ∧ h p = 1 := by
      rintro _ ⟨d, hd, rfl⟩
      by_contra hne
      exact hc ⟨d, hd, not_and_or.1 hne⟩
    obtain ⟨tL, tR⟩ := exists_corner hΓ hb r
    simp [ht _ tL, ht _ tR, ht _ ⟨Γ.rot r, Γ.vert_rot_apply r, rfl⟩, vertexPhase_one h₁ h₂ h₃,
      edgePhase, h₁, h₂]

/-- The composition law at a flat labelling. -/
theorem gaugePhase_mul_of_flat (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (hω : ∀ x y z v, ω (x * y) z v * ω x y (z * v) = ω x y z * ω x (y * z) v * ω y z v)
    (h₁ : ∀ a b, ω 1 a b = 1) (h₂ : ∀ a b, ω a 1 b = 1) (h₃ : ∀ a b, ω a b 1 = 1)
    (g h : F → G) {l : D → G} (hl : IsCrossingFlat Γ l) :
    gaugePhase Γ dir ω (g * h) l =
      gaugePhase Γ dir ω g (gauge Γ h l) * gaugePhase Γ dir ω h l :=
  gaugePhase_mul hΓ hb hω h₁ h₂ h₃ g h l fun r hr _ =>
    label_root_eq_mul hb hl.flip hr (hl.vertex r)

/-- A gauge transformation that fixes the trivial labelling has phase `1` there: at each vertex
it has one value `u` in the three corners, and the factors `ω u u⁻¹ u` cancel along the edges. -/
theorem gaugePhase_eq_one_of_gauge_one (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (h₁ : ∀ a b, ω 1 a b = 1) (h₂ : ∀ a b, ω a 1 b = 1) (h₃ : ∀ a b, ω a b 1 = 1)
    {g : F → G} (hg : gauge Γ g (1 : D → G) = 1) :
    gaugePhase Γ dir ω g (1 : D → G) = 1 := by
  have hside : ∀ d, g (Γ.face (Γ.flip d)) = g (Γ.face d) := fun d => by
    have hd := congrFun hg d
    simp only [gauge, Pi.one_apply, mul_one, mul_inv_eq_one] at hd
    exact hd.symm
  let f : E → A := fun e => (ω (g (Γ.face (dir e))) (g (Γ.face (dir e)))⁻¹ (g (Γ.face (dir e))))⁻¹
  rw [← prod_orientSign_edges hΓ hb f, gaugePhase]
  refine Finset.prod_congr rfl fun r hr => congrArg (orientSign Γ dir r) ?_
  obtain ⟨e1, e2, e3, e4⟩ := face_legs_root hΓ hb (Finset.mem_filter.1 hr).2
  have hM : g (Γ.face (Γ.rot r)) = g (Γ.face (dir (Γ.edge r))) := by
    rw [← e2, hside, e1]
  simp only [f, e1, e3, hside, hM, Pi.one_apply, vertexPhase_vacuum h₁ h₂ h₃,
    mul_div_cancel_right]

/-- A phase only reads a labelling at the edges at the vertices with a corner where the
transformation is not trivial. -/
theorem gaugePhase_congr (hΓ : Γ.IsTrivalent) (hb : Γ.IsBranching dir)
    (h₁ : ∀ a b, ω 1 a b = 1) (h₂ : ∀ a b, ω a 1 b = 1) (h₃ : ∀ a b, ω a b 1 = 1)
    {g : F → G} {l l' : D → G}
    (h : ∀ d d', Γ.vert d' = Γ.vert d → g (Γ.face d) ≠ 1 →
      l (dir (Γ.edge d')) = l' (dir (Γ.edge d'))) :
    gaugePhase Γ dir ω g l = gaugePhase Γ dir ω g l' := by
  refine Finset.prod_congr rfl fun r _ => congrArg (orientSign Γ dir r) ?_
  by_cases hc : ∃ d, Γ.vert d = Γ.vert r ∧ g (Γ.face d) ≠ 1
  · obtain ⟨d, hd, hne⟩ := hc
    have hfirst : Γ.vert (Γ.firstLeg dir r) = Γ.vert d := by
      rw [hd, CombinatorialMapB.firstLeg]
      split <;> simp [Γ.vert_rot_apply]
    have hsecond : Γ.vert (Γ.secondLeg dir r) = Γ.vert d := by
      rw [hd, CombinatorialMapB.secondLeg]
      split <;> simp [Γ.vert_rot_apply]
    rw [h d _ hfirst hne, h d _ hsecond hne]
  · have ht : ∀ p, (∃ d, Γ.vert d = Γ.vert r ∧ Γ.face d = p) → g p = 1 := by
      rintro _ ⟨d, hd, rfl⟩
      by_contra hne
      exact hc ⟨d, hd, hne⟩
    obtain ⟨tL, tR⟩ := exists_corner hΓ hb r
    simp only [ht _ tL, ht _ tR, ht _ ⟨Γ.rot r, Γ.vert_rot_apply r, rfl⟩,
      vertexPhase_one h₁ h₂ h₃]

end LatticeConjectures
