/-
The weight under renamings of the legs and changes of the root.
-/
import Canon.Jacobi.Operations
import Canon.Lemmas.Jacobi.Strands.Symmetry.Plane

/-!
# Renaming the legs

Changing the root leg is a change of the configurations of determinant one that keeps the slopes.
Renaming the legs permutes the coordinates, and exchanges the two slopes of the edges whose
direction changes, which multiplies the determinant of the system and the product of the vertical
signs alike.  So neither changes the weight or the parameter.

## Main results

* `Jacobi.Strands.indicator_weightDensity_root`, `Jacobi.Strands.parameter_root`
* `Jacobi.Strands.indicator_weightDensity_rename`, `Jacobi.Strands.parameter_rename`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Real

noncomputable section

namespace Jacobi.Strands

open SlopeSystem (SlopeMap sign_mul_eq)

variable {t s n n' : ℕ} (p v : Feet n) (col : Fin s → Fin n) (root : Fin s)
  (D : Diagram (Fin t) (Fin s))

section Root

variable {root} {r₀ : Fin s} (hr : r₀ ≠ root)

include hr in
theorem rootSlots :
    ∀ h ∈ ({Sum.inr r₀} : Finset (HalfEdge (Fin t) (Fin s))),
      Equiv.swap (Sum.inr r₀) (Sum.inr root) h ∉
        ({Sum.inr r₀} : Finset (HalfEdge (Fin t) (Fin s))) := by
  intro h hh
  rw [Finset.mem_singleton] at hh
  subst hh
  simpa using fun e : root = r₀ => hr e.symm

/-- The vertical coordinates other than the two roots. -/
def verticalVector (root r₀ : Fin s) : Coord t s :=
  Sum.elim (fun a => if a.2 = 2 then 1 else 0) fun l => if l = root ∨ l = r₀ then 0 else 1

theorem proj_verticalVector (root r₀ : Fin s) :
    (LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) (Sum.inr root))
      (verticalVector root r₀) = 0 := by
  simp [verticalVector]

/-- The coordinates for the root `r₀` from those for `root`. -/
def rootCoord : Coord t s ≃ₗ[ℝ] Coord t s :=
  (pairEquiv (A := {Sum.inr r₀}) (q := Equiv.swap (Sum.inr r₀) (Sum.inr root))
      (Equiv.swap_apply_self _ _) (rootSlots hr) (-(π / 2)) (κ := 1) (Or.inl rfl)).trans
    (LinearEquiv.transvection
      (f := LinearMap.proj (R := ℝ) (φ := fun _ : HalfEdge (Fin t) (Fin s) => ℝ) (Sum.inr root))
      (v := verticalVector root r₀) (proj_verticalVector root r₀))

theorem rootCoord_inl (x : Coord t s) (a : Fin t) (i : Fin 3) :
    rootCoord hr x (Sum.inl (a, i)) =
      if i = 2 then x (Sum.inl (a, i)) - x (Sum.inr r₀) else x (Sum.inl (a, i)) := by
  simp [rootCoord, pairEquiv, pairMap_apply, verticalVector, LinearMap.transvection.apply,
    Equiv.swap_apply_of_ne_of_ne, hr.symm]
  split <;> ring

theorem rootCoord_root (x : Coord t s) :
    rootCoord hr x (Sum.inr r₀) = x (Sum.inr root) := by
  simp [rootCoord, pairEquiv, pairMap_apply, verticalVector, LinearMap.transvection.apply,
    hr, hr.symm]

theorem height_rootCoord (x : Coord t s) (l : Fin s) :
    height r₀ l (rootCoord hr x) = height root l x - height root r₀ x := by
  rcases eq_or_ne l r₀ with rfl | h₀
  · simp [height]
  · rcases eq_or_ne l root with rfl | h
    · simp [height, coordinate, rootCoord, pairEquiv, pairMap_apply, verticalVector,
        LinearMap.transvection.apply, hr, hr.symm]
    · simp [height, coordinate, rootCoord, pairEquiv, pairMap_apply, verticalVector,
        LinearMap.transvection.apply, Equiv.swap_apply_of_ne_of_ne, hr, hr.symm, h, h₀]
      ring

theorem pointMap_rootCoord (x : Coord t s) (a : Fin t ⊕ Fin s) (i : Fin 3) :
    pointMap p v col r₀ a i (rootCoord hr x) =
      pointMap p v col root a i x - if i = 2 then height root r₀ x else 0 := by
  have h₀ : height root r₀ x = x (Sum.inr r₀) := by simp [height, hr, coordinate]
  rcases a with a | l
  · simp only [pointMap, Sum.elim_inl, coordinate, LinearMap.coe_toAffineMap, LinearMap.proj_apply,
      rootCoord_inl, h₀]
    split <;> simp
  · fin_cases i <;>
      simp [pointMap, coordinate, rootCoord_root, height_rootCoord]

theorem edgeMap_rootCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeMap p v col r₀ D b i (rootCoord hr x) = edgeMap p v col root D b i x := by
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply, pointMap_rootCoord, sub_sub_sub_cancel_right]

theorem den_rootCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (system p v col r₀ D).den b (rootCoord hr x) = (system p v col root D).den b x :=
  edgeMap_rootCoord p v col D hr x _ _

/-- The change of the root keeps the slopes. -/
def rootSlopeMap : SlopeMap (system p v col root D) (system p v col r₀ D) where
  map := (rootCoord hr).toAffineEquiv
  slopeMap := LinearEquiv.refl ℝ _
  regular_map x := forall_congr' fun b => by rw [LinearEquiv.coe_toAffineEquiv, den_rootCoord]
  slope_map x _ := funext fun b => by
    simp only [SlopeSystem.slope, LinearEquiv.refl_apply, LinearEquiv.coe_toAffineEquiv,
      den_rootCoord]
    rw [show (system p v col r₀ D).num b (rootCoord hr x) = (system p v col root D).num b x from
      edgeMap_rootCoord p v col D hr x _ _]

theorem detMap_rootSlopeMap : (rootSlopeMap p v col D hr).detMap = 1 := by
  refine (LinearMap.det_comp _ _).trans ?_
  rw [LinearEquiv.transvection.coe_toLinearMap, LinearMap.transvection.det, proj_verticalVector,
    add_zero, one_mul]
  exact (det_pairMap (A := ({Sum.inr r₀} : Finset (HalfEdge (Fin t) (Fin s))))
    (Equiv.swap_apply_self _ _) (rootSlots hr) _ 1).trans (one_pow _)

end Root

variable {root} {r₀ : Fin s}

/-- **The root does not matter for the weight.** -/
theorem indicator_weightDensity_root (u : Coord t s) :
    (admissibleSlopes p v col r₀ D univ).indicator (weightDensity p v col r₀ D) u =
      (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D) u := by
  rcases eq_or_ne r₀ root with rfl | hr
  · rfl
  have e := indicator_weightDensity_map (rootSlopeMap p v col D hr) (κ := 1) (fun x _ => ?_)
    (fun _ => rfl) (fun x _ => ?_) u
  · rw [detMap_rootSlopeMap] at e
    simpa [SlopeMap.detSlope, rootSlopeMap] using e
  · rw [one_mul]
    simp only [denSignProduct, rootSlopeMap, LinearEquiv.coe_toAffineEquiv, den_rootCoord]
  · simp only [Ordered, rootSlopeMap, LinearEquiv.coe_toAffineEquiv, height_rootCoord,
      sub_lt_sub_iff_right]

/-- The root does not matter for the parameter. -/
theorem parameter_root {u : Coord t s} (hu : (system p v col root D).Generic u) :
    (system p v col r₀ D).solve u (Sum.inr r₀) =
      (system p v col root D).solve u (Sum.inr root) := by
  rcases eq_or_ne r₀ root with rfl | hr
  · rfl
  have e := (rootSlopeMap p v col D hr).solve_eq hu
  simp only [rootSlopeMap, LinearEquiv.refl_apply, LinearEquiv.coe_toAffineEquiv] at e
  rw [e, rootCoord_root]

section Rename

variable (e : Equiv.Perm (Fin s))

/-- The renamed half-edges. -/
abbrev renameEdge : Equiv.Perm (HalfEdge (Fin t) (Fin s)) := Diagram.legEquiv (Fin t) e

/-- The tails that become heads. -/
def flippedTails : Finset (HalfEdge (Fin t) (Fin s)) :=
  D.edgeTails.filter fun h => renameEdge e h ∉ (D.relabelLegs e).edgeTails

theorem pair_relabelLegs (h : HalfEdge (Fin t) (Fin s)) :
    (D.relabelLegs e).pair (renameEdge e h) = renameEdge e (D.pair h) :=
  Diagram.map_pair_apply _ D h

theorem flippedTails_pair : ∀ h ∈ flippedTails D e, D.pair h ∉ flippedTails D e := fun h hh =>
  fun h' => (Invariance.isEdgeDirection_edgeTails D h).1 (Finset.mem_filter.1 hh).1
    (Finset.mem_filter.1 h').1

/-- The renaming as a change of coordinates. -/
def renameCoord : Coord t s ≃ₗ[ℝ] Coord t s :=
  LinearEquiv.funCongrLeft ℝ ℝ (renameEdge e).symm

theorem renameCoord_apply (x : Coord t s) (h : HalfEdge (Fin t) (Fin s)) :
    renameCoord e x (renameEdge e h) = x h := by
  change x ((renameEdge e).symm (renameEdge e h)) = x h
  rw [Equiv.symm_apply_apply]

/-- The change of slopes. -/
def renameSlope : Coord t s ≃ₗ[ℝ] Coord t s :=
  (pairEquiv (A := flippedTails D e) D.pair_pair (flippedTails_pair D e) (π / 2) (κ := -1)
    (Or.inr rfl)).trans (renameCoord e)

/-- At the tail that represents the renamed edge of `h` the slopes are those of `h`. -/
theorem renameSlope_apply (x : Coord t s) (h : HalfEdge (Fin t) (Fin s)) :
    renameSlope D e x (renameEdge e h) =
      if h ∈ flippedTails D e ∨ D.pair h ∈ flippedTails D e then x (D.pair h) else x h := by
  rw [renameSlope, LinearEquiv.trans_apply, renameCoord_apply]
  simp only [pairEquiv, LinearEquiv.coe_ofLinearMap, pairMap_apply, cos_pi_div_two, sin_pi_div_two]
  by_cases h₁ : h ∈ flippedTails D e
  · simp [h₁]
  · by_cases h₂ : D.pair h ∈ flippedTails D e <;> simp [h₁, h₂]

variable {p v col} {p' v' : Feet n'} {col' : Fin s → Fin n'}
  (hp : ∀ l, p' (col' (e l)) = p (col l)) (hv : ∀ l, v' (col' (e l)) = v (col l))

theorem height_renameCoord (x : Coord t s) (l : Fin s) :
    height (e root) (e l) (renameCoord e x) = height root l x := by
  rcases eq_or_ne l root with rfl | h
  · simp [height]
  · simp only [height, e.injective.ne h, h, if_false, coordinate, LinearMap.coe_toAffineMap,
      LinearMap.proj_apply]
    exact renameCoord_apply e x (Sum.inr l)

include hp hv in
theorem pointMap_renameCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    pointMap p' v' col' (e root) (Diagram.vertexOf (renameEdge e b)) i (renameCoord e x) =
      pointMap p v col root (Diagram.vertexOf b) i x := by
  rcases b with ⟨a, j⟩ | l
  · exact renameCoord_apply e x (Sum.inl (a, i))
  · have hroot : renameCoord e x (Sum.inr (e root)) = x (Sum.inr root) :=
      renameCoord_apply e x (Sum.inr root)
    fin_cases i <;>
      simp [Diagram.legEquiv, Diagram.vertexOf, pointMap, coordinate, hp l, hv l, hroot,
        height_renameCoord]

include hp hv in
theorem edgeMap_renameCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeMap p' v' col' (e root) (D.relabelLegs e) (renameEdge e b) i (renameCoord e x) =
      edgeMap p v col root D b i x := by
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply, pair_relabelLegs,
    pointMap_renameCoord e hp hv]

theorem edgeMap_pair_apply (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) (i : Fin 3) :
    edgeMap p v col root D (D.pair b) i x = - edgeMap p v col root D b i x := by
  simp only [edgeMap, AffineMap.coe_sub, Pi.sub_apply, D.pair_pair, neg_sub]

include hp hv in
theorem den_renameCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (system p' v' col' (e root) (D.relabelLegs e)).den (renameEdge e b) (renameCoord e x) =
      (if b ∈ flippedTails D e ∨ D.pair b ∈ flippedTails D e then -1 else 1) *
        (system p v col root D).den b x := by
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hT' := Invariance.isEdgeDirection_edgeTails (D.relabelLegs e)
  simp only [system, tailOf, flippedTails, Finset.mem_filter, ← pair_relabelLegs]
  by_cases hb : b ∈ D.edgeTails
  · have hb' := (hT b).1 hb
    by_cases hb2 : renameEdge e b ∈ (D.relabelLegs e).edgeTails
    · simp [hb, hb', hb2, edgeMap_renameCoord D e hp hv]
    · have := not_not.1 (mt (hT' _).2 hb2)
      rw [pair_relabelLegs] at this
      simp [hb, hb', hb2, this, pair_relabelLegs, edgeMap_renameCoord D e hp hv, edgeMap_pair_apply]
  · have hb' := not_not.1 (mt (hT b).2 hb)
    by_cases hb2 : renameEdge e b ∈ (D.relabelLegs e).edgeTails
    · have := (hT' _).1 hb2
      simp [hb, hb', hb2, this, edgeMap_renameCoord D e hp hv, edgeMap_pair_apply]
    · have := not_not.1 (mt (hT' _).2 hb2)
      rw [pair_relabelLegs] at this
      simp [hb, hb', hb2, this, pair_relabelLegs, edgeMap_renameCoord D e hp hv]

include hp hv in
theorem num_renameCoord (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (system p' v' col' (e root) (D.relabelLegs e)).num (renameEdge e b) (renameCoord e x) =
      if b ∈ flippedTails D e ∨ D.pair b ∈ flippedTails D e then
        -(system p v col root D).num (D.pair b) x else (system p v col root D).num b x := by
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hT' := Invariance.isEdgeDirection_edgeTails (D.relabelLegs e)
  simp only [system, tailOf, flippedTails, Finset.mem_filter, ← pair_relabelLegs]
  by_cases hb : b ∈ D.edgeTails
  · have hb' := (hT b).1 hb
    by_cases hb2 : renameEdge e b ∈ (D.relabelLegs e).edgeTails
    · simp [hb, hb', hb2, edgeMap_renameCoord D e hp hv]
    · have := not_not.1 (mt (hT' _).2 hb2)
      rw [pair_relabelLegs] at this
      simp [hb, hb', hb2, this, pair_relabelLegs, edgeMap_renameCoord D e hp hv, edgeMap_pair_apply,
        D.pair_pair]
  · have hb' := not_not.1 (mt (hT b).2 hb)
    by_cases hb2 : renameEdge e b ∈ (D.relabelLegs e).edgeTails
    · have := (hT' _).1 hb2
      simp [hb, hb', hb2, this, edgeMap_renameCoord D e hp hv, edgeMap_pair_apply]
    · have := not_not.1 (mt (hT' _).2 hb2)
      rw [pair_relabelLegs] at this
      simp [hb, hb', hb2, this, pair_relabelLegs, edgeMap_renameCoord D e hp hv]

theorem den_pair (x : Coord t s) (b : HalfEdge (Fin t) (Fin s)) :
    (system p v col root D).den (D.pair b) x = (system p v col root D).den b x := by
  have hT := Invariance.isEdgeDirection_edgeTails D
  by_cases hb : b ∈ D.edgeTails
  · simp [system, tailOf, hb, (hT b).1 hb, D.pair_pair]
  · simp [system, tailOf, hb, not_not.1 (mt (hT b).2 hb)]

/-- The change of configurations and of slopes. -/
def renameSlopeMap : SlopeMap (system p v col root D)
    (system p' v' col' (e root) (D.relabelLegs e)) where
  map := (renameCoord e).toAffineEquiv
  slopeMap := renameSlope D e
  regular_map x := by
    refine Iff.trans ?_ (forall_congr' fun b => Iff.rfl)
    constructor
    · intro h b
      have := h (renameEdge e b)
      rw [LinearEquiv.coe_toAffineEquiv, den_renameCoord D e hp hv] at this
      exact right_ne_zero_of_mul this
    · intro h b'
      obtain ⟨b, rfl⟩ := (renameEdge (t := t) e).surjective b'
      rw [LinearEquiv.coe_toAffineEquiv, den_renameCoord D e hp hv]
      exact mul_ne_zero (by split <;> norm_num) (h b)
  slope_map x _ := funext fun b' => by
    obtain ⟨b, rfl⟩ := (renameEdge (t := t) e).surjective b'
    simp only [SlopeSystem.slope, LinearEquiv.coe_toAffineEquiv, den_renameCoord D e hp hv,
      num_renameCoord D e hp hv, renameSlope_apply]
    split
    · rw [den_pair, neg_one_mul, neg_div_neg_eq]
    · rw [one_mul]

/-- The tail of the renamed edge, before the renaming. -/
def oldEnd (h : HalfEdge (Fin t) (Fin s)) : HalfEdge (Fin t) (Fin s) :=
  if h ∈ flippedTails D e then D.pair h else h

theorem prod_relabelLegs_edgeTails (f : HalfEdge (Fin t) (Fin s) → ℝ) :
    ∏ h ∈ (D.relabelLegs e).edgeTails, f h =
      ∏ h ∈ D.edgeTails, f (renameEdge e (oldEnd D e h)) := by
  have hT := Invariance.isEdgeDirection_edgeTails D
  have hT' := Invariance.isEdgeDirection_edgeTails (D.relabelLegs e)
  refine (Finset.prod_bij (fun h _ => renameEdge e (oldEnd D e h)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro h hh
    by_cases hF : h ∈ flippedTails D e
    · rw [oldEnd, if_pos hF, ← pair_relabelLegs]
      exact not_not.1 (mt (hT' _).2 (Finset.mem_filter.1 hF).2)
    · rw [oldEnd, if_neg hF]
      simpa [flippedTails, hh] using hF
  · intro a ha b hb hab
    have := (renameEdge (t := t) e).injective hab
    unfold oldEnd at this
    split_ifs at this
    · exact D.pair.injective this
    · exact absurd (this ▸ hb) ((hT a).1 ha)
    · exact absurd (this ▸ ha) ((hT b).1 hb)
    · exact this
  · intro b' hb'
    obtain ⟨b, rfl⟩ := (renameEdge (t := t) e).surjective b'
    by_cases hb : b ∈ D.edgeTails
    · exact ⟨b, hb, by simp [oldEnd, flippedTails, hb']⟩
    · have hpb := not_not.1 (mt (hT b).2 hb)
      have hflip : D.pair b ∈ flippedTails D e := by
        refine Finset.mem_filter.2 ⟨hpb, ?_⟩
        rw [← pair_relabelLegs]
        exact (hT' _).1 hb'
      exact ⟨D.pair b, hpb, by simp [oldEnd, hflip, D.pair_pair]⟩

theorem det_renameCoord_ne_zero :
    LinearMap.det (renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s) ≠ 0 :=
  (LinearEquiv.isUnit_det' _).ne_zero

theorem detSlope_renameSlopeMap :
    (renameSlopeMap (root := root) D e hp hv).detSlope =
      LinearMap.det (renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s) *
        (-1) ^ (flippedTails D e).card := by
  refine (LinearMap.det_comp _ _).trans ?_
  congr 1
  exact det_pairMap D.pair_pair (flippedTails_pair D e) _ _

/-- A renaming keeps the volume. -/
theorem abs_detSlope_renameSlopeMap :
    |(renameSlopeMap (root := root) D e hp hv).detSlope| = 1 := by
  rw [detSlope_renameSlopeMap, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have key : ∀ k : ℕ, LinearMap.det ((renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s)) ^ k =
      LinearMap.det ((renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s) ^ k) := fun k =>
    (map_pow (LinearMap.det (M := Coord t s) (A := ℝ)) _ k).symm
  have hiter : ∀ k : ℕ, ∀ x h, ((renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s) ^ k) x h =
      x (((renameEdge (t := t) e).symm ^ k) h) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro x h
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ']
      rfl
  have h1 : LinearMap.det ((renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s)) ^
      orderOf (renameEdge (t := t) e).symm = 1 := by
    rw [key, show (renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s) ^
        orderOf (renameEdge (t := t) e).symm = 1 from LinearMap.ext fun x => funext fun h => by
      rw [hiter, pow_orderOf_eq_one]; rfl, map_one]
  have hn : orderOf (renameEdge (t := t) e).symm ≠ 0 := (orderOf_pos _).ne'
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) hn).1 (by rw [← abs_pow, h1, abs_one])

include hp hv in
/-- **The names of the legs do not matter for the weight.** -/
theorem indicator_weightDensity_rename
    (hord : ∀ l l', col' (e l) = col' (e l') ∧ e l < e l' ↔ col l = col l' ∧ l < l')
    (u : Coord t s) :
    (admissibleSlopes p' v' col' (e root) (D.relabelLegs e) univ).indicator
        (weightDensity p' v' col' (e root) (D.relabelLegs e)) (renameSlope D e u) =
      (admissibleSlopes p v col root D univ).indicator (weightDensity p v col root D) u := by
  have key := indicator_weightDensity_map (renameSlopeMap (root := root) D e hp hv)
    (κ := (-1) ^ (flippedTails D e).card) (fun x _ => ?_) (fun u => ?_) (fun x _ => ?_) u
  · rw [detSlope_renameSlopeMap,
      show (renameSlopeMap (root := root) D e hp hv).detMap =
        LinearMap.det (renameCoord (t := t) e : Coord t s →ₗ[ℝ] Coord t s) from rfl,
      sign_mul_eq] at key
    refine key.trans ?_
    rcases Real.sign_apply_eq_of_ne_zero _ (det_renameCoord_ne_zero (t := t) e) with h | h <;>
      rcases neg_one_pow_eq_or ℝ (flippedTails D e).card with h' | h' <;>
      simp [h, h', Real.sign_neg]
  · have hcard : ((-1 : ℝ) ^ (flippedTails D e).card) =
        ∏ h ∈ D.edgeTails, if h ∈ flippedTails D e then (-1 : ℝ) else 1 := by
      rw [Finset.prod_ite_mem, Finset.inter_eq_right.2
        (show flippedTails D e ⊆ D.edgeTails from Finset.filter_subset _ _), Finset.prod_const]
    rw [denSignProduct, denSignProduct, prod_relabelLegs_edgeTails, hcard, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun h hh => ?_
    simp only [renameSlopeMap, LinearEquiv.coe_toAffineEquiv, den_renameCoord D e hp hv, oldEnd]
    by_cases hF : h ∈ flippedTails D e
    · simp [hF, D.pair_pair, den_pair, Real.sign_neg]
    · have : D.pair h ∉ flippedTails D e := fun h' =>
        (Invariance.isEdgeDirection_edgeTails D h).1 hh (Finset.mem_filter.1 h').1
      simp [hF, this]
  · rw [tailSlopeProduct, tailSlopeProduct, prod_relabelLegs_edgeTails]
    refine Finset.prod_congr rfl fun h hh => ?_
    simp only [renameSlopeMap, pair_relabelLegs, renameSlope_apply, oldEnd]
    by_cases hF : h ∈ flippedTails D e
    · simp [hF, D.pair_pair]
    · have : D.pair h ∉ flippedTails D e := fun h' =>
        (Invariance.isEdgeDirection_edgeTails D h).1 hh (Finset.mem_filter.1 h').1
      simp [hF, this, D.pair_pair]
  · simp only [Ordered, renameSlopeMap, LinearEquiv.coe_toAffineEquiv]
    constructor
    · intro h l l' h1 h2
      have := h (e l) (e l') ((hord l l').2 ⟨h1, h2⟩).1 ((hord l l').2 ⟨h1, h2⟩).2
      rwa [height_renameCoord, height_renameCoord] at this
    · intro h m m' h1 h2
      obtain ⟨l, rfl⟩ := e.surjective m
      obtain ⟨l', rfl⟩ := e.surjective m'
      rw [height_renameCoord, height_renameCoord]
      exact h l l' ((hord l l').1 ⟨h1, h2⟩).1 ((hord l l').1 ⟨h1, h2⟩).2

include hp hv in
/-- The names of the legs do not matter for the parameter. -/
theorem parameter_rename {u : Coord t s} (hu : (system p v col root D).Generic u) :
    (system p' v' col' (e root) (D.relabelLegs e)).solve (renameSlope D e u) (Sum.inr (e root)) =
      (system p v col root D).solve u (Sum.inr root) := by
  have key := (renameSlopeMap (root := root) D e hp hv).solve_eq hu
  simp only [renameSlopeMap, LinearEquiv.coe_toAffineEquiv] at key
  rw [key]
  exact renameCoord_apply e _ (Sum.inr root)

end Rename

end Jacobi.Strands

end
