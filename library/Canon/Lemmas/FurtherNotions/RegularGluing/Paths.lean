/-
Tetrahedra of a gluing spread over the tessellation by regular ideal tetrahedra.
-/
import Canon.Lemmas.FurtherNotions.RegularGluing.Chambers
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Spreading a gluing over the tessellation

Let tetrahedra be glued so that six of them lie around each edge.  Crossing their sides as one
crosses the sides of the regular tessellation puts a tetrahedron of the gluing on each tetrahedron
of the tessellation, because the Coxeter relations hold.  A path of crossings is recorded by the
linear map that gives the coordinates at its start from those at its end.

## Main definitions

* `FurtherNotions.RegularGluing.crossing`: the crossing of the side of a colour.
* `FurtherNotions.RegularGluing.IsRegular`: six tetrahedra lie around each edge.
* `FurtherNotions.RegularGluing.IsPath`: the paths of crossings.

## Main results

* `FurtherNotions.RegularGluing.IsPath.trans`, `FurtherNotions.RegularGluing.IsPath.symm`
* `FurtherNotions.RegularGluing.IsRegular.exists_path`: the tetrahedra cover the future.
* `FurtherNotions.RegularGluing.IsRegular.eq_one_of_apply_eq`: no path turns about a point.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra
open FurtherTheorems.FigureEight (form)

namespace FurtherNotions.RegularGluing

variable {N : Type*} [TopologicalSpace N] (T : GluedTetrahedra N)

/-- The crossing of the side of a colour, for a tetrahedron with coloured vertices. -/
def cross (i : Fin 4) (p : T.Tet × Perm (Fin 4)) : T.Tet × Perm (Fin 4) :=
  ((T.neighbourSide p.1 (p.2 i)).1, T.gluingPerm p.1 (p.2 i) * p.2)

theorem cross_cross (i : Fin 4) : Function.Involutive (cross T i) := fun p => by
  have h : (cross T i p).2 i = (T.neighbourSide p.1 (p.2 i)).2 :=
    T.gluingPerm_apply_self _ _
  refine Prod.ext ?_ ?_
  · show (T.neighbourSide (T.neighbourSide p.1 (p.2 i)).1 _).1 = _
    rw [h, T.neighbourSide_neighbourSide]
  · show T.gluingPerm (T.neighbourSide p.1 (p.2 i)).1 _ * _ = _
    rw [h, T.gluingPerm_neighbourSide]
    exact inv_mul_cancel_left (T.gluingPerm p.1 (p.2 i)) p.2

/-- The crossings permute the coloured tetrahedra. -/
def crossing (i : Fin 4) : Perm (T.Tet × Perm (Fin 4)) :=
  (cross_cross T i).toPerm

/-- A **regular gluing**: exactly six tetrahedra lie around each edge, on one side after the
other. -/
structure IsRegular : Prop where
  /-- The gluing is oriented, and all vertices are ideal. -/
  oriented : T.IsOrientedIdeal
  /-- Crossing six sides around an edge leads back. -/
  six : ∀ i j p, i ≠ j → cross T i (cross T j (cross T i (cross T j (cross T i (cross T j p))))) = p
  /-- Crossing two sides does not lead back to the same edge. -/
  two : ∀ t i j π, i ≠ j → cross T j (cross T i (t, 1)) = (t, π) → ¬ (π i = i ∧ π j = j ∨
    π i = j ∧ π j = i)
  /-- Crossing three sides does not lead back to the same edge. -/
  three : ∀ t i j π, i ≠ j → cross T i (cross T j (cross T i (t, 1))) = (t, π) →
    ¬ (π i = i ∧ π j = j ∨ π i = j ∧ π j = i)

variable {T}

namespace IsRegular

variable (h : IsRegular T)
include h

/-- The Coxeter relations hold. -/
theorem isLiftable : bonds.IsLiftable (crossing T) := fun i j => by
  by_cases hij : i = j
  · subst hij
    rw [bonds.diagonal, pow_one]
    exact Equiv.ext (cross_cross T i)
  · rw [show bonds i j = 3 from if_neg hij]
    exact Equiv.ext fun p => h.six i j p hij

/-- The action of the Coxeter group on the coloured tetrahedra. -/
def action : bonds.Group →* Perm (T.Tet × Perm (Fin 4)) :=
  bonds.toCoxeterSystem.lift ⟨crossing T, h.isLiftable⟩

theorem action_simple (i : Fin 4) : h.action (bonds.simple i) = crossing T i := by
  rw [← bonds.toCoxeterSystem_simple]
  exact bonds.toCoxeterSystem.lift_apply_simple h.isLiftable i

end IsRegular

/-- The coordinates in another order. -/
def reorder (π : Perm (Fin 4)) : Module.End ℝ (Fin 4 → ℝ) :=
  LinearMap.funLeft ℝ ℝ π

theorem reorder_apply (π : Perm (Fin 4)) (x : Fin 4 → ℝ) : reorder π x = x ∘ π :=
  rfl

/-- The coordinates in a tetrahedron of the point with given coordinates in the neighbour across a
side. -/
def crossMap (t : T.Tet) (a : Fin 4) : Module.End ℝ (Fin 4 → ℝ) :=
  chamberMap (bonds.simple a) * reorder (T.gluingPerm t a)

variable (T) in
/-- There is a path of crossings from one tetrahedron to another, with the linear map that gives the
coordinates at its start. -/
inductive IsPath (t : T.Tet) : Module.End ℝ (Fin 4 → ℝ) → T.Tet → Prop
  | refl : IsPath t 1 t
  | step {L t'} (h : IsPath t L t') (a : Fin 4) :
      IsPath t (L * crossMap t' a) (T.neighbourSide t' a).1

/-- Permuting the coordinates conjugates the reflections. -/
theorem reorder_mul_simple (π : Perm (Fin 4)) (a : Fin 4) :
    reorder π * chamberMap (bonds.simple a) =
      chamberMap (bonds.simple (π.symm a)) * reorder π := by
  refine LinearMap.ext fun x => funext fun j => ?_
  simp only [Module.End.mul_apply, reorder_apply, Function.comp_apply, chamberMap_simple,
    Equiv.eq_symm_apply, Equiv.apply_symm_apply]

theorem reorder_one : reorder 1 = 1 :=
  rfl

theorem reorder_mul (π σ : Perm (Fin 4)) : reorder π * reorder σ = reorder (σ * π) :=
  rfl

/-- Crossing the side of a colour, in the coordinates at the start. -/
theorem chamberMap_mul_crossMap (w : bonds.Group) (π : Perm (Fin 4)) (t : T.Tet) (i : Fin 4) :
    chamberMap w * reorder π * crossMap t (π i) =
      chamberMap (w * bonds.simple i) * reorder (T.gluingPerm t (π i) * π) := by
  rw [crossMap, mul_assoc, ← mul_assoc (reorder π), reorder_mul_simple, Equiv.symm_apply_apply,
    mul_assoc, reorder_mul, ← mul_assoc, ← map_mul]

/-- Crossing a side and crossing back. -/
theorem crossMap_mul_crossMap (t : T.Tet) (a : Fin 4) :
    crossMap t a * crossMap (T.neighbourSide t a).1 (T.neighbourSide t a).2 = 1 := by
  have h : (T.gluingPerm t a).symm * T.gluingPerm t a = 1 := inv_mul_cancel _
  rw [crossMap, crossMap, T.gluingPerm_neighbourSide, mul_assoc, ← mul_assoc (reorder _),
    reorder_mul_simple, ← T.gluingPerm_apply_self, Equiv.symm_apply_apply, mul_assoc, reorder_mul,
    h, ← mul_assoc, ← map_mul, simple_mul_simple, map_one]
  rfl

namespace IsPath

variable {t t' t'' : T.Tet} {L L' : Module.End ℝ (Fin 4 → ℝ)}

/-- Paths compose. -/
theorem trans (h : IsPath T t L t') (h' : IsPath T t' L' t'') : IsPath T t (L * L') t'' := by
  induction h' with
  | refl => rwa [mul_one]
  | step _ a ih => exact mul_assoc L _ _ ▸ ih.step a

/-- Paths lead back. -/
theorem symm (h : IsPath T t L t') : ∃ L', L * L' = 1 ∧ L' * L = 1 ∧ IsPath T t' L' t := by
  induction h with
  | refl => exact ⟨1, one_mul 1, one_mul 1, .refl⟩
  | @step L t' _ a ih =>
    obtain ⟨L', h1, h2, h3⟩ := ih
    have hc := crossMap_mul_crossMap t' a
    have hc' := crossMap_mul_crossMap (T.neighbourSide t' a).1 (T.neighbourSide t' a).2
    have hp := (IsPath.refl (T := T) (t := (T.neighbourSide t' a).1)).step (T.neighbourSide t' a).2
    rw [T.neighbourSide_neighbourSide] at hc' hp
    rw [one_mul] at hp
    refine ⟨_, ?_, ?_, hp.trans h3⟩
    · rw [mul_assoc, ← mul_assoc (crossMap t' a), hc, one_mul, h1]
    · rw [mul_assoc, ← mul_assoc L', h2, one_mul, hc']

end IsPath

namespace IsRegular

variable (h : IsRegular T)
include h

/-- Crossing one more side. -/
theorem action_inv_mul_simple (w : bonds.Group) (i : Fin 4) (p : T.Tet × Perm (Fin 4)) :
    h.action (w * bonds.simple i)⁻¹ p = cross T i (h.action w⁻¹ p) := by
  rw [mul_inv_rev, eq_comm, inv_eq_of_mul_eq_one_right (simple_mul_simple i), map_mul,
    Perm.mul_apply, action_simple]
  rfl

/-- Each chamber is reached by a path. -/
theorem isPath (t₀ : T.Tet) (w : bonds.Group) :
    IsPath T t₀ (chamberMap w * reorder (h.action w⁻¹ (t₀, 1)).2) (h.action w⁻¹ (t₀, 1)).1 := by
  induction w using bonds.toCoxeterSystem.simple_induction_right with
  | one => simpa [reorder_one] using IsPath.refl
  | mul_simple_right w i ih =>
    rw [bonds.toCoxeterSystem_simple, action_inv_mul_simple]
    have := ih.step ((h.action w⁻¹ (t₀, 1)).2 i)
    rwa [chamberMap_mul_crossMap] at this

/-- Each path leads to a chamber. -/
theorem exists_chamber {t₀ t : T.Tet} {L : Module.End ℝ (Fin 4 → ℝ)} (hL : IsPath T t₀ L t) :
    ∃ w π, h.action w⁻¹ (t₀, 1) = (t, π) ∧ L = chamberMap w * reorder π := by
  induction hL with
  | refl => exact ⟨1, 1, by simp, by simp [reorder_one]⟩
  | @step _ t _ a ih =>
    obtain ⟨w, π, h1, rfl⟩ := ih
    refine ⟨w * bonds.simple (π.symm a), T.gluingPerm t a * π, ?_, ?_⟩
    · rw [action_inv_mul_simple, h1]
      simp [cross]
    · simpa using chamberMap_mul_crossMap w π t (π.symm a)

omit h in
theorem nonneg_comp {y : Fin 4 → ℝ} (hy : 0 ≤ y) (π : Perm (Fin 4)) : 0 ≤ y ∘ π :=
  fun j => hy (π j)

/-- **The tetrahedra cover the future.** -/
theorem exists_path (t₀ : T.Tet) {x : Fin 4 → ℝ} (hs : 0 < ∑ j, x j) (hf : 0 < form x) :
    ∃ t L y, IsPath T t₀ L t ∧ 0 ≤ y ∧ L y = x := by
  obtain ⟨w, hw⟩ := exists_nonneg hs hf
  refine ⟨_, _, chamberMap w x ∘ (h.action w⁻¹⁻¹ (t₀, 1)).2.symm, h.isPath t₀ w⁻¹,
    nonneg_comp hw _, ?_⟩
  rw [Module.End.mul_apply, reorder_apply, Function.comp_assoc, Equiv.symm_comp_self,
    Function.comp_id, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply]

/-- What crossing the sides of some colours does not change is kept by their subgroup. -/
theorem apply_action {α : Type*} {F : T.Tet × Perm (Fin 4) → α} {J : Set (Fin 4)}
    (hF : ∀ i ∈ J, ∀ p, F (cross T i p) = F p) {v : bonds.Group}
    (hv : v ∈ bonds.toCoxeterSystem.parabolicSubgroup J) (p : T.Tet × Perm (Fin 4)) :
    F (h.action v p) = F p := by
  induction hv using Subgroup.closure_induction generalizing p with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    rw [bonds.toCoxeterSystem_simple, action_simple]
    exact hF i hi p
  | one => simp
  | mul v w _ _ hv hw => rw [map_mul, Perm.mul_apply, hv, hw]
  | inv v _ hv => rw [← hv, map_inv, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

/-- **No path turns about a point.** -/
theorem eq_one_of_apply_eq {t : T.Tet} {L : Module.End ℝ (Fin 4 → ℝ)} (hL : IsPath T t L t)
    {y : Fin 4 → ℝ} (hy : 0 ≤ y) (hf : 0 < form y) (e : L y = y) : L = 1 := by
  obtain ⟨w, π, hw, rfl⟩ := h.exists_chamber hL
  have e' : chamberMap w (y ∘ π) = y := e
  obtain ⟨h1, h2⟩ := bonds.eq_self_of_nonneg (nonneg_comp hy π) (e'.symm ▸ hy)
  have hπ : y ∘ π = y := h1.symm.trans e'
  rw [hπ] at h2
  obtain ⟨a, b, hab, ha, hb⟩ := FurtherTheorems.FigureEight.exists_pos_pos hy hf
  have hJ : ∀ i, y i = 0 → ∀ j, y j = 0 → ∀ k, y k = 0 → i ≠ j → k = i ∨ k = j := by
    intro i hi j hj k hk hij
    have : ∀ a b i j k : Fin 4, a ≠ b → i ≠ a → i ≠ b → j ≠ a → j ≠ b → k ≠ a → k ≠ b → i ≠ j →
        k = i ∨ k = j := by decide
    refine this a b i j k hab ?_ ?_ ?_ ?_ ?_ ?_ hij <;> rintro rfl <;> simp_all
  have hzero : ∀ i, y i = 0 → y (π i) = 0 := fun i hi => (congrFun hπ i).trans hi
  have hpair : ∀ i j, y i = 0 → y j = 0 → i ≠ j → π i = i ∧ π j = j ∨ π i = j ∧ π j = i := by
    intro i j hi hj hij
    have hne := π.injective.ne hij
    rcases hJ i hi j hj _ (hzero i hi) hij with h3 | h3 <;>
      rcases hJ i hi j hj _ (hzero j hj) hij with h4 | h4 <;> simp_all
  rcases exists_word (fun i hi j hj k hk => hJ i hi j hj k hk) h2 with
    rfl | ⟨i, hi, rfl | ⟨j, hj, hij, rfl | rfl⟩⟩
  · have : π = 1 := by simpa [eq_comm] using hw
    rw [this, map_one, one_mul, reorder_one]
  · rw [inv_eq_of_mul_eq_one_right (simple_mul_simple i), action_simple] at hw
    have hw' : ((T.neighbourSide t i).1, T.gluingPerm t i) = (t, π) := hw
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hw'
    dsimp only at h3 h4
    have h5 : π i = (T.neighbourSide t i).2 := h4 ▸ T.gluingPerm_apply_self t i
    have hij : i ≠ π i := fun h6 => T.neighbourSide_ne t i (Prod.ext h3 (h5.symm.trans h6.symm))
    obtain ⟨h6, -⟩ | ⟨-, h6⟩ := hpair i (π i) hi (hzero i hi) hij
    · exact absurd h6.symm hij
    refine absurd (.inl ⟨h6, ?_⟩) (h.two t i (π i) (π * π) hij ?_)
    · show cross T _ ((T.neighbourSide t i).1, T.gluingPerm t i * 1) = _
      rw [mul_one, hw', cross, h6, h4, h3]
    · rw [Perm.mul_apply, h6]
  · refine absurd (hpair i j hi hj hij) (h.two t i j π hij ?_)
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right (simple_mul_simple i),
      inv_eq_of_mul_eq_one_right (simple_mul_simple j), map_mul, action_simple, action_simple] at hw
    exact hw
  · refine absurd (hpair i j hi hj hij) (h.three t i j π hij ?_)
    rw [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_right (simple_mul_simple i),
      inv_eq_of_mul_eq_one_right (simple_mul_simple j), map_mul, map_mul, action_simple,
      action_simple] at hw
    exact hw

end IsRegular

end FurtherNotions.RegularGluing

end
