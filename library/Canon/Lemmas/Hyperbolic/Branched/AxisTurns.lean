/-
The deck transformations about a point over the singular set.
-/
import Canon.Lemmas.Hyperbolic.Branched.AxisDev
import Canon.Lemmas.Hyperbolic.Branched.AxisLine
import Canon.Topology.Covering.Deck

/-!
# Turns about singular points

The deck transformations that fix a point of the completion over the singular set are the powers
of one of infinite order, which is the rotation through the cone angle near that point.  Two
points over one singular point differ by a deck transformation.

## Main definitions

* `Hyperbolic.Branched.deckAction`: the action of the deck transformations on the completion.
* `Hyperbolic.Branched.singularSet`: the points over the singular set.
* `Hyperbolic.Branched.IsTurn`.

## Main results

* `Hyperbolic.Branched.exists_isTurn`, `exists_shift_of_fixed`, `exists_deckAction_eq`.
-/

open Set Metric Filter Topology
open UniformSpace (Completion)

noncomputable section

namespace Hyperbolic.Branched

open InfiniteCone LiftedSpace

variable {E Y : Type*} [TopologicalSpace E] [MetricSpace Y] {Sing : Set Y} {π : E → Y}

/-- The isometries of the completion given by the deck transformations. -/
def deckAction (h : IsLiftCover π) :
    deckTransformations π →* (Completion (LiftedSpace h) ≃ᵢ Completion (LiftedSpace h)) where
  toFun φ := deckIsometry φ.1 fun p => congrFun φ.2 p
  map_one' := IsometryEquiv.ext <| congrFun <| Completion.ext
    (IsometryEquiv.continuous _) continuous_id fun p => deckIsometry_coe _ _ p
  map_mul' φ ψ := IsometryEquiv.ext <| congrFun <| Completion.ext
    (IsometryEquiv.continuous _) (IsometryEquiv.continuous _) fun p => by
      rw [IsometryEquiv.mul_apply, deckIsometry_coe, deckIsometry_coe, deckIsometry_coe]
      rfl

/-- The points over the singular set. -/
def singularSet (h : IsLiftCover π) : Set (Completion (LiftedSpace h)) :=
  (range ((↑) : LiftedSpace h → Completion (LiftedSpace h)))ᶜ

/-- `τ` generates the deck transformations that fix `x` and has infinite order. -/
structure IsTurn (h : IsLiftCover π) (x : Completion (LiftedSpace h))
    (τ : deckTransformations π) : Prop where
  mem_zpowers_iff : ∀ φ, deckAction h φ x = x ↔ φ ∈ Subgroup.zpowers τ
  zpow_eq_one : ∀ n : ℤ, τ ^ n = 1 → n = 0

variable {h : IsLiftCover π}

/-- The action on a point of the covering space. -/
theorem deckAction_coe (φ : deckTransformations π) (e : E) :
    deckAction h φ (((↑) : LiftedSpace h → Completion (LiftedSpace h)) e) =
      ((↑) : LiftedSpace h → Completion (LiftedSpace h)) (φ.1 e) :=
  deckIsometry_coe (h := h) φ.1 (fun p => congrFun φ.2 p) e

/-- The projection is invariant under the deck transformations. -/
theorem proj_deckAction [CompleteSpace Y] (φ : deckTransformations π)
    (x : Completion (LiftedSpace h)) : proj (deckAction h φ x) = proj x :=
  proj_deckIsometry φ.1 (fun p => congrFun φ.2 p) x

variable [CompleteSpace Y]

/-- The singular set lies over the singular set. -/
theorem mem_singularSet_iff (hrange : range π = Singᶜ) {x : Completion (LiftedSpace h)} :
    x ∈ singularSet h ↔ proj x ∈ Sing := by
  rw [singularSet, range_coe, mem_compl_iff, mem_preimage, hrange, mem_compl_iff, not_not]

/-- The deck transformations keep the singular set. -/
theorem image_deckAction_singularSet (hrange : range π = Singᶜ) (φ : deckTransformations π) :
    deckAction h φ '' singularSet h = singularSet h := by
  have key : ∀ (ψ : deckTransformations π) z, z ∈ singularSet h →
      deckAction h ψ z ∈ singularSet h := fun ψ z hz => by
    rwa [mem_singularSet_iff hrange, proj_deckAction, ← mem_singularSet_iff hrange]
  refine Subset.antisymm (image_subset_iff.2 (key φ)) fun z hz => ⟨_, key φ⁻¹ z hz, ?_⟩
  rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id]

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

omit [CompleteSpace Y] in
/-- A deck transformation is determined by one value. -/
theorem deck_ext_of_eq (h : IsLiftCover π) {φ ψ : deckTransformations π} {e : E}
    (he : φ.1 e = ψ.1 e) : φ = ψ := by
  obtain ⟨F, -, huniq⟩ := h.isCoveringMapOn.existsUnique_continuousMap_lifts ⟨π, h.continuous⟩
    (a₀ := e) (e₀ := φ.1 e) (congrFun φ.2 e) fun a => mem_range_self a
  have h1 := huniq ⟨φ.1, φ.1.continuous⟩ ⟨rfl, φ.2⟩
  have h2 := huniq ⟨ψ.1, ψ.1.continuous⟩ ⟨he.symm, ψ.2⟩
  exact Subtype.ext (Homeomorph.ext fun a => DFunLike.congr_fun (h1.trans h2.symm) a)

omit [CompleteSpace Y] in
/-- Two points of a fibre differ by a deck transformation. -/
theorem exists_deck_apply_eq (h : IsLiftCover π) {e e' : E} (he : π e' = π e) :
    ∃ φ : deckTransformations π, φ.1 e = e' := by
  have lift : ∀ a b : E, π b = π a → ∃ F : C(E, E), F a = b ∧ π ∘ F = π := fun a b hab => by
    obtain ⟨F, hF, -⟩ := h.isCoveringMapOn.existsUnique_continuousMap_lifts ⟨π, h.continuous⟩
      (a₀ := a) (e₀ := b) hab fun a => mem_range_self a
    exact ⟨F, hF⟩
  obtain ⟨F, hF, hπF⟩ := lift e e' he
  obtain ⟨G, hG, hπG⟩ := lift e' e he.symm
  have inv : ∀ (F G : C(E, E)) (a : E), π ∘ F = π → π ∘ G = π → G (F a) = a →
      ∀ x, G (F x) = x := fun F G a hF hG ha => by
    obtain ⟨H, -, huniq⟩ := h.isCoveringMapOn.existsUnique_continuousMap_lifts ⟨π, h.continuous⟩
      (a₀ := a) (e₀ := a) rfl fun a => mem_range_self a
    have h1 := huniq (G.comp F) ⟨ha, by
      rw [ContinuousMap.coe_comp, ← Function.comp_assoc, hG, hF]
      rfl⟩
    exact fun x => DFunLike.congr_fun
      (h1.trans (huniq (ContinuousMap.id E) ⟨rfl, rfl⟩).symm) x
  exact ⟨⟨⟨⟨F, G, inv F G e hπF hπG (by rw [hF, hG]), inv G F e' hπG hπF (by rw [hG, hF])⟩,
    F.continuous, G.continuous⟩, hπF⟩, hF⟩

variable {y : Y} {C : AxisChart Y Sing y} {x : Completion (LiftedSpace h)}
  {Φ : InfiniteCone → Completion (LiftedSpace h)} {s : InfiniteCone → E}
  (hrange : range π = Singᶜ) (hfree : MeridianFree C π) (hb : IsAxisBall C x Φ s)
include hrange hb

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- A deck transformation that fixes the centre turns by a multiple of the cone angle. -/
theorem exists_shift_of_fixed {φ : deckTransformations π} (hx : deckAction h φ x = x) :
    ∃ k : ℤ, (∀ v ∈ punctured C.radius, φ.1 (s v) = s (shift (k * C.angle) v)) ∧
      ∀ p ∈ ball (axisPt 0) (C.radius / 8),
        deckAction h φ (Φ p) = Φ (shift (k * C.angle) p) := by
  have hR := C.radius_pos
  set v₀ := ofPolar (C.radius / 16) 0 0 (by positivity)
  have hv₀ : v₀ ∈ punctured (C.radius / 8) := by
    refine ⟨(mem_ball_axisPt_iff (by positivity)).2 ?_, show 0 < C.radius / 16 by positivity⟩
    simp only [v₀, ofPolar, Real.cosh_zero, one_mul]
    rw [Real.cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have hv₀' : v₀ ∈ punctured C.radius := ⟨ball_subset_ball (by linarith) hv₀.1, hv₀.2⟩
  have hmem : deckAction h φ (Φ v₀) ∈ ball x (C.radius / 8) := by
    rw [mem_ball]
    conv_lhs => arg 2; rw [← hx]
    rw [IsometryEquiv.dist_eq, ← mem_ball, ← hb.image_eq]
    exact mem_image_of_mem Φ hv₀.1
  obtain ⟨w, hw, hwe⟩ := hb.image_eq.symm.subset hmem
  obtain ⟨k, hk⟩ := C.exists_shift_eq hv₀'.1 (ball_subset_ball (by linarith) hw) (by
    rw [← hb.proj_eq w hw, hwe, proj_deckAction, hb.proj_eq v₀ hv₀.1])
  subst hk
  have hw' : shift (k * C.angle) v₀ ∈ punctured (C.radius / 8) :=
    ⟨hw, hv₀.2.trans_eq (rad_shift _ v₀).symm⟩
  rw [hb.eq_coe _ hw', hb.eq_coe _ hv₀, deckAction_coe] at hwe
  have h₀ : φ.1 (s v₀) = s (shift (k * C.angle) v₀) :=
    ((Completion.coe_isometry (α := LiftedSpace h)).injective hwe).symm
  exact ⟨k, fun v hv => hb.isAxisSheet.eqOn_shift h hrange φ.1.continuous
    (fun p => congrFun φ.2 p) hv₀' h₀ hv,
    fun p hp => hb.deckIsometry_eq hrange φ.1 (fun p => congrFun φ.2 p) hv₀' h₀ hp⟩

include hfree in
/-- **The turn about the centre** exists, and it turns by the cone angle. -/
theorem exists_isTurn_shift :
    ∃ τ, IsTurn h x τ ∧ ∀ p ∈ ball (axisPt 0) (C.radius / 8),
      deckAction h τ (Φ p) = Φ (shift C.angle p) := by
  have hs := hb.isAxisSheet
  set v₀ := ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le
  have hv₀ : v₀ ∈ punctured C.radius := circle_mem_punctured C 0
  have hmem : ∀ a : ℝ, shift a v₀ ∈ punctured C.radius := fun a => C.shift_mem_punctured a hv₀
  obtain ⟨τ, hτ⟩ := exists_deck_apply_eq h (e := s v₀) (e' := s (shift C.angle v₀)) (by
    rw [hs.proj_eq _ (hmem _), hs.proj_eq _ hv₀, C.fold_shift])
  have hone : ∀ v ∈ punctured C.radius, τ.1 (s v) = s (shift C.angle v) := fun v hv => by
    have := hs.eqOn_shift h hrange τ.1.continuous (fun p => congrFun τ.2 p) (k := 1) hv₀
      (by rwa [Int.cast_one, one_mul]) hv
    simpa using this
  have hpow : ∀ (k : ℤ), ∀ v ∈ punctured C.radius,
      (τ ^ k).1 (s v) = s (shift (k * C.angle) v) := by
    intro k
    induction k with
    | zero =>
      intro v _
      rw [zpow_zero, Int.cast_zero, zero_mul, shift_apply, add_zero, ofPolar_rad_ang_height]
      rfl
    | succ k ih =>
      intro v hv
      rw [zpow_add_one, Subgroup.coe_mul, Homeomorph.mul_apply, hone v hv,
        ih _ (C.shift_mem_punctured _ hv), Int.cast_add, Int.cast_one, add_mul, one_mul]
      exact congrArg s ((shiftFun_shiftFun _ _ v).trans (by rw [add_comm]; rfl))
    | pred k ih =>
      intro v hv
      have h1 := ih (shift (-C.angle) v) (C.shift_mem_punctured _ hv)
      have h2 := hone (shift (-C.angle) v) (C.shift_mem_punctured _ hv)
      rw [show shift C.angle (shift (-C.angle) v) = v from (shift C.angle).apply_symm_apply v] at h2
      rw [← h2, ← Homeomorph.mul_apply, ← Subgroup.coe_mul, ← zpow_add_one, sub_add_cancel, h1]
      exact congrArg s ((shiftFun_shiftFun _ _ v).trans
        (congrArg (fun a => shift a v) (by push_cast; ring)))
  refine ⟨τ, ⟨fun φ => ⟨fun hφ => ?_, ?_⟩, fun n hn => ?_⟩, fun p hp => ?_⟩
  · obtain ⟨k, hk, -⟩ := exists_shift_of_fixed hrange hb hφ
    exact ⟨k, deck_ext_of_eq h (e := s v₀) ((hpow k _ hv₀).trans (hk _ hv₀).symm)⟩
  · rintro ⟨k, rfl⟩
    have ho := mem_ball_self (x := axisPt 0) (ε := C.radius / 8) (by linarith [C.radius_pos])
    have e := hb.deckIsometry_eq hrange (τ ^ k).1 (fun p => congrFun (τ ^ k).2 p) hv₀
      (hpow k _ hv₀) ho
    rw [shift_axisPt, hb.map_center] at e
    exact e
  · have e := hpow n _ hv₀
    rw [hn] at e
    have e' := hs.injOn h hrange hfree hv₀ (hmem _) e
    have hne := (half_pos C.radius_pos).ne'
    have := congrArg InfiniteCone.ang e'
    rw [ang_shift (show v₀.rad ≠ 0 from hne)] at this
    exact_mod_cast (mul_eq_zero.1 (by linarith : (n : ℝ) * C.angle = 0)).resolve_right
      C.angle_pos.ne'
  · have := hb.deckIsometry_eq hrange τ.1 (fun p => congrFun τ.2 p) (k := 1) hv₀
      (by rwa [Int.cast_one, one_mul]) hp
    rw [Int.cast_one, one_mul] at this
    exact this

omit hb

variable (hS : ∀ y ∈ Sing, ∃ C : AxisChart Y Sing y, MeridianFree C π)
include hS

/-- **The deck transformations fixing a point over the singular set** are the powers of a turn. -/
theorem exists_isTurn (hx : x ∈ singularSet h) : ∃ τ, IsTurn h x τ := by
  obtain ⟨C, hC⟩ := hS _ ((mem_singularSet_iff hrange).1 hx)
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := x) rfl
  obtain ⟨τ, hτ, -⟩ := exists_isTurn_shift hrange hC hb
  exact ⟨τ, hτ⟩

/-- **Two points over one singular point** differ by a deck transformation. -/
theorem exists_deckAction_eq (hx : x ∈ singularSet h) {x' : Completion (LiftedSpace h)}
    (hproj : proj x' = proj x) : ∃ φ, deckAction h φ x = x' := by
  obtain ⟨C, hC⟩ := hS _ ((mem_singularSet_iff hrange).1 hx)
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall hrange hC (x := x) rfl
  obtain ⟨Φ', s', hb'⟩ := exists_isAxisBall hrange hC (x := x') hproj
  have hv₀ := circle_mem_punctured C 0
  obtain ⟨φ, hφ⟩ := exists_deck_apply_eq h
    (show π (s' (ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le)) =
      π (s (ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le)) by
      rw [hb.isAxisSheet.proj_eq _ hv₀, hb'.isAxisSheet.proj_eq _ hv₀])
  have heq := (hb.isAxisSheet.map φ.1.continuous fun p => congrFun φ.2 p).eqOn h hrange
    hb'.isAxisSheet hv₀ hφ
  refine ⟨φ, eq_of_forall_dist_le fun δ hδ => ?_⟩
  have hR := C.radius_pos
  have ho := mem_ball_self (x := axisPt 0) (ε := C.radius / 8) (by linarith)
  obtain ⟨q, hq, hoq⟩ := Metric.mem_closure_iff.1 (mem_closure_punctured ho) (δ / 2) (half_pos hδ)
  have hqq : deckAction h φ (Φ q) = Φ' q := by
    rw [hb.eq_coe q hq, hb'.eq_coe q hq, deckAction_coe]
    exact congrArg ((↑) : LiftedSpace h → Completion (LiftedSpace h))
      (heq ⟨ball_subset_ball (by linarith) hq.1, hq.2⟩)
  refine (dist_triangle _ (deckAction h φ (Φ q)) _).trans ?_
  rw [IsometryEquiv.dist_eq, hqq, ← hb.map_center, hb.dist_eq _ ho q hq.1, ← hb'.map_center,
    hb'.dist_eq q hq.1 _ ho]
  linarith [dist_comm q (axisPt 0)]

end Hyperbolic.Branched
