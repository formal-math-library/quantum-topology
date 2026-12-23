import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Laws
import Mathlib.Tactic.LinearCombination

/-!
# Fock spaces of spinors

## Main definitions

* `FurtherNotions.Filling.ofSpinors`: spinors whose boundary values are a Lagrangian subspace.
* `FurtherNotions.Fock.move D D' r v`: the map of Fock spaces for an isomorphism of spinors.

## Main results

* `FurtherNotions.Fock.move_move`: composites of isomorphisms.
* `FurtherNotions.Fock.move_map`: isomorphisms are compatible with gluing.
-/

noncomputable section

namespace FurtherNotions

open CliffordAlgebra (involute)
open Module (Dual)

variable {K : Type*} [Field K] {V V' V'' H H' H'' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] [AddCommGroup V''] [Module K V''] [AddCommGroup H] [Module K H]
  [AddCommGroup H'] [Module K H'] [AddCommGroup H''] [Module K H'']

theorem exists_section (f : V →ₗ[K] V') : ∃ s : V' →ₗ[K] V, ∀ v, f (s (f v)) = f v := by
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t, ht⟩ := LinearMap.exists_extend s
  exact ⟨t, fun v => (congrArg f (LinearMap.congr_fun ht (f.rangeRestrict v))).trans
    (congrArg Subtype.val (LinearMap.congr_fun hs (f.rangeRestrict v)))⟩

variable {Q : QuadraticForm K V} {Q' : QuadraticForm K V'} {Q'' : QuadraticForm K V''}

/-- Spinors whose boundary values are a Lagrangian subspace. -/
def Filling.ofSpinors [NeZero (2 : K)] (Q : QuadraticForm K V) (ρ : H →ₗ[K] V)
    (h : ∀ v, (∃ x, ρ x = v) ↔ ∀ x, Q.polarBilin v (ρ x) = 0) : Filling Q (Dual K H) where
  pair := Q.polarBilin.compl₂ ρ
  extend := Q.polarBilin.compl₂ (exists_section (Q.polarBilin.compl₂ ρ)).choose -
    (2 : K)⁻¹ • Q.polarBilin.compl₁₂ ((exists_section (Q.polarBilin.compl₂ ρ)).choose ∘ₗ
      Q.polarBilin.compl₂ ρ) (exists_section (Q.polarBilin.compl₂ ρ)).choose
  extend_pair v := by
    set w := (exists_section (Q.polarBilin.compl₂ ρ)).choose (Q.polarBilin.compl₂ ρ v)
    have hw : Q.polarBilin.compl₂ ρ w = Q.polarBilin.compl₂ ρ v :=
      (exists_section (Q.polarBilin.compl₂ ρ)).choose_spec v
    obtain ⟨x, hx⟩ := (h (v - w)).2 fun x => by
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact (LinearMap.congr_fun hw x).symm
    have h0 : Q.polarBilin (v - w) (v - w) = 0 := by
      rw [← hx]
      exact (h _).1 ⟨x, rfl⟩ x
    have h1 : QuadraticMap.polar Q w v = QuadraticMap.polar Q v w := QuadraticMap.polar_comm Q w v
    have h2 : QuadraticMap.polar Q v v = 2 * Q v :=
      (QuadraticMap.polar_self Q v).trans ((two_smul _ _).trans (two_mul _).symm)
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply] at h0
    change QuadraticMap.polar Q v v - QuadraticMap.polar Q w v -
      (QuadraticMap.polar Q v w - QuadraticMap.polar Q w w) = 0 at h0
    change QuadraticMap.polar Q v w - (2 : K)⁻¹ * QuadraticMap.polar Q w w = Q v
    refine mul_left_cancel₀ (two_ne_zero (α := K)) ?_
    rw [mul_sub, mul_inv_cancel_left₀ two_ne_zero]
    linear_combination h2 - h0 - h1
  pair_eq_zero v hv := LinearMap.ext fun x => hv (ρ x) (LinearMap.ext ((h (ρ x)).1 ⟨x, rfl⟩))

/-- An isomorphism of spinors that is compatible with the boundary values. -/
structure Filling.IsIso (D : Filling Q (Dual K H)) (D' : Filling Q' (Dual K H')) (r : H →ₗ[K] H')
    (v : V →ₗ[K] V') : Prop where
  bijective : Function.Bijective r
  bijective_value : Function.Bijective v
  quadratic : ∀ a, Q' (v a) = Q a
  pair : ∀ a x, D'.pair (v a) (r x) = D.pair a x

namespace Filling.IsIso

variable {D : Filling Q (Dual K H)} {D' : Filling Q' (Dual K H')} {D'' : Filling Q'' (Dual K H'')}
  {r : H →ₗ[K] H'} {v : V →ₗ[K] V'} {r' : H' →ₗ[K] H''} {v' : V' →ₗ[K] V''}

theorem comp (h : D.IsIso D' r v) (h' : D'.IsIso D'' r' v') :
    D.IsIso D'' (r' ∘ₗ r) (v' ∘ₗ v) where
  bijective := h'.bijective.comp h.bijective
  bijective_value := h'.bijective_value.comp h.bijective_value
  quadratic a := (h'.quadratic _).trans (h.quadratic a)
  pair a x := (h'.pair _ _).trans (h.pair a x)

theorem refl (D : Filling Q (Dual K H)) : D.IsIso D .id .id :=
  ⟨Function.bijective_id, Function.bijective_id, fun _ => rfl, fun _ _ => rfl⟩

theorem symm (h : D.IsIso D' r v) :
    D'.IsIso D (LinearEquiv.ofBijective r h.bijective).symm.toLinearMap
      (LinearEquiv.ofBijective v h.bijective_value).symm.toLinearMap where
  bijective := (LinearEquiv.ofBijective r h.bijective).symm.bijective
  bijective_value := (LinearEquiv.ofBijective v h.bijective_value).symm.bijective
  quadratic a := (h.quadratic _).symm.trans
    (congrArg Q' ((LinearEquiv.ofBijective v h.bijective_value).apply_symm_apply a))
  pair a x := (h.pair _ _).symm.trans (congrArg₂ (fun a x => D'.pair a x)
    ((LinearEquiv.ofBijective v h.bijective_value).apply_symm_apply a)
      ((LinearEquiv.ofBijective r h.bijective).apply_symm_apply x))

/-- An isomorphism of spinors as a map of fillings. -/
def reduction (h : D.IsIso D' r v) : Reduction D D' where
  restrict := (LinearEquiv.ofBijective r h.bijective).symm.toLinearMap.dualMap
  rel := v.graph
  surjective := (LinearEquiv.ofBijective r h.bijective).symm.dualMap.surjective
  quadratic x hx := (h.quadratic x.1).symm.trans (congrArg Q' hx.symm)
  restrict_pair x hx := LinearMap.ext fun y => by
    obtain ⟨y, rfl⟩ := h.bijective.2 y
    rw [show x.2 = v x.1 from hx, h.pair]
    exact congrArg (D.pair x.1) ((LinearEquiv.ofBijective r h.bijective).symm_apply_apply y)
  exists_mem_rel a := (h.bijective_value.2 a).imp fun _ => Eq.symm
  exists_pair_eq p hp := ⟨0, zero_mem _, (map_zero _).trans (LinearMap.ext fun x =>
    (LinearMap.congr_fun hp (r x)).symm.trans
      (congrArg p ((LinearEquiv.ofBijective r h.bijective).symm_apply_apply x)))⟩

theorem restrict_apply (h : D.IsIso D' r v) (p : Dual K H) (x : H) :
    h.reduction.restrict p (r x) = p x :=
  congrArg p ((LinearEquiv.ofBijective r h.bijective).symm_apply_apply x)

theorem mem_rel (h : D.IsIso D' r v) {a : V} {b : V'} : (a, b) ∈ h.reduction.rel ↔ b = v a :=
  Iff.rfl

end Filling.IsIso

namespace Fock

variable (D : Filling Q (Dual K H)) (D' : Filling Q' (Dual K H')) {D'' : Filling Q'' (Dual K H'')}
  (r : H →ₗ[K] H') (v : V →ₗ[K] V') {r' : H' →ₗ[K] H''} {v' : V' →ₗ[K] V''}

open Classical in
/-- The map of Fock spaces for an isomorphism of spinors.  For other maps of spinors it is zero. -/
def move : Fock D →ₗ[K] Fock D' :=
  if h : D.IsIso D' r v then h.reduction.map else 0

variable {D D' r v}

theorem move_eq (h : D.IsIso D' r v) : move D D' r v = h.reduction.map :=
  dif_pos h

variable [FiniteDimensional K H]

variable (D D' r v) in
theorem move_parity (x : Fock D) :
    move D D' r v (parity D x) = parity D' (move D D' r v x) := by
  by_cases h : D.IsIso D' r v
  · rw [move_eq h, Reduction.map_parity]
  · rw [move, dif_neg h]
    exact (map_zero _).symm

theorem move_id {r : H →ₗ[K] H} {v : V →ₗ[K] V} (hr : ∀ x, r x = x)
    (hv : ∀ a, v a = a) (x : Fock D) : move D D r v x = x := by
  obtain rfl : r = .id := LinearMap.ext hr
  obtain rfl : v = .id := LinearMap.ext hv
  rw [move_eq (.refl D)]
  refine (Reduction.map_congr ?_ ?_ x).trans (Reduction.map_refl x)
  · exact LinearMap.ext fun p => LinearMap.ext fun x => (Filling.IsIso.refl D).restrict_apply p x
  · exact fun _ h => h

theorem move_move [FiniteDimensional K H'] (h : D.IsIso D' r v) (h' : D'.IsIso D'' r' v')
    {r'' : H →ₗ[K] H''} {v'' : V →ₗ[K] V''} (hr : ∀ x, r' (r x) = r'' x)
    (hv : ∀ a, v' (v a) = v'' a) (x : Fock D) :
    move D' D'' r' v' (move D D' r v x) = move D D'' r'' v'' x := by
  obtain rfl : r' ∘ₗ r = r'' := LinearMap.ext hr
  obtain rfl : v' ∘ₗ v = v'' := LinearMap.ext hv
  rw [move_eq h, move_eq h', move_eq (h.comp h'), ← Reduction.map_comp]
  refine Reduction.map_congr (LinearMap.ext fun p => LinearMap.ext fun x => ?_) ?_ x
  · obtain ⟨x, rfl⟩ := (h.comp h').bijective.2 x
    rw [(h.comp h').restrict_apply]
    exact (h'.restrict_apply _ _).trans (h.restrict_apply _ _)
  · rintro ⟨a, b⟩ ⟨c, hc, hc'⟩
    exact hc'.trans (congrArg v' hc)

theorem bijective_move [FiniteDimensional K H'] (h : D.IsIso D' r v) :
    Function.Bijective (move D D' r v) := by
  let e := LinearEquiv.ofBijective r h.bijective
  let e' := LinearEquiv.ofBijective v h.bijective_value
  refine Function.bijective_iff_has_inverse.2 ⟨move D' D e.symm e'.symm, fun x => ?_, fun x => ?_⟩
  · exact (move_move (r'' := .id) (v'' := .id) h h.symm e.symm_apply_apply e'.symm_apply_apply
      x).trans (move_id (fun _ => rfl) (fun _ => rfl) x)
  · exact (move_move (r'' := .id) (v'' := .id) h.symm h e.apply_symm_apply e'.apply_symm_apply
      x).trans (move_id (fun _ => rfl) (fun _ => rfl) x)

/-- The negative of the identity acts by the parity. -/
theorem move_neg {r : H →ₗ[K] H} {v : V →ₗ[K] V} (hr : ∀ x, r x = -x) (hv : ∀ a, v a = -a)
    (x : Fock D) : move D D r v x = parity D x := by
  have h : D.IsIso D r v := by
    refine ⟨?_, ?_, fun a => ?_, fun a x => ?_⟩
    · exact (funext hr : ⇑r = Neg.neg) ▸ neg_involutive.bijective
    · exact (funext hv : ⇑v = Neg.neg) ▸ neg_involutive.bijective
    · rw [hv, QuadraticMap.map_neg]
    · rw [hr, hv, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  have hp : h.reduction.IsPropagator 0 := fun x hx y hy => by
    rw [show x.2 = -x.1 from hx.trans (hv _), show y.2 = -y.1 from hy.trans (hv _), map_neg,
      map_neg, map_neg, LinearMap.neg_apply, neg_neg, sub_self]
    rfl
  have hi : ExteriorAlgebra.map h.reduction.restrict = involute :=
    ExteriorAlgebra.hom_ext (LinearMap.ext fun p => by
      refine (ExteriorAlgebra.map_apply_ι _ p).trans
        (Eq.trans ?_ (CliffordAlgebra.involute_ι p).symm)
      rw [← map_neg]
      refine congrArg _ (LinearMap.ext fun x => ?_)
      have e := h.restrict_apply p (-x)
      rw [hr, neg_neg] at e
      exact e.trans (map_neg p x))
  obtain ⟨x, rfl⟩ := mk_surjective D x
  rw [move_eq h, Reduction.map_mk (fun _ => rfl) hp, wick_zero, hi, parity_mk]

end Fock

end FurtherNotions

end
