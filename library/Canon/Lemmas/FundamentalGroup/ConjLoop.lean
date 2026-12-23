/-
Classes of loops carried back to a base point along a path.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.VanKampen
import Canon.Lemmas.Topology.CircleMissesPoint
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# Loops carried back to a base point

For a path `p` from `x` to `a` and a loop `ℓ` at `a`, the loop `p · ℓ · p⁻¹` is a loop at `x`.
This file relates its class in the fundamental group at `x` to the class of `ℓ` at `a`: it is the
image under the change of base point along `p⁻¹`; another path gives a conjugate; the
construction commutes with continuous maps.  For maps to the circle, the winding number of
`p · ℓ · p⁻¹` is that of `ℓ`, and it is zero when `ℓ` stays in the preimage of a point or stays
off it.

A map of the unit square gives a homotopy between the two ways around its boundary.  In
particular a loop inside a subset can be pushed along a homotopy of the inclusion of the subset,
at the price of conjugating by the track of its base point.

Through the winding number of a map to the circle the fundamental group acts by translations on
the line, the graph on the integers in which `m` and `n` are adjacent exactly when they differ by
one (the Hasse diagram of `ℤ`).  One section shows that the line is a tree.

For two open path-connected sets with path-connected intersection that cover a space, and two
maps to the circle of which the first misses a point on the second set and the second misses a
point on the first set, the theorem of Seifert and van Kampen gives a homomorphism from the
fundamental group to any group with two chosen elements `g₁` and `g₂`: a loop in the first set
goes to the power of `g₁` given by its winding number under the first map, a loop in the second
set to the power of `g₂` given by its winding number under the second map
(`Circle.exists_monoidHom_zpow_of_isOpen_union`).  The last section shows that a half-plane with
a point removed is path-connected.
-/

open unitInterval

namespace FundamentalGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of `p · ℓ · p⁻¹` is the image of the class of `ℓ` under the change of base point
along the reversed path. -/
theorem mk_trans_trans_symm {x a : X} (p : Path x a) (ℓ : Path a a) :
    fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)) =
      fundamentalGroupMulEquivOfPath p.symm (fromPath (Path.Homotopic.Quotient.mk ℓ)) := by
  rw [fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
  show fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)) =
    fromPath (Path.Homotopic.Quotient.mk (p.trans (ℓ.trans p.symm)))
  exact congrArg fromPath (Quotient.sound ⟨Path.Homotopy.transAssoc p ℓ p.symm⟩)

/-- For the constant path the class of `p · ℓ · p⁻¹` is the class of `ℓ`. -/
theorem mk_refl_trans_trans_symm {a : X} (ℓ : Path a a) :
    fromPath (Path.Homotopic.Quotient.mk (((Path.refl a).trans ℓ).trans (Path.refl a).symm)) =
      fromPath (Path.Homotopic.Quotient.mk ℓ) := by
  rw [mk_trans_trans_symm, Path.refl_symm, fundamentalGroupMulEquivOfPath_refl]

/-- Two paths `p`, `p'` from `x` to `a` give conjugate classes: the class of `p' · ℓ · p'⁻¹` is
the conjugate of the class of `p · ℓ · p⁻¹` by the class of the loop `p · p'⁻¹`. -/
theorem mk_trans_trans_symm_eq_conj {x a : X} (p p' : Path x a) (ℓ : Path a a) :
    fromPath (Path.Homotopic.Quotient.mk ((p'.trans ℓ).trans p'.symm)) =
      fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm)) *
        fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)) *
        (fromPath (Path.Homotopic.Quotient.mk (p.trans p'.symm)))⁻¹ := by
  rw [← MulAut.conj_apply, ← fundamentalGroupMulEquivOfPath_loop,
    fundamentalGroupMulEquivOfPath_trans, mk_trans_trans_symm p ℓ, mk_trans_trans_symm p' ℓ]
  congr 1
  have h := fundamentalGroupMulEquivOfPath_symm_apply p.symm
    (fromPath (Path.Homotopic.Quotient.mk ℓ))
  rw [Path.symm_symm] at h
  exact h.symm

/-- Moving the end point along a path `q`: the class of `(p · q) · ℓ · (p · q)⁻¹` is the class
of `p · (q · ℓ · q⁻¹) · p⁻¹`. -/
theorem mk_trans_trans_symm_trans {x a a' : X} (p : Path x a) (q : Path a a') (ℓ : Path a' a') :
    fromPath (Path.Homotopic.Quotient.mk (((p.trans q).trans ℓ).trans (p.trans q).symm)) =
      fromPath (Path.Homotopic.Quotient.mk
        ((p.trans ((q.trans ℓ).trans q.symm)).trans p.symm)) := by
  rw [mk_trans_trans_symm, mk_trans_trans_symm, mk_trans_trans_symm, Path.trans_symm,
    fundamentalGroupMulEquivOfPath_trans]

/-- Moving the base point along a path `c`: the class of `(c · p) · ℓ · (c · p)⁻¹` is the image
of the class of `p · ℓ · p⁻¹` under the change of base point along `c⁻¹`. -/
theorem mk_trans_trans_symm_trans_left {x x' a : X} (c : Path x x') (p : Path x' a)
    (ℓ : Path a a) :
    fromPath (Path.Homotopic.Quotient.mk (((c.trans p).trans ℓ).trans (c.trans p).symm)) =
      fundamentalGroupMulEquivOfPath c.symm
        (fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm))) := by
  rw [mk_trans_trans_symm, mk_trans_trans_symm, Path.trans_symm,
    fundamentalGroupMulEquivOfPath_trans]

/-- A continuous map carries the class of `p · ℓ · p⁻¹` to the class of the image loop carried
back along the image path. -/
theorem map_mk_trans_trans_symm (f : C(X, Y)) {x a : X} (p : Path x a) (ℓ : Path a a) :
    map f x (fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm))) =
      fromPath (Path.Homotopic.Quotient.mk
        (((p.map f.continuous).trans (ℓ.map f.continuous)).trans (p.map f.continuous).symm)) := by
  rw [mk_trans_trans_symm, mk_trans_trans_symm, map_fundamentalGroupMulEquivOfPath]
  rfl

/-- The class of a loop `ℓ` at `a` in `X` that stays in a subset `A` is the image of a class of
the subspace `A`. -/
theorem exists_map_subtype_eq {A : Set X} {a : X} (ℓ : Path a a) (h : ∀ t, ℓ t ∈ A) :
    ∃ (ha : a ∈ A) (β : FundamentalGroup A ⟨a, ha⟩),
      map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β =
        fromPath (Path.Homotopic.Quotient.mk ℓ) := by
  have ha : a ∈ A := by simpa using h 0
  let ℓ' : Path (⟨a, ha⟩ : A) ⟨a, ha⟩ :=
    { toFun := fun t => ⟨ℓ t, h t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext ℓ.source
      target' := Subtype.ext ℓ.target }
  refine ⟨ha, fromPath (Path.Homotopic.Quotient.mk ℓ'), ?_⟩
  show fromPath (Path.Homotopic.Quotient.mk (ℓ'.map _)) = _
  congr 2

/-- A loop `q · ℓ · q⁻¹` stays in a subset when the path `q` and the loop `ℓ` do. -/
theorem trans_trans_symm_mem {A : Set X} {a a' : X} {q : Path a a'} {ℓ : Path a' a'}
    (hq : ∀ t, q t ∈ A) (hℓ : ∀ t, ℓ t ∈ A) (t : I) : ((q.trans ℓ).trans q.symm) t ∈ A := by
  have h1 : ((q.trans ℓ).trans q.symm) t ∈ Set.range ((q.trans ℓ).trans q.symm) :=
    Set.mem_range_self t
  rw [Path.trans_range, Path.trans_range, Path.symm_range] at h1
  rcases h1 with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩
  · exact hs ▸ hq s
  · exact hs ▸ hℓ s
  · exact hs ▸ hq s

/-- The classes of the loops `p · ℓ · p⁻¹`, for `ℓ` a loop at `a` inside a subset `A`, are the
images of the classes of the subspace `A` at `a` under the inclusion followed by the change of
base point along `p⁻¹`: a property holds for all the former exactly when it holds for all the
latter. -/
theorem forall_loop_iff_forall_map_subtype {A : Set X} {x a : X} (p : Path x a) (ha : a ∈ A)
    (P : FundamentalGroup X x → Prop) :
    (∀ ℓ : Path a a, (∀ t, ℓ t ∈ A) →
        P (fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)))) ↔
      ∀ β : FundamentalGroup A ⟨a, ha⟩,
        P (fundamentalGroupMulEquivOfPath p.symm
          (map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β)) := by
  constructor
  · intro h β
    obtain ⟨ℓ', hℓ'⟩ := Path.Homotopic.Quotient.mk_surjective (toPath β)
    have h1 := h (ℓ'.map continuous_subtype_val) fun t => (ℓ' t).2
    rw [mk_trans_trans_symm] at h1
    have h2 : fromPath (Path.Homotopic.Quotient.mk (ℓ'.map continuous_subtype_val)) =
        map ⟨Subtype.val, continuous_subtype_val⟩ ⟨a, ha⟩ β := by
      have h3 : β = fromPath (Path.Homotopic.Quotient.mk ℓ') := congrArg fromPath hℓ'.symm
      rw [h3]
      rfl
    rwa [h2] at h1
  · intro h ℓ hℓ
    obtain ⟨_, β, hβ⟩ := exists_map_subtype_eq ℓ hℓ
    rw [mk_trans_trans_symm, ← hβ]
    exact h β

/-- **Changing the path to the base point inside a path-connected set.**  Let `A` be a
path-connected subset containing the base point `x₀` and a point `a`, and let `p` be any path
from `x₀` to `a`, inside `A` or not.  For a homomorphism `ρ` to a group acting on `V` there is
a group element `g` such that every `v` fixed by the loops at `x₀` inside `A` gives a point
`g • v` fixed by the loops `p · ℓ · p⁻¹`, for `ℓ` a loop at `a` inside `A`. -/
theorem exists_smul_fixed_of_isPathConnected {Γ V : Type*} [Group Γ] [MulAction Γ V] {x₀ : X}
    (ρ : FundamentalGroup X x₀ →* Γ) {A : Set X} (hA : IsPathConnected A) (hx₀ : x₀ ∈ A) {a : X}
    (ha : a ∈ A) (p : Path x₀ a) :
    ∃ g : Γ, ∀ v : V,
      (∀ ℓ : Path x₀ x₀, (∀ t, ℓ t ∈ A) → ρ (fromPath (Path.Homotopic.Quotient.mk ℓ)) • v = v) →
      ∀ ℓ : Path a a, (∀ t, ℓ t ∈ A) →
        ρ (fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm))) • g • v = g • v := by
  have hj := hA.joinedIn x₀ hx₀ a ha
  refine ⟨ρ (fromPath (Path.Homotopic.Quotient.mk (hj.somePath.trans p.symm))), fun v hv ℓ hℓ => ?_⟩
  rw [mk_trans_trans_symm_eq_conj hj.somePath p ℓ, map_mul, map_mul, map_inv, mul_smul, mul_smul,
    inv_smul_smul, hv _ (trans_trans_symm_mem hj.somePath_mem hℓ)]

end FundamentalGroup

namespace Path

variable {X : Type*} [TopologicalSpace X]

/-- **Square relation.**  Let `G` be a map of the unit square into a space, and let `pb`, `pr`,
`pl`, `pt` be paths that run along the images of the lower edge `s ↦ (s, 0)`, the right edge
`s ↦ (1, s)`, the left edge `s ↦ (0, s)` and the upper edge `s ↦ (s, 1)`.  Then the lower edge
followed by the right edge is homotopic to the left edge followed by the upper edge. -/
theorem Homotopic.of_square (G : C(I × I, X)) {a b c d : X} (pb : Path a b) (pr : Path b c)
    (pl : Path a d) (pt : Path d c) (hb : ∀ s, pb s = G (s, 0)) (hr : ∀ s, pr s = G (1, s))
    (hl : ∀ s, pl s = G (0, s)) (ht : ∀ s, pt s = G (s, 1)) :
    (pb.trans pr).Homotopic (pl.trans pt) := by
  have := unitInterval.simplyConnectedSpace_prod
  let eb : Path ((0 : I), (0 : I)) (1, 0) := (unitInterval.straightPath 0 1).prod (Path.refl 0)
  let er : Path ((1 : I), (0 : I)) (1, 1) := (Path.refl 1).prod (unitInterval.straightPath 0 1)
  let el : Path ((0 : I), (0 : I)) (0, 1) := (Path.refl 0).prod (unitInterval.straightPath 0 1)
  let et : Path ((0 : I), (1 : I)) (1, 1) := (unitInterval.straightPath 0 1).prod (Path.refl 1)
  have e : ((eb.trans er).map G.continuous).Homotopic ((el.trans et).map G.continuous) :=
    (SimplyConnectedSpace.paths_homotopic (eb.trans er) (el.trans et)).map G
  refine Path.Homotopic.of_forall_eq (fun t => ?_) (fun t => ?_) e
  · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · rw [hb]
      change G (_, 0) = G (Set.Icc.convexComb 0 1 _, 0)
      rw [Set.Icc.convexComb_zero_one]
    · rw [hr]
      change G (1, _) = G (1, Set.Icc.convexComb 0 1 _)
      rw [Set.Icc.convexComb_zero_one]
  · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs with h
    · rw [hl]
      change G (0, _) = G (0, Set.Icc.convexComb 0 1 _)
      rw [Set.Icc.convexComb_zero_one]
    · rw [ht]
      change G (_, 1) = G (Set.Icc.convexComb 0 1 _, 1)
      rw [Set.Icc.convexComb_zero_one]

/-- **Pushing a loop along a homotopy.**  Let `h` be a homotopy of the inclusion of a subset
`S`, let `ℓ` be a loop inside `S` at `a`, let `c` be the track `t ↦ h (a, t)` of its base point
and `ℓ'` the pushed loop `t ↦ h (ℓ t, 1)`.  Then `ℓ` followed by `c` is homotopic to `c`
followed by `ℓ'`. -/
theorem Homotopic.trans_track {S : Set X} (h : C(S × I, X)) (h0 : ∀ s : S, h (s, 0) = s)
    {a : X} (ha : a ∈ S) (ℓ : Path a a) (hℓ : ∀ t, ℓ t ∈ S)
    (c : Path a (h (⟨a, ha⟩, 1))) (hc : ∀ t, c t = h (⟨a, ha⟩, t))
    (ℓ' : Path (h (⟨a, ha⟩, 1)) (h (⟨a, ha⟩, 1))) (hℓ' : ∀ t, ℓ' t = h (⟨ℓ t, hℓ t⟩, 1)) :
    (ℓ.trans c).Homotopic (c.trans ℓ') := by
  let G : C(I × I, X) := ⟨fun z => h (⟨ℓ z.1, hℓ z.1⟩, z.2),
    h.continuous.comp (((ℓ.continuous.comp continuous_fst).subtype_mk _).prodMk continuous_snd)⟩
  refine Homotopic.of_square G ℓ c c ℓ' (fun s => (h0 ⟨ℓ s, hℓ s⟩).symm) (fun s => ?_)
    (fun s => ?_) hℓ'
  · rw [hc]
    change h (⟨a, ha⟩, s) = h (⟨ℓ 1, hℓ 1⟩, s)
    congr 2
    exact Subtype.ext ℓ.target.symm
  · rw [hc]
    change h (⟨a, ha⟩, s) = h (⟨ℓ 0, hℓ 0⟩, s)
    congr 2
    exact Subtype.ext ℓ.source.symm

/-- A real function that is below `c` at the start of a path and does not take the value `c`
along it stays below `c`. -/
theorem lt_of_forall_ne {a b : X} (γ : Path a b) {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ t, f (γ t) ≠ c) (ha : f a < c) (t : I) : f (γ t) < c := by
  by_contra hle
  obtain ⟨s, hs⟩ := intermediate_value_univ (0 : I) t (hf.comp γ.continuous)
    (show c ∈ Set.Icc (f (γ 0)) (f (γ t)) from ⟨by rw [γ.source]; exact ha.le, not_lt.1 hle⟩)
  exact h s hs

/-- A real function that is above `c` at the start of a path and does not take the value `c`
along it stays above `c`. -/
theorem gt_of_forall_ne {a b : X} (γ : Path a b) {f : X → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ t, f (γ t) ≠ c) (ha : c < f a) (t : I) : c < f (γ t) := by
  by_contra hle
  obtain ⟨s, hs⟩ := intermediate_value_univ t (0 : I) (hf.comp γ.continuous)
    (show c ∈ Set.Icc (f (γ t)) (f (γ 0)) from ⟨not_lt.1 hle, by rw [γ.source]; exact ha.le⟩)
  exact h s hs

end Path

namespace Circle

open FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- For a map to the circle, the winding number of the image of `p · ℓ · p⁻¹` is the winding
number of the image of `ℓ`. -/
theorem fundamentalGroupEquiv_map_mk_trans_trans_symm (f : C(X, Circle)) {x a : X}
    (p : Path x a) (ℓ : Path a a) :
    fundamentalGroupEquiv (f x)
        (map f x (fromPath (Path.Homotopic.Quotient.mk ((p.trans ℓ).trans p.symm)))) =
      fundamentalGroupEquiv (f a) (map f a (fromPath (Path.Homotopic.Quotient.mk ℓ))) := by
  rw [mk_trans_trans_symm, map_fundamentalGroupMulEquivOfPath,
    fundamentalGroupEquiv_mulEquivOfPath]

/-- A loop whose image in the circle is constant has winding number zero. -/
theorem fundamentalGroupEquiv_map_eq_one_of_forall_eq (f : C(X, Circle)) (u : Circle) {a : X}
    (ℓ : Path a a) (h : ∀ t, f (ℓ t) = u) :
    fundamentalGroupEquiv (f a) (map f a (fromPath (Path.Homotopic.Quotient.mk ℓ))) = 1 := by
  have h1 : ℓ.map f.continuous = Path.refl (f a) := by
    ext t
    have h0 : f a = u := by simpa using h 0
    simp [h t, h0]
  have h2 : map f a (fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
    show fromPath (Path.Homotopic.Quotient.mk (ℓ.map f.continuous)) = 1
    rw [h1]
    rfl
  rw [h2, map_one]

/-- A loop whose image in the circle misses a point has winding number zero. -/
theorem fundamentalGroupEquiv_map_eq_one_of_forall_ne (f : C(X, Circle)) (u : Circle) {a : X}
    (ℓ : Path a a) (h : ∀ t, f (ℓ t) ≠ u) :
    fundamentalGroupEquiv (f a) (map f a (fromPath (Path.Homotopic.Quotient.mk ℓ))) = 1 := by
  obtain ⟨ha, β, hβ⟩ := exists_map_subtype_eq (A := {x | f x ≠ u}) ℓ h
  let ι : C({x | f x ≠ u}, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨θ, hθ⟩ := exists_continuous_lift_of_forall_ne (f.comp ι) u fun x => x.2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = u := ⟨_, Circle.exp_arg u⟩
  have h1 : map (f.comp ι) ⟨a, ha⟩ β = 1 := by
    refine map_eq_one_of_lift (f.comp ι) ⟨fun x => s + θ x, by fun_prop⟩ (fun x => ?_) _ β
    show Circle.exp (s + θ x) = _
    rw [Circle.exp_add, hs, ← hθ x]
  have h2 := map_comp_apply f ι ⟨a, ha⟩ β
  rw [← hβ]
  exact (congrArg _ (h2.symm.trans h1)).trans (map_one _)

/-- A loop whose image under a map `f` to the circle is `t ↦ exp (θ + 2πt)` has winding number
one. -/
theorem fundamentalGroupEquiv_map_eq_ofAdd_one (f : C(X, Circle)) {a : X} (ℓ : Path a a) (θ : ℝ)
    (h : ∀ t : I, f (ℓ t) = Circle.exp (θ + 2 * Real.pi * t)) :
    fundamentalGroupEquiv (f a) (map f a (fromPath (Path.Homotopic.Quotient.mk ℓ))) =
      Multiplicative.ofAdd 1 :=
  (fundamentalGroupEquiv_apply_eq_iff (ℓ.map f.continuous)
    ⟨fun t : I => θ + 2 * Real.pi * t, by fun_prop⟩ (fun t => (h t).symm) 1).2 (by simp)

/-- **Homomorphisms through winding numbers on a union of two open sets.**  Let a space be the
union of two open path-connected sets `U` and `V` with path-connected intersection, and let the
base point `x₀` lie in both.  Let `f₁` and `f₂` be maps to the circle such that `f₁` misses a
point on `V` and `f₂` misses a point on `U`.  For elements `g₁` and `g₂` of a group there is a
homomorphism from the fundamental group at `x₀` that sends a loop inside `U` to the power of
`g₁` given by its winding number under `f₁`, and a loop inside `V` to the power of `g₂` given by
its winding number under `f₂`. -/
theorem exists_monoidHom_zpow_of_isOpen_union {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (hUVc : IsPathConnected (U ∩ V)) {x₀ : X} (hxU : x₀ ∈ U) (hxV : x₀ ∈ V)
    (f₁ f₂ : C(X, Circle)) {u₁ u₂ : Circle} (h₁ : ∀ z ∈ V, f₁ z ≠ u₁) (h₂ : ∀ z ∈ U, f₂ z ≠ u₂)
    {Γ : Type*} [Group Γ] (g₁ g₂ : Γ) :
    ∃ ρ : FundamentalGroup X x₀ →* Γ,
      (∀ ℓ : Path x₀ x₀, (∀ t, ℓ t ∈ U) → ρ (fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        g₁ ^ Multiplicative.toAdd (fundamentalGroupEquiv (f₁ x₀)
          (map f₁ x₀ (fromPath (Path.Homotopic.Quotient.mk ℓ))))) ∧
      ∀ ℓ : Path x₀ x₀, (∀ t, ℓ t ∈ V) → ρ (fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        g₂ ^ Multiplicative.toAdd (fundamentalGroupEquiv (f₂ x₀)
          (map f₂ x₀ (fromPath (Path.Homotopic.Quotient.mk ℓ)))) := by
  -- the winding number under a map to the circle, as a homomorphism
  let W : C(X, Circle) → FundamentalGroup X x₀ →* Multiplicative ℤ := fun f =>
    (fundamentalGroupEquiv (f x₀)).toMonoidHom.comp (FundamentalGroup.map f x₀)
  let F : FundamentalGroup U ⟨x₀, hxU⟩ →* Γ :=
    (zpowersHom Γ g₁).comp ((W f₁).comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hxU⟩))
  let G : FundamentalGroup V ⟨x₀, hxV⟩ →* Γ :=
    (zpowersHom Γ g₂).comp ((W f₂).comp
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ ⟨x₀, hxV⟩))
  have hFG : ∀ c : FundamentalGroup ↥(U ∩ V) ⟨x₀, hxU, hxV⟩,
      F (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_left) _ c) =
        G (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_right) _ c) := by
    intro c
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective (toPath c)
    have hc : c = fromPath (Path.Homotopic.Quotient.mk ℓ) := congrArg fromPath hℓ.symm
    subst hc
    have e1 : F (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_left) _
        (fromPath (Path.Homotopic.Quotient.mk ℓ))) = 1 := by
      have e : W f₁ (fromPath (Path.Homotopic.Quotient.mk
          (ℓ.map (continuous_subtype_val.comp (continuous_inclusion Set.inter_subset_left))))) =
          1 :=
        fundamentalGroupEquiv_map_eq_one_of_forall_ne f₁ u₁ _ fun t => h₁ _ (ℓ t).2.2
      show zpowersHom Γ g₁ (W f₁ (fromPath (Path.Homotopic.Quotient.mk
        (ℓ.map (continuous_subtype_val.comp (continuous_inclusion Set.inter_subset_left)))))) = 1
      rw [e, map_one]
    have e2 : G (FundamentalGroup.map (ContinuousMap.inclusion Set.inter_subset_right) _
        (fromPath (Path.Homotopic.Quotient.mk ℓ))) = 1 := by
      have e : W f₂ (fromPath (Path.Homotopic.Quotient.mk
          (ℓ.map (continuous_subtype_val.comp (continuous_inclusion Set.inter_subset_right))))) =
          1 :=
        fundamentalGroupEquiv_map_eq_one_of_forall_ne f₂ u₂ _ fun t => h₂ _ (ℓ t).2.1
      show zpowersHom Γ g₂ (W f₂ (fromPath (Path.Homotopic.Quotient.mk
        (ℓ.map (continuous_subtype_val.comp (continuous_inclusion Set.inter_subset_right)))))) = 1
      rw [e, map_one]
    rw [e1, e2]
  obtain ⟨ρ, ⟨hρ1, hρ2⟩, -⟩ :=
    existsUnique_monoidHom_of_isOpen_union hU hV hUV hUc hVc hUVc hxU hxV F G hFG
  refine ⟨ρ, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_⟩
  · obtain ⟨_, β, hβ⟩ := exists_map_subtype_eq ℓ hℓ
    have e := congrArg (fun φ => φ β) hρ1
    simp only [MonoidHom.comp_apply] at e
    rw [← hβ, e]
    rfl
  · obtain ⟨_, β, hβ⟩ := exists_map_subtype_eq ℓ hℓ
    have e := congrArg (fun φ => φ β) hρ2
    simp only [MonoidHom.comp_apply] at e
    rw [← hβ, e]
    rfl

end Circle

/-! ### The line -/

namespace SimpleGraph

/-- Two integers are adjacent in the Hasse diagram of `ℤ` exactly when they differ by one. -/
theorem hasse_int_adj {m n : ℤ} : (hasse ℤ).Adj m n ↔ n = m + 1 ∨ m = n + 1 := by
  rw [hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm
  · rintro (h | h)
    · exact Or.inl h.symm
    · exact Or.inr h.symm

/-- Translations preserve adjacency in the line. -/
theorem hasse_int_adj_add (k : ℤ) {m n : ℤ} (h : (hasse ℤ).Adj m n) :
    (hasse ℤ).Adj (k + m) (k + n) := by
  rw [hasse_int_adj] at h ⊢
  omega

/-- The line has no circuits. -/
theorem isAcyclic_hasse_int : (hasse ℤ).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro x y hxy
  rw [isBridge_iff]
  -- the integers on the side of `x`
  have key : ∀ (a b : ℤ), b = a + 1 → ¬ ((hasse ℤ).deleteEdges {s(a, b)}).Reachable a b := by
    rintro a b rfl ⟨w⟩
    have hstep : ∀ v w' : ℤ, v ≤ a →
        ((hasse ℤ).deleteEdges {s(a, a + 1)}).Adj v w' → w' ≤ a := by
      intro v w' hv hadj
      rw [deleteEdges_adj, hasse_int_adj] at hadj
      obtain ⟨hadj, hne⟩ := hadj
      rcases hadj with h | h
      · by_contra hcon
        apply hne
        have h1 : v = a := le_antisymm hv (Int.le_of_lt_add_one ((not_le.1 hcon).trans_eq h))
        rw [h, h1]
        exact Set.mem_singleton _
      · exact le_of_lt (Int.lt_of_add_one_le (h.ge.trans hv))
    have hall : ∀ (u v : ℤ) (p : ((hasse ℤ).deleteEdges {s(a, a + 1)}).Walk u v),
        u ≤ a → v ≤ a := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun hu => ih (hstep _ _ hu h)
    have := hall _ _ w le_rfl
    exact this.not_gt (Int.lt_add_one_of_le le_rfl)
  rcases hasse_int_adj.1 hxy with h | h
  · exact key x y h
  · intro hr
    refine key y x h ?_
    rw [Sym2.eq_swap]
    exact hr.symm

/-- The line is a tree. -/
theorem isTree_hasse_int : (hasse ℤ).IsTree :=
  ⟨⟨hasse_preconnected_of_succ ℤ⟩, isAcyclic_hasse_int⟩

end SimpleGraph

/-! ### Half-planes with a point removed -/

namespace Complex

open Set

/-- An open left half-plane with a point removed is path-connected. -/
theorem isPathConnected_re_lt_diff_singleton {c : ℝ} {w : ℂ} (hw : w.re < c) :
    IsPathConnected {z : ℂ | z.re < c ∧ z ≠ w} := by
  have h1 : IsPathConnected {z : ℂ | z.re < w.re} :=
    (convex_halfSpace_re_lt w.re).isPathConnected
      ⟨⟨w.re - 1, w.im⟩, show w.re - 1 < w.re by linarith⟩
  have h2 : IsPathConnected ({z : ℂ | z.re < c} ∩ {z : ℂ | w.im < z.im}) :=
    ((convex_halfSpace_re_lt c).inter (convex_halfSpace_im_gt w.im)).isPathConnected
      ⟨⟨w.re - 1, w.im + 1⟩, show w.re - 1 < c by linarith, show w.im < w.im + 1 by linarith⟩
  have h3 : IsPathConnected ({z : ℂ | w.re < z.re} ∩ {z : ℂ | z.re < c}) :=
    ((convex_halfSpace_re_gt w.re).inter (convex_halfSpace_re_lt c)).isPathConnected
      ⟨⟨(w.re + c) / 2, w.im⟩, show w.re < (w.re + c) / 2 by linarith,
        show (w.re + c) / 2 < c by linarith⟩
  have h4 : IsPathConnected ({z : ℂ | z.re < c} ∩ {z : ℂ | z.im < w.im}) :=
    ((convex_halfSpace_re_lt c).inter (convex_halfSpace_im_lt w.im)).isPathConnected
      ⟨⟨(w.re + c) / 2, w.im - 1⟩, show (w.re + c) / 2 < c by linarith,
        show w.im - 1 < w.im by linarith⟩
  have h12 := h1.union h2 ⟨⟨w.re - 1, w.im + 1⟩, show w.re - 1 < w.re by linarith,
    show w.re - 1 < c by linarith, show w.im < w.im + 1 by linarith⟩
  have h123 := h12.union h3 ⟨⟨(w.re + c) / 2, w.im + 1⟩,
    Or.inr ⟨show (w.re + c) / 2 < c by linarith, show w.im < w.im + 1 by linarith⟩,
    show w.re < (w.re + c) / 2 by linarith, show (w.re + c) / 2 < c by linarith⟩
  have h1234 := h123.union h4 ⟨⟨(w.re + c) / 2, w.im - 1⟩,
    Or.inr ⟨show w.re < (w.re + c) / 2 by linarith, show (w.re + c) / 2 < c by linarith⟩,
    show (w.re + c) / 2 < c by linarith, show w.im - 1 < w.im by linarith⟩
  convert h1234 using 1
  ext z
  simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
  constructor
  · rintro ⟨hz, hne⟩
    rcases lt_trichotomy z.re w.re with h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · rcases lt_trichotomy z.im w.im with h' | h' | h'
      · exact Or.inr ⟨hz, h'⟩
      · exact (hne (Complex.ext h h')).elim
      · exact Or.inl (Or.inl (Or.inr ⟨hz, h'⟩))
    · exact Or.inl (Or.inr ⟨h, hz⟩)
  · rintro (((h | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact ⟨h.trans hw, fun e => by rw [e] at h; exact lt_irrefl _ h⟩
    · exact ⟨h, fun e => by rw [e] at h'; exact lt_irrefl _ h'⟩
    · exact ⟨h', fun e => by rw [e] at h; exact lt_irrefl _ h⟩
    · exact ⟨h, fun e => by rw [e] at h'; exact lt_irrefl _ h'⟩

/-- An open right half-plane with a point removed is path-connected. -/
theorem isPathConnected_lt_re_diff_singleton {c : ℝ} {w : ℂ} (hw : c < w.re) :
    IsPathConnected {z : ℂ | c < z.re ∧ z ≠ w} := by
  have h := (isPathConnected_re_lt_diff_singleton (c := -c) (w := -w) (by simpa using hw)).image
    continuous_neg
  convert h using 1
  ext z
  simp only [mem_ofPred_eq, mem_image]
  constructor
  · rintro ⟨hz, hne⟩
    exact ⟨-z, ⟨by simpa using hz, fun e => hne (neg_injective e)⟩, neg_neg z⟩
  · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
    exact ⟨by simpa using (neg_lt_neg hy), fun e => hne (by rw [← e, neg_neg])⟩

end Complex
