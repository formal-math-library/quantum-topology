/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Paths in the image of a simply connected space

All paths in a simply connected space between two points have homotopic images.  So two tracks that
end at points of the image of such a space differ by an element of the group.

## Main definitions

* `FurtherTheorems.GraphHQFT.straight`: straight paths in the unit interval.
* `FurtherTheorems.GraphHQFT.along`: the class of the images of the paths between two points.
* `FurtherTheorems.GraphHQFT.between`: the element by which two tracks differ, led together along a
  class of paths.
-/

open Set FurtherTheory.GraphHQFT
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheorems.GraphHQFT

instance : ContractibleSpace I :=
  (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

/-- The straight path between two points of the unit interval. -/
def straight (a b : I) : Path a b where
  toFun s := ⟨AffineMap.lineMap (a : ℝ) b (s : ℝ),
    (convex_Icc (0 : ℝ) 1).lineMap_mem a.2 b.2 s.2⟩
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem coe_straight (a b s : I) : (straight a b s : ℝ) = a + s * (b - a) := by
  simp [straight, AffineMap.lineMap_apply, add_comm]

variable {X : Type v'} [TopologicalSpace X] {K L : Type*} [TopologicalSpace K]
  [SimplyConnectedSpace K] [TopologicalSpace L] [SimplyConnectedSpace L]

/-- The class of the images of the paths between two points of a simply connected space. -/
def along (κ : C(K, X)) {s t : K} {y z : X} (hy : κ s = y) (hz : κ t = z) :
    Path.Homotopic.Quotient y z :=
  ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath s t)).map κ).cast hy.symm hz.symm

/-- It contains the image of every path. -/
theorem mk_eq_along {κ : C(K, X)} {s t : K} {y z : X} (hy : κ s = y) (hz : κ t = z) (p : Path y z)
    (c : Path s t) (h : ∀ u, p u = κ (c u)) : .mk p = along κ hy hz := by
  subst hy hz
  obtain rfl : p = c.map κ.continuous := Path.ext (funext h)
  exact congrArg (fun q => Path.Homotopic.Quotient.map q κ) <|
    Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _)

theorem along_self {κ : C(K, X)} {s : K} {y : X} (hy hy' : κ s = y) :
    along κ hy hy' = .refl y :=
  (mk_eq_along hy hy' (.refl y) (.refl s) fun _ => hy.symm).symm

theorem along_trans {κ : C(K, X)} {s t r : K} {y z w : X} (hy : κ s = y) (hz : κ t = z)
    (hw : κ r = w) : (along κ hy hz).trans (along κ hz hw) = along κ hy hw := by
  subst hy hz hw
  obtain ⟨c⟩ := (inferInstance : PathConnectedSpace K).joined s t
  obtain ⟨d⟩ := (inferInstance : PathConnectedSpace K).joined t r
  rw [← mk_eq_along rfl rfl (c.map κ.continuous) c fun _ => rfl,
    ← mk_eq_along rfl rfl (d.map κ.continuous) d fun _ => rfl, ← Path.Homotopic.Quotient.mk_trans]
  refine mk_eq_along rfl rfl _ (c.trans d) fun u => ?_
  rw [← Path.map_trans]
  rfl

theorem along_congr {κ : C(K, X)} {s s' t t' : K} (hs : s = s') (ht : t = t') {y z : X}
    (hy : κ s = y) (hz : κ t = z) :
    along κ hy hz = along κ (s := s') (t := t') (hs ▸ hy) (ht ▸ hz) := by
  subst hs ht
  rfl

/-- The name of the point at which two classes of paths are put together does not matter. -/
theorem along_trans_congr (κ : C(K, X)) (κ' : C(L, X)) {s t t' : K} (ht : t = t') {p q : L}
    {y z z' w : X} (hy : κ s = y) (hz : κ t = z) (hz' : κ t' = z') (hp : κ' p = z) (hp' : κ' p = z')
    (hw : κ' q = w) :
    (along κ hy hz).trans (along κ' hp hw) = (along κ hy hz').trans (along κ' hp' hw) := by
  subst ht
  obtain rfl : z = z' := hz.symm.trans hz'
  rfl

/-- A map of simply connected spaces. -/
theorem along_comp {κ : C(K, X)} {κ' : C(L, X)} (θ : C(L, K)) (h : ∀ u, κ' u = κ (θ u)) {s t : L}
    {y z : X} (hy : κ' s = y) (hz : κ' t = z) :
    along κ' hy hz = along κ ((h s).symm.trans hy) ((h t).symm.trans hz) := by
  obtain ⟨c⟩ := (inferInstance : PathConnectedSpace L).joined s t
  rw [← mk_eq_along hy hz ((c.map κ'.continuous).cast hy.symm hz.symm) c fun _ => rfl]
  exact mk_eq_along _ _ _ (c.map θ.continuous) fun u => h (c u)

variable {x : X} {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G) {y z w : X}

/-- The element by which the class `α` differs from the class `β`, where the end of `α` is led to
that of `β` by the class `δ`. -/
def between (α : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (β : Path.Homotopic.Quotient x z) : G :=
  quot φ (α.trans δ) β

theorem between_mul (α : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (β : Path.Homotopic.Quotient x z) (ε : Path.Homotopic.Quotient z w)
    (γ : Path.Homotopic.Quotient x w) :
    between φ α δ β * between φ β ε γ = between φ α (δ.trans ε) γ := by
  rw [between, between, between, ← quot_trans φ (α.trans δ) β ε, quot_mul,
    Path.Homotopic.Quotient.trans_assoc]

theorem between_self (α : Path.Homotopic.Quotient x y) : between φ α (.refl y) α = 1 := by
  rw [between, Path.Homotopic.Quotient.trans_refl, quot_self]

end FurtherTheorems.GraphHQFT

end
