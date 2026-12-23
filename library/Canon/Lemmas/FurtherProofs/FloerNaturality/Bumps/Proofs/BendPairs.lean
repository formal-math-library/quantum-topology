/-
The boundaries of a side before and after a bend, and maps that move points in a ball only.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled

/-!
# Surfaces before and after a bend

The boundary of a side changes under a bend in a ball only: there it is a disc before, and a disc
with a handle afterwards. What the comparison of local cocycles of the two surfaces needs of this is
collected here.

## Main definitions

* `FurtherProofs.FloerNaturality.IsBendPair`: the two surfaces.
* `FurtherProofs.FloerNaturality.IsBallMap`: maps that move points in a ball only.
-/

noncomputable section

open Set Filter Canon FloerAnalysis
open scoped Manifold Topology

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface} {M : Type*} [TopologicalSpace M]

/-- The surfaces `F` and `F'` in a space are equal off the closed set `B`, which holds the circle of
a cut of `F'` with capped surface `F`. In the open set `B'` about `B` the surface `F` is a disc: its
local cocycles have potentials there, and the ring between `B` and `B'` is connected. -/
structure IsBendPair (i : C(F, M)) (i' : C(F', M)) (K : Cut F') (h : Diffeo F K.base)
    (B B' : Set M) : Prop where
  isClosed : IsClosed B
  isOpen : IsOpen B'
  subset : B ⊆ B'
  killed {G : Type} [Group G] {α : F → F → G} (hα : IsLocalCocycle α) : Killed α (i ⁻¹' B')
  isPreconnected : IsPreconnected (i ⁻¹' (B' \ B))
  curve_mem (t : ℝ) : i' (K.curve t) ∈ B
  exists_old (x : F') (hx : i' x ∉ B) : ∃ b, i b = i' x ∧ h b = K.cap.toFun x
  exists_new (b : F) (hb : i b ∉ B) : ∃ x, i' x = i b ∧ h b = K.cap.toFun x

namespace IsBendPair

variable {i : C(F, M)} {i' : C(F', M)} {K : Cut F'} {h : Diffeo F K.base} {B B' : Set M}

/-- Off `B` a point of the new surface is one of the old surface. -/
theorem apply_symm (H : IsBendPair i i' K h B B') {x : F'} (hx : i' x ∉ B) :
    i (h.symm (K.cap.toFun x)) = i' x := by
  obtain ⟨b, hb, e⟩ := H.exists_old x hx
  rw [← e, ← hb]
  exact congrArg i (h.toDiffeomorph.symm_apply_apply b)

/-- The circle lies in `B`. -/
theorem notMem_range (H : IsBendPair i i' K h B B') {x : F'} (hx : i' x ∉ B) :
    x ∉ K.curve.range := by
  rintro ⟨t, rfl⟩
  exact hx (H.curve_mem t)

/-- A point of the new surface off the circle lies in `B` together with that of the old surface. -/
theorem mem_iff (H : IsBendPair i i' K h B B') {x : F'} (hx : x ∉ K.curve.range) :
    i (h.symm (K.cap.toFun x)) ∈ B ↔ i' x ∈ B := by
  refine ⟨fun h1 => by_contra fun h2 => h2 (H.apply_symm h2 ▸ h1), fun h1 => by_contra fun h2 => ?_⟩
  obtain ⟨y, hy, e⟩ := H.exists_new _ h2
  have e' : K.cap.toFun x = K.cap.toFun y := (h.toDiffeomorph.apply_symm_apply _).symm.trans e
  rw [← hy, ← K.cap.leftInvOn.injOn hx (H.notMem_range (hy ▸ h2)) e'] at h2
  exact h2 h1

/-- Off the circle the point of the old surface varies continuously. -/
theorem continuousAt_symm (i : C(F, M)) (h : Diffeo F K.base) {x : F'} (hx : x ∉ K.curve.range) :
    ContinuousAt (fun x => i (h.symm (K.cap.toFun x))) x :=
  (i.continuous.comp h.symm.toDiffeomorph.continuous).continuousAt.comp
    (SimpleClosedCurve.CutAndCap.contMDiffAt_toFun hx).continuousAt

end IsBendPair

/-- The map takes `S` to `S'` and moves points in the ball `B` only, where it keeps them. -/
structure IsBallMap (f : M → M) (S S' B : Set M) : Prop where
  continuousOn : ContinuousOn f S
  mapsTo : MapsTo f S S'
  eq_self (x : M) (hx : x ∉ B) : f x = x
  mapsTo_ball : MapsTo f (S ∩ B) B

end FurtherProofs.FloerNaturality

end
