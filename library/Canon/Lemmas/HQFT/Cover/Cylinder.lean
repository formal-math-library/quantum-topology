import Canon.Lemmas.HQFT.Cover.Isotopy
import Mathlib.Topology.Homotopy.Lifting

/-!
# The homomorphism of a cylinder on lifts

The characteristic map of a cylinder over an X-manifold `M` is a homotopy from the characteristic
map of `M` to itself that keeps the base points at the base point of the target. Through a
covering map `p` this homotopy lifts from every lift `a` of the characteristic map of `M`; the
lifted homotopy does not move the base points, so it ends at a lift with the values of `a` at the
base points, which is `a`. Hence a lift on the incoming base of the cylinder extends to exactly
one lift on the cylinder, whose restriction to the outgoing base is the same lift, and the
homomorphism `coverTau` of the cylinder is the identity.

## Main definitions

* `HQFT.Model.cylinderExtend`: the lift on a cylinder that extends a lift on the X-manifold.

## Main statements

* `HQFT.Model.res₀_cylinderExtend`, `HQFT.Model.res₁_cylinderExtend`: its restrictions to the
  two bases.
* `HQFT.Model.eq_cylinderExtend`: it is the only lift with its restriction to the incoming base.
* `HQFT.Model.coverTau_cylinder`: the homomorphism `coverTau` of a cylinder is the identity.
-/

open Set
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HQFT.Model

universe v w

variable {E : Type} [TopologicalSpace E] {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ}
  {p : C(E, X)} {M : XManifold.{0} X x n} {W : XCobordism.{0} X x n}

/-- The characteristic map of a cylinder over `M` as a homotopy `(t, m) ↦ F (m, t)` of maps
from `M`. -/
def cylinderHomotopy (C : M.Cylinder W) : C(I × M.M, X) :=
  W.charMap.comp ⟨fun q => C.toDiffeomorph (q.2, q.1),
    C.toDiffeomorph.continuous.comp (continuous_snd.prodMk continuous_fst)⟩

theorem cylinderHomotopy_apply (C : M.Cylinder W) (t : I) (m : M.M) :
    cylinderHomotopy C (t, m) = W.charMap (C.toDiffeomorph (m, t)) :=
  rfl

theorem cylinderHomotopy_zero (C : M.Cylinder W) (m : M.M) :
    cylinderHomotopy C (0, m) = M.charMap m :=
  (congrArg W.charMap (C.zero m)).trans (C.base₀.charMap_comp m)

theorem cylinderHomotopy_one (C : M.Cylinder W) (m : M.M) :
    cylinderHomotopy C (1, m) = M.charMap m :=
  (congrArg W.charMap (C.one m)).trans (C.base₁.charMap_comp m)

/-- The lift through a covering map `p` of the characteristic map of a cylinder over `M`, as a
homotopy, that starts at the lift `a` of the characteristic map of `M`. -/
def cylinderLift (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap) :
    C(I × M.M, E) :=
  hp.liftHomotopy (cylinderHomotopy C) a.1 fun m => (cylinderHomotopy_zero C m).trans (a.2 m).symm

theorem cylinderLift_lifts (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap)
    (q : I × M.M) : p (cylinderLift hp C a q) = cylinderHomotopy C q :=
  congrFun (hp.liftHomotopy_lifts ..) q

theorem cylinderLift_zero (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap)
    (m : M.M) : cylinderLift hp C a (0, m) = a.1 m :=
  hp.liftHomotopy_zero ..

/-- The lifted homotopy of a cylinder ends at the lift at which it starts: it does not move the
base points, and every component of the X-manifold contains a base point. -/
theorem cylinderLift_one (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap)
    (m : M.M) : cylinderLift hp C a (1, m) = a.1 m := by
  let a' : Lifts p M.charMap :=
    ⟨(cylinderLift hp C a).comp ((ContinuousMap.const M.M (1 : I)).prodMk (ContinuousMap.id M.M)),
      fun m => (cylinderLift_lifts hp C a (1, m)).trans (cylinderHomotopy_one C m)⟩
  have h : a' = a := Lifts.eq_of_basepoints hp fun b hb => by
    show cylinderLift hp C a (1, b) = a.1 b
    rw [← cylinderLift_zero hp C a b]
    refine hp.const_of_comp (g := fun s : I => cylinderLift hp C a (s, b))
      ((cylinderLift hp C a).continuous.comp (by fun_prop)) (fun s s' => ?_) 1 0
    rw [cylinderLift_lifts, cylinderLift_lifts, cylinderHomotopy_apply, cylinderHomotopy_apply,
      C.charMap_basepoint b hb, C.charMap_basepoint b hb]
  exact congrArg (fun G : Lifts p M.charMap => G.1 m) h

/-- The lift of the characteristic map of a cylinder over `M` through a covering map `p` that
extends the lift `a` of the characteristic map of `M` on the incoming base. -/
def cylinderExtend (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap) :
    Lifts p W.charMap :=
  ⟨(cylinderLift hp C a).comp ⟨fun w => ((C.toDiffeomorph.symm w).2, (C.toDiffeomorph.symm w).1),
      (continuous_snd.prodMk continuous_fst).comp C.toDiffeomorph.symm.continuous⟩, fun w => by
    have h := cylinderLift_lifts hp C a ((C.toDiffeomorph.symm w).2, (C.toDiffeomorph.symm w).1)
    rw [cylinderHomotopy_apply, Prod.mk.eta, C.toDiffeomorph.apply_symm_apply] at h
    exact h⟩

theorem cylinderExtend_apply (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap)
    (m : M.M) (t : I) :
    (cylinderExtend hp C a).1 (C.toDiffeomorph (m, t)) = cylinderLift hp C a (t, m) := by
  show cylinderLift hp C a ((C.toDiffeomorph.symm (C.toDiffeomorph (m, t))).2,
    (C.toDiffeomorph.symm (C.toDiffeomorph (m, t))).1) = _
  rw [C.toDiffeomorph.symm_apply_apply]

/-- The restriction to the incoming base of the lift on a cylinder that extends a lift `a`. -/
theorem res₀_cylinderExtend (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap) :
    (cylinderExtend hp C a).res₀ = liftsCongr p C.base₀ a := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, C.base₀.toDiffeomorph m = z :=
    ⟨C.base₀.toDiffeomorph.symm z, C.base₀.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  show (cylinderExtend hp C a).1 (W.incl₀ (C.base₀.toDiffeomorph m)) = a.1 m
  rw [← C.zero]
  exact (cylinderExtend_apply hp C a m 0).trans (cylinderLift_zero hp C a m)

/-- The restriction to the outgoing base of the lift on a cylinder that extends a lift `a`. -/
theorem res₁_cylinderExtend (hp : IsCoveringMap p) (C : M.Cylinder W) (a : Lifts p M.charMap) :
    (cylinderExtend hp C a).res₁ = liftsCongr p C.base₁ a := by
  refine Lifts.ext fun z => ?_
  obtain ⟨m, rfl⟩ : ∃ m, C.base₁.toDiffeomorph m = z :=
    ⟨C.base₁.toDiffeomorph.symm z, C.base₁.toDiffeomorph.apply_symm_apply z⟩
  rw [liftsCongr_apply]
  show (cylinderExtend hp C a).1 (W.incl₁ (C.base₁.toDiffeomorph m)) = a.1 m
  rw [← C.one]
  exact (cylinderExtend_apply hp C a m 1).trans (cylinderLift_one hp C a m)

/-- A lift on a cylinder is determined by its restriction to the incoming base: the segments
`m × [0, 1]` are connected. -/
theorem eq_cylinderExtend (hp : IsCoveringMap p) (C : M.Cylinder W) {a : Lifts p M.charMap}
    {G : Lifts p W.charMap} (h : G.res₀ = liftsCongr p C.base₀ a) : G = cylinderExtend hp C a := by
  refine Lifts.ext fun w => ?_
  obtain ⟨⟨m, t⟩, rfl⟩ : ∃ q, C.toDiffeomorph q = w :=
    ⟨C.toDiffeomorph.symm w, C.toDiffeomorph.apply_symm_apply w⟩
  have hc : Continuous fun s : I => C.toDiffeomorph (m, s) :=
    C.toDiffeomorph.continuous.comp (continuous_const.prodMk continuous_id)
  have h0 : ∀ G' : Lifts p W.charMap, G'.res₀ = liftsCongr p C.base₀ a →
      G'.1 (C.toDiffeomorph (m, (0 : I))) = a.1 m := fun G' hG' => by
    have h1 := congrArg (fun b : Lifts p W.xBase₀.charMap => b.1 (C.base₀.toDiffeomorph m)) hG'
    simp only [liftsCongr_apply] at h1
    rw [← h1]
    exact congrArg G'.1 (C.zero m)
  exact congrFun (hp.eq_of_comp_eq (g₁ := fun s : I => G.1 (C.toDiffeomorph (m, s)))
    (g₂ := fun s : I => (cylinderExtend hp C a).1 (C.toDiffeomorph (m, s)))
    (G.1.continuous.comp hc) ((cylinderExtend hp C a).1.continuous.comp hc)
    (funext fun s => (G.2 _).trans ((cylinderExtend hp C a).2 _).symm) 0
    ((h0 G h).trans (h0 _ (res₀_cylinderExtend hp C a)).symm)) t

/-- The homomorphism `coverTau` of a cylinder over an X-manifold is the identity, for a covering
map `p`. -/
theorem coverTau_cylinder (hp : IsCoveringMap p) (K : Type w) [CommRing K]
    {M : XManifold.{0} X x n} {W : XCobordism.{0} X x n} (C : M.Cylinder W) :
    coverTau p K W ∘ₗ (coverAct p K C.base₀).toLinearMap = (coverAct p K C.base₁).toLinearMap := by
  refine Finsupp.lhom_ext fun a r => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, coverAct_single, coverTau_single]
  rw [coverTauVec, finsum_eq_single _ ⟨cylinderExtend hp C a, res₀_cylinderExtend hp C a⟩
    fun G hG => absurd (Subtype.ext (eq_cylinderExtend hp C G.2)) hG, res₁_cylinderExtend,
    Finsupp.smul_single, smul_eq_mul, mul_one]

end HQFT.Model

end
