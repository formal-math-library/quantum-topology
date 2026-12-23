/-
The pull-back of a group cocycle along a principal bundle, and the classical action: the versions of
the proofs and the official ones.
-/
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.FiniteGauge.ClosedAction
import Canon.Lemmas.GroupCohomology.TuplePrism
import Canon.Lemmas.Links2.Proofs.FiniteGauge.PrincipalBundle
import Canon.Other.Proofs.TQFT.FiniteGauge.Action
import Canon.Published2.FiniteGauge.PullbackCocycle

/-!
# The pull-back of a group cocycle and the classical action

In the proofs a group cochain is pulled back to the base of a principal bundle along an equivariant
labelling of the total space by the group; officially it is pulled back along a choice of a point in
every fibre. The labellings are the choices of points, and the two singular cochains are the same,
in every degree and for every discrete group. So the value of the pull-back on a cycle is the same,
and for a `3`-cocycle and a fundamental cycle of a closed oriented `3`-manifold it is the official
action.

## Main definitions

* `Published2.Links.FiniteGauge.labelEquiv`: the choices of a point in every fibre are the
  equivariant labellings of the total space.

## Main results

* `Published2.Links.FiniteGauge.isCircleCocycle_iff`: the cocycles of the group.
* `Published2.Links.FiniteGauge.pullbackCochain_eq_pullbackCocycle`: the pulled back cocycles.
* `Published2.Links.FiniteGauge.cycleValue_eq`: their values on cycles.
* `Published2.Links.FiniteGauge.closedAction_eq`: the action over a closed oriented `3`-manifold.
-/

open AlgebraicTopology CategoryTheory MulOpposite Simplicial groupCohomology

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

variable {G X : Type} [Group G] [TopologicalSpace X] {n : ℕ}

/-- The official bundle `principalBundle P` of a principal bundle of the proofs, written out. -/
abbrev official (P : Canon.FiniteGauge.PrincipalBundle G X) : PrincipalBundleB G X :=
  ⟨P.TotalSpace, P.proj, P.isQuotientCoveringMap⟩

/-- The bundle `official P` is the official bundle of `P`. -/
theorem principalBundle_eq_official (P : Canon.FiniteGauge.PrincipalBundle G X) :
    principalBundle P = official P :=
  rfl

/-! ### Cocycles of the group -/

/-- **The circle-valued cocycles agree**: a function of `n` elements of a group with values in the
circle, read additively, is killed by Mathlib's differential exactly when it is a cocycle in the
official sense, for the trivial action. -/
theorem isCircleCocycle_iff (α : (Fin n → G) → Circle) :
    Canon.FiniteGauge.IsCircleCocycle (fun g => Additive.ofMul (α g)) ↔
      IsMulCocycleOf (1 : G →* MulAut Circle) α := by
  rw [Canon.FiniteGauge.IsCircleCocycle, funext_iff]
  refine forall_congr' fun g => ?_
  rw [inhomogeneousCochains.d_hom_apply]
  have h := ofMul_mulCoboundaryOf_one α g
  exact ⟨fun h' => Additive.ofMul.injective (h.trans h'), fun h' => h.symm.trans (congrArg _ h')⟩

/-! ### Labellings and choices of points -/

variable (P : Canon.FiniteGauge.PrincipalBundle G X)

/-- The labelling of the total space by a choice `S` of a point in every fibre: the label of a point
is the group element that moves the chosen point of its fibre to it. -/
def label (S : ∀ x, P.proj ⁻¹' {x}) (p : P.TotalSpace) : G :=
  unop (P.isQuotientCoveringMap.fiberEquivGroup (S (P.proj p)) ⟨p, rfl⟩)

/-- The label of a point moves the chosen point of its fibre to it. -/
theorem op_label_smul (S : ∀ x, P.proj ⁻¹' {x}) {x : X} {p : P.TotalSpace} (h : P.proj p = x) :
    op (label P S p) • (S x : P.TotalSpace) = p := by
  subst h
  exact P.isQuotientCoveringMap.fiberEquivGroup_smul_self (S (P.proj p))

/-- The label is the only group element that moves the chosen point to the given one. -/
theorem label_eq_iff (S : ∀ x, P.proj ⁻¹' {x}) {x : X} {p : P.TotalSpace} (h : P.proj p = x)
    (g : G) : label P S p = g ↔ op g • (S x : P.TotalSpace) = p := by
  constructor
  · rintro rfl
    exact op_label_smul P S h
  · intro hg
    exact op_injective (P.isQuotientCoveringMap.isCancelSMul.right_cancel' _ _ _
      ((op_label_smul P S h).trans hg.symm))

/-- The labelling of a choice of points is equivariant. -/
theorem isLabelling_label (S : ∀ x, P.proj ⁻¹' {x}) : P.IsLabelling (label P S) := by
  intro g p
  rw [label_eq_iff P S (P.proj_smul (op g) p), op_mul, mul_smul, op_label_smul P S rfl]

/-- The point over `x` with the label `1`, for an equivariant labelling. -/
def points (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) (x : X) : P.proj ⁻¹' {x} :=
  ⟨op (ψ.1 (P.isQuotientCoveringMap.surjective x).choose)⁻¹ •
    (P.isQuotientCoveringMap.surjective x).choose,
    (P.proj_smul _ _).trans (P.isQuotientCoveringMap.surjective x).choose_spec⟩

/-- The chosen points of a labelling have the label `1`. -/
theorem apply_points (ψ : {ψ : P.TotalSpace → G // P.IsLabelling ψ}) (x : X) :
    ψ.1 (points P ψ x) = 1 := by
  rw [points, ψ.2, mul_inv_cancel]

/-- **The labellings of a bundle are the choices of a point in every fibre**: the chosen points are
the points with the label `1`. -/
def labelEquiv : (∀ x, P.proj ⁻¹' {x}) ≃ {ψ : P.TotalSpace → G // P.IsLabelling ψ} where
  toFun S := ⟨label P S, isLabelling_label P S⟩
  invFun ψ := points P ψ
  left_inv S := by
    funext x
    have h := (label_eq_iff P S (points P ⟨label P S, isLabelling_label P S⟩ x).2 1).1
      (apply_points P ⟨label P S, isLabelling_label P S⟩ x)
    rw [op_one, one_smul] at h
    exact Subtype.ext h.symm
  right_inv ψ := by
    refine Subtype.ext (funext fun p => ?_)
    have h := congrArg ψ.1 (op_label_smul P (points P ψ) (p := p) rfl)
    rwa [ψ.2, apply_points, one_mul] at h

/-! ### Transport along the edges of a simplex -/

/-- The transport of a path, relative to the points `S`, is the quotient of the labels of the ends
of any lift of the path. -/
theorem transport_eq_label_mul (S : ∀ x, P.proj ⁻¹' {x}) {x y : X} (γ : Path x y)
    {Γ : unitInterval → P.TotalSpace} (hΓ : Continuous Γ) (hΓγ : ∀ t, P.proj (Γ t) = γ t) :
    (official P).transport S γ = label P S (Γ 0) * (label P S (Γ 1))⁻¹ := by
  have h0 : P.proj (Γ 0) = x := (hΓγ 0).trans γ.source
  have h1 : P.proj (Γ 1) = y := (hΓγ 1).trans γ.target
  rw [PrincipalBundleB.transport_eq_iff]
  have hm := P.isCoveringMap.monodromy_mk_eq_of_lift γ (S x)
    (Γ := fun t => op (label P S (Γ 0))⁻¹ • Γ t)
    ((P.isQuotientCoveringMap.continuous_const_smul _).comp hΓ)
    (fun t => (P.proj_smul _ _).trans (hΓγ t)) (by
      rw [MulOpposite.op_inv, inv_smul_eq_iff, op_label_smul P S h0])
  rw [hm, ← mul_smul, ← op_mul, inv_mul_cancel_left, MulOpposite.op_inv, inv_smul_eq_iff,
    op_label_smul P S h1]

/-- On every singular simplex the pull-back of the proofs, for the labelling of a choice of points,
has the value of the group cochain at the transports along the edges relative to this choice. -/
theorem pullbackCochain_eq (α : (Fin n → G) → Circle) (S : ∀ x, P.proj ⁻¹' {x})
    (σ : Canon.SingularSimplex X n) :
    P.pullbackCochain (fun g => Additive.ofMul (α g)) (label P S) σ =
      (official P).transportCochain S α (SingularSimplex.ofMap σ) := by
  rw [PrincipalBundleB.transportCochain_apply, Canon.FiniteGauge.PrincipalBundle.pullbackCochain]
  congr 2
  funext i
  have h := transport_eq_label_mul P S
    (SingularSimplex.vertexPath (SingularSimplex.ofMap σ) i.castSucc i.succ)
    (Γ := fun t => P.lift σ (SingularSimplex.stdVertexPath i.castSucc i.succ t))
    ((P.lift σ).continuous.comp (SingularSimplex.stdVertexPath i.castSucc i.succ).continuous)
    fun t => P.proj_lift σ _
  rw [h, Path.source, Path.target]
  rfl

/-- The value of a cochain on a chain is the same in the two models of singular chains. -/
theorem evalChain_otherChainEquiv {A : Type} [AddCommGroup A] (φ : singularCochain X A n)
    (z : singularChain X n) :
    Canon.evalChain (fun σ => φ (SingularSimplex.ofMap σ)) (otherChainEquiv X n z) =
      Finsupp.linearCombination ℤ φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s c =>
    rw [otherChainEquiv_apply, chainToOther_single, map_zsmul, Canon.evalChain_toChain,
      SingularSimplex.ofMap_toMap, Finsupp.linearCombination_single]

/-- On every singular chain the pull-back of the proofs, for the labelling of a choice of points,
has the value of the cochain of the transports relative to this choice. -/
theorem pullbackEval_eq (α : (Fin n → G) → Circle) (S : ∀ x, P.proj ⁻¹' {x})
    (z : singularChain X n) :
    P.pullbackEval (fun g => Additive.ofMul (α g)) (label P S) (otherChainEquiv X n z) =
      Finsupp.linearCombination ℤ ((official P).transportCochain S α) z := by
  rw [← evalChain_otherChainEquiv, Canon.FiniteGauge.PrincipalBundle.pullbackEval]
  congr 2
  funext σ
  exact pullbackCochain_eq P α S σ

/-- **The pulled back cocycles agree**: for every group cocycle, every principal bundle and every
choice of a point in each fibre, the cochain that the proofs pull back along the labelling of the
chosen points has on every singular simplex the value of the official pull-back along these points.
Every labelling is that of exactly one choice of points (`labelEquiv`). -/
theorem pullbackCochain_eq_pullbackCocycle {α : (Fin n → G) → Circle}
    (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) (S : ∀ x, P.proj ⁻¹' {x})
    (σ : Canon.SingularSimplex X n) :
    P.pullbackCochain (fun g => Additive.ofMul (α g)) (label P S) σ =
      (Published2.FiniteGauge.pullbackCocycle (official P) α hα S).1 (SingularSimplex.ofMap σ) :=
  pullbackCochain_eq P α S σ

/-- **The values on cycles agree**: for every group cocycle and every singular cycle of the base,
the value that the proofs give the cycle is the value of the official pulled back cocycle on it, for
any choice of the points. -/
theorem cycleValue_eq {α : (Fin n → G) → Circle} (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ∀ x, P.proj ⁻¹' {x}) {z : singularChain X n}
    (hz : Canon.IsSingularCycle (otherChainEquiv X n z)) :
    P.cycleValue (fun g => Additive.ofMul (α g)) (otherChainEquiv X n z) =
      Finsupp.linearCombination ℤ
        (Published2.FiniteGauge.pullbackCocycle (official P) α hα S).1 z := by
  rw [P.cycleValue_eq ((isCircleCocycle_iff α).2 hα) hz (isLabelling_label P S), pullbackEval_eq]
  rfl

/-- **The actions agree**: the official exponentiated action of a principal bundle over a closed
oriented `3`-manifold, for a `3`-cocycle of the group, is the value of the proofs at every
fundamental cycle. So the official action is the special case of degree three and of fundamental
cycles of the notion of the proofs, which is defined for cycles of every degree in every space. -/
theorem closedAction_eq {Y : BordismB.ClosedOrientedManifold 3}
    (P : Canon.FiniteGauge.PrincipalBundle G Y.carrier) {ω : G → G → G → Circle}
    (hω : IsMulCocycle₃B ω) (S : ∀ x, P.proj ⁻¹' {x}) (y : BordismB.FundamentalCycle Y) :
    (official P).closedAction ω hω S y =
      Additive.toMul (P.cycleValue (fun g => Additive.ofMul (ω (g 0) (g 1) (g 2)))
        (otherChainEquiv Y.carrier 3 y.chain)) := by
  rw [cycleValue_eq P hω.isMulCocycleOf S
    (Manifold.IsFundamentalCycle.toOther y.isFundamentalCycle).isSingularCycle]
  rfl

end Published2.Links.FiniteGauge
