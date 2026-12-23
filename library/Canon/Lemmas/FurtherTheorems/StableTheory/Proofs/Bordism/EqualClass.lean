/-
Maps of closed four-manifolds with the same class in homology are bordant.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.SignatureFunctional
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellCycle
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.SimplexSphere

/-!
# Maps with the same class in homology are bordant

Let `X` be a path connected space. Two maps `f : M → X` and `g : N → X` of closed oriented
four-manifolds with the same signature are bordant if they send the fundamental classes to the same
class of `H₄(X; ℤ)`.

For smooth triangulations the two fundamental cycles differ in `X` by the boundary of a chain, so
by a sum of boundaries of singular simplices. Each of these is a map of a sphere homotopic to a
constant map. So the top cells of the disjoint union of `M`, of `N` reversed and of some spheres
cancel, and the map is bordant to a constant map (`CellularMap.exists_isBordantMap_const`). The
signature detects the class of a constant map.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB AlgebraicTopology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X]

/-- **Every map of a closed oriented four-manifold is cellular**, and its chain is homologous to
the image of the fundamental cycle. -/
theorem exists_cellularMap (M : ClosedOrientedManifold 4) (f : C(M.carrier, X))
    {z : singularChain M.carrier 4} (hz : Manifold.IsFundamentalCycle M.orientation z) :
    ∃ (D : CellularMap M f) (w : singularChain X 5),
      singularChainBoundary X 5 w = singularChainPush 4 f z - D.chain := by
  obtain ⟨D, z', hz', hD⟩ := exists_isCellCycle M f
  obtain ⟨w, hw⟩ := hz'.1.exists_boundary_eq_sub hz
  refine ⟨D, singularChainPush 5 f w, ?_⟩
  rw [hD, ← map_sub, ← hw]
  exact singularChainBoundary_singularChainPush 5 f w

/-- The classes of constant maps. -/
def constantClasses (X : Type) [TopologicalSpace X] (x₀ : X) :
    AddSubgroup (SingularBordismGroup X 4) :=
  (SingularBordismGroup.map (ContinuousMap.const Unit x₀)).range

/-- The class of a map that is bordant to a constant map. -/
theorem mk_mem_constantClasses {x₀ : X} {M L : ClosedOrientedManifold 4} {f : C(M.carrier, X)}
    (h : IsBordantMap f (ContinuousMap.const L.carrier x₀)) :
    SingularBordismGroup.mk f ∈ constantClasses X x₀ :=
  ⟨SingularBordismGroup.mk (ContinuousMap.const L.carrier ()),
    (SingularBordismGroup.map_mk _ _).trans (SingularBordismGroup.mk_eq_mk h).symm⟩

/-- The boundary of a singular chain is the chain of a cellular map with the class of a constant
map. -/
theorem exists_cellularMap_of_boundary [PathConnectedSpace X] (x₀ : X) (c : singularChain X 5) :
    ∃ (W : ClosedOrientedManifold 4) (h : C(W.carrier, X)) (D : CellularMap W h),
      D.chain = singularChainBoundary X 5 c ∧ SingularBordismGroup.mk h ∈ constantClasses X x₀ := by
  let P : singularChain X 5 → Prop := fun c => ∃ (W : ClosedOrientedManifold 4)
    (h : C(W.carrier, X)) (D : CellularMap W h),
    D.chain = singularChainBoundary X 5 c ∧ SingularBordismGroup.mk h ∈ constantClasses X x₀
  have hadd : ∀ {c c'}, P c → P c' → P (c + c') := by
    rintro c c' ⟨W, h, D, hD, hK⟩ ⟨W', h', D', hD', hK'⟩
    refine ⟨_, _, D.sum D', by rw [D.chain_sum, hD, hD', map_add], ?_⟩
    rw [SingularBordismGroup.mk_sumMap]
    exact add_mem hK hK'
  have hneg : ∀ {c}, P c → P (-c) := by
    rintro c ⟨W, h, D, hD, hK⟩
    refine ⟨_, _, D.reverse, by rw [D.chain_reverse, hD, map_neg], ?_⟩
    rw [SingularBordismGroup.mk_reverse]
    exact neg_mem hK
  have h1 : ∀ u : C(stdSimplex ℝ (Fin (5 + 1)), X),
      P (Finsupp.single (SingularSimplex.ofMap u) 1) := fun u => by
    obtain ⟨x, hx⟩ := exists_homotopic_const_sphereToSimplex u
    exact ⟨_, _, boundaryCells u, chain_boundaryCells u, mk_mem_constantClasses
      (L := ClosedOrientedManifold.sphere 4)
      (IsBordantMap.of_homotopic (hx.trans
        (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined x x₀))))⟩
  let S : AddSubgroup (singularChain X 5) :=
    { carrier := {c | P c}
      add_mem' := hadd
      zero_mem' := by
        have h := h1 (ContinuousMap.const _ x₀)
        have h' := hadd h (hneg h)
        rwa [add_neg_cancel] at h'
      neg_mem' := hneg }
  show c ∈ S
  induction c using Finsupp.induction_linear with
  | zero => exact S.zero_mem
  | add c c' hc hc' => exact S.add_mem hc hc'
  | single σ a =>
    have h : Finsupp.single σ a = a • Finsupp.single σ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact h ▸ S.zsmul_mem (SingularSimplex.ofMap_toMap σ ▸ h1 (SingularSimplex.toMap σ)) a

/-- **Maps of closed oriented four-manifolds to a path connected space with the same class in
homology differ in the bordism group by a constant map.** -/
theorem sub_mem_constantClasses [PathConnectedSpace X] (x₀ : X) {M N : ClosedOrientedManifold 4}
    {f : C(M.carrier, X)} {g : C(N.carrier, X)} {y : singularChain M.carrier 4}
    {z : singularChain N.carrier 4} (hy : Manifold.IsFundamentalCycle M.orientation y)
    (hz : Manifold.IsFundamentalCycle N.orientation z) {w : singularChain X 5}
    (hw : singularChainBoundary X 5 w = singularChainPush 4 f y - singularChainPush 4 g z) :
    SingularBordismGroup.mk f - SingularBordismGroup.mk g ∈ constantClasses X x₀ := by
  obtain ⟨D, w₁, h₁⟩ := exists_cellularMap M f hy
  obtain ⟨E, w₂, h₂⟩ := exists_cellularMap N g hz
  obtain ⟨W, h, F, hF, hK⟩ := exists_cellularMap_of_boundary x₀ (w - w₁ + w₂)
  have hc : ((D.sum E.reverse).sum F.reverse).chain = D.chain + -E.chain + -F.chain :=
    (CellularMap.chain_sum _ _).trans (congrArg₂ _ ((CellularMap.chain_sum _ _).trans
      (congrArg₂ _ rfl E.chain_reverse)) F.chain_reverse)
  obtain ⟨L, hL⟩ := ((D.sum E.reverse).sum F.reverse).exists_isBordantMap_const x₀ (by
    rw [hc, hF, map_add, map_sub, hw, h₁, h₂]
    abel)
  have h3 : SingularBordismGroup.mk f + -SingularBordismGroup.mk g + -SingularBordismGroup.mk h ∈
      constantClasses X x₀ :=
    ((SingularBordismGroup.mk_sumMap _ _).trans (congrArg₂ _
      ((SingularBordismGroup.mk_sumMap _ _).trans (congrArg₂ _ rfl
        (SingularBordismGroup.mk_reverse g))) (SingularBordismGroup.mk_reverse h))) ▸
      mk_mem_constantClasses hL
  have h4 := add_mem h3 hK
  rwa [neg_add_cancel_right, ← sub_eq_add_neg] at h4

/-- **Maps with the same class in homology are bordant**, if the manifolds have the same class in
the bordism group. -/
theorem isBordantMap_of_mk_eq [PathConnectedSpace X] {M N : ClosedOrientedManifold 4}
    {f : C(M.carrier, X)} {g : C(N.carrier, X)} {y : singularChain M.carrier 4}
    {z : singularChain N.carrier 4} (hy : Manifold.IsFundamentalCycle M.orientation y)
    (hz : Manifold.IsFundamentalCycle N.orientation z) {w : singularChain X 5}
    (hw : singularChainBoundary X 5 w = singularChainPush 4 f y - singularChainPush 4 g z)
    (h : BordismGroup.mk M = BordismGroup.mk N) : IsBordantMap f g := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  obtain ⟨θ, hθ⟩ := sub_mem_constantClasses x₀ hy hz hw
  have h1 : SingularBordismGroup.toBordismGroup X 4 (SingularBordismGroup.map
      (ContinuousMap.const Unit x₀) θ) = SingularBordismGroup.equivBordismGroup Unit 4 θ := by
    obtain ⟨L, k, rfl⟩ := SingularBordismGroup.exists_eq_mk θ
    rw [SingularBordismGroup.map_mk, SingularBordismGroup.toBordismGroup_mk,
      SingularBordismGroup.equivBordismGroup_mk]
  rw [hθ, map_sub, SingularBordismGroup.toBordismGroup_mk, SingularBordismGroup.toBordismGroup_mk,
    h, sub_self] at h1
  rw [(map_eq_zero_iff _ (SingularBordismGroup.equivBordismGroup Unit 4).injective).1 h1.symm,
    map_zero] at hθ
  exact SingularBordismGroup.mk_eq_mk_iff.1 (sub_eq_zero.1 hθ.symm)

/-- **Maps of closed oriented four-manifolds with the same signature to a path connected space are
bordant if they have the same class in homology.** -/
theorem isBordantMap_of_signature_eq [PathConnectedSpace X] {M N : ClosedOrientedManifold 4}
    {f : C(M.carrier, X)} {g : C(N.carrier, X)} {y : singularChain M.carrier 4}
    {z : singularChain N.carrier 4} (hy : Manifold.IsFundamentalCycle M.orientation y)
    (hz : Manifold.IsFundamentalCycle N.orientation z) {w : singularChain X 5}
    (hw : singularChainBoundary X 5 w = singularChainPush 4 f y - singularChainPush 4 g z)
    (h : BordismPresentation.Signature.signature M = BordismPresentation.Signature.signature N) :
    IsBordantMap f g := by
  refine isBordantMap_of_mk_eq hy hz hw (sub_eq_zero.1 ?_)
  rw [← BordismPresentation.Signature.signatureHom_eq_zero_iff, map_sub,
    BordismPresentation.Signature.signatureHom_mk, BordismPresentation.Signature.signatureHom_mk, h,
    sub_self]

end FurtherTheorems.StableTheory
