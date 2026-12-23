/-
The product of two states of finite gauge theory: the relation of the proofs and the official
product.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.Links2.Proofs.FiniteGauge.TwistedState
import Canon.Other.Proofs.TQFT.FiniteGauge.BordismMap
import Canon.Published2.FiniteGauge.ProductState

/-!
# The product of two states

In the proofs a state of a disjoint union is the product of states of the two parts if it has the
products of their values, at all bundles and in all trivialisations that restrict to given ones.
The official product of two states is a state of the disjoint union.  A state is a product in the
sense of the proofs exactly when its official state has the values of the official product, for
closed oriented manifolds of every dimension.

## Main results

* `Published2.Links.FiniteGauge.isProductState_iff`: the products of two states agree.
-/

open AlgebraicTopology MulOpposite groupCohomology
open BordismB (FundamentalCycle)
open BordismB.ClosedOrientedManifold (ofOther)
open scoped Manifold

noncomputable section

namespace Published2.Links.FiniteGauge

open _root_.FiniteGauge

section Points

variable {G : Type} [Group G] {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
  {P : Canon.FiniteGauge.PrincipalBundle G M} {Q : Canon.FiniteGauge.PrincipalBundle G N}
  {j : N → M} (φ : Q.Map P j)

/-- A map of bundles carries labels to labels exactly when it carries the chosen points to the
chosen points. -/
theorem label_map_eq_iff (S : ∀ x, P.proj ⁻¹' {x}) (S' : ∀ y, Q.proj ⁻¹' {y}) :
    (∀ q, label P S (φ q) = label Q S' q) ↔ ∀ y, φ (S' y) = (S (j y) : P.TotalSpace) := by
  have hj : ∀ y, P.proj (φ (S' y)) = j y := fun y =>
    (φ.proj_apply' _).trans (congrArg j (S' y).2)
  constructor
  · intro h y
    have h1 := (label_eq_iff P S (hj y) _).1 (h (S' y))
    have h2 : label Q S' (S' y) = 1 :=
      (label_eq_iff Q S' (S' y).2 1).2 (by rw [op_one, one_smul])
    rw [h2, op_one, one_smul] at h1
    exact h1.symm
  · intro h q
    refine (label_eq_iff P S (φ.proj_apply' q) _).2 ?_
    rw [← h, ← φ.map_smul', op_label_smul Q S' rfl]

variable (P) in
/-- The map of a pull-back of a bundle to the bundle. -/
def pullbackMap (f : C(N, M)) : (principalBundle.symm ((official P).pullback f)).Map P f where
  toFun := fun q : {q : N × P.TotalSpace // f q.1 = P.proj q.2} => q.1.2
  continuous' := continuous_snd.comp continuous_subtype_val
  map_smul' _ _ := rfl
  proj_apply' q := (Subtype.prop (p := fun q : N × P.TotalSpace => f q.1 = P.proj q.2) q).symm

end Points

variable {G : Type} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α) {X Y : Canon.ClosedOrientedManifold d}

/-- The fundamental cycles of a disjoint union, for the two ways to orient it. -/
theorem isFundamentalCycle_disjointUnion {y : singularChain (X.carrier ⊕ Y.carrier) d} :
    Manifold.IsFundamentalCycle (ofOther (X.disjointUnion Y)).orientation y ↔
      Manifold.IsFundamentalCycle ((ofOther X).sum (ofOther Y)).orientation y := by
  have h := congrArg Manifold.Orientation.ofOther
    (BordismB.ClosedOrientedManifold.toOther_sum_orientation (ofOther X) (ofOther Y))
  exact iff_of_eq (congrArg (fun o => Manifold.IsFundamentalCycle o y) h.symm)

section Values

variable (v : (Canon.FiniteGauge.twistedStateSpace X.orientation fun g => Additive.ofMul (α g)).1)
  (w : (Canon.FiniteGauge.twistedStateSpace Y.orientation fun g => Additive.ofMul (α g)).1)

/-- The official product of two states of the proofs, at a bundle over the disjoint union with
chosen points and at a fundamental cycle: the product of the values at the restrictions. -/
theorem productState_apply_choice
    {P : Canon.FiniteGauge.PrincipalBundle G (X.carrier ⊕ Y.carrier)}
    {Q : Canon.FiniteGauge.PrincipalBundle G X.carrier}
    {R : Canon.FiniteGauge.PrincipalBundle G Y.carrier} (iQ : Q.Map P Sum.inl)
    (iR : R.Map P Sum.inr) {S : ∀ x, P.proj ⁻¹' {x}} {SQ : ∀ x, Q.proj ⁻¹' {x}}
    {SR : ∀ y, R.proj ⁻¹' {y}} (hQ : ∀ x, iQ (SQ x) = (S (Sum.inl x) : P.TotalSpace))
    (hR : ∀ y, iR (SR y) = (S (Sum.inr y) : P.TotalSpace))
    (yQ : FundamentalCycle (ofOther X)) (yR : FundamentalCycle (ofOther Y)) :
    Published2.FiniteGauge.productState (twistedStateEquiv hα (ofOther X) v)
        (twistedStateEquiv hα (ofOther Y) w) ((official P).toPathTransport S)
        (sumChainEquiv d (yQ.chain, yR.chain)) =
      v.1 Q.isoClass ⟨Q, rfl⟩ (choiceEquiv (Y := ofOther X) Q (SQ, yQ)) *
        w.1 R.isoClass ⟨R, rfl⟩ (choiceEquiv (Y := ofOther Y) R (SR, yR)) := by
  have eQ := PrincipalBundleB.toPathTransport_eq_comap (official P) (official Q)
    ContinuousMap.sumInl iQ.continuous' iQ.map_smul' iQ.proj_apply' S SQ hQ
  have eR := PrincipalBundleB.toPathTransport_eq_comap (official P) (official R)
    ContinuousMap.sumInr iR.continuous' iR.map_smul' iR.proj_apply' S SR hR
  have ec := (sumChainEquiv d).symm_apply_apply (yQ.chain, yR.chain)
  refine Eq.trans ?_ (congrArg₂ (· * ·) (twistedStateEquiv_apply hα (ofOther X) v Q SQ yQ)
    (twistedStateEquiv_apply hα (ofOther Y) w R SR yR))
  exact congrArg₂ (· * ·)
    (congrArg₂ (fun τ c => twistedStateEquiv hα (ofOther X) v τ c) eQ.symm (congrArg Prod.fst ec))
    (congrArg₂ (fun τ c => twistedStateEquiv hα (ofOther Y) w τ c) eR.symm (congrArg Prod.snd ec))

/-- **The products of two states agree**: a state of a disjoint union is the product of two states
in the sense of the proofs exactly when the official state that belongs to it has the values of the
official product. -/
theorem isProductState_iff
    (u : (Canon.FiniteGauge.twistedStateSpace (X.disjointUnion Y).orientation
      fun g => Additive.ofMul (α g)).1) :
    Canon.FiniteGauge.IsProductState (fun g => Additive.ofMul (α g)) v w u ↔
      ∀ (τ : PathTransport (X.carrier ⊕ Y.carrier) G)
        (y : singularChain (X.carrier ⊕ Y.carrier) d),
        twistedStateEquiv hα (ofOther (X.disjointUnion Y)) u τ y =
          Published2.FiniteGauge.productState (twistedStateEquiv hα (ofOther X) v)
            (twistedStateEquiv hα (ofOther Y) w) τ y := by
  have hchain : ∀ (yQ : FundamentalCycle (ofOther X)) (yR : FundamentalCycle (ofOther Y)),
      otherChainEquiv (X.carrier ⊕ Y.carrier) d (sumChainEquiv d (yQ.chain, yR.chain)) =
        Canon.pushChain ⟨Sum.inl, continuous_inl⟩ d (otherChainEquiv X.carrier d yQ.chain) +
          Canon.pushChain ⟨Sum.inr, continuous_inr⟩ d (otherChainEquiv Y.carrier d yR.chain) :=
    fun yQ yR => (map_add _ _ _).trans (congrArg₂ (· + ·)
      (otherChainEquiv_mapDomain ContinuousMap.sumInl yQ.chain)
      (otherChainEquiv_mapDomain ContinuousMap.sumInr yR.chain))
  constructor
  · intro h τ y
    by_cases hy : Manifold.IsFundamentalCycle (ofOther (X.disjointUnion Y)).orientation y
    · have : LocallyPathConnectedSpace (X.carrier ⊕ Y.carrier) :=
        ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡 d) _
      obtain ⟨P, S, rfl⟩ := PrincipalBundleB.exists_toPathTransport_eq
        (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡 d)
          (X.carrier ⊕ Y.carrier)) τ
      obtain ⟨⟨yQ, yR⟩, rfl⟩ := (sumChainEquiv d).surjective y
      have hy' := Published2.FiniteGauge.isFundamentalCycle_sumChainEquiv.1
        (isFundamentalCycle_disjointUnion.1 hy)
      have h1 := twistedStateEquiv_apply hα (ofOther (X.disjointUnion Y)) u
        (principalBundle.symm P) S ⟨_, hy⟩
      refine h1.trans ((h (principalBundle.symm P) _ _ (pullbackMap _ ContinuousMap.sumInl)
        (pullbackMap _ ContinuousMap.sumInr) _
        (choiceEquiv (Y := ofOther X) _ (P.pullbackPoints ContinuousMap.sumInl S, ⟨yQ, hy'.1⟩))
        (choiceEquiv (Y := ofOther Y) _ (P.pullbackPoints ContinuousMap.sumInr S, ⟨yR, hy'.2⟩))
        ?_ ?_ ?_).trans ?_)
      · exact (label_map_eq_iff _ _ _).2 fun _ => rfl
      · exact (label_map_eq_iff _ _ _).2 fun _ => rfl
      · exact hchain ⟨yQ, hy'.1⟩ ⟨yR, hy'.2⟩
      · exact (productState_apply_choice hα v w (pullbackMap _ ContinuousMap.sumInl)
          (pullbackMap _ ContinuousMap.sumInr) (fun _ => rfl) (fun _ => rfl) ⟨yQ, hy'.1⟩
          ⟨yR, hy'.2⟩).symm
    · refine ((twistedStateEquiv hα (ofOther (X.disjointUnion Y)) u).2.1 τ y hy).trans ?_
      exact ((Published2.FiniteGauge.productState (twistedStateEquiv hα (ofOther X) v)
        (twistedStateEquiv hα (ofOther Y) w)).2.1 τ y
          (mt isFundamentalCycle_disjointUnion.2 hy)).symm
  · intro h P Q R iQ iR t tQ tR hl hr hc
    obtain ⟨⟨S, y⟩, rfl⟩ := (choiceEquiv (Y := ofOther (X.disjointUnion Y)) P).surjective t
    obtain ⟨⟨SQ, yQ⟩, rfl⟩ := (choiceEquiv (Y := ofOther X) Q).surjective tQ
    obtain ⟨⟨SR, yR⟩, rfl⟩ := (choiceEquiv (Y := ofOther Y) R).surjective tR
    have ec : y.chain = sumChainEquiv d (yQ.chain, yR.chain) :=
      (otherChainEquiv (X.carrier ⊕ Y.carrier) d).injective (hc.trans (hchain yQ yR).symm)
    refine (twistedStateEquiv_apply hα (ofOther (X.disjointUnion Y)) u P S y).symm.trans
      ((h _ _).trans (Eq.trans ?_ (productState_apply_choice hα v w iQ iR
        ((label_map_eq_iff iQ S SQ).1 hl) ((label_map_eq_iff iR S SR).1 hr) yQ yR)))
    exact congrArg (Published2.FiniteGauge.productState (twistedStateEquiv hα (ofOther X) v)
      (twistedStateEquiv hα (ofOther Y) w) ((official P).toPathTransport S)) ec

end Values

end Published2.Links.FiniteGauge
