/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellFilling
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.CellHomology
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.NullBordant

/-!
# Singular chains represented by compact manifolds

Let `f : N → X` be a map of a closed oriented manifold of dimension one, two or three, and let `b`
be a singular chain of `X` whose boundary is the image of a fundamental cycle of `N`. Then `N` is
the boundary of a compact oriented manifold `W`, and `f` extends to a map `F : W → X` which
represents `b`: the image of a fundamental chain of `W` differs from `b` by a boundary.

The chain `b` has a filling by a compact manifold whose boundary `K` is mapped by a cellular map
with the same chain as `f`. So `K` and `N` are bordant in the complex of the cells. This complex has
no homology in the dimension of the bordism, which contributes nothing to the class.

## Main results

* `FurtherTheorems.StableTheory.exists_bordism_of_boundary_eq`: the manifold `W` and its map.
-/

open scoped Manifold ContDiff
open Set Function BordismB AlgebraicTopology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- **Cellular maps with the same chain are bordant in a complex**, and the bordism has no class. -/
theorem CellularMap.exists_bordism_of_chain_eq (hn : n + 1 ≤ 3)
    {M N : ClosedOrientedManifold (n + 1)} {f : C(M.carrier, X)} {g : C(N.carrier, X)}
    {D : CellularMap M f} {E : CellularMap N g} {y : singularChain M.carrier (n + 1)}
    {z : singularChain N.carrier (n + 1)} (hy : D.IsCellCycle y) (hz : E.IsCellCycle z)
    (h : D.chain = E.chain) :
    ∃ (W : BordismB M N) (F : C(W.carrier, X)) (w : singularChain W.carrier (n + 1 + 1))
      (e : singularChain X (n + 1 + 2)), F.comp W.inEnd = f ∧ F.comp W.outEnd = g ∧
        Manifold.IsFundamentalCycle W.orientation w ∧
        singularChainBoundary W.carrier (n + 1 + 1) w =
          singularChainPush (n + 1) W.outEnd z - singularChainPush (n + 1) W.inEnd y ∧
        singularChainBoundary X (n + 1 + 2) e = singularChainPush (n + 1 + 1) F w := by
  let f' : C(M.reverse.carrier, X) := f
  let D' : CellularMap M.reverse f' := D.reverse
  let T : CellularMap (N.sum M.reverse) (sumMap g f') := E.sum D'
  have hT : T.chain = 0 := (CellularMap.chain_sum E D').trans (by
    rw [show D'.chain = -D.chain from D.chain_reverse, h, add_neg_cancel])
  let a : C(N.carrier, realize T.cells) :=
    T.toRealize.comp (⟨Sum.inl, continuous_inl⟩ : C(N.carrier, (N.sum M.reverse).carrier))
  let b' : C(M.reverse.carrier, realize T.cells) := T.toRealize.comp
    (⟨Sum.inr, continuous_inr⟩ : C(M.reverse.carrier, (N.sum M.reverse).carrier))
  let b : C(M.carrier, realize T.cells) := b'
  have h1 : SingularBordismGroup.mk a + -SingularBordismGroup.mk b = 0 := by
    refine (SingularBordismGroup.mk_sumMap a b').symm.trans (Eq.trans ?_
      (SingularBordismGroup.mk_eq_mk (T.isBordantMap_emptyMap (Nat.le_add_left 1 n) hn hT)))
    exact congrArg SingularBordismGroup.mk (ContinuousMap.ext (by rintro (x | x) <;> rfl))
  obtain ⟨W, G, hGb, hGa⟩ :=
    SingularBordismGroup.mk_eq_mk_iff.1 (add_neg_eq_zero.1 h1).symm
  have hGb' : G.comp W.inEnd = b := ContinuousMap.ext hGb
  have hGa' : G.comp W.outEnd = a := ContinuousMap.ext hGa
  obtain ⟨w, hw, hdw⟩ := W.exists_isFundamentalCycle_boundary_eq hy.1 hz.1
  -- the image of the bordism in the complex is a cycle
  have hcyc : singularChainBoundary (realize T.cells) (n + 1 + 1)
      (singularChainPush (n + 1 + 1) G w) = 0 := by
    refine singularChainPush_injective (n + 1) (f := ⟨Subtype.val, continuous_subtype_val⟩)
      Subtype.val_injective ?_
    refine (congrArg (singularChainPush (n + 1) _)
      ((singularChainBoundary_singularChainPush (n + 1 + 1) G w).trans
        (congrArg (singularChainPush (n + 1) G) hdw))).trans ?_
    rw [map_sub, ← singularChainPush_comp, ← singularChainPush_comp, hGb', hGa', map_sub, map_zero,
      ← singularChainPush_comp, ← singularChainPush_comp, sub_eq_zero]
    exact hz.2.trans ((congrArg (coordChain X (n + 1)) h.symm).trans hy.2.symm)
  obtain ⟨v, hv⟩ := exists_boundary_eq_realize T.cells T.isFaceClosed T.dim_le hcyc
  refine ⟨W, (evaluate T.cells).comp G, w, singularChainPush (n + 1 + 2) (evaluate T.cells) v,
    ?_, ?_, hw, hdw, ?_⟩
  · rw [ContinuousMap.comp_assoc, hGb']
    exact ContinuousMap.ext fun x => DFunLike.congr_fun T.evaluate_comp_toRealize (Sum.inr x)
  · rw [ContinuousMap.comp_assoc, hGa']
    exact ContinuousMap.ext fun x => DFunLike.congr_fun T.evaluate_comp_toRealize (Sum.inl x)
  · refine (singularChainBoundary_singularChainPush (n + 1 + 2) _ v).trans
      ((congrArg (singularChainPush (n + 1 + 1) _) hv).trans ?_)
    exact (singularChainPush_comp _ _ _ _).symm

/-- **A singular chain whose boundary is a closed manifold is represented by a compact manifold.**
If the boundary of the chain `b` is the image of a fundamental cycle `y` of the closed oriented
manifold `N` of dimension one, two or three under `f : N → X`, then `N` bounds a compact oriented
manifold `W`, and `f` extends to a map `F` of `W` which sends a fundamental chain of `W` with
boundary `y` to `b`, up to a boundary. -/
theorem exists_bordism_of_boundary_eq [Nonempty X] (hn : n + 1 ≤ 3)
    {N : ClosedOrientedManifold (n + 1)} (f : C(N.carrier, X))
    {y : singularChain N.carrier (n + 1)} (hy : Manifold.IsFundamentalCycle N.orientation y)
    {b : singularChain X (n + 1 + 1)}
    (hb : singularChainBoundary X (n + 1 + 1) b = singularChainPush (n + 1) f y) :
    ∃ (W : BordismB (ClosedOrientedManifold.empty (n + 1)) N) (F : C(W.carrier, X))
      (w : singularChain W.carrier (n + 1 + 1)) (e : singularChain X (n + 1 + 2)),
        F.comp W.outEnd = f ∧ Manifold.IsFundamentalCycle W.orientation w ∧
        singularChainBoundary W.carrier (n + 1 + 1) w = singularChainPush (n + 1) W.outEnd y ∧
        singularChainBoundary X (n + 1 + 2) e = singularChainPush (n + 1 + 1) F w - b := by
  -- a cellular structure of the map, for another fundamental cycle
  obtain ⟨E, z, hE, hEz⟩ := exists_isCellCycle N f
  obtain ⟨v, hv⟩ := N.exists_boundary_eq_sub hy hE.1
  replace hv : singularChainBoundary N.carrier (n + 1 + 1) v = z - y := hv
  -- a filling of the corrected chain
  let c : singularChain X (n + 1 + 1) := b + singularChainPush (n + 1 + 1) f v
  have hc : singularChainBoundary X (n + 1 + 1) c = E.chain := by
    have h1 : singularChainBoundary X (n + 1 + 1) (singularChainPush (n + 1 + 1) f v) =
        singularChainPush (n + 1) f (z - y) :=
      (singularChainBoundary_singularChainPush (n + 1 + 1) f v).trans
        (congrArg (singularChainPush (n + 1) f) hv)
    rw [map_add, hb, h1, map_sub, hEz]
    exact add_sub_cancel _ _
  obtain ⟨K⟩ := nonempty_cellFilling hn c
  obtain ⟨W', F', w', e', hF₁, hF₂, hw', hdw', he'⟩ := CellularMap.exists_bordism_of_chain_eq hn
    K.isCellCycle_cycle hE (K.chain_cells.trans hc)
  -- the two pieces glued along the common boundary
  let G := glue K.bordism W'
  let F : C(G.carrier, X) := ⟨GluedSpace.desc K.extension F' fun x =>
      DFunLike.congr_fun (K.extension_comp_outEnd.trans hF₁.symm) x,
    GluedSpace.continuous_desc _ K.extension.continuous F'.continuous⟩
  have hG := isGluing_glue K.bordism W'
  obtain ⟨hu, hdu⟩ := hG.isFundamentalCycle K.isFundamentalCycle_chain hw' (y := 0)
    (K.boundary_chain.trans (by rw [map_zero, sub_zero])) hdw'
  let u : singularChain G.carrier (n + 1 + 1) :=
    singularChainPush (n + 1 + 1) ⟨_, hG.continuous_left⟩ K.chain +
      singularChainPush (n + 1 + 1) ⟨_, hG.continuous_right⟩ w'
  replace hdu : singularChainBoundary G.carrier (n + 1 + 1) u =
    singularChainPush (n + 1) G.outEnd z := hdu.trans (by rw [map_zero, sub_zero])
  have hFu : singularChainPush (n + 1 + 1) F u = singularChainPush (n + 1 + 1) K.extension K.chain +
      singularChainPush (n + 1 + 1) F' w' := by
    refine (map_add _ _ _).trans (congrArg₂ _ ?_ ?_) <;>
    exact (singularChainPush_comp _ _ _ _).symm
  -- the source of the filling has no points
  let φ : (ClosedOrientedManifold.empty (n + 1)).carrier ≃ₘ^∞⟮𝓡 (n + 1), 𝓡 (n + 1)⟯
      K.source.carrier :=
    have := K.isEmpty_source
    { toEquiv := Equiv.equivOfIsEmpty _ _
      contMDiff_toFun := isEmptyElim
      contMDiff_invFun := isEmptyElim }
  have hdv : singularChainBoundary G.carrier (n + 1 + 1)
      (singularChainPush (n + 1 + 1) G.outEnd v) = singularChainPush (n + 1) G.outEnd (z - y) :=
    (singularChainBoundary_singularChainPush (n + 1 + 1) G.outEnd v).trans
      (congrArg (singularChainPush (n + 1) G.outEnd) hv)
  refine ⟨G.relabelIn φ isEmptyElim, F, u - singularChainPush (n + 1 + 1) G.outEnd v,
    K.difference + e', hF₂, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    refine hu.add_of_mem_boundary (Submodule.neg_mem _
      (singularChainPush_mem_singularChainsIn_of_forall (n + 1 + 1) G.outEnd (fun x => ?_) v))
    rw [G.boundary_eq]
    exact Or.inr ⟨(Manifold.halfLineMk 0, x), (halfLine_coord_eq_zero_iff _).2 rfl, rfl⟩
  · refine (map_sub (singularChainBoundary G.carrier (n + 1 + 1)) _ _).trans
      ((congrArg₂ _ hdu hdv).trans ?_)
    rw [← map_sub, sub_sub_cancel]
    rfl
  · refine (map_add (singularChainBoundary X (n + 1 + 2)) _ _).trans
      ((congrArg₂ _ K.boundary_difference he').trans ?_)
    have h1 : singularChainPush (n + 1 + 1) F (singularChainPush (n + 1 + 1) G.outEnd v) =
        singularChainPush (n + 1 + 1) f v :=
      (singularChainPush_comp _ _ _ _).symm.trans
        (congrArg (singularChainPush (n + 1 + 1) · v) hF₂)
    refine Eq.trans ?_ (congrArg (· - b) (map_sub (singularChainPush (n + 1 + 1) F) u _).symm)
    rw [hFu, h1]
    simp only [c]
    show _ - (b + _) + _ = _
    abel

end FurtherTheorems.StableTheory
