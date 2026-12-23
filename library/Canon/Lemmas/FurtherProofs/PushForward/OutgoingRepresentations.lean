/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PushPullExists
import Canon.Lemmas.FurtherProofs.PushForward.RepMultiples
import Canon.Lemmas.FurtherProofs.PushForward.TransportedRepresentations

/-!
# Representations at the outgoing circles of a surface

Over the flat connections of a surface the parallel transport between the base points of two
outgoing circles identifies the bundles of a representation at these points.  The push-forward along
the correspondence of the surface is linear over the representation ring, and multiplication with
the Thom class and with the class of a point is injective; so a representation acts on the values of
the push-forward in the same way at every outgoing circle.

## Main results

* `KTheory.ConjugationTwisting.repAct_eq_of_isTubePush`
-/

open Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory

namespace CompactOperatorBundle

section product

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {r : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))}

/-- If a class of representations kills a class, then it kills the products. -/
theorem Pairing.IsProduct.repAct_eq_zero {f : EquivariantMap G (X₁ × X₂) X}
    {μ : Pairing τ₁ τ₂ τ f} {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z : equivariantK0 τ.action} (h : μ.IsProduct x y z) (hr : KTheory.repAct r x = 0) :
    KTheory.repAct r z = 0 :=
  Pairing.IsProduct.unique (hr ▸ h.repAct r)
    (μ.isProduct_zero_left h.isHomeomorph h.augmentation_right)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- If a class of representations kills the product with the class of a point, then it kills the
class. -/
theorem Pairing.IsProduct.repAct_eq_zero_of_point [Unique X₂]
    {τ : CompactOperatorBundle G X₁ H P} {ν : Pairing τ₁ τ₂ τ EquivariantMap.fst}
    {c₀ : equivariantK0 τ₂.action}
    (hc₀ : τ₂.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀)
    {x : equivariantK0 τ₁.action} {z : equivariantK0 τ.action} (h : ν.IsProduct x c₀ z)
    (hx : x ∈ τ₁.twistedK) (hr : KTheory.repAct r z = 0) : KTheory.repAct r x = 0 := by
  have h1 := h.repAct r
  rw [hr] at h1
  exact (existsUnique_isProduct_point ν hc₀ (zero_mem _)).unique ⟨repAct_mem_twistedK hx r, h1⟩
    ⟨zero_mem _, ν.isProduct_zero_left h.isHomeomorph h.augmentation_right⟩

/-- The pull-back along a homeomorphism is injective. -/
theorem pullbackK0_injective [T2Space X] (f : EquivariantMap G X₁ X) (hf : IsHomeomorph f.1)
    (hfp : IsProperMap f.1) : Function.Injective (τ.pullbackK0 f hfp) := by
  have hb := τ.isBundleMap_pullback f
  refine Function.LeftInverse.injective (g := hb.push hf.isOpenEmbedding) fun y =>
    (k0_map_map_eq _ _ _ _ (AlgHom.id ℂ _) (fun _ _ => rfl) (fun r => ?_) y).trans (k0_map_id _ y)
  have hi := (hb.isOpenEmbedding hf.isOpenEmbedding).injective
  have h : ((sectionUnitMap (hb.extendSection hf.isOpenEmbedding)).comp (τ.pullbackUnit f hfp)) =
      AlgHom.id ℂ _ := Unitization.algHom_ext'' fun s => by
    have hs : hb.extendSection hf.isOpenEmbedding (τ.pullbackSection f hfp s) = s :=
      Subtype.ext (funext fun p => by
        obtain ⟨y, hy⟩ := hf.surjective (τ.proj p)
        exact hi.extend_apply (τ.pullbackSection f hfp s).1 0 (⟨(y, p), hy⟩ : τ.PullbackFrames f))
    simp [pullbackUnit, sectionUnitMap, hs]
  exact DFunLike.congr_fun h r

/-- If a class of representations kills the pull-back of a class, then it kills the class. -/
theorem repAct_eq_zero_of_pullbackK0 [T2Space X] {f : EquivariantMap G X₁ X}
    (hf : IsHomeomorph f.1) {hfp : IsProperMap f.1} {y : equivariantK0 τ.action}
    (h : repAct r (τ.pullbackK0 f hfp y) = 0) : repAct r y = 0 :=
  pullbackK0_injective f hf hfp (((map_repAct _ _ r y).trans h).trans (map_zero _).symm)

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V]
  [ContinuousSMul G V] {q : V → ℝ} {S : SpinorModule G V q}

/-- If a class of representations kills the image of a class under a Thom isomorphism, then it
kills the class. -/
theorem IsThomImage.repAct_eq_zero {f : EquivariantMap G X₁ X}
    {x : equivariantK0 (τ.pullback f).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) f)).action} (h : τ.IsThomImage f S x z)
    (hx : x ∈ (τ.pullback f).twistedK)
    (h0 : ∃! y : (τ.pullback f).twistedK, τ.IsThomImage f S y
      (0 : equivariantK0 (τ.pullback (compFst (V := V) f)).action)) (hr : repAct r z = 0) :
    repAct r x = 0 := by
  have h1 := Pairing.IsProduct.repAct h r
  rw [hr] at h1
  exact congrArg Subtype.val (h0.unique (y₁ := ⟨_, repAct_mem_twistedK hx r⟩) (y₂ := 0) h1
    ((τ.scalarPairing f).isProduct_zero_left IsHomeomorph.id S.augmentation_thomClass_eq_zero))

omit [IsTopologicalGroup G] [CompactSpace G] in
/-- If a class of representations kills a class, then it kills the push-forwards. -/
theorem IsTubularPushforward.repAct_eq_zero [T2Space X₂] {b : EquivariantMap G X₂ X}
    {j : EquivariantMap G (X₁ × V) X₂} {hj : IsOpenEmbedding j.1} {κ} {c : equivariantK0 τ₁.action}
    {x : equivariantK0 (τ.pullback b).action} (h : τ.IsTubularPushforward b j hj κ S c x)
    (hr : KTheory.repAct r c = 0) : KTheory.repAct r x = 0 := by
  obtain ⟨v, hv, rfl⟩ := h
  exact (map_repAct _ _ r v).symm.trans ((congrArg _ (hv.repAct_eq_zero hr)).trans (map_zero _))

end product

end CompactOperatorBundle

namespace ConjugationTwisting

open CompactOperatorBundle LieAlgebra.IsKilling

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  [CompactSpace G] {L : Type} [LieRing L] [LieAlgebra ℂ L] [LieAlgebra.IsKilling ℂ L]
  [FiniteDimensional ℂ L] {φ : L →ₗ[ℂ] Matrix n n ℂ} {g p m d : ℕ} {H P : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G (Conjugation G) H P}
  {T : PowerSystem τ d}

section actions

open FurtherProofs.PushForward

attribute [local instance 10000] baseGroup baseMonoid conjugationAction powerMonoid circlesAction
  connectionAction sourceAction targetAction

-- The frames carry their actions through several layers of products; the linter of variables reads
-- the proof term as a tree, which takes minutes.
set_option maxHeartbeats 2000000 in
set_option linter.unusedSectionVars false in
/-- If a class of representations kills the pull-back of a class to the connections of a surface,
then it kills the push-forwards. -/
private theorem repAct_eq_zero_of_isTubePush
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {O : NormalSpinors G g p m d} {x : T.CirclesK p} {y : T.CirclesK (m + 1)}
    (hxy : IsTubePush T O x y) (r : equivariantK0 (1 : (Fin (m + 1) → G) →* (ℂ →ₐ[ℂ] ℂ)))
    (hr : repAct r (inPull (g := g) (m := m) T x.val) = 0) : repAct r y.val = 0 := by
  classical
  obtain ⟨Q₀, _, _, σ₀, c₀, Q', _, _, τ', ν', y', Q, _, _, σ, ν, c, π, j, hj, z, hc₀, hy', hc, -,
    ⟨_, hz⟩, hthom⟩ := hxy
  have h1 : repAct r z = 0 := hz.repAct_eq_zero (hc.repAct_eq_zero hr)
  obtain ⟨_, _, _, _, _, -, -, hF⟩ := LieStrata.exists_isCompactFrame hG
  have hya : τ'.augmentation y' = 0 := Pairing.IsProduct.augmentation_product hy'
  have h2 : repAct r y' = 0 :=
    repAct_eq_zero_of_pullbackK0 IsHomeomorph.id (hthom.repAct_eq_zero
      (τ'.pullbackK0_mem_twistedK _ _ hya)
      (τ'.existsUnique_isThomImage_pi hF (circlesId G d (m + 1)) O.target 0) h1)
  exact Pairing.IsProduct.repAct_eq_zero_of_point hc₀ hy' y.2 h2

/-- **A representation acts in the same way at every outgoing circle** on the classes over the
connections of a surface. -/
private theorem repAct_inPull_eq {x : equivariantK0 (T.twisting p).action}
    (hx : x ∈ (T.twisting p).twistedK) (f : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ)))
    (k : Fin (m + 1)) :
    repAct (repPull (factorHom G k) f) (inPull (g := g) (m := m) T x) =
      repAct (repPull (factorHom G 0) f) (inPull T x) := by
  have hx : inPull T x ∈ (inSystem (g := g) (m := m) T).twistedK :=
    pullbackK0_mem_twistedK _ _ _ (alongK0_mem_twistedK _ _ hx)
  induction k using Fin.cases with
  | zero => rfl
  | succ k =>
    have hδ : Continuous fun x : SurfaceConnection G g p m => x.transport (.inr (.inr k)) :=
      (continuous_apply _).comp continuous_fst
    exact repAct_repPull_eq (τ := inSystem T) (factorHom G 0) (factorHom G k.succ)
      (hδ.comp continuous_fst) (fun _ _ => rfl) hx f

end actions

-- The frames of the pull-backs carry their actions through several layers of products.
set_option maxHeartbeats 2000000 in
/-- **Representations at the outgoing circles of a surface act in the same way** on its values: the
parallel transport between two base points identifies the bundles of a representation there. -/
theorem repAct_eq_of_isTubePush (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ)
    {O : NormalSpinors G g p m d} {x : T.CirclesK p} {y : T.CirclesK (m + 1)}
    (hxy : IsTubePush T O x y) (f : equivariantK0 (1 : G →* (ℂ →ₐ[ℂ] ℂ))) (k : Fin (m + 1)) :
    repAct (repPull (factorHom G k) f) y.val = repAct (repPull (factorHom G 0) f) y.val := by
  have h1 := repAct_eq_zero_of_isTubePush hG hxy
    (repPull (factorHom G k) f - repPull (factorHom G 0) f)
    ((DFunLike.congr_fun (map_sub repAct _ _) _).trans (sub_eq_zero.2 (repAct_inPull_eq x.2 f k)))
  exact sub_eq_zero.1 ((DFunLike.congr_fun (map_sub repAct _ _) y.val).symm.trans h1)

end ConjugationTwisting

end KTheory
