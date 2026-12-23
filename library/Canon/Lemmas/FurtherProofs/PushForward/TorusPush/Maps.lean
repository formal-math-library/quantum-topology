/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.FieldPush
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ScalarClasses
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.TorusField

/-!
# The push-forwards from a torus as maps of functions

The push-forwards along the frames over a product of tori, of a pulled-back class and of one that is
extended from an open subspace, are those along the functions times the field of lines at the frames
over the second torus.

## Main results

* `KTheory.CompactOperatorBundle.TorusFrames.push_scalarPull`,
  `KTheory.CompactOperatorBundle.TorusFrames.push_scalarPush`: the two push-forwards.
-/

noncomputable section

open Topology InnerProductSpace
open scoped ZeroAtInfty

namespace KTheory

/-- The change of group along the identity is a map of classes. -/
theorem restrictMap_id_eq_map {K R S : Type*} [Group K] [TopologicalSpace K] [Semiring R]
    [Algebra ℂ R] [Semiring S] [Algebra ℂ S] {σ : K →* (R →ₐ[ℂ] R)} {τ : K →* (S →ₐ[ℂ] S)}
    (f : R →ₐ[ℂ] S) (hf : ∀ k r, f (σ (MonoidHom.id K k) r) = τ k (f r))
    (hf' : ∀ k r, f (σ k r) = τ k (f r)) (x : equivariantK0 σ) :
    restrictMap hf continuous_id x = equivariantK0.map f hf' x :=
  DFunLike.congr_fun (AlgAction.k0_hom_ext (φ := restrictMap hf continuous_id)
    (ψ := equivariantK0.map f hf') fun P => by
      rw [restrictMap_of, equivariantK0.map_of]
      rfl) x

namespace CompactOperatorBundle.TorusFrames

variable {K B H P κ W V : Type} [TopologicalSpace B] [T2Space B] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MulAction K B] [ContinuousSMul K B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K B H P} [Fintype κ]
  [AddCommGroup W] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
  [DistribMulAction K W] [ContinuousSMul K W] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [T2Space V] [MulAction K V] [ContinuousSMul K V] (D : τ.TorusFrames κ W V) {v₀ : H}
  {φ : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra →ₙₐ[ℂ]
    (τ.prodSpace V).sectionAlgebra}
  (hφ : (τ.prodSpace V).IsLineMap D.J.1 (fun q => (D.F q, (D.J.1 q).2)) v₀ φ)
  {L : W × TorusPair K κ → H →L[ℂ] H} (hL : Continuous L) (hi : ∀ q, L q * L q = L q)
  (hb : ∀ q, ‖L q‖ ≤ 1) (hc : ∀ q, IsCompactOperator (L q))
  (hLk : ∀ (k : K) q, L (k • q) = (D.π k : H →L[ℂ] H) * L q * star (D.π k : H →L[ℂ] H))
  (hLu : ∀ q (u : unitary (H →L[ℂ] H)), (τ.prodSpace V).act (D.frame q) u = D.baseFrame q →
    L q = star (u : H →L[ℂ] H) * rankOne ℂ v₀ v₀ * (u : H →L[ℂ] H))

include hφ hLu in
omit [T2Space B] [IsTopologicalGroup K] [CompactSpace K] [T2Space W] [LocallyCompactSpace W]
  [T2Space V] in
/-- The values of a line map at the base frames. -/
theorem lineMap_baseFrame (a : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra)
    (q : W × TorusPair K κ) :
    (φ a).1 (D.baseFrame q) = scalarOf (a.1 (unitFrame K (q.2, q.1))) • L q := by
  obtain ⟨u, hu⟩ := (τ.prodSpace V).exists_act_eq (D.frame q) (D.baseFrame q)
    ((D.proj_frame' q).trans (D.proj_baseFrame q).symm)
  rw [hLu q u hu, ← hu]
  exact hφ.apply_act a (q.2, q.1) u

include hLu in
/-- **The push-forward of a pulled-back class.** -/
theorem push_scalarPull (x : (trivialTwisting K W ℂ).sectionsAction.k0) :
    hφ.push (scalarPull (ψ := MonoidHom.id K) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) x.1) =
      (AlgAction.k0Map _ (isEquivariant_projectionPush D.isOpenEmbedding_embedding
        D.continuous_baseFrame D.proj_baseFrame (fstCocompact W (TorusPair K κ)) D.embedding_smul
          D.smul_baseFrame (fun _ _ => rfl) hL hi hb hc hLk)
            (AlgAction.k0Map _ isEquivariant_lineFunctions x)).1 := by
  let s := scalarsComp (G := K) (K := K) (v := (Prod.snd : TorusPair K κ × W → W))
    isProperMap_snd_of_compactSpace
  have hs : ∀ k r, sectionUnitMap (φ.comp s) ((trivialTwisting K W ℂ).action k r) =
      (τ.prodSpace V).action k (sectionUnitMap (φ.comp s) r) :=
    sectionUnitMap_action _ fun k a => (congrArg φ (scalarsComp_translate (ψ := MonoidHom.id K)
      isProperMap_snd_of_compactSpace (fun _ _ => rfl) k a)).trans (hφ.map_translate k _)
  refine Eq.trans ?_ (map_sectionUnitMap_eq hs _ (fun a p => ?_) x)
  · refine (congrArg hφ.push (restrictMap_id_eq_map (sectionUnitMap s) _ (fun k r =>
      sectionUnitMap_action s (fun k a => scalarsComp_translate (ψ := MonoidHom.id K)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) k a) k r) x.1)).trans
      (k0_map_map_eq _ _ _ _ _ hs (fun r => ?_) x.1)
    exact (lift_comp_eq _ s r).symm
  · have h : (show (τ.prodSpace V).Sections from φ (s a)) =
        projectionPush D.isOpenEmbedding_embedding D.continuous_baseFrame D.proj_baseFrame
          (fstCocompact W (TorusPair K κ)) hL hi hb hc
            ((trivialTwisting K W ℂ).lineFunctions a) := by
      refine Sections.ext_frames D.proj_baseFrame (fun q => ?_) fun p hp => ?_
      · rw [projectionPush_frame]
        refine (D.lineMap_baseFrame hφ hLu (s a) q).trans (congrArg (· • L q) ?_)
        exact (lineFunctions_eq a q.1).symm
      · rw [projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hp]
        exact hφ.apply_eq_zero _ _ fun ⟨q, hq⟩ => hp ⟨(q.2, q.1), hq⟩
    exact congrArg (fun t : (τ.prodSpace V).Sections => t p) h

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [MulAction K Y]
  [ContinuousSMul K Y] (j : EquivariantMap K Y (TorusPair K κ × W)) (hj : IsOpenEmbedding j.1)

omit [T2Space B] [IsTopologicalGroup K] [CompactSpace K] [T2Space W] [LocallyCompactSpace W]
  [ContinuousSMul K W] [T2Space V] [ContinuousSMul K V] [T2Space Y] [LocallyCompactSpace Y]
  [ContinuousSMul K Y] in
include hj in
/-- The embedding of an open subspace. -/
theorem isOpenEmbedding_comp : IsOpenEmbedding fun y => D.embedding (j.1 y).swap :=
  D.isOpenEmbedding_embedding.comp
    ((Homeomorph.prodComm (TorusPair K κ) W).isOpenEmbedding.comp hj)

omit [T2Space B] [IsTopologicalGroup K] [CompactSpace K] [T2Space W] [LocallyCompactSpace W]
  [ContinuousSMul K W] [T2Space V] [ContinuousSMul K V] [T2Space Y] [LocallyCompactSpace Y]
  [ContinuousSMul K Y] in
/-- The base frames over an open subspace. -/
theorem continuous_comp : Continuous fun y => D.baseFrame (j.1 y).swap :=
  D.continuous_baseFrame.comp (continuous_swap.comp j.1.continuous)

omit [T2Space B] [IsTopologicalGroup K] [CompactSpace K] [T2Space W] [LocallyCompactSpace W]
  [ContinuousSMul K W] [T2Space V] [ContinuousSMul K V] [T2Space Y] [LocallyCompactSpace Y]
  [ContinuousSMul K Y] in
/-- The embedding of an open subspace is equivariant. -/
theorem embedding_comp_smul (k : K) (y : Y) :
    D.embedding (j.1 (k • y)).swap = k • D.embedding (j.1 y).swap :=
  (congrArg (fun q : TorusPair K κ × W => D.embedding q.swap) (j.2 k y)).trans
    (D.embedding_smul k (j.1 y).swap)

omit [T2Space B] [IsTopologicalGroup K] [CompactSpace K] [T2Space W] [LocallyCompactSpace W]
  [ContinuousSMul K W] [T2Space V] [T2Space Y] [LocallyCompactSpace Y] [ContinuousSMul K Y] in
/-- The group moves the base frames over an open subspace by the representation. -/
theorem smul_baseFrame_comp (k : K) (y : Y) : k • D.baseFrame (j.1 y).swap =
    (τ.prodSpace V).act (D.baseFrame (j.1 (k • y)).swap) (D.π k) :=
  (D.smul_baseFrame k (j.1 y).swap).trans (congrArg (fun q : TorusPair K κ × W =>
    (τ.prodSpace V).act (D.baseFrame q.swap) (D.π k)) (j.2 k y).symm)

omit [T2Space W] [LocallyCompactSpace W] [ContinuousSMul K W] [T2Space Y] in
include hLk in
/-- The functions on an open subspace times the field of lines. -/
theorem isEquivariant_comp :
    ((AlgAction.trivialAction K ℂ).zeroAtInftySpace Y).IsEquivariant (τ.prodSpace V).sectionsAction
      (projectionPush (D.isOpenEmbedding_comp j hj) (D.continuous_comp j)
        (fun y => D.proj_baseFrame (j.1 y).swap) (CocompactMap.id Y)
        (hL.comp (continuous_swap.comp j.1.continuous)) (fun y => hi (j.1 y).swap)
        (fun y => hb (j.1 y).swap) fun y => hc (j.1 y).swap) :=
  isEquivariant_projectionPush _ _ _ _ (D.embedding_comp_smul j) (D.smul_baseFrame_comp j)
    (fun _ _ => rfl) _ _ _ _
    fun k y => (congrArg (fun q : TorusPair K κ × W => L q.swap) (j.2 k y)).trans
      (hLk k (j.1 y).swap)

omit [LocallyCompactSpace W] in
include hLu in
/-- **The push-forward of a class that is extended from an open subspace.** -/
theorem push_scalarPush (y : (trivialTwisting K Y ℂ).sectionsAction.k0) :
    hφ.push (scalarPush j hj y.1) = (AlgAction.k0Map _ (D.isEquivariant_comp hL hi hb hc hLk j hj)
      (AlgAction.k0Map _ isEquivariant_lineFunctions y)).1 := by
  let s := (isBundleMap_scalar j).extendSection hj
  have hs : ∀ k r, sectionUnitMap (φ.comp s) ((trivialTwisting K Y ℂ).action k r) =
      (τ.prodSpace V).action k (sectionUnitMap (φ.comp s) r) :=
    sectionUnitMap_action _ fun k a => (congrArg φ
      ((isBundleMap_scalar j).extendSection_translate hj k a)).trans (hφ.map_translate k _)
  refine Eq.trans ?_ (map_sectionUnitMap_eq hs _ (fun a p => ?_) y)
  · refine k0_map_map_eq _ _ _ _ _ hs (fun r => ?_) y.1
    exact (lift_comp_eq _ s r).symm
  · have hp' : ∀ y, (τ.prodSpace V).proj (D.baseFrame (j.1 y).swap) = D.embedding (j.1 y).swap :=
      fun y => D.proj_baseFrame _
    have hF : Function.Injective (Prod.map j.1 (id : Frame ℂ → Frame ℂ)) :=
      hj.injective.prodMap Function.injective_id
    have h : (show (τ.prodSpace V).Sections from φ (s a)) =
        projectionPush (D.isOpenEmbedding_comp j hj) (D.continuous_comp j) hp' (CocompactMap.id Y)
          (hL.comp (continuous_swap.comp j.1.continuous)) (fun y => hi (j.1 y).swap)
          (fun y => hb (j.1 y).swap) (fun y => hc (j.1 y).swap)
          ((trivialTwisting K Y ℂ).lineFunctions a) := by
      refine Sections.ext_frames hp' (fun y => ?_) fun p hp => ?_
      · rw [projectionPush_frame]
        refine (D.lineMap_baseFrame hφ hLu (s a) (j.1 y).swap).trans
          (congrArg (· • L (j.1 y).swap) ?_)
        refine Eq.trans ?_ (lineFunctions_eq a y).symm
        exact congrArg scalarOf (hF.extend_apply a.1 0 (unitFrame K y))
      · rw [projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hp]
        by_cases h : (τ.prodSpace V).proj p ∈ Set.range D.embedding
        · obtain ⟨q, hq⟩ := h
          obtain ⟨u, rfl⟩ := (τ.prodSpace V).exists_act_eq (D.baseFrame q) p
            ((D.proj_baseFrame q).trans hq)
          have h₀ : (s a).1 (unitFrame K (q.2, q.1)) = 0 :=
            Function.extend_apply' _ _ _ fun ⟨r, hr⟩ => hp ⟨r.1, hq ▸ congrArg
              (fun x : (TorusPair K κ × W) × Frame ℂ => D.embedding x.1.swap) hr⟩
          refine ((φ (s a)).2.2.2.1 _ u).trans ?_
          rw [D.lineMap_baseFrame hφ hLu, h₀]
          simp
        · exact hφ.apply_eq_zero _ _ fun ⟨q, hq⟩ => h ⟨(q.2, q.1), hq⟩
    exact congrArg (fun t : (τ.prodSpace V).Sections => t p) h

end CompactOperatorBundle.TorusFrames

end KTheory

end
