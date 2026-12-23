/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting.SectionsProduct
import Canon.Lemmas.FurtherProofs.PushForward.ThomLines
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ChartPush
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.CollapseClass
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.LineClassMap
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ScalarProduct

/-!
# The push-forward of products with the Thom class of the squares

The product of a class of a representation with a class of the squares around the unit of the tori,
extended by zero, has the push-forward of the pull-back of the class of the squares along the
collapse of their complement.

## Main results

* `KTheory.CompactOperatorBundle.TorusFrames.push_scalarPush_of_isProduct`: the comparison.
-/

noncomputable section

open Topology InnerProductSpace
open scoped ZeroAtInfty OnePoint

namespace KTheory

open CompactOperatorBundle

section ChartField

variable {K H κ : Type} [Group K] [TopologicalSpace K] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype κ] {π : K → unitary (H →L[ℂ] H)} {v₀ : H}
  {ν : K → ℂ} (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (π k : H →L[ℂ] H) v₀ = ν k • v₀)
  {r : ℝ → ℝ} (hr : Continuous r) (hmono : StrictMono r) (hπ : ∀ t, |r t| < Real.pi)

/-- The scalar functions on the squares, extended by zero, times a line. -/
def chartField : (trivialTwisting K (TorusPlane K κ) ℂ).Sections →ₙₐ[ℂ]
    CommutingFields (TorusPair K κ) π :=
  (lineField (TorusPair K κ) hv₀ hν).comp
    ((extendFunctions (isOpenEmbedding_torusChart_self hr hmono hπ)).comp
      (trivialTwisting K (TorusPlane K κ) ℂ).lineFunctions)

/-- The field depends continuously on the functions. -/
theorem continuous_chartField : Continuous (chartField (κ := κ) hv₀ hν hr hmono hπ) :=
  (continuous_lineField hv₀ hν).comp
    ((continuous_extendFunctions (isOpenEmbedding_torusChart_self hr hmono hπ)).comp
      (trivialTwisting K (TorusPlane K κ) ℂ).continuous_lineFunctions)

/-- The field depends equivariantly on the functions. -/
theorem isEquivariant_chartField [IsTopologicalGroup K] [CompactSpace K] :
    (trivialTwisting K (TorusPlane K κ) ℂ).sectionsAction.IsEquivariant
      (AlgAction.trivialAction K (CommutingFields (TorusPair K κ) π))
        (chartField hv₀ hν hr hmono hπ) := fun k s =>
  congrArg (lineField (TorusPair K κ) hv₀ hν)
    (isEquivariant_extendFunctions (isOpenEmbedding_torusChart_self hr hmono hπ) k s)

/-- The image of a class is that of its pull-back along the collapse of the complement. -/
theorem k0Map_chartField_eq [IsTopologicalGroup K] [CompactSpace K]
    (C : C(TorusPair K κ, OnePoint (TorusPlane K κ))) (h₁ : ∀ u, C ((torusChart K κ hr).1 u) = u)
    (h₂ : ∀ x ∉ Set.range (torusChart K κ hr).1, C x = ∞)
    (x : (trivialTwisting K (TorusPlane K κ) ℂ).sectionsAction.k0) :
    AlgAction.k0Map _ (isEquivariant_chartField hv₀ hν hr hmono hπ) x =
      AlgAction.ofUnital (lineField (TorusPair K κ) hv₀ hν) (AlgAction.apply_trivialAction _)
        (SpaceK.pullCollapse C (equivariantK0.map (scalarValues K (TorusPlane K κ))
          scalarValues_action x.1)) := by
  have he := isOpenEmbedding_torusChart_self (K := K) (κ := κ) hr hmono hπ
  have hg : (AlgAction.trivialAction K C(TorusPair K κ, ℂ)).IsEquivariant
      (AlgAction.trivialAction K (CommutingFields (TorusPair K κ) π))
        (lineField (TorusPair K κ) hv₀ hν) := fun _ _ => rfl
  rw [← AlgAction.k0Map_ofUnital (NonUnitalAlgHom.id ℂ _) (AlgAction.apply_trivialAction _)
      (lineField (TorusPair K κ) hv₀ hν) hg (lineField (TorusPair K κ) hv₀ hν)
      (AlgAction.apply_trivialAction _) (fun _ => rfl),
    ← k0Map_extendFunctions_eq he C h₁ h₂ x, AlgAction.k0Map_k0Map]
  rfl

end ChartField

namespace CompactOperatorBundle.TorusFrames

variable {K B H P κ W V : Type} [TopologicalSpace B] [T2Space B] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K] [MulAction K B] [ContinuousSMul K B]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K B H P} [Fintype κ]
  [AddCommGroup W] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
  [DistribMulAction K W] [ContinuousSMul K W] [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [T2Space V] [MulAction K V] [ContinuousSMul K V] (D : τ.TorusFrames κ W V) {v₀ : H} {ν : K → ℂ}
  (hv₀ : ‖v₀‖ = 1) (hν : ∀ k, (D.π k : H →L[ℂ] H) v₀ = ν k • v₀)
  {r : ℝ → ℝ} (hr : Continuous r) (hmono : StrictMono r) (hπ : ∀ t, |r t| < Real.pi)

omit [IsTopologicalGroup K] [CompactSpace K] [LocallyCompactSpace W] in
/-- The constant line over the squares, in the two ways. -/
theorem projectionPush_const_eq (s : (trivialTwisting K (TorusPlane K κ × W) ℂ).Sections) :
    projectionPush (D.isOpenEmbedding_comp (chartMap hr hmono hπ W)
        (isOpenEmbedding_torusChart hr hmono hπ W)) (D.continuous_comp (chartMap hr hmono hπ W))
      (fun y => D.proj_baseFrame ((chartMap hr hmono hπ W).1 y).swap) (CocompactMap.id _)
      continuous_const (fun _ => (isIdempotentElem_rankOne_self hv₀).eq)
      (fun _ => by rw [norm_rankOne, hv₀, one_mul]) (fun _ => isCompactOperator_rankOne_apply v₀ v₀)
        ((trivialTwisting K (TorusPlane K κ × W) ℂ).lineFunctions s) =
      fieldPush D.isOpenEmbedding_embedding D.continuous_baseFrame D.proj_baseFrame
        (ZeroAtInftyContinuousMap.mapValues W (chartField hv₀ hν hr hmono hπ)
          (continuous_chartField hv₀ hν hr hmono hπ) (scalarCurry K (TorusPlane K κ) W s)) := by
  have hval : ∀ q, fieldPush D.isOpenEmbedding_embedding D.continuous_baseFrame D.proj_baseFrame
      (ZeroAtInftyContinuousMap.mapValues W (chartField hv₀ hν hr hmono hπ)
        (continuous_chartField hv₀ hν hr hmono hπ) (scalarCurry K (TorusPlane K κ) W s))
          (D.baseFrame q) = extendFunctions (isOpenEmbedding_torusChart_self hr hmono hπ)
        ((trivialTwisting K (TorusPlane K κ) ℂ).lineFunctions
          (scalarCurry K (TorusPlane K κ) W s q.1)) q.2 • rankOne ℂ v₀ v₀ := fun q =>
    fieldPush_frame _ _ _ _ q
  have hr₀ : ∀ q : W × TorusPair K κ, q.2 ∉ Set.range (torusChart K κ hr).1 → D.embedding q ∉
      Set.range fun y => D.embedding ((chartMap hr hmono hπ W).1 y).swap := fun q hq ⟨y, hy⟩ =>
    hq ⟨y.1, congrArg Prod.snd (D.isOpenEmbedding_embedding.injective hy)⟩
  refine Sections.ext_frames D.proj_baseFrame (fun q => ?_) fun p hp => ?_
  · rw [hval]
    by_cases hq : q.2 ∈ Set.range (torusChart K κ hr).1
    · obtain ⟨w, x⟩ := q
      obtain ⟨u, rfl⟩ := hq
      refine (projectionPush_frame _ _ _ _ _ _ _ _ _ (u, w)).trans
        (congrArg (· • rankOne ℂ v₀ v₀) ?_)
      refine (lineFunctions_eq s (u, w)).trans (Eq.trans ?_ (extendFunctions_apply _ _ u).symm)
      exact (lineFunctions_eq (scalarCurry K (TorusPlane K κ) W s w) u).symm
    · rw [extendFunctions_eq_zero _ _ hq, zero_smul]
      refine projectionPush_eq_zero _ _ _ _ _ _ _ _ _ ?_
      rw [D.proj_baseFrame]
      exact hr₀ q hq
  · refine (projectionPush_eq_zero _ _ _ _ _ _ _ _ _ fun ⟨y, hy⟩ => hp ⟨_, hy⟩).trans
      (fieldPush_eq_zero _ _ _ _ hp).symm

variable {φ : (trivialTwisting K (TorusPair K κ × W) ℂ).sectionAlgebra →ₙₐ[ℂ]
    (τ.prodSpace V).sectionAlgebra}
  (hφ : (τ.prodSpace V).IsLineMap D.J.1 (fun q => (D.F q, (D.J.1 q).2)) v₀ φ)

/-- The push-forward of a class of the squares. -/
theorem push_scalarPush_chart
    (z : (trivialTwisting K (TorusPlane K κ × W) ℂ).sectionsAction.k0) :
    hφ.push (scalarPush (chartMap hr hmono hπ W) (isOpenEmbedding_torusChart hr hmono hπ W) z.1) =
      (AlgAction.k0Map _ (isEquivariant_fieldPush D.isOpenEmbedding_embedding D.continuous_baseFrame
        D.proj_baseFrame (fun _ _ => rfl) D.embedding_smul D.smul_baseFrame)
        (AlgAction.k0Map _
          ((isEquivariant_chartField (κ := κ) hv₀ hν hr hmono hπ).mapValuesSpace (X := W)
            (continuous_chartField hv₀ hν hr hmono hπ))
          (AlgAction.k0Map (scalarCurry K (TorusPlane K κ) W) isEquivariant_scalarCurry z))).1 := by
  have h₀ := D.exists_lineField hv₀ hν
  obtain ⟨L, h₁⟩ := h₀
  obtain ⟨hL, h₁⟩ := h₁
  obtain ⟨hLu, hLw, hLk, hL₁, -⟩ := h₁
  have hi : ∀ q, L q * L q = L q := fun q => by
    obtain ⟨w, hw, h⟩ := hLw q
    rw [h]
    exact (isIdempotentElem_rankOne_self hw).eq
  have hb' : ∀ q, ‖L q‖ ≤ 1 := fun q => by
    obtain ⟨w, hw, h⟩ := hLw q
    rw [h, norm_rankOne, hw, one_mul]
  have hc : ∀ q, IsCompactOperator (L q) := fun q => by
    obtain ⟨w, hw, h⟩ := hLw q
    rw [h]
    exact isCompactOperator_rankOne_apply w w
  have hT : ∀ k, rankOne ℂ v₀ v₀ =
      (D.π k : H →L[ℂ] H) * rankOne ℂ v₀ v₀ * star (D.π k : H →L[ℂ] H) := fun k => by
    rw [mul_rankOne_eq (norm_ne_zero_iff.1 (hv₀ ▸ one_ne_zero)) (hν k) (hν k), mul_assoc,
      Unitary.mul_star_self_of_mem (D.π k).2, mul_one]
  refine (D.push_scalarPush hφ hL hi hb' hc hLk hLu (chartMap hr hmono hπ W)
    (isOpenEmbedding_torusChart hr hmono hπ W) z).trans (congrArg Subtype.val ?_)
  refine (D.k0Map_chart_eq hL hi hb' hc hLk hL₁ hr hmono hπ hv₀ hT _).trans ?_
  refine (AlgAction.k0Map_k0Map _ _ z).trans ?_
  refine Eq.trans ?_ (congrArg (AlgAction.k0Map _ _) (AlgAction.k0Map_k0Map _ _ z)).symm
  refine Eq.trans ?_ (AlgAction.k0Map_k0Map _ _ z).symm
  exact AlgAction.k0Map_congr _ _ (fun s => D.projectionPush_const_eq hv₀ hν hr hmono hπ s) z

/-- **The push-forward of a product with a class of the squares.** -/
theorem push_scalarPush_of_isProduct (C : C(TorusPair K κ, OnePoint (TorusPlane K κ)))
    (h₁ : ∀ u, C ((torusChart K κ hr).1 u) = u)
    (h₂ : ∀ x ∉ Set.range (torusChart K κ hr).1, C x = ∞) {x : ScalarK K W}
    (hx : equivariantK0.map (evalHom (∞ : OnePoint W))
      (evalInfty_onePointAction (1 : K →* (ℂ →ₐ[ℂ] ℂ)) fun _ => continuous_id)
        (equivariantK0.map (scalarValues K W) scalarValues_action x) = 0)
    (β : (trivialTwisting K (TorusPlane K κ) ℂ).sectionsAction.k0)
    (z : (trivialTwisting K (TorusPlane K κ × W) ℂ).sectionsAction.k0)
    (hz : (trivialPairing K (TorusPlane K κ) W).IsProduct β.1 x z.1) :
    hφ.push (scalarPush (chartMap hr hmono hπ W) (isOpenEmbedding_torusChart hr hmono hπ W) z.1) =
      (linePush D.isOpenEmbedding_embedding D.continuous_baseFrame D.proj_baseFrame
        (fun _ _ => rfl) D.embedding_smul D.smul_baseFrame hv₀ hν hx
          (SpaceK.pullCollapse C (equivariantK0.map (scalarValues K (TorusPlane K κ))
            scalarValues_action β.1))).1 := by
  refine (D.push_scalarPush_chart hv₀ hν hr hmono hπ hφ z).trans (congrArg Subtype.val
    (congrArg (AlgAction.k0Map _ _) ?_))
  refine (congrArg (AlgAction.k0Map _ _) (k0Map_scalarCurry_of_isProduct hx hz)).trans ?_
  refine (AlgAction.thomHom_k0Map hx (isEquivariant_chartField hv₀ hν hr hmono hπ) _
    β).symm.trans ?_
  exact congrArg (AlgAction.thomHom _ hx) (k0Map_chartField_eq hv₀ hν hr hmono hπ C h₁ h₂ β)

end CompactOperatorBundle.TorusFrames

end KTheory

end
